//! Runs functions of `system.rt` on every system, for tests: what they compute, and what they make of the answers of
//! Windows, whose functions the test plays.

use super::lang::{Expr, Module, Statement, Width};
use std::collections::HashMap;

/// The functions of Windows: the memory, the name and the arguments, and the result.
type Windows<'a> = Box<dyn FnMut(&mut Memory, &str, &[i64]) -> i64 + 'a>;

/// All memory there is. The state is at the start, then what the test puts there, and frames.
pub(super) struct Memory(Vec<u8>);

impl Memory {
    fn place(&self, at: i64, size: usize) -> std::ops::Range<usize> {
        let at = usize::try_from(at).expect("an address");
        assert!(at >= 16 && at + size <= self.0.len(), "{at:#x} is not in the memory");
        at..at + size
    }

    pub(super) fn get(&self, at: i64, size: usize) -> &[u8] {
        &self.0[self.place(at, size)]
    }

    pub(super) fn set(&mut self, at: i64, bytes: &[u8]) {
        let place = self.place(at, bytes.len());
        self.0[place].copy_from_slice(bytes);
    }

    pub(super) fn units(&self, at: i64, count: usize) -> Vec<u16> {
        self.get(at, 2 * count).chunks(2).map(|c| u16::from_le_bytes([c[0], c[1]])).collect()
    }

    /// New room for these bytes.
    pub(super) fn put(&mut self, bytes: &[u8]) -> i64 {
        let at = self.0.len().next_multiple_of(16);
        self.0.resize(at + bytes.len(), 0xA5);
        self.0[at..].copy_from_slice(bytes);
        at as i64
    }
}

pub(super) fn le(units: &[u16]) -> Vec<u8> {
    units.iter().flat_map(|u| u.to_le_bytes()).collect()
}

enum Flow {
    On,
    Break,
    Continue,
    Return(i64),
}

pub(super) struct Machine<'a> {
    module: &'a Module,
    pub(super) memory: Memory,
    windows: Windows<'a>,
}

impl<'a> Machine<'a> {
    pub(super) fn new(module: &'a Module, windows: impl FnMut(&mut Memory, &str, &[i64]) -> i64 + 'a) -> Machine<'a> {
        Machine { module, memory: Memory(vec![0; 16 + module.state_size as usize]), windows: Box::new(windows) }
    }

    pub(super) fn state(&self, name: &str) -> i64 {
        16 + self.module.state(name) as i64
    }

    pub(super) fn call(&mut self, name: &str, args: &[i64]) -> i64 {
        let f = &self.module.functions[name];
        assert_eq!(args.len(), f.params.len(), "{name}");
        let top = self.memory.0.len();
        let mut names: Vec<HashMap<&str, i64>> = vec![f.params.iter().map(String::as_str).zip(args.iter().copied()).collect()];
        let flow = self.block(&f.body, &mut names);
        self.memory.0.truncate(top);
        if let Flow::Return(v) = flow {
            v
        } else {
            0
        }
    }

    fn block<'b>(&mut self, body: &'b [Statement], names: &mut Vec<HashMap<&'b str, i64>>) -> Flow
    where
        'a: 'b,
    {
        names.push(HashMap::new());
        let mut flow = Flow::On;
        for s in body {
            flow = self.statement(s, names);
            if !matches!(flow, Flow::On) {
                break;
            }
        }
        names.pop();
        flow
    }

    fn statement<'b>(&mut self, s: &'b Statement, names: &mut Vec<HashMap<&'b str, i64>>) -> Flow
    where
        'a: 'b,
    {
        match s {
            Statement::Let(name, e) => {
                let v = self.expr(e, names);
                names.last_mut().expect("a block").insert(name, v);
            }
            Statement::Bytes(name, size) => {
                let at = self.memory.put(&vec![0xA5; *size as usize]);
                names.last_mut().expect("a block").insert(name, at);
            }
            Statement::Set(name, e) => {
                let v = self.expr(e, names);
                *names.iter_mut().rev().find_map(|n| n.get_mut(name.as_str())).expect("a variable") = v;
            }
            Statement::Store(w, p, e) => {
                let (at, v) = (self.expr(p, names), self.expr(e, names));
                self.memory.set(at, &v.to_le_bytes()[..size(*w)]);
            }
            Statement::If(cond, then, other) => {
                let yes = self.expr(cond, names) != 0;
                return self.block(if yes { then } else { other }, names);
            }
            Statement::While(cond, body) => {
                while self.expr(cond, names) != 0 {
                    match self.block(body, names) {
                        Flow::Break => break,
                        Flow::Return(v) => return Flow::Return(v),
                        Flow::On | Flow::Continue => {}
                    }
                }
            }
            Statement::Break => return Flow::Break,
            Statement::Continue => return Flow::Continue,
            Statement::Return(e) => return Flow::Return(e.as_ref().map_or(0, |e| self.expr(e, names))),
            Statement::Do(e) => {
                self.expr(e, names);
            }
        }
        Flow::On
    }

    fn expr<'b>(&mut self, e: &'b Expr, names: &mut Vec<HashMap<&'b str, i64>>) -> i64
    where
        'a: 'b,
    {
        match e {
            Expr::Number(n) => *n,
            Expr::Name(name) => {
                let known = names.iter().rev().find_map(|n| n.get(name.as_str()).copied());
                known.unwrap_or_else(|| self.state(name))
            }
            Expr::Text(t) => self.memory.put(t),
            Expr::Function(name) => panic!("the address of {name}"),
            Expr::Load(w, p) => {
                let at = self.expr(p, names);
                let mut b = [0; 8];
                b[..size(*w)].copy_from_slice(self.memory.get(at, size(*w)));
                extended(*w, i64::from_le_bytes(b))
            }
            Expr::Not(a) => (self.expr(a, names) == 0).into(),
            Expr::Binary("&&", a, b) => (self.expr(a, names) != 0 && self.expr(b, names) != 0).into(),
            Expr::Binary("||", a, b) => (self.expr(a, names) != 0 || self.expr(b, names) != 0).into(),
            Expr::Binary(op, a, b) => {
                let (x, y) = (self.expr(a, names), self.expr(b, names));
                match *op {
                    "+" => x.wrapping_add(y),
                    "-" => x.wrapping_sub(y),
                    "*" => x.wrapping_mul(y),
                    "/" => (x as u64 / y as u64) as i64,
                    "%" => (x as u64 % y as u64) as i64,
                    "&" => x & y,
                    "|" => x | y,
                    "^" => x ^ y,
                    "<<" => x << y,
                    ">>" => ((x as u64) >> y) as i64,
                    "==" => (x == y).into(),
                    "!=" => (x != y).into(),
                    "<" => (x < y).into(),
                    "<=" => (x <= y).into(),
                    ">" => (x > y).into(),
                    ">=" => (x >= y).into(),
                    other => panic!("{other}"),
                }
            }
            Expr::Call(name, args) => {
                let args: Vec<i64> = args.iter().map(|a| self.expr(a, names)).collect();
                if name == "below" {
                    return ((args[0] as u64) < args[1] as u64).into();
                }
                match self.module.foreign.get(name) {
                    Some(f) => {
                        assert_eq!(args.len(), f.params, "{name}");
                        extended(f.result, (self.windows)(&mut self.memory, name, &args))
                    }
                    None => self.call(name, &args),
                }
            }
        }
    }
}

fn size(w: Width) -> usize {
    match w {
        Width::U8 => 1,
        Width::U16 => 2,
        Width::U32 | Width::I32 => 4,
        Width::U64 => 8,
    }
}

fn extended(w: Width, v: i64) -> i64 {
    match w {
        Width::U8 => v & 0xFF,
        Width::U16 => v & 0xFFFF,
        Width::U32 => v & 0xFFFF_FFFF,
        Width::I32 => (v as i32).into(),
        Width::U64 => v,
    }
}

mod tests {
    use super::*;

    fn module() -> Module {
        Module::read(super::super::text(), true)
    }

    fn no_windows(_: &mut Memory, name: &str, _: &[i64]) -> i64 {
        panic!("{name} is not asked for")
    }

    /// A caller takes anything that is not negative for a result, and `-0` for one, too.
    #[test]
    fn an_error_is_never_a_result() {
        let module = module();
        let mut m = Machine::new(&module, no_windows);
        for code in (0..12_100).chain([99_999, 0x8007_0005, 0xFFFF_FFFF]) {
            for f in ["errno", "socket_errno"] {
                let e = m.call(f, &[code]);
                assert!((1..=133).contains(&e), "{f}({code}) is {e}");
            }
        }
        for (code, e) in
            [(6, 9), (8, 12), (87, 22), (10004, 4), (10013, 13), (10022, 22), (10035, 11), (10048, 98), (10049, 99), (10060, 110)]
        {
            assert_eq!(m.call("socket_errno", &[code]), e, "{code}");
        }
    }

    /// Windows' own translation, which takes nothing but UTF-8.
    fn translate(memory: &mut Memory, name: &str, args: &[i64]) -> i64 {
        assert_eq!((name, args[0], args[1]), ("MultiByteToWideChar", 65001, 8));
        let Ok(text) = std::str::from_utf8(memory.get(args[2], args[3] as usize)) else { return 0 };
        let units: Vec<u16> = text.encode_utf16().collect();
        assert!(units.len() <= args[5] as usize, "no room");
        memory.set(args[4], &le(&units));
        units.len() as i64
    }

    /// Every name that Windows can have has one text, which leads back to it, and nothing else does.
    #[test]
    fn names_that_are_no_text() {
        let module = module();
        let mut m = Machine::new(&module, translate);
        let (from, to) = (m.memory.put(&[0; 64]), m.memory.put(&[0; 64]));
        let mut names: Vec<Vec<u16>> = (1..=0xFFFF).step_by(251).map(|u| vec![u]).collect();
        let parts = [0x61, 0x7F, 0x80, 0x7FF, 0x800, 0xD7FF, 0xD800, 0xDBFF, 0xDC00, 0xDFFF, 0xE000, 0xFFFF];
        for a in parts {
            for b in parts {
                names.push(vec![a, b]);
                names.extend(parts.map(|c| vec![a, b, c]));
            }
        }
        let mut seen = HashMap::new();
        for name in names {
            m.memory.set(from, &le(&name));
            let n = m.call("bytes_of", &[from, name.len() as i64, to]);
            assert!(n as usize <= 3 * name.len());
            let text = m.memory.get(to, n as usize).to_vec();
            if let Ok(s) = String::from_utf16(&name) {
                assert_eq!(text, s.as_bytes(), "{name:x?}");
            } else {
                assert!(std::str::from_utf8(&text).is_err(), "{name:x?}");
            }
            m.memory.set(to, &[&text[..], &[0]].concat());
            let count = m.call("units_of", &[to, n + 1, from, 32]);
            assert_eq!(m.memory.units(from, count as usize), [&name[..], &[0]].concat(), "{text:x?}");
            if let Some(other) = seen.insert(text, name.clone()) {
                assert_eq!(other, name);
            }
        }
        for bad in [
            &b"\xed\xa0\xbd\xed\xb8\x80"[..], // two halves that are a character
            b"a\xed\xaf\xbf\xed\xb0\x80b",
            b"\xed\xa0",
            b"\xed\xa0a",
            b"\xed\xc0\x80",
            b"\xed\xa0\x80\xff",
            b"\xff\xed\xa0\x80",
            b"\xed",
            b"\xc0\x80",
            b"\xf4\x90\x80\x80",
        ] {
            m.memory.set(to, &[bad, &[0]].concat());
            assert_eq!(m.call("units_of", &[to, bad.len() as i64 + 1, from, 32]), 0, "{bad:x?}");
        }
    }

    #[test]
    fn the_address_without_a_machine_is_this_one() {
        let module = module();
        let mut m = Machine::new(&module, no_windows);
        let v4 = |ip: [u8; 4]| [&[2, 0, 0, 80][..], &ip, &[0; 20]].concat();
        let v6 = |ip: &str| {
            let ip: std::net::Ipv6Addr = ip.parse().expect("an address");
            [&[23, 0, 0, 80, 0, 0, 0, 0][..], &ip.octets(), &[0; 4]].concat()
        };
        for (from, to, local) in [
            (v4([0; 4]), v4([127, 0, 0, 1]), true),
            (v4([127, 1, 2, 3]), v4([127, 1, 2, 3]), true),
            (v4([0, 0, 0, 1]), v4([0, 0, 0, 1]), false),
            (v4([10, 0, 0, 127]), v4([10, 0, 0, 127]), false),
            (v6("::"), v6("::1"), true),
            (v6("::1"), v6("::1"), true),
            (v6("::2"), v6("::2"), false),
            (v6("1::"), v6("1::"), false),
            (v6("::ffff:0.0.0.0"), v6("::ffff:127.0.0.1"), true),
            (v6("::ffff:127.0.0.9"), v6("::ffff:127.0.0.9"), true),
            (v6("::ffff:10.0.0.1"), v6("::ffff:10.0.0.1"), false),
        ] {
            let a = m.memory.put(&from);
            let size = if from[0] == 2 { 16 } else { 28 };
            m.call("to_this_machine", &[a, size]);
            assert_eq!(m.memory.get(a, 28), to, "{from:?}");
            assert_eq!(m.call("local_address", &[a]) != 0, local, "{from:?}");
        }
    }

    /// What a console answers: the units, and the error that the call leaves behind if it sets one.
    type Answer = (Result<Vec<u16>, i64>, Option<i64>);

    /// What a program reads from a console that answers so, in pieces of `most` bytes, up to the end or an error; and how many answers are left.
    fn read(answers: Vec<Answer>, most: i64) -> (Vec<u8>, i64, usize) {
        let module = module();
        let mut left = answers.into_iter();
        // Something went wrong before.
        let mut last = 995;
        let mut m = Machine::new(&module, |memory, name, args| match name {
            "SetLastError" => {
                last = args[0];
                0
            }
            "GetLastError" => last,
            "ReadConsoleW" => {
                let (result, code) = left.next().expect("nobody answers any more");
                last = code.unwrap_or(last);
                let Ok(units) = result else { return 0 };
                assert!(units.len() as i64 <= args[2]);
                memory.set(args[1], &le(&units));
                memory.set(args[3], &(units.len() as u32).to_le_bytes());
                1
            }
            "WideCharToMultiByte" => {
                let text = String::from_utf16_lossy(&memory.units(args[2], args[3] as usize));
                assert!(text.len() as i64 <= args[5]);
                memory.set(args[4], text.as_bytes());
                text.len() as i64
            }
            "AcquireSRWLockExclusive" | "ReleaseSRWLockExclusive" => 0,
            other => panic!("{other}"),
        });
        let to = m.memory.put(&vec![0; most as usize]);
        let mut all = Vec::new();
        loop {
            let n = m.call("read_console", &[7, to, most]);
            if n <= 0 {
                drop(m);
                return (all, n, left.count());
            }
            all.extend(m.memory.get(to, n as usize));
        }
    }

    /// Ctrl-C looks like the end of the input, but for the error behind it.
    #[test]
    fn an_interrupted_read_is_not_the_end() {
        let line = |s: &str| (Ok(s.encode_utf16().collect::<Vec<u16>>()), None);
        let interrupted = || (Ok(Vec::new()), Some(995));
        let answers =
            || vec![line("one\r\n"), interrupted(), interrupted(), line("łwo\r\n"), interrupted(), line("\u{1a}\r\n"), line("no\r\n")];
        for most in [1, 3, 4096] {
            assert_eq!(read(answers(), most), ("one\nłwo\n".as_bytes().to_vec(), 0, 1), "{most}");
        }
        // No character and no error of this call: the end, whatever went wrong before.
        assert_eq!(read(vec![line(""), line("no\r\n")], 9), (vec![], 0, 1));
        assert_eq!(read(vec![interrupted(), (Err(6), Some(6)), line("no\r\n")], 9), (vec![], -9, 1));
        // A character in two answers, and Ctrl-C between them: the half waits.
        let halves = vec![(Ok(vec![0x61, 0xD83D]), None), interrupted(), (Ok(vec![0xDE00, 13, 10]), None), line("")];
        assert_eq!(read(halves, 9), ("a😀\n".as_bytes().to_vec(), 0, 0));
    }

    /// Kind, whether a key goes down, and the character.
    fn event(kind: u16, down: u32, c: u16) -> Vec<u8> {
        let mut e = vec![0; 20];
        e[..2].copy_from_slice(&kind.to_le_bytes());
        e[4..8].copy_from_slice(&down.to_le_bytes());
        e[14..16].copy_from_slice(&c.to_le_bytes());
        e
    }

    #[test]
    fn a_console_is_ready_when_a_line_is() {
        let module = module();
        let a = || vec![event(1, 1, 97), event(1, 0, 97)];
        let enter = || vec![event(1, 1, 13)];
        // Lines, without lines, and what waits.
        for (events, lines, keys) in [
            (vec![], false, false),
            (a(), false, true),
            (enter(), true, true),
            ([a(), enter()].concat(), true, true),
            // Enter goes up: it was pressed for the program before. Shift has no character.
            (vec![event(1, 0, 13), event(1, 1, 0)], false, false),
            // The mouse, the size, the focus and a menu, with anything in the same place.
            (vec![event(2, 13, 13), event(4, 13, 13), event(16, 1, 13), event(8, 1, 13)], false, false),
            ([vec![event(16, 1, 0); 500], enter()].concat(), true, true),
        ] {
            for (mode, ready) in [(7, lines), (0x1F7, lines), (5, keys)] {
                let all = events.concat();
                let room = std::cell::Cell::new(0);
                let mut m = Machine::new(&module, |memory, name, args| match name {
                    "GetConsoleMode" => {
                        memory.set(args[1], &(mode as u32).to_le_bytes());
                        1
                    }
                    "GetNumberOfConsoleInputEvents" => {
                        memory.set(args[1], &(events.len() as u32).to_le_bytes());
                        1
                    }
                    "PeekConsoleInputW" => {
                        assert!(args[2] as usize >= events.len());
                        memory.set(args[1], &all);
                        memory.set(args[3], &(events.len() as u32).to_le_bytes());
                        1
                    }
                    "GetProcessHeap" => 1,
                    "HeapAlloc" => {
                        assert!(args[2] as usize <= 20 * 501);
                        room.get()
                    }
                    "HeapFree" => 1,
                    other => panic!("{other}"),
                });
                room.set(m.memory.put(&[0xA5; 20 * 501]));
                assert_eq!(m.call("was_typed", &[7]) != 0, ready, "{mode}: {events:?}");
                // The console keeps the rest of a long line where no event tells of it.
                let more = m.state("typed_more");
                m.memory.set(more, &[1]);
                assert_eq!(m.call("was_typed", &[7]) != 0, ready || mode & 2 != 0, "{mode}: {events:?}");
            }
        }
    }

    /// A link that leads nowhere is there. Without this flag Windows makes the file that it leads to.
    #[test]
    fn a_new_file_is_no_link() {
        const LINK_ITSELF: i64 = 0x0020_0000;
        let module = module();
        // Only to write: new, made if it is not there, and there.
        for (flags, disposition, itself) in [(0xC1, 1, true), (0x41, 4, false), (1, 3, false), (0x20001, 3, true)] {
            let mut asked = Vec::new();
            let mut m = Machine::new(&module, |memory, name, args| match name {
                "MultiByteToWideChar" => translate(memory, name, args),
                "GetFullPathNameW" => {
                    memory.set(args[2], &le(&"C:\\a\0".encode_utf16().collect::<Vec<_>>()));
                    4
                }
                "CreateFileW" => {
                    asked.push((args[4], args[5] & LINK_ITSELF != 0));
                    -1
                }
                "GetLastError" => 80,
                other => panic!("{other}"),
            });
            let name = m.memory.put(b"a\0");
            assert_eq!(m.call("sys_open", &[name, flags, 0o644]), -17);
            drop(m);
            assert_eq!(asked, [(disposition, itself)], "{flags:x}");
        }
    }
}
