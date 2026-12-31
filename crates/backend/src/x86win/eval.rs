//! Runs functions of `system.rt` on every system, for tests: what they compute, and what they make of the answers of
//! Windows, whose functions the test plays. Within [`translated`] it runs their translation to ARM64.

use super::arm64::machine;
use super::lang::{Expr, Has, Module, Statement, Width};
use std::cell::Cell;
use std::collections::HashMap;

/// The functions of Windows: the memory, the name and the arguments, and the result.
pub(super) type Windows<'a> = Box<dyn FnMut(&mut Memory, &str, &[i64]) -> i64 + 'a>;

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

thread_local! {
    static TRANSLATED: Cell<bool> = const { Cell::new(false) };
}

/// Runs a test with the translation to ARM64.
pub(super) fn translated(test: impl FnOnce()) {
    TRANSLATED.set(true);
    test();
    TRANSLATED.set(false);
}

pub(super) struct Machine<'a> {
    module: &'a Module,
    /// Where the translation is, if it is the one to run.
    code: Option<i64>,
    pub(super) memory: Memory,
    windows: Windows<'a>,
}

impl<'a> Machine<'a> {
    pub(super) fn new(module: &'a Module, windows: impl FnMut(&mut Memory, &str, &[i64]) -> i64 + 'a) -> Machine<'a> {
        let mut memory = Memory(vec![0; 16 + module.state_size as usize]);
        let code = TRANSLATED.get().then(|| memory.put(module.translated().bytes()));
        Machine { module, code, memory, windows: Box::new(windows) }
    }

    pub(super) fn state(&self, name: &str) -> i64 {
        16 + self.module.state(name) as i64
    }

    pub(super) fn call(&mut self, name: &str, args: &[i64]) -> i64 {
        let f = &self.module.functions[name];
        assert_eq!(args.len(), f.params.len(), "{name}");
        let top = self.memory.0.len();
        if let Some(code) = self.code {
            let result = machine::call(self.module.translated(), code, &mut self.memory, &mut self.windows, name, args);
            self.memory.0.truncate(top);
            return result;
        }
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
            Statement::Store(w, p, e) | Statement::Publish(w, p, e) => {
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
            Expr::Load(w, p) | Expr::Shared(w, p) => {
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
                if name == "swap" || name == "cas" {
                    let old = extended(Width::U32, i32::from_le_bytes(self.memory.get(args[0], 4).try_into().expect("4 bytes")).into());
                    let new = args[args.len() - 1];
                    if name == "swap" || old == extended(Width::U32, args[1]) {
                        self.memory.set(args[0], &new.to_le_bytes()[..4]);
                    }
                    return old;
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

/// The tests below, with the translation to ARM64.
pub(super) fn on_arm64() {
    tests::ALL.iter().for_each(translated);
}

mod tests {
    use super::*;

    pub(super) const ALL: &[fn()] = &[
        an_error_is_never_a_result,
        names_that_are_no_text,
        the_address_without_a_machine_is_this_one,
        a_secret_leaves_the_cursor_where_it_was,
        an_interrupted_read_is_not_the_end,
        a_console_is_ready_when_a_line_is,
        a_new_file_is_no_link,
        a_link_is_no_directory,
        many_sockets_are_waited_for,
        a_wrong_time_to_wait,
        the_permission_that_windows_has,
        a_file_is_not_given_away,
        the_access_list_of_another_file,
    ];

    fn module() -> Module {
        Module::read(super::super::text(), Has::ALL)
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
            // It gives lines, as every console at first.
            "GetConsoleMode" => {
                memory.set(args[1], &7_u32.to_le_bytes());
                1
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

    /// After a line that is not shown the cursor is where it was, whether Windows begins a new line on the screen or not.
    #[test]
    fn a_secret_leaves_the_cursor_where_it_was() {
        let module = module();
        // The mode, where the cursor is before and after, and where it is put.
        for (mode, before, after, put) in [
            (3, (10, 4), (0, 5), Some((10, 4))),
            // The window had no line below, so all have moved up.
            (3, (10, 24), (0, 24), Some((10, 23))),
            (3, (10, 4), (10, 4), None),
            (3, (0, 4), (0, 5), None),
            (7, (10, 4), (0, 5), None),
        ] {
            let (mut asked, mut moved) = (0, None);
            let mut m = Machine::new(&module, |memory, name, args| match name {
                "GetConsoleMode" => {
                    memory.set(args[1], &(mode as u32).to_le_bytes());
                    1
                }
                "CreateFileW" => 9,
                "GetConsoleScreenBufferInfo" => {
                    let (x, y): (u16, u16) = if asked == 0 { before } else { after };
                    asked += 1;
                    memory.set(args[1] + 4, &le(&[x, y]));
                    1
                }
                "SetConsoleCursorPosition" => {
                    moved = Some((args[1] & 0xFFFF, args[1] >> 16));
                    1
                }
                "ReadConsoleW" => {
                    memory.set(args[1], &le(&[0x61, 13, 10]));
                    memory.set(args[3], &3_u32.to_le_bytes());
                    1
                }
                "WideCharToMultiByte" => {
                    memory.set(args[4], b"a\n");
                    args[3]
                }
                "SetLastError" | "CloseHandle" | "AcquireSRWLockExclusive" | "ReleaseSRWLockExclusive" => 0,
                other => panic!("{other}"),
            });
            let to = m.memory.put(&[0; 16]);
            assert_eq!(m.call("read_console", &[7, to, 16]), 2);
            drop(m);
            assert_eq!(moved, put, "{mode} {before:?} {after:?}");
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

    const SYMBOLIC: u32 = 0xA000_000C;
    const JUNCTION: u32 = 0xA000_0003;

    /// What `readlink` says of `C:\a` with this tag, whose data hold `target`, where the system calls the link and what it leads to by these names.
    fn leads(tag: u32, target: &str, relative: bool, own: Option<&str>, there: Result<Option<&str>, i64>) -> Result<String, i64> {
        let wide = |s: &str| le(&s.encode_utf16().chain([0]).collect::<Vec<_>>());
        let module = module();
        let last = std::cell::Cell::new(0);
        let open = std::cell::Cell::new(0);
        let heap = std::cell::Cell::new(0);
        let mut m = Machine::new(&module, |memory, name, args| match name {
            "MultiByteToWideChar" => translate(memory, name, args),
            "WideCharToMultiByte" => {
                let units: Vec<u16> = memory.units(args[2], args[3] as usize);
                let text = String::from_utf16(&units).expect("text");
                memory.set(args[4], text.as_bytes());
                text.len() as i64
            }
            "GetFullPathNameW" => {
                memory.set(args[2], &wide("C:\\a"));
                4
            }
            "CreateFileW" => {
                let itself = args[5] & 0x0020_0000 != 0;
                if let (false, Err(code)) = (itself, there) {
                    last.set(code);
                    return -1;
                }
                open.set(open.get() + 1);
                if itself {
                    1
                } else {
                    2
                }
            }
            "CloseHandle" => {
                open.set(open.get() - 1);
                1
            }
            "GetFileInformationByHandleEx" => {
                assert_eq!(args[1], 9);
                memory.set(args[2] + 4, &tag.to_le_bytes());
                1
            }
            "DeviceIoControl" => {
                let head: i64 = if tag == SYMBOLIC { 20 } else { 16 };
                let bytes = wide(target);
                assert!(head as usize + bytes.len() <= args[5] as usize);
                memory.set(args[4], &tag.to_le_bytes());
                memory.set(args[4] + 8, &0u16.to_le_bytes());
                memory.set(args[4] + 10, &(bytes.len() as u16 - 2).to_le_bytes());
                if tag == SYMBOLIC {
                    memory.set(args[4] + 16, &u32::from(relative).to_le_bytes());
                }
                memory.set(args[4] + head, &bytes);
                1
            }
            "GetFinalPathNameByHandleW" => match if args[0] == 1 { own } else { there.expect("open") } {
                Some(name) => {
                    memory.set(args[1], &wide(name));
                    name.len() as i64
                }
                None => {
                    last.set(3);
                    0
                }
            },
            "GetLastError" => last.get(),
            "GetProcessHeap" | "HeapFree" => 1,
            "HeapAlloc" => heap.get(),
            other => panic!("{other}"),
        });
        heap.set(m.memory.put(&[0; 4096]));
        let (name, to) = (m.memory.put(b"C:/a\0"), m.memory.put(&[0; 4096]));
        let n = m.call("sys_readlink", &[name, to, 4096]);
        let got = if n < 0 { Err(-n) } else { Ok(String::from_utf8(m.memory.get(to, n as usize).to_vec()).expect("text")) };
        drop(m);
        assert_eq!(open.get(), 0, "{target}: a handle is still open");
        got
    }

    /// `EINVAL` says that something is no link, and who follows the links of a path goes on into it. So a link never has it, however it is written.
    #[test]
    fn a_link_is_no_directory() {
        const NO_LINK: i64 = 22;
        const NO_NAME: i64 = 95;
        let own = Some(r"\\?\C:\a");
        let out = Ok(Some(r"\\?\C:\out\b"));
        let text = |s: &str| Ok(s.to_string());
        for (target, relative, want) in [
            ("b", true, "b"),
            (r"..\b", true, "../b"),
            (r"\b", true, "/b"),
            (r"\??\D:\b", false, "D:/b"),
            (r"\??\UNC\host\b", false, r"\\host/b"),
        ] {
            assert_eq!(leads(SYMBOLIC, target, relative, None, Err(2)), text(want), "{target}");
        }
        assert_eq!(leads(JUNCTION, r"\??\D:\", false, None, Err(2)), text("D:/"));
        // Not as it is written: programs have no name for these, or the text would be the name of another place.
        for (target, relative) in [
            (r"\??\Volume{12}\out\b", false),
            (r"\\?\Volume{12}\out\b", false),
            (r"\??\GLOBALROOT\Device\Disk1\out\b", false),
            (r"\Device\Disk1\out\b", false),
            (r"\??\UNC\.\pipe\b", false),
            (r"\??\C:", false),
            (r"C:\b", false),
            (r"\\?\C:\b", true),
            (r"\\host\b", true),
            ("", true),
        ] {
            for tag in [SYMBOLIC, JUNCTION] {
                if tag == JUNCTION && relative {
                    continue;
                }
                assert_eq!(leads(tag, target, relative, own, out), text("C:/out/b"), "{target}");
                assert_eq!(leads(tag, target, relative, own, Ok(None)), Err(NO_NAME), "{target}");
                assert_eq!(leads(tag, target, relative, None, out), Err(NO_NAME), "{target}");
                assert_eq!(leads(tag, target, relative, own, Err(2)), Err(2), "{target}");
                // Windows cannot read the name (123), which is `EINVAL` everywhere else.
                assert_eq!(leads(tag, target, relative, own, Err(123)), Err(NO_NAME), "{target}");
            }
        }
        // A disk that has no other name than this directory is one; the same disk with a letter is another place.
        assert_eq!(leads(JUNCTION, r"\??\Volume{12}\", false, own, Ok(own)), Err(NO_LINK));
        assert_eq!(leads(JUNCTION, r"\??\Volume{12}\", false, own, Ok(Some(r"\\?\C:\"))), text("C:/"));
        // Files in a cloud and compressed ones are what they are. Links of WSL are followed by nobody, and others by the system alone.
        assert_eq!(leads(0x9000_101A, "", false, own, out), Err(NO_LINK));
        assert_eq!(leads(0, "", false, own, out), Err(NO_LINK));
        assert_eq!(leads(0xA000_001D, "", false, own, Err(1920)), Err(13));
        assert_eq!(leads(0xA000_0019, "", false, own, out), text("C:/out/b"));
        // Names that programs cannot have.
        let module = module();
        let mut m = Machine::new(&module, |memory, name, args| match name {
            "MultiByteToWideChar" => translate(memory, name, args),
            other => panic!("{other}"),
        });
        for name in ["C:/a.", "C:/a. /b", "C:/nul", "C:/a:b", "C:a"] {
            let at = m.memory.put(format!("{name}\0").as_bytes());
            let to = m.memory.put(&[0; 64]);
            assert_eq!(m.call("sys_readlink", &[at, to, 64]), -NO_NAME, "{name}");
        }
    }

    const IN: u16 = 1;
    const OUT: u16 = 4;
    const ERROR: u16 = 8;
    const OVER: u16 = 16;

    /// What is open: its kind and flags, and the socket of a listener that says when to stop.
    type Open = (u32, u32, i64);
    const SOCKET: Open = (5, 0, 0);
    const LISTENER: Open = (5, 0, 99);
    const STOPPED: Open = (5, 0x2000_0000, 0);
    const READER: Open = (8, 0, 0);
    const WRITER: Open = (8, 1, 0);

    /// `watch_all` for these entries for a second. `says` gives the answers of `WSAPoll` for the questions, each a socket and what is asked: the sockets are
    /// 100, 101 and so on. What the entries get, how many are ready, and how long it took in milliseconds.
    fn watched(entries: &[(Option<Open>, u16)], mut says: impl FnMut(&[(i64, u16)]) -> Vec<u16>) -> (Vec<u16>, i64, i64) {
        let module = module();
        let now = std::cell::Cell::new(0);
        let mut m = Machine::new(&module, |memory, name, args| match name {
            "QueryPerformanceCounter" => {
                memory.set(args[0], &i64::to_le_bytes(now.get()));
                1
            }
            "QueryPerformanceFrequency" => {
                memory.set(args[0], &1_000_000_000i64.to_le_bytes());
                1
            }
            "WSAPoll" => {
                let at = |k: i64| args[0] + 16 * k;
                let questions: Vec<(i64, u16)> = (0..args[1])
                    .map(|k| {
                        let s = i64::from_le_bytes(memory.get(at(k), 8).try_into().unwrap());
                        assert_eq!(memory.get(at(k) + 10, 2), [0, 0], "an old answer");
                        (s, memory.units(at(k) + 8, 1)[0])
                    })
                    .collect();
                let answers = says(&questions);
                assert_eq!(answers.len(), questions.len());
                for (k, a) in answers.iter().enumerate() {
                    memory.set(at(k as i64) + 10, &a.to_le_bytes());
                }
                let n = answers.iter().filter(|a| **a != 0).count() as i64;
                now.set(now.get() + if n == 0 { args[2] * 1_000_000 } else { 1000 });
                n
            }
            "recv" => 0,
            "Sleep" => {
                now.set(now.get() + args[0] * 1_000_000);
                0
            }
            other => panic!("{other}"),
        });
        let (mut asked, mut records) = (Vec::new(), Vec::new());
        for (k, (open, what)) in entries.iter().enumerate() {
            asked.extend(if open.is_some() { k as i32 } else { -1 }.to_le_bytes());
            asked.extend(what.to_le_bytes());
            asked.extend(0xAAAAu16.to_le_bytes());
            let mut record = [0; 64];
            if let Some((kind, flags, stop)) = open {
                record[..8].copy_from_slice(&(100 + k as i64).to_le_bytes());
                record[8..12].copy_from_slice(&kind.to_le_bytes());
                record[16..20].copy_from_slice(&flags.to_le_bytes());
                record[48..56].copy_from_slice(&stop.to_le_bytes());
            }
            let at = m.memory.put(&record);
            records.extend(if open.is_some() { at } else { 0 }.to_le_bytes());
        }
        records.resize(48 * entries.len() + 8, 0x55);
        let (asked, d) = (m.memory.put(&asked), m.memory.put(&records));
        let n = m.call("watch_all", &[asked, entries.len() as i64, d, 1_000_000_000]);
        let got = (0..entries.len() as i64).map(|k| m.memory.units(asked + 8 * k + 6, 1)[0]).collect();
        drop(m);
        (got, n, now.get() / 1_000_000)
    }

    /// The answers of `WSAPoll` in the numbers of Linux: 0x100 something to read, 0x10 room, 1 an error, 2 the other side sends nothing more.
    #[test]
    fn many_sockets_are_waited_for() {
        for (open, asked, says, want) in [
            (SOCKET, IN, 0x100, IN),
            (SOCKET, IN, 2, IN),
            (SOCKET, IN | OUT, 0x112, IN | OUT),
            (SOCKET, OUT, 0x10, OUT),
            (SOCKET, OUT, 0x12, OUT),
            (SOCKET, IN, 3, IN | ERROR | OVER),
            (SOCKET, 0, 1, ERROR | OVER),
            (SOCKET, IN, 4, IN | ERROR | OVER),
            (STOPPED, IN, 1, OVER),
            (STOPPED, OUT, 1, OUT | OVER),
            (READER, IN, 2, OVER),
            (READER, 0, 2, OVER),
            (WRITER, OUT, 2, ERROR),
            (WRITER, OUT, 0x12, OUT | ERROR),
        ] {
            let what = if asked & IN != 0 { 0x100 } else { 0 } | if asked & OUT != 0 { 0x10 } else { 0 };
            let got = watched(&[(Some(open), asked)], |q| {
                assert_eq!(q, [(100, what)]);
                vec![says]
            });
            assert_eq!(got, (vec![want], 1, 0), "{open:?} {asked} {says}");
        }
        // Who only writes hears nothing of an end of what comes, and the processor is not kept busy with the question.
        let mut times = 0;
        let got = watched(&[(Some(SOCKET), OUT)], |_| {
            times += 1;
            vec![2]
        });
        assert_eq!((got.0, got.1), (vec![0], 0));
        assert!((1000..1020).contains(&got.2) && times <= 101, "{} ms, {times} times", got.2);
        // Several, with one that is not asked about, and a listener, which has a second question.
        let all = [(Some(SOCKET), IN), (None, IN), (Some(LISTENER), IN), (Some(SOCKET), IN), (Some(LISTENER), IN), (Some(SOCKET), IN)];
        for (at, want) in [(0, 0), (1, 2), (3, 3), (4, 4), (6, 5)] {
            let got = watched(&all, |q| {
                assert_eq!(q.iter().map(|q| q.0).collect::<Vec<_>>(), [100, 102, 99, 103, 104, 99, 105]);
                (0..7).map(|k| if k == at { 0x100 } else { 0 }).collect()
            });
            let one: Vec<u16> = (0..6).map(|k| if k == want { IN } else { 0 }).collect();
            assert_eq!(got, (one, 1, 0), "{at}");
        }
        assert_eq!(watched(&all, |q| vec![0; q.len()]), (vec![0; 6], 0, 1000));
        assert_eq!(watched(&all, |q| vec![0x100; q.len()]), (vec![IN, 0, IN, IN, IN, IN], 5, 0));
        assert_eq!(watched(&[], |_| panic!("a question")), (vec![], 0, 1000));
        assert_eq!(watched(&[(None, IN)], |_| panic!("a question")), (vec![0], 0, 1000));
    }

    /// A time that is none, as on Linux.
    #[test]
    fn a_wrong_time_to_wait() {
        let module = module();
        let mut m = Machine::new(&module, no_windows);
        for (seconds, more) in [(-1, 0), (0, -1), (0, 1_000_000_000)] {
            let time = m.memory.put(&[i64::to_le_bytes(seconds), i64::to_le_bytes(more)].concat());
            assert_eq!(m.call("sys_watch", &[0, 0, time]), -22);
        }
    }

    /// `fchmod` with this mode for something open of this kind with these attributes. The answer, and what the attributes become.
    fn permitted(kind: u32, attributes: u32, mode: i64) -> (i64, u32) {
        let module = module();
        let (now, open) = (std::cell::Cell::new(attributes), std::cell::Cell::new(0));
        let mut m = Machine::new(&module, |memory, name, args| match name {
            // Only the right to read and to write attributes is asked for: a file that is read-only gives no other.
            "ReOpenFile" => {
                assert_eq!((args[0], args[1]), (100, 0x180));
                open.set(open.get() + 1);
                7
            }
            "CloseHandle" => {
                assert_eq!(args[0], 7);
                open.set(open.get() - 1);
                1
            }
            "GetFileInformationByHandleEx" => {
                assert_eq!((args[0], args[1], args[3]), (7, 0, 40));
                memory.set(args[2], &[0x11; 32]);
                memory.set(args[2] + 32, &now.get().to_le_bytes());
                1
            }
            "SetFileInformationByHandle" => {
                assert_eq!((args[0], args[1], args[3]), (7, 0, 40));
                let info = memory.get(args[2], 36).to_vec();
                assert_eq!(info[..32], [0; 32], "the times stay as they are");
                now.set(u32::from_le_bytes(info[32..].try_into().unwrap()));
                1
            }
            other => panic!("{other}"),
        });
        let mut record = [0; 64];
        record[..8].copy_from_slice(&100i64.to_le_bytes());
        record[8..12].copy_from_slice(&kind.to_le_bytes());
        let d = m.memory.put(&record);
        let e = m.call("permit", &[d, mode]);
        drop(m);
        assert_eq!(open.get(), 0);
        (e, now.get())
    }

    /// The write bit of the owner is the attribute "read-only", and nothing else changes.
    #[test]
    fn the_permission_that_windows_has() {
        const FILE: u32 = 1;
        for (attributes, mode, want) in [
            (0x20, 0o444, 0x21),
            (0x20, 0o577, 0x21),
            (0x20, 0o600, 0x20),
            (0x21, 0o200, 0x20),
            (0x21, 0o444, 0x21),
            (0x23, 0o7777, 0x22),
            // None at all is a number of its own, since 0 changes nothing.
            (0x01, 0o644, 0x80),
            (0x80, 0, 0x81),
        ] {
            assert_eq!(permitted(FILE, attributes, mode), (0, want), "{attributes:x} {mode:o}");
        }
        assert_eq!(permitted(2, 0x10, 0o755), (-1, 0x10), "a directory");
        for stream in [3, 4, 5, 8] {
            assert_eq!(permitted(stream, 0, 0o600), (0, 0), "{stream}");
        }
    }

    /// Everything belongs to 0. A number of 32 bits that is -1 changes nothing.
    #[test]
    fn a_file_is_not_given_away() {
        let module = module();
        let mut m = Machine::new(&module, no_windows);
        for (who, want) in [(0, 1), (-1, 1), (0xFFFF_FFFF, 1), (1, 0), (12345, 0), (-2, 0), (0xFFFF_FFFE, 0)] {
            assert_eq!(m.call("stays", &[who]), want, "{who}");
        }
    }
    /// A DACL with these entries, each some bytes, in a descriptor with this control word; `None`: without one. Behind it is what has no meaning.
    fn descriptor(control: u16, entries: Option<&[&[u8]]>, rest: u8) -> Vec<u8> {
        let mut d = vec![1, 0];
        d.extend((control | 0x8004).to_le_bytes());
        d.extend([0; 12]);
        d.extend(if entries.is_some() { 24u32 } else { 0 }.to_le_bytes());
        d.extend([rest; 4]);
        if let Some(entries) = entries {
            let of = |e: &&[u8]| [&[0, 0][..], &(4 + e.len() as u16).to_le_bytes(), e].concat();
            let all: Vec<u8> = entries.iter().flat_map(of).collect();
            d.extend([2, 0]);
            d.extend((8 + all.len() as u16 + 4).to_le_bytes());
            d.extend((entries.len() as u32).to_le_bytes());
            d.extend(all);
            d.extend([rest; 4]);
        }
        d
    }

    /// `copy_access` from a file with the first descriptor to one with the second. The answer, and what the second one was given, if anything.
    /// `keeps`: whether the file system does what it is told.
    fn copied(from: &[u8], to: &[u8], keeps: bool) -> (i64, Option<Vec<u8>>) {
        let module = module();
        let (now, given) = (std::cell::RefCell::new(to.to_vec()), std::cell::RefCell::new(None));
        let open = std::cell::Cell::new(0);
        let mut m = Machine::new(&module, |memory, name, args| match name {
            // Nothing that others could be in the way of: the rights to read and to set the list.
            "ReOpenFile" => {
                open.set(open.get() + 1);
                match (args[0], args[1]) {
                    (100, 0x20000) => 7,
                    (200, 0x60000) => 8,
                    other => panic!("{other:x?}"),
                }
            }
            "CloseHandle" => {
                open.set(open.get() - 1);
                1
            }
            "GetProcessHeap" | "HeapFree" => 1,
            // The machine takes the room for its frames back in order, so it is there before.
            "HeapAlloc" => {
                assert_eq!(args[2], 0x10040);
                let at = 32 + 0x10040 * open.get();
                open.set(open.get() + 1);
                at
            }
            "NtQuerySecurityObject" => {
                assert_eq!((args[1], args[3]), (4, 0x10040));
                let d = if args[0] == 7 { from.to_vec() } else { now.borrow().clone() };
                memory.set(args[2], &d);
                0
            }
            "NtSetSecurityObject" => {
                assert_eq!((args[0], args[1]), (8, 4));
                let d = memory.get(args[2], from.len()).to_vec();
                if keeps {
                    *now.borrow_mut() = d.clone();
                }
                *given.borrow_mut() = Some(d);
                0
            }
            other => panic!("{other}"),
        });
        m.memory.put(&vec![0; 5 * 0x10040]);
        let e = m.call("copy_access", &[100, 200]);
        drop(m);
        (e, given.into_inner())
    }

    /// The second file gets the DACL of the first unless it has it already, and an error says that it did not work.
    #[test]
    fn the_access_list_of_another_file() {
        const PROTECTED: u16 = 0x1000;
        let (a, b): (&[u8], &[u8]) = (b"\x01\x02\x03\x04", b"\x01\x02\x03\x04\x05\x06\x07\x08");
        let first = descriptor(0, Some(&[a, b]), 1);
        assert_eq!(copied(&first, &descriptor(0, Some(&[a, b]), 2), true), (0, None), "the same");
        let others = [
            descriptor(PROTECTED, Some(&[a, b]), 1),
            descriptor(0, Some(&[b, a]), 1),
            descriptor(0, Some(&[a]), 1),
            descriptor(0, Some(&[]), 1),
            descriptor(0, None, 1),
        ];
        for other in &others {
            assert_eq!(copied(&first, other, true), (0, Some(first.clone())));
            assert_eq!(copied(other, &first, true), (0, Some(other.clone())));
            assert_eq!(copied(&first, other, false).0, -95);
        }
        // No list allows everything, and an empty one nothing.
        assert_eq!(copied(&others[3], &others[4], true).1, Some(others[3].clone()));
        // Entries of the directory stay entries of the directory.
        let (_, given) = copied(&descriptor(0x400, Some(&[a]), 1), &others[4], true);
        assert_eq!(given, Some(descriptor(0x500, Some(&[a]), 1)));
    }
}
