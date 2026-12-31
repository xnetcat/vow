//! Runs the translation of `system.rt` on every system, for tests: a processor that knows the few instructions that `arm64/lang.rs` uses.
//!
//! It is stricter than a real one. `x18` may not be named, nothing below the stack pointer may be used, the stack has to be touched page by
//! page, what a call may destroy is destroyed, and at each place of the code the unwind data has to lead to the caller.

use super::super::eval::{Memory, Windows};
use super::super::lang::Module;
use super::{align, lang, pe, routine, unwind, used, CHECK, OWN, POINTERS};
use crate::a64::{self, Asm};
use crate::a64opt::Way;
use crate::a64rt::{Os, Runtime};
use crate::check::Uses;
use crate::x86par::Records;
use std::collections::{HashMap, HashSet};

/// Where the pointers to functions of Windows are, and what they point to.
const POINTER: i64 = 1 << 40;
const FUNCTION: i64 = 1 << 41;
/// Where the outermost caller is.
const OUTSIDE: i64 = 1 << 42;
const STACK: usize = 1 << 18;
const PAGE: i64 = 4096;

/// All functions of a module.
pub(crate) struct Code {
    code: Vec<u8>,
    functions: HashMap<String, u64>,
    /// What each `adrp` with its `add` gives.
    refs: HashMap<u64, i64>,
    imports: Vec<String>,
    unwind: Vec<(u64, u64, Vec<u8>)>,
}

impl Code {
    pub(crate) fn of(module: &Module) -> Code {
        let names = module.names();
        let mut asm = Asm::new(a64::Reach::FULL);
        let way = Way {
            os: Os::Windows,
            reach: a64::Reach::FULL,
            most_memory: None,
            deletes_itself: false,
            validate: false,
            counts: None,
            workers: Default::default(),
            library: false,
            memory: None,
            shuffle: false,
        };
        let records = Records { targets: Vec::new(), size: 0, wasm: false, handler: 0 };
        let mut rt = Runtime::new(&mut asm, way, &Uses::default(), true, &records);
        let first = asm.labels(names.len() + OWN.len());
        let w = used(&mut rt);
        w.names = names.iter().cloned().chain(OWN.map(String::from)).collect();
        (w.first, w.state) = (first, module.state_size);
        for name in OWN {
            asm.bind(routine(&mut rt, name));
            asm.put(a64::UDF);
        }
        for name in &names {
            align(&mut asm);
            asm.bind(routine(&mut rt, name));
            lang::translate(&mut rt, &mut asm, module, name);
        }
        let state = rt.system_state();
        let w = rt.windows.take().expect("it was there");
        let mut labels: Vec<_> = (0..names.len()).map(|k| first.after(k)).collect();
        labels.extend(w.unwind.iter().flat_map(|u| u.labels()));
        let made = asm.finish_with(pe::BASE, 1 << 24, |_| pe::BASE, &labels).unwrap_or_else(|e| panic!("{e:?}"));
        let ends = made.labels[names.len()..].chunks(3);
        let place = |to: u64| if to < POINTERS { POINTER + to as i64 } else { 16 + (to - POINTERS - state) as i64 };
        Code {
            functions: names.into_iter().zip(made.labels.iter().copied()).collect(),
            refs: made.refs.iter().map(|(at, to)| (*at, place(*to))).collect(),
            imports: rt.imports.functions.iter().map(|f| f.1.clone()).collect(),
            unwind: w.unwind.iter().zip(ends).flat_map(|(u, l)| u.entries([l[0], l[1], l[2]], None)).collect(),
            code: made.code,
        }
    }

    pub(crate) fn bytes(&self) -> &[u8] {
        &self.code
    }
}

/// What a function has to leave as it was.
#[derive(Clone, Debug, PartialEq)]
struct Kept {
    pc: i64,
    sp: i64,
    x: Vec<i64>,
}

struct Processor<'c, 'm> {
    code: &'c Code,
    /// Where the code is.
    base: i64,
    memory: &'m mut Memory,
    x: [i64; 31],
    sp: i64,
    pc: i64,
    /// What the flags say about `a` and `b` of the last comparison.
    flags: (i64, i64),
    exclusive: Option<i64>,
    /// The stack, and its lowest page that was touched.
    stack: (i64, i64),
    touched: i64,
    callers: Vec<Kept>,
    seen: HashSet<i64>,
}

fn bits(word: u32, from: u32, count: u32) -> u32 {
    word >> from & ((1 << count) - 1)
}

fn signed(v: u32, count: u32) -> i64 {
    i64::from((v << (32 - count)) as i32 >> (32 - count))
}

/// Calls the function `name`, whose module's code is at `base`.
pub(crate) fn call(code: &Code, base: i64, memory: &mut Memory, windows: &mut Windows, name: &str, args: &[i64]) -> i64 {
    let bottom = memory.put(&vec![0xA5; STACK]);
    let extra = args.len().saturating_sub(8);
    let sp = (bottom + STACK as i64 - 8 * extra as i64) & -16;
    for (i, a) in args.iter().skip(8).enumerate() {
        memory.set(sp + 8 * i as i64, &a.to_le_bytes());
    }
    let mut x: [i64; 31] = std::array::from_fn(|i| 0x5A5A_0000_0000_0000 + i as i64);
    x[..args.len() - extra].copy_from_slice(&args[..args.len() - extra]);
    let pc = base + code.functions[name] as i64;
    let mut p = Processor {
        code,
        base,
        memory,
        x,
        sp,
        pc,
        flags: (0, 0),
        exclusive: None,
        stack: (bottom, bottom + STACK as i64),
        touched: sp & -PAGE,
        callers: Vec::new(),
        seen: HashSet::new(),
    };
    p.x[30] = OUTSIDE;
    p.enter(OUTSIDE);
    while p.pc != OUTSIDE {
        if p.pc >= FUNCTION {
            p.windows(windows);
        } else {
            p.step();
        }
    }
    p.x[0]
}

impl Processor<'_, '_> {
    fn enter(&mut self, back: i64) {
        self.callers.push(Kept { pc: back, sp: self.sp, x: self.x[19..30].to_vec() });
    }

    fn get(&self, r: u32) -> i64 {
        assert_ne!(r, 18, "x18 is of Windows");
        if r == 31 {
            0
        } else {
            self.x[r as usize]
        }
    }

    fn put(&mut self, r: u32, v: i64) {
        assert_ne!(r, 18, "x18 is of Windows");
        if r != 31 {
            self.x[r as usize] = v;
        }
    }

    fn at(&self, r: u32) -> i64 {
        if r == 31 {
            self.sp
        } else {
            self.get(r)
        }
    }

    fn put_at(&mut self, r: u32, v: i64) {
        if r == 31 {
            assert_eq!(v % 16, 0, "sp");
            assert!(v > self.stack.0, "the stack of the test is used up");
            self.sp = v;
        } else {
            self.put(r, v);
        }
    }

    /// Checks an access of the program. `probe`: it only touches the page.
    fn reach(&mut self, at: i64, probe: bool) {
        if (self.stack.0..self.stack.1).contains(&at) {
            assert!(probe || at >= self.sp, "an access below the stack pointer");
            assert!(at >= self.touched - PAGE, "a page of the stack is left out");
            self.touched = self.touched.min(at & -PAGE);
        }
    }

    fn read(&mut self, at: i64, size: usize, probe: bool) -> i64 {
        if at >= POINTER {
            assert_eq!(size, 8);
            return FUNCTION + (at - POINTER) * 2;
        }
        self.reach(at, probe);
        let mut b = [0; 8];
        b[..size].copy_from_slice(self.memory.get(at, size));
        i64::from_le_bytes(b)
    }

    fn write(&mut self, at: i64, size: usize, v: i64) {
        self.reach(at, false);
        self.memory.set(at, &v.to_le_bytes()[..size]);
    }

    fn windows(&mut self, windows: &mut Windows) {
        let k = (self.pc - FUNCTION) / 16;
        if k == CHECK as i64 / 8 {
            assert!(self.x[15] % 16 == 0 || self.x[15] >= FUNCTION, "a function that Windows does not let anyone call");
            (self.x[16], self.x[17]) = (-1, -1);
        } else {
            let name = &self.code.imports[k as usize];
            let mut args: Vec<i64> = self.x[..8].to_vec();
            args.extend(
                (0..8)
                    .filter(|k| self.sp + 8 * k < self.stack.1)
                    .map(|k| i64::from_le_bytes(self.memory.get(self.sp + 8 * k, 8).try_into().expect("8 bytes"))),
            );
            let result = windows(self.memory, name, &args);
            for r in (0..18).filter(|r| *r != 0) {
                self.x[r] = -1 - r as i64;
            }
            self.x[0] = result;
        }
        self.exclusive = None;
        self.back();
    }

    fn back(&mut self) {
        let k = self.callers.pop().expect("a caller");
        assert_eq!(Kept { pc: self.x[30], sp: self.sp, x: self.x[19..30].to_vec() }, k, "what the caller has is lost");
        self.pc = self.x[30];
    }

    fn holds(&self, cc: u32) -> bool {
        let (a, b) = self.flags;
        let yes = match cc >> 1 {
            0 => a == b,
            1 => a as u64 >= b as u64,
            4 => a as u64 > b as u64,
            5 => a >= b,
            6 => a > b,
            _ => panic!("the condition {cc}"),
        };
        yes != (cc & 1 == 1)
    }

    fn jump(&mut self, words: i64) {
        self.pc += 4 * words - 4;
    }

    fn step(&mut self) {
        let here = (self.pc - self.base) as u64;
        let w = u32::from_le_bytes(self.memory.get(self.pc, 4).try_into().expect("a word"));
        if self.seen.insert(self.pc) {
            self.unwinds(here);
        }
        if let Some(to) = self.code.refs.get(&here) {
            assert_eq!(w & 0x9F00_0000, 0x9000_0000);
            self.put(w & 31, *to);
            self.pc += 8;
            return;
        }
        self.pc += 4;
        let (d, n, m) = (w & 31, bits(w, 5, 5), bits(w, 16, 5));
        let wide = w >> 31 == 1;
        let cut = |v: i64| if wide { v } else { v & 0xFFFF_FFFF };
        match w {
            _ if w == a64::RET => {
                self.back();
            }
            _ if w & 0xFFFF_FC1F == 0xD63F_0000 => {
                let to = self.get(n);
                self.put(30, self.pc);
                self.enter(self.pc);
                self.pc = to;
            }
            // dmb ish
            0xD503_3BBF => {}
            _ if w >> 26 == 0b10_0101 => {
                self.put(30, self.pc);
                self.enter(self.pc);
                self.jump(signed(bits(w, 0, 26), 26));
            }
            _ if w >> 26 == 0b00_0101 => self.jump(signed(bits(w, 0, 26), 26)),
            _ if w & 0xFF00_0010 == 0x5400_0000 => {
                if self.holds(w & 15) {
                    self.jump(signed(bits(w, 5, 19), 19));
                }
            }
            _ if w & 0x7E00_0000 == 0x3400_0000 => {
                if (cut(self.get(d)) == 0) == (bits(w, 24, 1) == 0) {
                    self.jump(signed(bits(w, 5, 19), 19));
                }
            }
            // adr
            _ if w & 0x9F00_0000 == 0x1000_0000 => {
                self.put(d, self.pc - 4 + (signed(bits(w, 5, 19), 19) << 2 | i64::from(bits(w, 29, 2))));
            }
            // movn, movz, movk
            _ if w & 0x1F80_0000 == 0x1280_0000 => {
                let by = 16 * bits(w, 21, 2);
                let k = i64::from(bits(w, 5, 16)) << by;
                self.put(
                    d,
                    cut(match bits(w, 29, 2) {
                        0 => !k,
                        2 => k,
                        3 => self.get(d) & !(0xFFFF << by) | k,
                        _ => panic!("{w:#x}"),
                    }),
                );
            }
            // add, sub, adds, subs with a number
            _ if w & 0x1F80_0000 == 0x1100_0000 => {
                assert!(wide);
                let k = i64::from(bits(w, 10, 12)) << (12 * bits(w, 22, 1));
                let a = self.at(n);
                let v = if bits(w, 30, 1) == 1 { a.wrapping_sub(k) } else { a.wrapping_add(k) };
                if bits(w, 29, 1) == 1 {
                    assert_eq!(bits(w, 30, 1), 1);
                    self.flags = (a, k);
                    self.put(d, v);
                } else {
                    self.put_at(d, v);
                }
            }
            // The same with a register, and with sp
            _ if w & 0x1F20_0000 == 0x0B00_0000 || w & 0x3FE0_FC00 == 0x0B20_6000 => {
                assert!(wide && (bits(w, 21, 1) == 1 || bits(w, 10, 6) == 0));
                let sp = bits(w, 21, 1) == 1;
                let (a, b) = (if sp { self.at(n) } else { self.get(n) }, self.get(m));
                let v = if bits(w, 30, 1) == 1 { a.wrapping_sub(b) } else { a.wrapping_add(b) };
                if bits(w, 29, 1) == 1 {
                    assert_eq!(bits(w, 30, 1), 1);
                    self.flags = (a, b);
                }
                if sp {
                    self.put_at(d, v)
                } else {
                    self.put(d, v)
                }
            }
            // and, orr, eor
            _ if w & 0x9F20_FC00 == 0x8A00_0000 => {
                let (a, b) = (self.get(n), self.get(m));
                self.put(
                    d,
                    match bits(w, 29, 2) {
                        0 => a & b,
                        1 => a | b,
                        2 => a ^ b,
                        _ => panic!("{w:#x}"),
                    },
                );
            }
            // orr with a number, as `constant` makes it
            _ if w & 0xFF80_0000 == 0xB200_0000 && n == 31 => {
                let (ones, turn) = (bits(w, 10, 6), bits(w, 16, 6));
                let size = if bits(w, 22, 1) == 1 { 64 } else { 1 << (31 - (!ones & 63).leading_zeros()) };
                let ones = (ones & (size - 1)) + 1;
                let part = u64::MAX >> (64 - ones);
                let mask = u64::MAX >> (64 - size);
                let turn = turn & (size - 1);
                let part = if turn == 0 { part } else { (part >> turn | part << (size - turn)) & mask };
                self.put_at(d, (0..64 / size).fold(0, |v, k| v | part << (k * size)) as i64);
            }
            // madd, msub
            _ if w & 0xFFE0_0000 == 0x9B00_0000 => {
                let v = self.get(n).wrapping_mul(self.get(m));
                let a = self.get(bits(w, 10, 5));
                self.put(d, if bits(w, 15, 1) == 1 { a.wrapping_sub(v) } else { a.wrapping_add(v) });
            }
            _ if w & 0xFFE0_0000 == 0x9AC0_0000 => {
                let (a, b) = (self.get(n) as u64, self.get(m) as u64);
                self.put(
                    d,
                    match bits(w, 10, 6) {
                        2 => a.checked_div(b).unwrap_or(0),
                        8 => a << (b & 63),
                        9 => a >> (b & 63),
                        _ => panic!("{w:#x}"),
                    } as i64,
                );
            }
            // sbfm, ubfm as `extract` makes them
            _ if w & 0x9F80_0000 == 0x9300_0000 => {
                let (from, to) = (bits(w, 16, 6), bits(w, 10, 6));
                assert!(to >= from);
                let v = self.get(n) << (63 - to);
                self.put(
                    d,
                    match bits(w, 29, 2) {
                        0 => v >> (63 - to + from),
                        2 => (v as u64 >> (63 - to + from)) as i64,
                        _ => panic!("{w:#x}"),
                    },
                );
            }
            // csel, csinc
            _ if w & 0xFFE0_0800 == 0x9A80_0000 => {
                let v = if self.holds(bits(w, 12, 4)) { self.get(n) } else { self.get(m) + i64::from(bits(w, 10, 1)) };
                self.put(d, v);
            }
            // stp, ldp
            _ if w & 0xFE00_0000 == 0xA800_0000 => {
                let k = signed(bits(w, 15, 7), 7) * 8;
                let base = self.at(n);
                let (step, load, second) = (bits(w, 23, 2), bits(w, 22, 1) == 1, bits(w, 10, 5));
                let at = if step == 1 { base } else { base + k };
                if step == 3 {
                    self.put_at(n, at);
                }
                for (r, at) in [(d, at), (second, at + 8)] {
                    if load {
                        let v = self.read(at, 8, false);
                        self.put(r, v);
                    } else {
                        self.write(at, 8, self.get(r));
                    }
                }
                if step == 1 {
                    self.put_at(n, base + k);
                }
            }
            // ldr, str: a multiple of the size, or any small distance
            _ if w & 0x3F00_0000 == 0x3900_0000 || w & 0x3F20_0C00 == 0x3800_0000 => {
                let size = 1 << (w >> 30);
                let k = if bits(w, 24, 1) == 1 { i64::from(bits(w, 10, 12)) * size as i64 } else { signed(bits(w, 12, 9), 9) };
                let at = self.at(n) + k;
                match bits(w, 22, 2) {
                    0 => self.write(at, size, self.get(d)),
                    1 => {
                        let v = self.read(at, size, d == 31);
                        self.put(d, v);
                    }
                    2 if size == 4 => {
                        let v = self.read(at, size, false);
                        self.put(d, (v as i32).into());
                    }
                    _ => panic!("{w:#x}"),
                }
            }
            // ldar, stlr, ldaxr, stlxr
            _ if w & 0xBF20_FC00 & !(1 << 22) == 0x8820_FC00 & !(1 << 21) || w & 0xBFA0_7C00 & !(1 << 22) == 0x8880_7C00 => {
                let (size, alone, load) = (if bits(w, 30, 1) == 1 { 8 } else { 4 }, bits(w, 23, 1) == 0, bits(w, 22, 1) == 1);
                assert_eq!(bits(w, 15, 1), 1, "an access without its order");
                let at = self.at(n);
                assert_eq!(at % size as i64, 0, "the place of an access that is one");
                if load {
                    let v = self.read(at, size, false);
                    self.put(d, v);
                    self.exclusive = alone.then_some(at).or(self.exclusive);
                } else if alone {
                    assert_eq!(self.exclusive.take(), Some(at));
                    self.write(at, size, self.get(d));
                    self.put(m, 0);
                } else {
                    self.write(at, size, self.get(d));
                }
            }
            _ => panic!("the instruction {w:#010x} is not known"),
        }
    }

    /// What Windows does to find the caller of the code at `here`.
    fn unwinds(&mut self, here: u64) {
        let (start, _, data) = self.code.unwind.iter().find(|(a, b, _)| (*a..*b).contains(&here)).expect("code without unwind data");
        let (words, epilogues, codes) = unwind::parts(data);
        let passed = ((here - start) / 4) as usize;
        let mut to_undo = &codes[..];
        let within = epilogues.iter().find_map(|(at, index)| {
            let done = passed.checked_sub(*at)?;
            Some((done, *index))
        });
        // An epilogue is the last thing in its piece.
        assert!(passed < words);
        let skip = match within {
            Some((done, index)) => {
                to_undo = &codes[index..];
                done
            }
            None => (codes.iter().take_while(|c| c[0] != 0xE4 && c[0] != 0xE5).count()).saturating_sub(passed),
        };
        let kept = self.callers.last().expect("a caller");
        let (mut sp, mut frame, mut back) = (self.sp, self.x[29], self.x[30]);
        let word = |at: i64| i64::from_le_bytes(self.memory.get(at, 8).try_into().expect("8 bytes"));
        for c in to_undo.iter().skip(skip) {
            match c[0] {
                0xE4 => break,
                0xE3 | 0xE5 => {}
                0xE1 => sp = frame,
                0x00..=0x1F => sp += 16 * i64::from(c[0]),
                0xC0..=0xC7 => sp += 16 * (i64::from(c[0] & 7) << 8 | i64::from(c[1])),
                0xE0 => sp += 16 * (i64::from(c[1]) << 16 | i64::from(c[2]) << 8 | i64::from(c[3])),
                0x80..=0xBF => {
                    (frame, back) = (word(sp), word(sp + 8));
                    sp += 8 * (i64::from(c[0] & 63) + 1);
                }
                other => panic!("the code {other:#x} is not known"),
            }
        }
        assert_eq!((back, sp, frame), (kept.pc, kept.sp, kept.x[10]), "the unwind data at {here:#x} of the code");
    }
}

mod tests {
    use super::super::super::eval::{translated, Machine};
    use super::super::super::lang::{Has, Module};
    use super::super::super::text;

    /// Texts in the language of `system.rt`, made at random.
    struct Writer {
        seed: u64,
        names: Vec<String>,
        /// How many loops there are, each with a counter of its own.
        loops: usize,
    }

    impl Writer {
        fn below(&mut self, n: usize) -> usize {
            self.seed = self.seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            (self.seed >> 33) as usize % n
        }

        fn one(&mut self, of: &[&str]) -> String {
            of[self.below(of.len())].into()
        }

        /// An address of 8 bytes that everything may use.
        fn place(&mut self, depth: usize) -> String {
            let base = self.one(&["room", "local", "SHARED"]);
            format!("{base} + ({} & 0x38)", self.expr(depth))
        }

        fn expr(&mut self, depth: usize) -> String {
            if depth == 0 {
                return match self.below(4) {
                    0 => self.one(&[
                        "0",
                        "1",
                        "4095",
                        "0xFFFFFFFF",
                        "0x7FFFFFFFFFFFFFFF",
                        "0x123456789",
                        "0xFFFF0000",
                        "65536",
                        "0x5555555555555555",
                    ]),
                    _ => {
                        let k = self.below(self.names.len());
                        self.names[k].clone()
                    }
                };
            }
            let d = depth - 1;
            match self.below(14) {
                0 => format!("!{}", self.expr(0)),
                1 => format!("({} {} {})", self.expr(d), self.one(&["/", "%"]), format_args!("({} | 1)", self.expr(d))),
                2 => format!("({} {} ({} & 63))", self.expr(d), self.one(&["<<", ">>"]), self.expr(d)),
                3 => format!("({} {} {})", self.expr(d), self.one(&["==", "!=", "<", "<=", ">", ">="]), self.expr(d)),
                4 => format!("({} {} {})", self.expr(d), self.one(&["&&", "||"]), self.expr(d)),
                5 => format!("below({}, {})", self.expr(d), self.expr(d)),
                6 => format!("{}[{}]", self.one(&["u8", "u16", "u32", "i32", "u64"]), self.place(d)),
                7 => format!("shared {}[{}]", self.one(&["u32", "i32", "u64"]), self.place(d)),
                8 => format!("many({})", (0..11).map(|_| self.expr(d.min(1))).collect::<Vec<_>>().join(", ")),
                9 => format!("Ask({})", (0..10).map(|_| self.expr(d.min(1))).collect::<Vec<_>>().join(", ")),
                10 => format!("Small({})", self.expr(d)),
                11 => match self.below(2) {
                    0 => format!("swap({}, {} & 0xFFFFFFFF)", self.place(d), self.expr(d)),
                    _ => format!("cas({0}, {1}, {2} & 0xFFFFFFFF)", self.place(d), self.expr(d), self.expr(d)),
                },
                _ => format!("({} {} {})", self.expr(d), self.one(&["+", "-", "*", "&", "|", "^"]), self.expr(d)),
            }
        }

        fn block(&mut self, depth: usize) -> String {
            let known = self.names.len();
            let mut out = String::new();
            for _ in 0..1 + self.below(4) {
                let e = self.expr(2);
                out += &match self.below(9) {
                    0 | 1 => {
                        let name = format!("v{}", self.names.len());
                        self.names.push(name.clone());
                        format!("let {name} = {e};\n")
                    }
                    2 | 3 => match self.expr(0) {
                        name if name.starts_with('v') => format!("{name} = {e};\n"),
                        _ => format!("Small({e});\n"),
                    },
                    4 => format!("{}[{}] = {e};\n", self.one(&["u8", "u16", "u32", "u64", "shared u32", "shared u64"]), self.place(1)),
                    5 if depth > 0 => format!("if {e} {{\n{}}} else {{\n{}}}\n", self.block(depth - 1), self.block(depth - 1)),
                    6 if depth > 0 => format!("if {e} && !{} {{\n{}}}\n", self.expr(0), self.block(depth - 1)),
                    7 if depth > 0 => {
                        self.loops += 1;
                        let n = format!("n{}", self.loops);
                        let leave = self.one(&["break;", "continue;", "return v1;", ""]);
                        let when = self.expr(1);
                        format!("let {n} = 0;\nwhile {n} < 5 {{\n{n} = {n} + 1;\nif {when} {{ {leave} }}\n{}}}\n", self.block(depth - 1))
                    }
                    _ => format!("Small({e});\n"),
                };
            }
            self.names.truncate(known);
            out
        }

        fn text(&mut self) -> String {
            self.names = ["v1", "v2", "v3"].map(String::from).to_vec();
            // Some frames are just under a page, some just over it, and some have several.
            let large = [16, 3900, 4000, 4096, 4200, 9000, 70_000][self.below(7)];
            let body = self.block(3);
            format!(
                "dll kernel32 {{ u64 Ask(a, b, c, d, e, f, g, h, i, j); i32 Small(a); }}\nstate SHARED[64];\n\
                 fn many(a, b, c, d, e, f, g, h, i, j, k) {{ return a - b * 3 + c * 5 - d + e * 7 - f + g * 9 - h + i * 11 - j * 13 + k * 17; }}\n\
                 fn run(room, v1, v2, v3) {{\nlet local[64];\nlet large[{large}];\nlet at = 0;\n\
                 while at < 64 {{ u64[local + at] = v1 * at; at = at + 8; }}\n{body}\
                 return v1 ^ v2 ^ v3 ^ u64[local] ^ u64[local + 24] ^ u64[large + ({large} - 8) / 8 * 8 * 0] * 0;\n}}\n"
            )
        }
    }

    /// What a text computes, does with its memory and asks Windows, by its rules and in its translation.
    #[test]
    fn random_texts_do_what_they_say() {
        let mut w = Writer { seed: 1, names: Vec::new(), loops: 0 };
        let mut calls = 0;
        for round in 0..400 {
            let text = w.text();
            let module = Module::read(&text, Has::ALL);
            let args: Vec<i64> = (0..3).map(|_| (w.below(1 << 30) as i64) << w.below(34) >> w.below(20)).collect();
            let run = || {
                let mut asked = Vec::new();
                let mut m = Machine::new(&module, |_, name, args| {
                    let count = if name == "Ask" { 10 } else { 1 };
                    asked.push((name.to_owned(), args[..count].to_vec()));
                    args[..count].iter().fold(asked.len() as i64, |a, b| a.wrapping_mul(31).wrapping_add(*b))
                });
                let room = m.memory.put(&[7; 64]);
                let result = m.call("run", &[room, args[0], args[1], args[2]]);
                let (room, shared) = (m.memory.get(room, 64).to_vec(), m.memory.get(m.state("SHARED"), 64).to_vec());
                drop(m);
                (result, room, shared, asked)
            };
            let plain = run();
            calls += plain.3.len();
            let mut other = None;
            translated(|| other = Some(run()));
            assert_eq!(other, Some(plain), "round {round}:\n{text}");
        }
        assert!(calls > 2000, "{calls}");
    }

    /// The tests of `system.rt` again.
    #[test]
    fn the_translation_passes_the_other_tests() {
        super::super::super::eval::on_arm64();
        super::super::super::started::on_arm64();
        super::super::super::locked::on_arm64();
        super::super::super::ended::on_arm64();
    }

    /// The documentation says of each `state` what keeps the order of its accesses.
    #[test]
    fn the_order_of_every_state_is_written_down() {
        let page = include_str!("../../../../../docs/internals/windows.md");
        let table = page.split("| State | Who uses it |").nth(1).and_then(|t| t.split("\n\n").next()).expect("the table");
        let cells = table.lines().skip(2).filter_map(|l| l.split('|').nth(1));
        let mut said: Vec<&str> = cells.flat_map(|c| c.split('`').skip(1).step_by(2)).collect();
        let mut there: Vec<&str> = text().lines().filter_map(|l| l.strip_prefix("state ")?.split('[').next()).collect();
        said.sort_unstable();
        there.sort_unstable();
        assert_eq!(said, there);
    }

    /// Every function has a translation with unwind data, and none names `x18`.
    #[test]
    fn all_of_system_rt() {
        for has in [Has { arm64: true, ..Has::NOTHING }, Has { arm64: true, ..Has::ALL }] {
            let module = Module::read(text(), has);
            let code = module.translated();
            assert!(code.functions.len() > 200, "{}", code.functions.len());
        }
    }
}
