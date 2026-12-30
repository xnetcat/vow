//! ARM64 code of the runtime as code for x86-64.
//!
//! What the operations of `SYS_TABLE` do on macOS is written once, for ARM64 (`a64mac.rs`), and so is how threads
//! sleep there (`a64par.rs`). For a Mac with an Intel processor the compiler translates these routines, one
//! instruction after the other. They spend their time in the system, so the code may be slow; it has
//! to be obviously right.
//!
//! - The registers `x0`-`x30` and the flags are words of a frame that `rbp` points to. An instruction loads its
//!   operands into `rax`, `rcx` and `rsi`, does its work there, and stores the result.
//! - `sp` is `rsp`. So is the rule that it is a multiple of 16 where a function is called.
//! - A call writes the address behind it to the word of `x30`, and `ret` jumps there: nothing is pushed.
//! - A function of libSystem gets `x0`-`x5` in the registers of the System V convention, and its result goes to `x0`.
//!   Four functions take variable arguments, which are on the stack on ARM64 and in a register here
//!   ([`VARIADIC`], and `openat`).
//! - The flag C of ARM64 is the opposite of the carry of x86-64 after a subtraction, and the same after an addition. The
//!   word of the flags always has it as after a subtraction.
//!
//! - `ldaxr` keeps what it read, and `stlxr` stores if the word still has that (`lock cmpxchg`). A word that was changed and
//!   changed back is one that the ARM64 code would read again. For what the runtime does, a new value for the one it read, that
//!   makes no difference.
//!
//! An instruction that is not known here is a panic, which the compiler reports as an internal error. A test
//! translates every operation.

use crate::a64::{self, Item, Part, Reach};
use crate::ra::{R8, R9, RAX, RBP, RCX, RDI, RDX, RSI, RSP};
use crate::x86::{Asm, Label};
use crate::x86c;
use crate::x86opt::{based, enc, mov_r_imm, mov_r_rm, mov_rm_r, Rm, LEA};

/// The bytes of the frame: `x0`-`x30`, the flags, and [`LOADED`].
pub(crate) const FRAME: i32 = 272;
const FLAGS: u8 = 32;
/// The word for what the last exclusive load read.
const LOADED: u8 = 33;
/// The register of the return address, and that of the thread's block.
const LINK: u8 = 30;
pub(crate) const BLOCK: u8 = 29;

/// Functions whose third argument is a variable one: on the stack on ARM64.
const VARIADIC: [&str; 3] = ["_open", "_fcntl", "_ioctl"];

/// Functions that have another name on Intel, where the first one is that of an older `struct stat`.
const RENAMED: [(&str, &str); 4] =
    [("_stat", "_stat$INODE64"), ("_lstat", "_lstat$INODE64"), ("_fstat", "_fstat$INODE64"), ("_fstatat", "_fstatat$INODE64")];

/// The word of a register in the frame.
pub(crate) fn word(r: u8) -> Rm {
    based(RBP, 8 * i32::from(r) - FRAME)
}

/// ARM64 code under construction, to be translated.
pub(crate) fn code() -> a64::Asm {
    a64::Asm::new(Reach::FULL)
}

/// The labels of the translation: `first.after(number)` for each one of the code.
pub(crate) fn label(first: Label, l: a64::Label) -> Label {
    first.after(l.number())
}

struct Translator<'a> {
    asm: &'a mut Asm,
    first: Label,
    /// The names of the functions of libSystem by the numbers of their pointers in the code.
    functions: &'a [(usize, String)],
    /// Where the bytes behind the pointers are here, and how many bytes the pointers have there.
    state: i32,
    pointers: u64,
    /// The function whose address `x16` is about to get.
    function: Option<usize>,
    /// The register that has the bits of this one in the opposite order.
    reversed: Option<(u8, u8)>,
}

/// Writes the translation of `arm`, whose labels are at `first` and after it, and which starts nowhere: every routine has
/// a label. `state` is the address of what `a64rt::Runtime::state` counts from.
pub(crate) fn translate(asm: &mut Asm, arm: &a64::Asm, first: Label, functions: &[(usize, String)], state: i32) {
    let mut t = Translator { asm, first, functions, state, pointers: crate::a64rt::POINTERS, function: None, reversed: None };
    for part in arm.parts() {
        match part {
            Part::Bind(l) => t.asm.bind(first.after(l)),
            Part::Data(w) => t.asm.bytes(&w.to_le_bytes()),
            Part::Word(w) => t.instruction(w),
            Part::Item(i) => t.item(i),
        }
    }
}

/// The code of a condition in `jcc`, by that of ARM64.
fn condition(cc: u32) -> u8 {
    match cc {
        0 => 0x4,
        1 => 0x5,
        2 => 0x3, // Hs
        3 => 0x2,
        4 => 0x8, // Mi
        5 => 0x9,
        8 => 0x7, // Hi
        9 => 0x6,
        10 => 0xD, // Ge
        11 => 0xC,
        12 => 0xF, // Gt
        13 => 0xE,
        _ => panic!("no condition of the runtime: {cc}"),
    }
}

/// The constant that `N`, `immr` and `imms` stand for in a logical instruction ([`a64::bitmask`]).
fn unmask(fields: u32) -> u64 {
    let (n, immr, imms) = (fields >> 12 & 1, fields >> 6 & 63, fields & 63);
    let size = 1u32 << (31 - (n << 6 | !imms & 63).leading_zeros());
    let ones = (imms & (size - 1)) + 1;
    let run = u64::MAX >> (64 - ones);
    let turn = immr & (size - 1);
    let all = u64::MAX >> (64 - size);
    let part = if turn == 0 { run } else { (run >> turn | run << (size - turn)) & all };
    (0..64 / size).fold(0, |k, i| k | part << (i * size))
}

impl Translator<'_> {
    fn op(&mut self, wide: bool, opcode: &[u8], r: u8, m: Rm) {
        enc(self.asm, wide, false, opcode, r, m);
    }

    /// `to` = the register `r`; number 31 is `sp` if `stack`, and else 0.
    fn get(&mut self, to: u8, r: u8, stack: bool) {
        match r {
            31 if stack => mov_r_rm(self.asm, to, Rm::R(RSP)),
            31 => mov_r_imm(self.asm, to, 0, true),
            r => mov_r_rm(self.asm, to, word(r)),
        }
    }

    fn set(&mut self, r: u8, from: u8, stack: bool) {
        match r {
            31 if stack => mov_r_rm(self.asm, RSP, Rm::R(from)),
            31 => {}
            r => mov_rm_r(self.asm, word(r), from),
        }
    }

    /// Keeps the flags of the instruction before: a subtraction, or an addition, whose carry is turned.
    fn keep_flags(&mut self, turned: bool) {
        if turned {
            self.asm.bytes(&[0xF5]); // cmc
        }
        self.asm.bytes(&[0x9C]); // pushfq
        self.op(false, &[0x8F], 0, word(FLAGS)); // pop
    }

    fn flags(&mut self) {
        self.op(false, &[0xFF], 6, word(FLAGS)); // push
        self.asm.bytes(&[0x9D]); // popfq
    }

    /// `r` shifted by a constant: 4 to the left, 5 to the right, 7 with the sign, 1 around.
    fn shift(&mut self, r: u8, how: u8, by: u32) {
        if by != 0 {
            self.op(true, &[0xC1], how, Rm::R(r));
            self.asm.bytes(&[by as u8]);
        }
    }

    fn shifted(&mut self, r: u8, kind: u32, by: u32) {
        self.shift(r, [4, 5, 7, 1][kind as usize], by);
    }

    /// `d` = `rax + rcx`, or `rax - rcx`.
    fn sum(&mut self, sub: bool, flags: bool, d: u8) {
        self.op(true, &[if sub { 0x2B } else { 0x03 }], RAX, Rm::R(RCX));
        if flags {
            self.keep_flags(!sub);
        }
        self.set(d, RAX, !flags);
    }

    /// `d` = `rax` and, or, xor, "and with flags" `rcx`.
    fn logic(&mut self, op: u32, d: u8, stack: bool) {
        self.op(true, &[[0x23, 0x0B, 0x33, 0x23][op as usize]], RAX, Rm::R(RCX));
        if op == 3 {
            // C is 0 there, so it is 1 here.
            self.asm.bytes(&[0xF9]); // stc
            self.keep_flags(false);
        }
        self.set(d, RAX, stack && op != 3);
    }

    /// A load or store of `t` at `m`: the logarithm of the bytes, and 0 to store, 1 to load, 2 to load with the sign.
    fn access(&mut self, size: u32, what: u32, t: u8, m: Rm) {
        match what {
            0 => {
                self.get(RAX, t, false);
                match size {
                    0 => enc(self.asm, false, true, &[0x88], RAX, m),
                    1 => {
                        self.asm.bytes(&[0x66]);
                        self.op(false, &[0x89], RAX, m);
                    }
                    2 => self.op(false, &[0x89], RAX, m),
                    _ => self.op(true, &[0x89], RAX, m),
                }
            }
            _ => {
                match (size, what) {
                    (0, 1) => self.op(false, &[0x0F, 0xB6], RAX, m),
                    (1, 1) => self.op(false, &[0x0F, 0xB7], RAX, m),
                    (2, 1) => self.op(false, &[0x8B], RAX, m),
                    (3, 1) => self.op(true, &[0x8B], RAX, m),
                    (1, 2) => self.op(true, &[0x0F, 0xBF], RAX, m),
                    (2, 2) => self.op(true, &[0x63], RAX, m),
                    _ => panic!("no access of the runtime"),
                }
                self.set(t, RAX, false);
            }
        }
    }

    fn call_function(&mut self, k: usize) {
        let name = self.functions[k].1.as_str();
        for (r, to) in [RDI, RSI, RDX, RCX, R8, R9].into_iter().enumerate() {
            mov_r_rm(self.asm, to, word(r as u8));
        }
        if VARIADIC.contains(&name) {
            mov_r_rm(self.asm, RDX, based(RSP, 0));
            mov_r_imm(self.asm, RAX, 0, false); // no floats
        }
        if name == "_openat" {
            // Its fourth argument is the variable one.
            mov_r_rm(self.asm, RCX, based(RSP, 0));
            mov_r_imm(self.asm, RAX, 0, false);
        }
        x86c::system(self.asm, RENAMED.iter().find(|(n, _)| *n == name).map_or(name, |(_, n)| n));
        mov_rm_r(self.asm, word(0), RAX);
    }

    fn instruction(&mut self, w: u32) {
        let field = |at: u32| (w >> at & 31) as u8;
        let bit = |at: u32| w >> at & 1 == 1;
        let (d, n, a, m) = (field(0), field(5), field(10), field(16));
        let is = |mask: u32, bits: u32| w & mask == bits;
        if let Some(k) = self.function {
            // `ldr x16, [x16]`, then `blr x16`
            if w == a64::load(a64::Mem::X, a64::X16, a64::X16, 0) {
                return;
            }
            assert_eq!(w, a64::blr(a64::X16), "the address of a function is there to call it");
            self.function = None;
            return self.call_function(k);
        }
        if let Some((of, r)) = self.reversed.take() {
            // The zeros above the lowest 1 of the opposite order are those below it.
            assert!(is(0xFFFF_FC00, 0xDAC0_1000) && n == r, "rbit goes with clz");
            self.get(RAX, of, false);
            mov_r_imm(self.asm, RCX, 64, false);
            self.op(true, &[0x0F, 0xBC], RAX, Rm::R(RAX)); // bsf
            self.op(true, &[0x0F, 0x44], RAX, Rm::R(RCX)); // cmovz
            return self.set(d, RAX, false);
        }
        if is(0x1F80_0000, 0x1100_0000) && bit(31) {
            // add, sub with a constant
            self.get(RAX, n, true);
            mov_r_imm(self.asm, RCX, i64::from(w >> 10 & 0xFFF) << if bit(22) { 12 } else { 0 }, false);
            self.sum(bit(30), bit(29), d);
        } else if is(0x9F20_0000, 0x8B00_0000) {
            // add, sub of registers
            self.get(RAX, n, false);
            self.get(RCX, m, false);
            self.shifted(RCX, w >> 22 & 3, w >> 10 & 63);
            assert!(d != 31 || bit(29), "a sum for nobody");
            self.sum(bit(30), bit(29), d);
        } else if is(0xBFE0_FC00, 0x8B20_6000) {
            // the same with `sp`
            self.get(RAX, n, true);
            self.get(RCX, m, false);
            self.sum(bit(30), false, d);
        } else if is(0x9F80_0000, 0x9200_0000) {
            // and, orr, eor, ands with a constant
            self.get(RAX, n, false);
            mov_r_imm(self.asm, RCX, unmask(w >> 10 & 0x1FFF) as i64, false);
            self.logic(w >> 29 & 3, d, true);
        } else if is(0x9F00_0000, 0x8A00_0000) {
            // the same of registers
            self.get(RAX, n, false);
            self.get(RCX, m, false);
            self.shifted(RCX, w >> 22 & 3, w >> 10 & 63);
            if bit(21) {
                self.op(true, &[0xF7], 2, Rm::R(RCX)); // not
            }
            self.logic(w >> 29 & 3, d, false);
        } else if is(0x9F80_0000, 0x9280_0000) {
            // movn, movz, movk
            let (k, at) = (u64::from(w >> 5 & 0xFFFF), 16 * (w >> 21 & 3));
            match w >> 29 & 3 {
                0 => mov_r_imm(self.asm, RAX, !(k << at) as i64, false),
                2 => mov_r_imm(self.asm, RAX, (k << at) as i64, false),
                _ => {
                    self.get(RAX, d, false);
                    mov_r_imm(self.asm, RCX, !(0xFFFFu64 << at) as i64, false);
                    self.op(true, &[0x23], RAX, Rm::R(RCX));
                    mov_r_imm(self.asm, RCX, (k << at) as i64, false);
                    self.op(true, &[0x0B], RAX, Rm::R(RCX));
                }
            }
            self.set(d, RAX, false);
        } else if is(0xFFE0_0000, 0x9B00_0000) {
            // madd, msub
            self.get(RCX, n, false);
            self.get(RAX, m, false);
            self.op(true, &[0x0F, 0xAF], RCX, Rm::R(RAX)); // imul
            self.get(RAX, a, false);
            self.op(true, &[if bit(15) { 0x2B } else { 0x03 }], RAX, Rm::R(RCX));
            self.set(d, RAX, false);
        } else if is(0xFFE0_FC00, 0x9AC0_0800) {
            // udiv, by something that is not 0
            self.get(RAX, n, false);
            self.get(RCX, m, false);
            mov_r_imm(self.asm, RDX, 0, false);
            self.op(true, &[0xF7], 6, Rm::R(RCX));
            self.set(d, RAX, false);
        } else if is(0xFFE0_F000, 0x9AC0_2000) {
            // lsl, lsr, asr, ror by a register, modulo 64 on both
            self.get(RAX, n, false);
            self.get(RCX, m, false);
            self.op(true, &[0xD3], [4, 5, 7, 1][(w >> 10 & 3) as usize], Rm::R(RAX));
            self.set(d, RAX, false);
        } else if is(0xBF80_0000, 0x9300_0000) {
            // sbfm, ubfm: the bits up to `last` go to the top, and from there down to their place
            let (turn, last) = (w >> 16 & 63, w >> 10 & 63);
            assert!(bit(22), "with 64 bits");
            self.get(RAX, n, false);
            self.shift(RAX, 4, 63 - last);
            self.shift(RAX, if bit(30) { 5 } else { 7 }, if last >= turn { 63 - last + turn } else { turn - last - 1 });
            self.set(d, RAX, false);
        } else if is(0xFFFF_FC00, 0xDAC0_0000) {
            self.reversed = Some((n, d)); // rbit
        } else if is(0xBFE0_0800, 0x9A80_0000) {
            // csel, csinc, csinv, csneg
            self.get(RAX, m, false);
            if bit(30) {
                self.op(true, &[0xF7], if bit(10) { 3 } else { 2 }, Rm::R(RAX));
            // neg, not
            } else if bit(10) {
                self.op(true, &[0x83], 0, Rm::R(RAX));
                self.asm.bytes(&[1]);
            }
            self.get(RCX, n, false);
            self.flags();
            self.op(true, &[0x0F, 0x40 | condition(w >> 12 & 15)], RAX, Rm::R(RCX)); // cmovcc
            self.set(d, RAX, false);
        } else if is(0x3F00_0000, 0x3900_0000) {
            // at a register and a constant, in units of its size
            let size = w >> 30;
            self.get(RSI, n, true);
            self.access(size, w >> 22 & 3, d, based(RSI, ((w >> 10 & 0xFFF) << size) as i32));
        } else if is(0x3F20_0C00, 0x3800_0000) {
            self.get(RSI, n, true);
            self.access(w >> 30, w >> 22 & 3, d, based(RSI, ((w << 11) as i32) >> 23));
        } else if is(0x3F20_EC00, 0x3820_6800) {
            // at the sum of two registers
            self.get(RSI, n, true);
            self.get(RCX, m, false);
            let scale = if bit(12) { (w >> 30) as u8 } else { 0 };
            self.access(w >> 30, w >> 22 & 3, d, Rm::M { base: Some(RSI), index: Some((RCX, scale)), disp: 0 });
        } else if is(0xFE00_0000, 0xA800_0000) {
            // ldp, stp
            let (step, what) = (w >> 23 & 3, w >> 22 & 1);
            let k = (((w << 10) as i32) >> 25) * 8;
            assert!((1..=3).contains(&step) && (what == 0 || d != a));
            self.get(RSI, n, true);
            if step == 3 {
                self.op(true, &[LEA], RSI, based(RSI, k));
                self.set(n, RSI, true);
            }
            let at = if step == 2 { k } else { 0 };
            assert!(what == 0 || step != 2 || d != n);
            self.access(3, what, d, based(RSI, at));
            self.access(3, what, a, based(RSI, at + 8));
            if step == 1 {
                self.op(true, &[LEA], RSI, based(RSI, k));
                self.set(n, RSI, true);
            }
        } else if is(0xFFFF_7C00, 0xC85F_7C00) {
            // ldxr, ldaxr of 64 bits
            self.get(RSI, n, true);
            self.op(true, &[0x8B], RAX, based(RSI, 0));
            mov_rm_r(self.asm, word(LOADED), RAX);
            self.set(d, RAX, false);
        } else if is(0xFFE0_7C00, 0xC800_7C00) {
            // stxr, stlxr of 64 bits
            self.get(RSI, n, true);
            self.get(RCX, d, false);
            mov_r_rm(self.asm, RAX, word(LOADED));
            self.asm.bytes(&[0xF0]); // lock
            self.op(true, &[0x0F, 0xB1], RCX, based(RSI, 0)); // cmpxchg
            mov_r_imm(self.asm, RAX, 0, true);
            self.op(false, &[0x0F, 0x95], RAX, Rm::R(RAX)); // setne al
            self.set(m, RAX, false);
        } else if is(0xFFFF_FC00, 0xC89F_FC00) {
            // stlr of 64 bits: every store of x86-64 is one, and one that is exclusive has a `lock`
            self.get(RSI, n, true);
            self.access(3, 0, d, based(RSI, 0));
        } else if w == a64::UDF {
            self.asm.bytes(&[0x0F, 0x0B]); // ud2
        } else if w == a64::RET {
            self.op(false, &[0xFF], 4, word(LINK)); // jmp
        } else {
            panic!("no instruction of the runtime: {w:#010x}");
        }
    }

    fn to(&self, l: a64::Label) -> Label {
        label(self.first, l)
    }

    fn item(&mut self, i: Item) {
        assert!(self.function.is_none() && self.reversed.is_none());
        match i {
            Item::Jump(l) => {
                let l = self.to(l);
                self.asm.jmp(l);
            }
            Item::Call(l) => {
                let (l, back) = (self.to(l), self.asm.label());
                self.asm.address(RAX, back);
                self.set(LINK, RAX, false);
                self.asm.jmp(l);
                self.asm.bind(back);
            }
            Item::If(cc, l) => {
                let l = self.to(l);
                self.flags();
                self.asm.jcc(condition(cc as u32), l);
            }
            Item::Zero(not, r, l) => {
                let l = self.to(l);
                self.get(RAX, r, false);
                self.op(true, &[0x85], RAX, Rm::R(RAX)); // test
                self.asm.jcc(if not { 0x5 } else { 0x4 }, l);
            }
            Item::Bit(set, r, bit, l) => {
                let l = self.to(l);
                self.get(RAX, r, false);
                self.op(true, &[0x0F, 0xBA], 4, Rm::R(RAX)); // bt
                self.asm.bytes(&[bit]);
                self.asm.jcc(if set { 0x2 } else { 0x3 }, l);
            }
            Item::Address(d, l) => {
                let l = self.to(l);
                self.asm.address(RAX, l);
                self.set(d, RAX, false);
            }
            Item::Data(d, at) if at < self.pointers => {
                assert_eq!(d, a64::X16);
                self.function = Some((at / 8) as usize);
            }
            Item::Data(d, at) => {
                mov_r_imm(self.asm, RAX, i64::from(self.state) + (at - self.pointers) as i64, false);
                self.set(d, RAX, false);
            }
            Item::Align(_) => {}
            Item::Load(..) | Item::Distance(..) => panic!("the runtime has no constants behind it"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::a64opt::Way;
    use crate::a64rt::{Os, Runtime};
    use crate::check::Uses;
    use crate::layout::Layout;
    use crate::x86par::Records;
    use crate::{a64mac, a64par, foreign, Target};
    use vow_ir::{Expr, Func, FuncId, Program, Ty, SYS_TABLE};

    /// Every operation alone and all together, with threads and without: there is a translation for each instruction,
    /// and each label that is referred to has a place.
    #[test]
    fn every_operation_has_a_translation() {
        let main = Func { name: "main".into(), params: 0, locals: vec![], ret: Ty::I64, body: Expr::Int(0) };
        let p = Program { types: vec![], funcs: vec![main], main: FuncId(0), imports: vec![], exports: vec![], data: vec![] };
        let records = Records::new(&p, &Layout::new(&p.types).unwrap());
        // Those of `crypt.rs` are instructions, and x86-64 has its own.
        let all: Vec<_> = SYS_TABLE.iter().map(|r| r.op).filter(|op| !crate::crypt::is(*op)).collect();
        let sets = all.iter().map(|op| vec![*op]).chain([all.clone()]);
        for (ops, threads) in sets.flat_map(|s| [(s.clone(), false), (s, true)]) {
            let mut uses = Uses { spawn: threads, memory: true, ..Uses::default() };
            ops.iter().for_each(|op| uses.sys |= 1 << *op as u8);
            let mut arm = code();
            let way = Way {
                os: Os::Mac,
                reach: Reach::FULL,
                most_memory: None,
                deletes_itself: false,
                library: false,
                validate: false,
                counts: None,
                workers: Default::default(),
                memory: Some((0x2000_0000, 1 << 30)),
                shuffle: false,
            };
            let mut rt = Runtime::new(&mut arm, way, &uses, false, &records);
            for op in &ops {
                arm.bind(rt.labels.sys(*op));
                a64mac::operation(&mut rt, &mut arm, *op);
            }
            arm.bind(rt.labels.release);
            crate::a64proc::emit_release(&mut rt, &mut arm);
            a64mac::shared(&mut rt, &mut arm);
            if threads {
                a64par::parking(&mut rt, &mut arm);
            }
            let mut asm = Asm::default();
            let imports = foreign::imports(Target::X86_64Macos);
            asm.foreign = Some(x86c::Foreign::new(&mut asm, imports, false, true));
            let first = asm.labels(arm.label_count());
            translate(&mut asm, &arm, first, &rt.imports.functions, 0x1810_0000);
            if threads {
                rt.threads().sleeping()[2..].iter().for_each(|l| asm.bind(label(first, *l)));
            }
            assert!(!asm.finish().unwrap().is_empty(), "{ops:?}");
        }
    }

    #[test]
    fn the_constants_of_logical_instructions_come_back() {
        let mut n = 0;
        for size in [2u32, 4, 8, 16, 32, 64] {
            let all = u64::MAX >> (64 - size);
            for ones in 1..size {
                for turn in 0..size {
                    let run = u64::MAX >> (64 - ones);
                    let part = if turn == 0 { run } else { (run << turn | run >> (size - turn)) & all };
                    let k = (0..64 / size).fold(0, |k, i| k | part << (i * size));
                    assert_eq!(unmask(a64::bitmask(k).expect("a constant")), k, "{k:#x}");
                    n += 1;
                }
            }
        }
        assert_eq!(n, 5334);
    }
}
