//! Vector loops in x86-64 code, with SSE2 or with AVX2.
//!
//! A [`Kernel`] is a routine of its own behind the functions, which equal ones share: much that
//! is inlined, as the copying of strings is, has the same loops. Its operands come in the
//! registers [`VECTOR_ARGS`], in their order. `rax` counts the turns done, `rdx` is free for steps
//! in between. The code of a version is
//!
//! ```text
//!      cmp byte [AVX2], 0 ; je skip                    (AVX2 only)
//!      lea rdx, [rax + turns] ; cmp rdx, count ; jg skip
//!      sub count, turns ; setup
//! top: body ; add rax, turns ; cmp rax, count ; jle top
//!      finish ; add count, turns
//! skip:
//! ```
//!
//! # Registers
//!
//! What lives through the whole loop (constants, values in every lane, counters and reductions)
//! has one home: a register, or memory if the others need the registers more. The rest is
//! straight-line code, in which each value gets a free register where it is computed, and the
//! one that is needed last goes to the stack when there is none. Constants without a register
//! are read where they are, in the pool behind the function.
//!
//! # Encodings
//!
//! Both versions use the same instructions, but AVX2 with the VEX prefix, a third operand and 32
//! bytes. No instruction without that prefix runs while the upper halves of the registers may
//! hold something: that costs a state transition on some processors. So the AVX2 version ends
//! with `vzeroupper`, and moves between register files have the prefix, too.

use super::{Isa, Kernel, Lane, Mem, ReduceOp, Reg, Version, Vi, Vop, NO};
use crate::mir::{BinOp, FBinOp, Fun, Inst, Map};
use crate::ra::*;
use crate::state::x86 as state;
use crate::x86::{Asm, Label};
use crate::x86opt::{self, alu_imm, based, enc, mov_r_imm, mov_r_rm, mov_rm_r, Body, Code, Mark, Reach, Rm, CMP, HEAP, LEA};
use std::sync::Arc;

/// A byte that is not 0 if the processor has AVX2 and the system saves its registers.
pub(crate) const AVX2: Rm = Rm::Abs(state::AVX2);

/// The registers a vector loop destroys besides those of its operands.
pub(crate) const CLOBBERS: Set = 1 << RAX | 1 << RDX | 0xFFFF << XMM0;

const CC_E: u8 = 0x4;
const CC_NE: u8 = 0x5;
const CC_L: u8 = 0xC;
const CC_G: u8 = 0xF;
const CC_LE: u8 = 0xE;

/// Finds out whether there is AVX2; for the start of the program.
pub(crate) fn emit_detect(asm: &mut Asm) {
    let no = asm.label();
    asm.bytes(&[0x31, 0xC0, 0x0F, 0xA2]); // xor eax, eax ; cpuid: the highest leaf
    asm.bytes(&[0x83, 0xF8, 7]); // cmp eax, 7
    asm.jcc(CC_L, no);
    asm.bytes(&[0xB8, 1, 0, 0, 0, 0x0F, 0xA2]); // mov eax, 1 ; cpuid
    asm.bytes(&[0x81, 0xE1, 0, 0, 0, 0x18]); // and ecx, 1 << 27 | 1 << 28: OSXSAVE and AVX
    asm.bytes(&[0x81, 0xF9, 0, 0, 0, 0x18]); // cmp ecx, 1 << 27 | 1 << 28
    asm.jcc(CC_NE, no);
    asm.bytes(&[0x31, 0xC9, 0x0F, 0x01, 0xD0]); // xor ecx, ecx ; xgetbv
    asm.bytes(&[0x83, 0xE0, 6, 0x83, 0xF8, 6]); // and eax, 6 ; cmp eax, 6: xmm and ymm are saved
    asm.jcc(CC_NE, no);
    asm.bytes(&[0xB8, 7, 0, 0, 0, 0x31, 0xC9, 0x0F, 0xA2]); // mov eax, 7 ; xor ecx, ecx ; cpuid
    asm.bytes(&[0xC1, 0xEB, 5, 0x83, 0xE3, 1]); // shr ebx, 5 ; and ebx, 1: AVX2
    enc(asm, false, false, &[0x88], RBX, AVX2); // mov [AVX2], bl
    asm.bind(no);
}

/// The mandatory prefix, the table and the number of an instruction.
#[derive(Clone, Copy)]
struct Form {
    /// 0: none, 1: 66, 2: F3, 3: F2.
    pp: u8,
    /// 1: 0F, 2: 0F 38, 3: 0F 3A.
    map: u8,
    op: u8,
}

const fn form(pp: u8, map: u8, op: u8) -> Form {
    Form { pp, map, op }
}

const MOVUPS_LOAD: Form = form(0, 1, 0x10);
const MOVUPS_STORE: Form = form(0, 1, 0x11);
const MOVAPS: Form = form(0, 1, 0x28);
const PAND: Form = form(1, 1, 0xDB);
const POR: Form = form(1, 1, 0xEB);
const PXOR: Form = form(1, 1, 0xEF);
const PSHUFD: Form = form(1, 1, 0x70);

/// `[rex or vex] opcode modrm`: `reg` and, with VEX, `v` are registers, `rm` is one or memory.
/// `wide`: 32 bytes. `w`: 64-bit integers.
#[allow(clippy::too_many_arguments)]
fn insn(b: &mut Body, vex: bool, wide: bool, w: bool, f: Form, reg: u8, v: u8, rm: Rm) {
    if !vex {
        if f.pp != 0 {
            b.put(&[[0x66, 0xF3, 0xF2][f.pp as usize - 1]]);
        }
        let code = [0x0F, [0, 0x38, 0x3A][f.map as usize - 1], f.op];
        let code: &[u8] = if f.map == 1 { &[0x0F, f.op] } else { &code };
        return enc(b, w, false, code, reg, rm);
    }
    x86opt::vex(b, wide, w, x86opt::Form(f.pp, f.map, f.op), reg, v, rm);
}

/// The instruction for binary32 or binary64.
fn float(l: Lane, op: u8) -> Form {
    form(u8::from(l == Lane::W8), 1, op)
}

/// The instruction for one number.
fn scalar(l: Lane, op: FBinOp) -> Form {
    let code = match op {
        FBinOp::Add => 0x58,
        FBinOp::Sub => 0x5C,
        FBinOp::Mul => 0x59,
        FBinOp::Div => 0x5E,
        FBinOp::Min | FBinOp::Max => unreachable!("see `Lower::float_bin`"),
    };
    form(if l == Lane::W8 { 3 } else { 2 }, 1, code)
}

/// `op reg, v, rm`: its form, whether its operands may change places, and what follows it.
fn binary(op: Vop) -> Option<(Form, bool, Option<u8>)> {
    let of = |l: Lane, codes: [u8; 4]| codes[l as usize];
    let int = |op: u8| form(1, 1, op);
    Some(match op {
        Vop::Add(l) => (int(of(l, [0xFC, 0xFD, 0xFE, 0xD4])), true, None),
        Vop::Sub(l) => (int(of(l, [0xF8, 0xF9, 0xFA, 0xFB])), false, None),
        Vop::Mul16 => (int(0xD5), true, None),
        Vop::Mul32 => (form(1, 2, 0x40), true, None),
        Vop::MulU32 => (int(0xF4), true, None),
        Vop::MulS32 => (form(1, 2, 0x28), true, None),
        Vop::MulHigh16 => (int(0xE4), true, None),
        Vop::MulPairs => (int(0xF5), true, None),
        Vop::Sad => (int(0xF6), true, None),
        Vop::And => (PAND, true, None),
        Vop::Or => (POR, true, None),
        Vop::Xor => (PXOR, true, None),
        Vop::AndNot => (int(0xDF), false, None),
        Vop::By(op, _) => (form(1, 2, if op == BinOp::Shl { 0x47 } else { 0x45 + u8::from(op == BinOp::ShrS) }), false, None),
        Vop::All(op, l) => {
            let code = match op {
                BinOp::Shl => 0xF0,
                BinOp::ShrU => 0xD0,
                _ => 0xE0,
            };
            (int(code | l as u8), false, None)
        }
        Vop::Eq(Lane::W8) => (form(1, 2, 0x29), true, None),
        Vop::Eq(l) => (int(of(l, [0x74, 0x75, 0x76, 0])), true, None),
        Vop::Greater(Lane::W8) => (form(1, 2, 0x37), false, None),
        Vop::Greater(l) => (int(of(l, [0x64, 0x65, 0x66, 0])), false, None),
        Vop::Best { lane, signed, max } => {
            let f = match (lane, signed, max) {
                (Lane::W1, false, false) => int(0xDA),
                (Lane::W1, false, true) => int(0xDE),
                (Lane::W2, true, false) => int(0xEA),
                (Lane::W2, true, true) => int(0xEE),
                (Lane::W1, true, _) => form(1, 2, 0x38 | u8::from(max) << 2),
                (Lane::W2, false, _) => form(1, 2, 0x3A | u8::from(max) << 2),
                (_, true, _) => form(1, 2, 0x39 | u8::from(max) << 2),
                (_, false, _) => form(1, 2, 0x3B | u8::from(max) << 2),
            };
            (f, true, None)
        }
        Vop::UnpackLow(l) => (int(of(l, [0x60, 0x61, 0x62, 0x6C])), false, None),
        Vop::UnpackHigh(l) => (int(of(l, [0x68, 0x69, 0x6A, 0x6D])), false, None),
        Vop::PackS(l) => (int(if l == Lane::W2 { 0x63 } else { 0x6B }), false, None),
        Vop::PackU(Lane::W2) => (int(0x67), false, None),
        Vop::PackU(_) => (form(1, 2, 0x2B), false, None),
        Vop::ShufBytes => (form(1, 2, 0x00), false, None),
        Vop::ShufPs(k) => (form(0, 1, 0xC6), false, Some(k)),
        Vop::Join => (form(1, 3, 0x38), false, Some(1)),
        Vop::FAdd(l) => (float(l, 0x58), true, None),
        Vop::FSub(l) => (float(l, 0x5C), false, None),
        Vop::FMul(l) => (float(l, 0x59), true, None),
        Vop::FDiv(l) => (float(l, 0x5E), false, None),
        Vop::First(op, l) => (scalar(l, op), op.commutes(), None),
        Vop::FMin(l) => (float(l, 0x5D), false, None),
        Vop::FMax(l) => (float(l, 0x5F), false, None),
        Vop::FEq(l) => (float(l, 0xC2), true, Some(0)),
        Vop::FLt(l) => (float(l, 0xC2), false, Some(1)),
        Vop::FLe(l) => (float(l, 0xC2), false, Some(2)),
        _ => return None,
    })
}

/// `op reg, rm`: its form, what follows it, and whether the encoding says 64 bits.
fn unary(op: Vop) -> Option<(Form, Option<u8>, bool)> {
    Some(match op {
        Vop::Extend { from, signed, .. } => (extend(from, Lane::of(2 * from.bytes()), signed), None, false),
        Vop::Permute(k) => (form(1, 3, 0x00), Some(k), true),
        Vop::Shuf32(k) => (PSHUFD, Some(k), false),
        Vop::Swap => (PSHUFD, Some(0x4E), false),
        Vop::ShufLow16(k) => (form(3, 1, 0x70), Some(k), false),
        Vop::ShufHigh16(k) => (form(2, 1, 0x70), Some(k), false),
        Vop::FSqrt(l) => (float(l, 0x51), None, false),
        // Without an exception for an inexact result.
        Vop::Round(l, k) => (form(1, 3, 0x08 | u8::from(l == Lane::W8)), Some(8 | k), false),
        Vop::FromI32(Lane::W8) => (form(2, 1, 0xE6), None, false),
        Vop::FromI32(_) => (form(0, 1, 0x5B), None, false),
        Vop::ToI32(Lane::W8) => (form(1, 1, 0xE6), None, false),
        Vop::ToI32(_) => (form(2, 1, 0x5B), None, false),
        Vop::FromF32 => (form(0, 1, 0x5A), None, false),
        Vop::ToF32 => (form(1, 1, 0x5A), None, false),
        _ => return None,
    })
}

/// `pmovsx` and `pmovzx`
fn extend(from: Lane, to: Lane, signed: bool) -> Form {
    let k = match (from, to) {
        (Lane::W1, Lane::W2) => 0,
        (Lane::W1, Lane::W4) => 1,
        (Lane::W1, _) => 2,
        (Lane::W2, Lane::W4) => 3,
        (Lane::W2, _) => 4,
        _ => 5,
    };
    form(1, 2, if signed { 0x20 } else { 0x30 } | k)
}

/// Where a value that lives through the whole loop is.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Home {
    /// It does not: see [`Gen::at`].
    None,
    Reg(u8),
    Slot(u32),
    Const(u16),
}

const NOWHERE: u8 = u8::MAX;

struct Gen<'a> {
    b: &'a mut Body,
    k: &'a Kernel,
    v: &'a Version,
    /// AVX2, with registers of 32 bytes.
    vex: bool,
    /// Whether turns may have been done before this version starts.
    later: bool,
    home: Vec<Home>,
    /// The register of a value without a home while it is in one.
    at: Vec<u8>,
    /// Its place on the stack once it was moved there. It is computed once, so it stays right.
    slot: Vec<Option<u32>>,
    free_slots: Vec<u32>,
    slots: u32,
    /// Loads that are part of the instruction that uses them.
    folded: Vec<Option<Mem>>,
    /// Which value each register holds.
    holds: [Reg; 16],
    /// Registers that are homes, and those of the current instruction, as bit sets.
    fixed: u16,
    busy: u16,
    /// Where the current piece of code reads each value, the first place last.
    uses: Vec<Vec<u32>>,
}

/// Whether `i`, with the VEX prefix, can read `r` from memory at any address.
fn folds(i: &Vi, r: Reg) -> bool {
    binary(i.op).is_some_and(|(_, commutes, _)| i.b == r && i.a != r || i.a == r && i.b != r && commutes)
}

/// The kernels of a program, and where the code of each will be.
#[derive(Default)]
pub(crate) struct Kernels {
    /// The place of each in the list.
    of: Map<Arc<Kernel>, usize>,
    all: Vec<(Arc<Kernel>, Label)>,
}

impl Kernels {
    /// Adds those of `f`.
    pub(crate) fn add(&mut self, f: &Fun, asm: &mut Asm) {
        for i in f.blocks.iter().flat_map(|b| &b.insts) {
            if let Inst::Vector { kernel, .. } = i {
                self.of.entry(kernel.clone()).or_insert_with(|| {
                    self.all.push((kernel.clone(), asm.label()));
                    self.all.len() - 1
                });
            }
        }
    }

    /// The routine to call for `k`.
    pub(crate) fn label(&self, k: &Arc<Kernel>) -> Label {
        self.all[self.of[k]].1
    }

    /// Its place among [`Kernels::routines`].
    pub(crate) fn number(&self, k: &Kernel) -> u32 {
        self.of[k] as u32
    }

    /// Each routine with the registers in which it finds its operands and leaves its results.
    pub(crate) fn routines(&self) -> Vec<(Label, Vec<u8>, Vec<u8>)> {
        self.all
            .iter()
            .map(|(k, l)| (*l, VECTOR_ARGS[..k.args()].to_vec(), crate::ra::vector_results(k.args(), k.rets()).collect()))
            .collect()
    }

    /// Appends the routines that are `called`, in the order of their first calls, to code that starts at address `origin`.
    /// Returns the most bytes that one takes on the stack.
    pub(crate) fn emit(self, called: &[u32], asm: &mut Asm, origin: u64) -> u64 {
        let mut most = 0;
        let mut there = vec![false; self.all.len()];
        for &n in called {
            if std::mem::replace(&mut there[n as usize], true) {
                continue;
            }
            let (k, label) = &self.all[n as usize];
            asm.bind(*label);
            let mut b = Body::default();
            b.reach = asm.reach();
            if b.reach == Reach::R15 {
                // An address has no room for `r15` beside the pointer and the turns.
                b.pointers = true;
                for p in 0..k.ptrs.len() {
                    enc(&mut b, true, false, &[0x03], VECTOR_ARGS[1 + p], Rm::R(R15));
                }
            }
            // An area at a multiple of its size, and the return address.
            most = most.max(32 * (u64::from(emit(&mut b, k)) + 2) + 8);
            b.put(&[0xC3]); // ret
            b.flush(asm, origin);
        }
        most
    }
}

/// Appends the loops of `k`. Returns the most slots that one needs on the stack.
fn emit(b: &mut Body, k: &Kernel) -> u32 {
    let mut most = 0;
    b.put(&[0x31, 0xC0]); // xor eax, eax
    let end = b.label();
    let count = VECTOR_ARGS[0];
    for (i, v) in k.versions.iter().enumerate() {
        let last = i + 1 == k.versions.len();
        let skip = if last { end } else { b.label() };
        let turns = v.turns as i32;
        if v.isa == Isa::Avx2 {
            enc(b, false, false, &[0x80], 7, AVX2);
            b.put(&[0]);
            b.jcc(CC_E, skip);
        }
        // For the only version, the test in front of the kernel was enough.
        if i > 0 {
            enc(b, true, false, &[LEA], RDX, based(RAX, turns));
            enc(b, true, false, &[CMP], RDX, Rm::R(count));
            b.jcc(CC_G, skip);
        } else if !last {
            alu_imm(b, 7, Rm::R(count), turns);
            b.jcc(CC_L, skip);
        }
        // The size of the stack area is known behind the code that uses it, so it is written twice.
        let slots = Gen::new(&mut Body::default(), k, v, i > 0).version(0, skip, end, last);
        Gen::new(b, k, v, i > 0).version(slots, skip, end, last);
        most = most.max(slots);
        if !last {
            b.bind(skip);
        }
    }
    b.bind(end);
    most
}

impl Gen<'_> {
    fn new<'a>(b: &'a mut Body, k: &'a Kernel, v: &'a Version, later: bool) -> Gen<'a> {
        let n = v.regs as usize;
        let mut g = Gen {
            b,
            k,
            v,
            vex: v.isa == Isa::Avx2,
            later,
            home: vec![Home::None; n],
            at: vec![NOWHERE; n],
            slot: vec![None; n],
            free_slots: Vec::new(),
            slots: 0,
            folded: vec![None; n],
            holds: [NO; 16],
            fixed: 0,
            busy: 0,
            uses: vec![Vec::new(); n],
        };
        g.homes();
        g
    }

    /// Gives a home to what is used in another piece of code than the one that computes it.
    fn homes(&mut self) {
        let v = self.v;
        let mut outside = vec![0u32; v.regs as usize];
        let mut inside = outside.clone();
        for i in &v.body {
            [i.a, i.b, i.c].into_iter().filter(|r| *r != NO).for_each(|r| inside[r as usize] += 1);
        }
        for i in &v.finish {
            [i.a, i.b, i.c].into_iter().filter(|r| *r != NO).for_each(|r| outside[r as usize] += 1);
        }
        // Most wanted in a register first.
        let mut wish: Vec<(u8, u32, Reg)> = Vec::new();
        for i in &v.setup {
            let r = i.dst as usize;
            let constant = if let Vop::Const(k) = i.op { Some(k) } else { None };
            if self.home[r] != Home::None || constant.is_none() && inside[r] + outside[r] == 0 {
                continue;
            }
            let class = if v.carried.contains(&i.dst) { 0 } else { 1 + u8::from(constant.is_some()) };
            // The slots are numbered when it is known what has none.
            self.home[r] = constant.map_or(Home::Slot(0), Home::Const);
            if inside[r] > 0 {
                wish.push((class, inside[r], i.dst));
            }
        }
        wish.sort_by_key(|w| (w.0, std::cmp::Reverse(w.1)));
        // The most values without a home at once.
        let mut last = vec![0; v.regs as usize];
        for (p, i) in v.body.iter().enumerate() {
            [i.a, i.b, i.c].into_iter().filter(|r| *r != NO).for_each(|r| last[r as usize] = p);
        }
        let (mut now, mut most) = (0i32, 0i32);
        for (p, i) in v.body.iter().enumerate() {
            let temp = |r: Reg| r != NO && self.home[r as usize] == Home::None;
            now += i32::from(temp(i.dst));
            most = most.max(now);
            let mut dead = vec![i.a, i.b, i.c];
            dead.sort_unstable();
            dead.dedup();
            now -= dead.into_iter().filter(|r| temp(*r) && last[*r as usize] == p).count() as i32;
        }
        let mut room = 16 - (most + 1).clamp(3, 16);
        if wish.len() as i32 > room {
            // One register to bring in what has none; and not all for what is in use briefly.
            room = 16 - (most + 2).clamp(3, 12);
        }
        for (k, (_, _, r)) in wish.into_iter().take(room.max(0) as usize).enumerate() {
            let x = 15 - k as u8;
            self.home[r as usize] = Home::Reg(x);
            self.fixed |= 1 << x;
        }
        for home in &mut self.home {
            if let Home::Slot(s) = home {
                *s = self.slots;
                self.slots += 1;
            }
        }
    }

    fn bytes(&self) -> i32 {
        if self.vex {
            32
        } else {
            16
        }
    }

    /// The whole version. Returns the slots it needs on the stack.
    fn version(mut self, slots: u32, skip: u32, end: u32, last: bool) -> u32 {
        let v = self.v;
        let area = slots as i32 * self.bytes();
        if slots > 0 {
            mov_r_rm(self.b, RDX, Rm::R(RSP));
            alu_imm(self.b, 5, Rm::R(RSP), area + self.bytes());
            alu_imm(self.b, 4, Rm::R(RSP), -self.bytes());
            mov_rm_r(self.b, based(RSP, area), RDX);
        }
        let done = |g: &mut Self| {
            if slots > 0 {
                mov_r_rm(g.b, RSP, based(RSP, area));
            }
            if g.vex {
                g.b.put(&[0xC5, 0xF8, 0x77]); // vzeroupper
            }
        };
        let (count, turns) = (VECTOR_ARGS[0], v.turns as i32);
        alu_imm(self.b, 5, Rm::R(count), turns);
        self.run(&v.setup, 0);
        let (top, bottom, out) = (self.b.label(), self.b.label(), self.b.label());
        self.b.mark(Mark::Align { end: bottom });
        self.b.bind(top);
        let exact =
            v.body.iter().find_map(|i| if let Vop::Leave { exact: true, lane, before } = i.op { Some((lane, before)) } else { None });
        self.run(&v.body, if exact.is_some() { out } else { bottom });
        for (p, s) in self.k.ptrs.iter().enumerate().filter(|(_, s)| scale(**s).is_none()) {
            alu_imm(self.b, 0, Rm::R(VECTOR_ARGS[1 + p]), (*s * i64::from(turns)) as i32);
        }
        alu_imm(self.b, 0, Rm::R(RAX), turns);
        enc(self.b, true, false, &[CMP], RAX, Rm::R(count));
        self.b.jcc(CC_LE, top);
        self.b.bind(bottom);
        self.run(&v.finish, 0);
        done(&mut self);
        if !last {
            alu_imm(self.b, 0, Rm::R(count), turns);
        }
        if let Some((lane, before)) = exact {
            self.b.jmp(skip);
            // The place of the lowest bit is the turn that leaves.
            self.b.bind(out);
            self.b.put(&[0x0F, 0xBC, 0xD2]); // bsf edx, edx
            if lane == Lane::W2 {
                self.b.put(&[0xD1, 0xEA]); // shr edx, 1
            }
            enc(self.b, true, false, &[LEA], RAX, Rm::M { base: Some(RAX), index: Some((RDX, 0)), disp: before as i32 });
            done(&mut self);
            if !last {
                self.b.jmp(end);
            }
        }
        self.slots
    }

    /// `out`: where a `Leave` goes.
    fn run(&mut self, code: &[Vi], out: u32) {
        self.uses.iter_mut().for_each(Vec::clear);
        for (p, i) in code.iter().enumerate().rev() {
            for r in [i.a, i.b, i.c] {
                if r != NO {
                    self.uses[r as usize].push(p as u32);
                }
            }
        }
        for (p, i) in code.iter().enumerate() {
            self.busy = 0;
            let operands = [i.a, i.b, i.c];
            for r in operands {
                if r != NO {
                    self.uses[r as usize].pop();
                }
            }
            let unread = i.dst != NO && self.home[i.dst as usize] == Home::None && self.uses[i.dst as usize].is_empty();
            if !unread {
                self.inst(i, &code[p + 1..], out);
            }
            for r in operands {
                if r != NO && self.dies(r) && r != i.dst {
                    let r = r as usize;
                    if self.at[r] != NOWHERE && self.holds[self.at[r] as usize] == r as Reg {
                        self.holds[self.at[r] as usize] = NO;
                    }
                    self.at[r] = NOWHERE;
                    self.free_slots.extend(self.slot[r].take());
                }
            }
        }
    }

    // ----- Registers -----

    /// Whether the current instruction is the last to read `r`.
    fn dies(&self, r: Reg) -> bool {
        self.home[r as usize] == Home::None && self.uses[r as usize].is_empty()
    }

    fn stack(&self, slot: u32) -> Rm {
        based(RSP, slot as i32 * self.bytes())
    }

    /// Between registers, or to one from memory.
    fn mov(&mut self, x: u8, from: Rm) {
        if from != Rm::R(x) {
            let f = if let Rm::R(_) = from { MOVAPS } else { MOVUPS_LOAD };
            insn(self.b, self.vex, self.vex, false, f, x, 0, from);
        }
    }

    fn spill(&mut self, x: u8, slot: u32) {
        let to = self.stack(slot);
        insn(self.b, self.vex, self.vex, false, form(0, 1, 0x29), x, 0, to);
    }

    /// A register for the current instruction.
    fn take(&mut self) -> u8 {
        let taken = self.fixed | self.busy;
        let open = || (0..16u8).filter(|x| taken & (1 << x) == 0);
        let x = match open().find(|x| self.holds[*x as usize] == NO) {
            Some(x) => x,
            None => {
                // The value that is needed last goes to the stack.
                let next = |x: &u8| self.uses[self.holds[*x as usize] as usize].last().copied().unwrap_or(u32::MAX);
                let x = open().max_by_key(next).expect("an instruction uses few registers");
                let r = self.holds[x as usize] as usize;
                if self.slot[r].is_none() {
                    let slot = self.free_slots.pop().unwrap_or_else(|| {
                        self.slots += 1;
                        self.slots - 1
                    });
                    self.slot[r] = Some(slot);
                    self.spill(x, slot);
                }
                self.at[r] = NOWHERE;
                self.holds[x as usize] = NO;
                x
            }
        };
        self.busy |= 1 << x;
        x
    }

    /// Where the value of an operand is. A constant is `Pool` only if `pool`.
    fn rm(&mut self, r: Reg, pool: bool) -> Rm {
        if let Some(m) = self.folded[r as usize] {
            return self.mem(m);
        }
        match self.home[r as usize] {
            Home::Reg(x) => {
                self.busy |= 1 << x;
                Rm::R(x)
            }
            Home::Slot(s) => self.stack(s),
            Home::Const(k) if pool => self.pool(k),
            Home::Const(k) => {
                let x = self.take();
                self.constant(x, k);
                Rm::R(x)
            }
            Home::None => match (self.at[r as usize], self.slot[r as usize]) {
                (NOWHERE, Some(s)) => self.stack(s),
                (x, _) => {
                    debug_assert_ne!(x, NOWHERE, "a value that nothing computes");
                    self.busy |= 1 << x;
                    Rm::R(x)
                }
            },
        }
    }

    /// The same in a register.
    fn reg(&mut self, r: Reg) -> u8 {
        match self.rm(r, false) {
            Rm::R(x) => x,
            m => {
                let x = self.take();
                self.mov(x, m);
                if self.home[r as usize] == Home::None && self.folded[r as usize].is_none() {
                    self.at[r as usize] = x;
                    self.holds[x as usize] = r;
                }
                x
            }
        }
    }

    /// The register for the result of the current instruction; `reuse` if it has to be new.
    fn result(&mut self, i: &Vi, reuse: Option<u8>) -> u8 {
        match self.home[i.dst as usize] {
            Home::Reg(x) => x,
            Home::None => {
                let x = reuse.unwrap_or_else(|| self.take());
                self.at[i.dst as usize] = x;
                self.holds[x as usize] = i.dst;
                x
            }
            _ => self.take(),
        }
    }

    /// To be called when the result of `i` is in `x`.
    fn put(&mut self, i: &Vi, x: u8) {
        if let Home::Slot(s) = self.home[i.dst as usize] {
            self.spill(x, s);
        }
    }

    fn pool(&mut self, k: u16) -> Rm {
        let bits = self.v.consts[k as usize];
        if self.vex {
            self.b.pooled(bits, 32)
        } else {
            self.b.pooled([bits[0], bits[1], 0, 0], 16)
        }
    }

    fn constant(&mut self, x: u8, k: u16) {
        let bits = self.v.consts[k as usize];
        let bits = &bits[..if self.vex { 4 } else { 2 }];
        if bits.iter().all(|b| *b == 0) {
            insn(self.b, self.vex, false, false, PXOR, x, x, Rm::R(x));
        } else if bits.iter().all(|b| *b == u64::MAX) {
            insn(self.b, self.vex, self.vex, false, form(1, 1, 0x76), x, x, Rm::R(x));
        // pcmpeqd
        } else {
            let from = self.pool(k);
            self.mov(x, from);
        }
    }

    fn mem(&self, m: Mem) -> Rm {
        let ptr = VECTOR_ARGS[1 + m.ptr as usize];
        let index = scale(self.k.ptrs[m.ptr as usize]).map(|s| (RAX, s));
        if self.b.reach == Reach::R15 {
            return Rm::M { base: Some(ptr), index, disp: m.disp };
        }
        Rm::Heap { base: Some(ptr), index, disp: m.disp + HEAP }
    }

    // ----- Instructions -----

    fn inst(&mut self, i: &Vi, rest: &[Vi], out: u32) {
        let wide = self.vex;
        if let Some((f, commutes, imm)) = binary(i.op) {
            return self.binary(i, f, commutes, imm);
        }
        if let Some((f, imm, w)) = unary(i.op) {
            let a = self.rm(i.a, imm.is_none());
            let reuse = if let (Rm::R(x), true) = (a, self.dies(i.a)) { Some(x) } else { None };
            let x = self.result(i, reuse);
            insn(self.b, self.vex, wide, w, f, x, 0, a);
            imm.into_iter().for_each(|k| self.b.put(&[k]));
            return self.put(i, x);
        }
        match i.op {
            Vop::Copy => {
                let a = self.rm(i.a, true);
                let reuse = if let (Rm::R(x), true) = (a, self.dies(i.a)) { Some(x) } else { None };
                let x = self.result(i, reuse);
                self.mov(x, a);
                self.put(i, x);
            }
            Vop::Const(k) => {
                if let Home::Reg(x) = self.home[i.dst as usize] {
                    self.constant(x, k);
                }
            }
            Vop::Splat(lane, k) => self.splat(i, lane, k),
            Vop::SoFar(lane, k) => {
                let from = VECTOR_ARGS[1 + self.k.ptrs.len() + self.k.values.len() + k as usize];
                self.everywhere(i, lane, from);
            }
            Vop::Load(n) => self.load(i, n, rest),
            Vop::LoadF32 | Vop::LoadExtend { .. } => {
                let f = if let Vop::LoadExtend { from, to, signed } = i.op { extend(from, to, signed) } else { form(0, 1, 0x5A) };
                let m = self.mem(i.mem.expect("a load"));
                let x = self.result(i, None);
                insn(self.b, self.vex, wide, false, f, x, 0, m);
                self.put(i, x);
            }
            Vop::LoadLane(lane, n) => {
                let a = self.reg(i.a);
                let x = self.result(i, self.dies(i.a).then_some(a));
                let m = self.mem(i.mem.expect("a load"));
                if !self.vex {
                    self.mov(x, Rm::R(a));
                }
                let (f, imm) = match lane {
                    Lane::W8 => (form(1, 1, 0x16), None), // movhpd
                    Lane::W4 => (form(1, 3, 0x22), Some(n)),
                    Lane::W2 => (form(1, 1, 0xC4), Some(n)),
                    Lane::W1 => (form(1, 3, 0x20), Some(n)),
                };
                insn(self.b, self.vex, false, false, f, x, a, m);
                imm.into_iter().for_each(|k| self.b.put(&[k]));
                self.put(i, x);
            }
            Vop::Store(n) => {
                let a = self.reg(i.a);
                let m = self.mem(i.mem.expect("a store"));
                match n {
                    32 | 16 => insn(self.b, self.vex, n == 32, false, MOVUPS_STORE, a, 0, m),
                    8 => insn(self.b, self.vex, false, false, form(1, 1, 0xD6), a, 0, m), // movq
                    4 => insn(self.b, self.vex, false, false, form(1, 1, 0x7E), a, 0, m), // movd
                    _ => {
                        insn(self.b, self.vex, false, false, form(1, 1, 0x7E), a, 0, Rm::R(RDX));
                        self.b.put(&[0x66]);
                        enc(self.b, false, false, &[0x89], RDX, m); // mov word
                    }
                }
            }
            Vop::Shl(l, k) => self.shift(i, l, 6, k),
            Vop::ShrU(l, k) => self.shift(i, l, 2, k),
            Vop::ShrS(l, k) => self.shift(i, l, 4, k),
            Vop::ShrBytes(k) => self.shift_by(i, 0x73, 3, k),
            Vop::Upper => {
                let a = self.reg(i.a);
                let x = self.result(i, self.dies(i.a).then_some(a));
                insn(self.b, true, true, false, form(1, 3, 0x39), a, 0, Rm::R(x));
                self.b.put(&[1]);
                self.put(i, x);
            }
            Vop::Blend => {
                let (m, a) = (self.reg(i.c), self.reg(i.a));
                let b = self.rm(i.b, false);
                let x = self.result(i, self.dies(i.a).then_some(a));
                insn(self.b, true, true, false, form(1, 3, 0x4C), x, a, b);
                self.b.put(&[m << 4]);
                self.put(i, x);
            }
            Vop::Leave { lane, .. } => {
                let a = self.reg(i.a);
                let f = match lane {
                    Lane::W8 => form(1, 1, 0x50), // movmskpd
                    Lane::W4 => form(0, 1, 0x50), // movmskps
                    _ => form(1, 1, 0xD7),        // pmovmskb
                };
                insn(self.b, self.vex, wide, false, f, RDX, 0, Rm::R(a));
                self.b.put(&[0x85, 0xD2]); // test edx, edx
                self.b.jcc(CC_NE, out);
            }
            Vop::LeaveAny => {
                let a = self.reg(i.a);
                let b = self.rm(i.b, true);
                insn(self.b, true, true, false, form(1, 2, 0x17), a, 0, b); // vptest
                self.b.jcc(CC_NE, out);
            }
            Vop::Out(o) => {
                let a = self.reg(i.a);
                let to = VECTOR_ARGS[1 + self.k.ptrs.len() + self.k.values.len() + o.reduction as usize];
                self.fold(a, to, o.op, o.lane, o.signed);
            }
            other => unreachable!("{:?} is not of x86", other),
        }
    }

    fn binary(&mut self, i: &Vi, f: Form, commutes: bool, imm: Option<u8>) {
        let (mut a, mut b) = (self.rm(i.a, true), self.rm(i.b, imm.is_none()));
        let (mut da, mut db) = (self.dies(i.a), self.dies(i.b));
        let is_reg = |m: Rm| matches!(m, Rm::R(_));
        let home = if let Home::Reg(x) = self.home[i.dst as usize] { Some(Rm::R(x)) } else { None };
        // The first operand is the one to overwrite, or with VEX has to be in a register.
        let swap = commutes
            && imm.is_none()
            && if self.vex { !is_reg(a) && is_reg(b) } else { home == Some(b) || home != Some(a) && !(is_reg(a) && da) && is_reg(b) && db };
        if swap {
            std::mem::swap(&mut a, &mut b);
            std::mem::swap(&mut da, &mut db);
        }
        let reuse = match (a, b) {
            (Rm::R(x), _) if da => Some(x),
            (Rm::R(_), Rm::R(y)) if db && self.vex => Some(y),
            _ => None,
        };
        let mut x = self.result(i, reuse);
        // Where writing the result early would destroy the second operand.
        let home = x;
        if b == Rm::R(x) && a != b && (!self.vex || !is_reg(a)) {
            x = self.take();
        }
        let v = match a {
            Rm::R(a) if self.vex => a,
            _ => {
                self.mov(x, a);
                x
            }
        };
        let whole = matches!(i.op, Vop::By(_, Lane::W8));
        insn(self.b, self.vex, self.vex && !matches!(i.op, Vop::First(..)), whole, f, x, v, b);
        imm.into_iter().for_each(|k| self.b.put(&[k]));
        if x != home {
            self.mov(home, Rm::R(x));
        }
        self.put(i, home);
    }

    fn shift(&mut self, i: &Vi, l: Lane, number: u8, k: u8) {
        let code = match l {
            Lane::W2 => 0x71,
            Lane::W4 => 0x72,
            Lane::W8 => 0x73,
            Lane::W1 => unreachable!("no shift has lanes of a byte"),
        };
        self.shift_by(i, code, number, k);
    }

    fn shift_by(&mut self, i: &Vi, code: u8, number: u8, k: u8) {
        let f = form(1, 1, code);
        if self.vex {
            let a = self.reg(i.a);
            let x = self.result(i, self.dies(i.a).then_some(a));
            insn(self.b, true, true, false, f, number, x, Rm::R(a));
            self.b.put(&[k]);
            return self.put(i, x);
        }
        let a = self.rm(i.a, true);
        let reuse = if let (Rm::R(x), true) = (a, self.dies(i.a)) { Some(x) } else { None };
        let x = self.result(i, reuse);
        self.mov(x, a);
        insn(self.b, false, false, false, f, number, 0, Rm::R(x));
        self.b.put(&[k]);
        self.put(i, x);
    }

    fn load(&mut self, i: &Vi, n: u8, rest: &[Vi]) {
        let at = i.mem.expect("a load");
        if n == 32 && self.home[i.dst as usize] == Home::None && self.uses[i.dst as usize].len() == 1 {
            // As part of the instruction that uses it, if nothing is written before.
            let user = rest.iter().take_while(|i| !matches!(i.op, Vop::Store(_))).find(|u| [u.a, u.b, u.c].contains(&i.dst));
            let other = |u: &Vi| if u.a == i.dst { u.b } else { u.a };
            if user.is_some_and(|u| folds(u, i.dst) && self.folded[other(u) as usize].is_none()) {
                self.folded[i.dst as usize] = Some(at);
                return;
            }
        }
        self.folded[i.dst as usize] = None;
        let m = self.mem(at);
        let x = self.result(i, None);
        match n {
            32 | 16 => insn(self.b, self.vex, n == 32, false, MOVUPS_LOAD, x, 0, m),
            8 => insn(self.b, self.vex, false, false, form(2, 1, 0x7E), x, 0, m), // movq
            4 => insn(self.b, self.vex, false, false, form(1, 1, 0x6E), x, 0, m), // movd
            _ => {
                enc(self.b, false, false, &[0x0F, if n == 2 { 0xB7 } else { 0xB6 }], RDX, m); // movzx
                insn(self.b, self.vex, false, false, form(1, 1, 0x6E), x, 0, Rm::R(RDX));
            }
        }
        self.put(i, x);
    }

    fn splat(&mut self, i: &Vi, lane: Lane, k: u16) {
        let mut from = VECTOR_ARGS[1 + self.k.ptrs.len() + k as usize];
        let step = self.k.values[k as usize];
        if self.later && step != 0 {
            // `rdx = from + rax * step`
            match i32::try_from(step) {
                Ok(1) => mov_r_rm(self.b, RDX, Rm::R(RAX)),
                Ok(s) => {
                    enc(self.b, true, false, &[0x69], RDX, Rm::R(RAX)); // imul
                    self.b.put(&s.to_le_bytes());
                }
                Err(_) => {
                    mov_r_imm(self.b, RDX, step, false);
                    enc(self.b, true, false, &[0x0F, 0xAF], RDX, Rm::R(RAX));
                }
            }
            enc(self.b, true, false, &[0x03], RDX, Rm::R(from));
            from = RDX;
        }
        self.everywhere(i, lane, from);
    }

    /// The low bits of an integer register in every lane.
    fn everywhere(&mut self, i: &Vi, lane: Lane, from: u8) {
        let x = self.result(i, None);
        insn(self.b, self.vex, false, lane == Lane::W8, form(1, 1, 0x6E), x, 0, Rm::R(from));
        if self.vex {
            let f = form(1, 2, [0x78, 0x79, 0x58, 0x59][lane as usize]);
            insn(self.b, true, true, false, f, x, 0, Rm::R(x));
            return self.put(i, x);
        }
        if lane == Lane::W8 {
            insn(self.b, false, false, false, form(1, 1, 0x6C), x, 0, Rm::R(x));
        // punpcklqdq
        } else {
            if lane == Lane::W1 {
                insn(self.b, false, false, false, form(1, 1, 0x60), x, 0, Rm::R(x));
                // punpcklbw
            }
            if lane <= Lane::W2 {
                insn(self.b, false, false, false, form(1, 1, 0x61), x, 0, Rm::R(x));
                // punpcklwd
            }
            insn(self.b, false, false, false, PSHUFD, x, 0, Rm::R(x));
            self.b.put(&[0]);
        }
        self.put(i, x);
    }

    /// Puts the lowest lane of register `a` together with the integer register `to`.
    fn fold(&mut self, a: u8, to: u8, op: ReduceOp, lane: Lane, signed: bool) {
        if op.float() {
            return insn(self.b, self.vex, false, true, form(1, 1, 0x7E), a, 0, Rm::R(to));
            // movq
        }
        insn(self.b, self.vex, false, lane == Lane::W8, form(1, 1, 0x7E), a, 0, Rm::R(RDX));
        let rdx = Rm::R(RDX);
        match (lane, signed) {
            (Lane::W8, _) | (Lane::W4, false) => {}
            (Lane::W4, true) => enc(self.b, true, false, &[0x63], RDX, rdx), // movsxd
            (l, _) => enc(self.b, true, false, &[0x0F, 0xB6 | u8::from(l == Lane::W2) | u8::from(signed) << 3], RDX, rdx),
        }
        let code = match op {
            ReduceOp::Add => 0x03,
            ReduceOp::And => 0x23,
            ReduceOp::Or => 0x0B,
            ReduceOp::Xor => 0x33,
            _ => {
                enc(self.b, true, false, &[CMP], RDX, Rm::R(to));
                let cc = if op == ReduceOp::Min { CC_L } else { CC_G };
                return enc(self.b, true, false, &[0x0F, 0x40 | cc], to, rdx); // cmov
            }
        };
        enc(self.b, true, false, &[code], to, rdx);
    }
}

/// How `rax`, the turns done, is scaled in the address of a pointer that moves by `stride`
/// bytes a turn. If no address can do it, the pointer itself moves.
fn scale(stride: i64) -> Option<u8> {
    match stride {
        1 | 2 | 4 | 8 => Some(stride.trailing_zeros() as u8),
        _ => None,
    }
}
