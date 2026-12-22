//! Optimising x86-64 code generator (`Options { optimize: true }`), next to the
//! straightforward one in `x86.rs`, which stays the reference and the fallback.
//!
//! # Pipeline
//!
//! The functions of the (already IR-optimised) program become control-flow graphs in SSA
//! form (`mir.rs`), callees first. Each is simplified, calls are inlined into it (loops
//! included, so nested Vow loops become nested loops of one function), and the functions
//! still called are finished: loop-invariant code moves out, divisions by constants
//! become multiplications, addresses become x86 addressing modes (`mopt.rs`). Then
//! registers are allocated (`ra.rs`) and this file encodes the instructions.
//!
//! # Block order
//!
//! Reverse postorder in which a block that leaves a loop comes after the whole loop, so
//! that loops are contiguous and (after `mopt::rotate`) end with their only taken branch.
//! Of two paths in one loop the likelier one follows ([`unlikely`]). Innermost loops and the
//! targets of jump tables in loops start at a multiple of 16 bytes,
//! small loops where they touch few cache lines ([`padding`]). Jumps are two bytes
//! where the target is close.
//!
//! # Calling convention
//!
//! Argument slot `i < 6` is passed in `rdi rsi rcx r8 r9 r10` (`ARG_REGS[i]`), result slot
//! `j < 6` is returned in the same registers. Wider values use the stack: the caller
//! reserves, at `rsp` when it calls, argument slots `6..` at `rsp + 8 * (i - 6)` and after
//! them the result slots `6..`; the callee reads and writes them above its return address.
//! Callee-saved registers (`rbx rbp r12`-`r15`) a function uses are pushed in its prologue
//! and popped before each `ret`. The others a call destroys, except that a call to a
//! function whose code is already generated only destroys those its code (and what it
//! calls) really uses. The stack is not kept 16-byte aligned: no code needs it.
//!
//! Frames: `push` callee-saved, then `sub rsp, 8 * (out + slots)`; outgoing stack
//! arguments and results at `rsp`, spill slots above them. If some paths return before
//! the first call, the prologue moves behind them when they need nothing it provides.
//!
//! # Linear memory and bounds checks
//!
//! The memory is reserved as in `x86.rs`, but at the fixed address [`HEAP`] below 2 GiB, so
//! an access at IR address `a + 8 i + c` is one operand `[a + i * 8 + (HEAP + c)]` and no
//! register holds the base. (`MAP_FIXED_NOREPLACE`; a static executable that never calls
//! `brk` has nothing else there.) Its size and the reserved and committed byte counts live
//! in a small writable segment just below. The range asks for huge pages, which the
//! kernel uses once the heap has grown past 2 MiB.
//!
//! With `Options::bounds_checks` each access first compares its address with the size in
//! that segment, unless the address is a constant in the initial memory or an equal check
//! dominates it (the memory never shrinks); a failed check executes `ud2`, as in
//! `x86.rs`. Without, loads and stores are plain.
//!
//! # Running out
//!
//! A program that overflows its stack is ended by `SIGSEGV`, and one that gets no more
//! memory ends with status 134. Both say so on the standard error output first, which for
//! the stack takes a signal handler ([`emit_handle_faults`]).
//!
//! # Limits
//!
//! Frames over `MAX_FRAME_SLOTS`, functions over `mir::MAX_INSTS` instructions or code over
//! `MAX_PROGRAM_BYTES` are reported as `ErrorKind::Limit`, and the caller then falls back
//! to `x86.rs` on the unoptimised program, which `validate` measured.

use crate::check::Validated;
use crate::limits::{MAX_FRAME_SLOTS, MAX_PROGRAM_BYTES};
use crate::mir::{self, Addr, BinOp, Cc, Cfg, Cond, Fun, Inst, Op, RtFn, Term, B, NONE, V};
use crate::mopt::{self, Effects, Inliner};
use crate::ra::*;
use crate::x86::{self, Asm, Label};
use crate::x86rt::{self, Labels, Place};
use crate::{opt, BackendError, Options};
use vow_ir::{FuncId, Program, INITIAL_MEMORY};

const CC_AE: u8 = 0x3;
const CC_B: u8 = 0x2;
const CC_E: u8 = 0x4;
const CC_NE: u8 = 0x5;
const CC_BE: u8 = 0x6;
const CC_A: u8 = 0x7;
const CC_S: u8 = 0x8;
const CC_L: u8 = 0xC;

/// The linear memory's address: above the largest program (`MAX_PROGRAM_BYTES` from
/// 0x40_0000), low enough for `mopt::disp_ok` displacements to fit in 31 bits with it.
pub(crate) const HEAP: i32 = 0x2000_0000;
/// The writable segment, a page below the memory. Its first 32 bytes are here, and
/// `x86rt.rs` keeps the output buffer in front of it and its state from offset 64 on.
pub(crate) const STATE: i32 = HEAP - 0x1000;
/// Bytes of address space reserved, bytes committed, the size, and the size minus 7.
const RESERVED: Rm = Rm::Abs(STATE);
const COMMITTED: Rm = Rm::Abs(STATE + 8);
pub(crate) const SIZE: Rm = Rm::Abs(STATE + 16);
const SIZE_7: Rm = Rm::Abs(STATE + 24);

// ---------------------------------------------------------------------------------------
// Encoding

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Rm {
    R(u8),
    /// `[base + (index << shift) + disp]`
    M { base: Option<u8>, index: Option<(u8, u8)>, disp: i32 },
    /// An absolute 32-bit address.
    Abs(i32),
}

fn stack(disp: i32) -> Rm {
    Rm::M { base: Some(RSP), index: None, disp }
}

pub(crate) fn based(base: u8, disp: i32) -> Rm {
    Rm::M { base: Some(base), index: None, disp }
}

/// Code under construction: the program's `Asm`, or one function's.
pub(crate) trait Code {
    fn put(&mut self, b: &[u8]);
}

impl Code for Asm {
    fn put(&mut self, b: &[u8]) {
        self.bytes(b)
    }
}

/// `[rex] opcode modrm [sib] [disp]` with `reg` in the ModRM reg field.
pub(crate) fn enc(a: &mut impl Code, w: bool, byte_regs: bool, opcode: &[u8], reg: u8, rm: Rm) {
    let (x, b) = match rm {
        Rm::R(r) => (0, r >> 3),
        Rm::M { base, index, .. } => (index.map_or(0, |i| i.0 >> 3), base.map_or(0, |b| b >> 3)),
        Rm::Abs(_) => (0, 0),
    };
    let rex = 0x40 | (u8::from(w) << 3) | (((reg >> 3) & 1) << 2) | (x << 1) | b;
    if rex != 0x40 || byte_regs {
        a.put(&[rex]);
    }
    a.put(opcode);
    let reg = (reg & 7) << 3;
    match rm {
        Rm::R(r) => a.put(&[0xC0 | reg | (r & 7)]),
        Rm::Abs(d) => {
            a.put(&[0x04 | reg, 0x25]);
            a.put(&d.to_le_bytes());
        }
        Rm::M { base: None, index, disp } => {
            let (i, s) = index.map_or((4, 0), |(i, s)| (i & 7, s));
            a.put(&[0x04 | reg, (s << 6) | (i << 3) | 5]);
            a.put(&disp.to_le_bytes());
        }
        Rm::M { base: Some(base), index, disp } => {
            let md: u8 = if disp == 0 && base & 7 != 5 {
                0
            } else if i8::try_from(disp).is_ok() {
                1
            } else {
                2
            };
            match index {
                None if base & 7 != 4 => a.put(&[(md << 6) | reg | (base & 7)]),
                None => a.put(&[(md << 6) | reg | 4, 0x24]),
                Some((i, s)) => a.put(&[(md << 6) | reg | 4, (s << 6) | ((i & 7) << 3) | (base & 7)]),
            }
            match md {
                1 => a.put(&[disp as i8 as u8]),
                2 => a.put(&disp.to_le_bytes()),
                _ => {}
            }
        }
    }
}

/// `mov r, rm`
pub(crate) fn mov_r_rm(a: &mut impl Code, r: u8, rm: Rm) {
    if rm != Rm::R(r) {
        enc(a, true, false, &[0x8B], r, rm);
    }
}

/// `mov rm, r`
pub(crate) fn mov_rm_r(a: &mut impl Code, rm: Rm, r: u8) {
    if rm != Rm::R(r) {
        enc(a, true, false, &[0x89], r, rm);
    }
}

/// `mov r, v`, without touching the flags if `keep_flags`.
pub(crate) fn mov_r_imm(a: &mut impl Code, r: u8, v: i64, keep_flags: bool) {
    if v == 0 && !keep_flags {
        enc(a, false, false, &[0x31], r, Rm::R(r)); // xor r32, r32
    } else if (0..=i64::from(u32::MAX)).contains(&v) {
        if r >= 8 {
            a.put(&[0x41]);
        }
        a.put(&[0xB8 | (r & 7)]); // mov r32, imm32 (zero-extends)
        a.put(&(v as u32).to_le_bytes());
    } else if let Ok(small) = i32::try_from(v) {
        enc(a, true, false, &[0xC7], 0, Rm::R(r));
        a.put(&small.to_le_bytes());
    } else {
        a.put(&[0x48 | (r >> 3), 0xB8 | (r & 7)]); // movabs
        a.put(&v.to_le_bytes());
    }
}

/// `op rm, imm` for the group-1 instructions (`ext`: add 0, or 1, and 4, sub 5, xor 6, cmp 7).
/// The number of `op` among the operations that share their encodings.
fn alu_number(op: BinOp) -> u8 {
    match op {
        BinOp::Add => 0,
        BinOp::Or => 1,
        BinOp::And => 4,
        BinOp::Sub => 5,
        BinOp::Xor => 6,
        _ => unreachable!("shifts and multiplication are encoded apart"),
    }
}

pub(crate) fn alu_imm(a: &mut impl Code, ext: u8, rm: Rm, v: i32) {
    if let Ok(b) = i8::try_from(v) {
        enc(a, true, false, &[0x83], ext, rm);
        a.put(&[b as u8]);
    } else {
        enc(a, true, false, &[0x81], ext, rm);
        a.put(&v.to_le_bytes());
    }
}

const ADD: u8 = 0x03;
const SUB: u8 = 0x2B;
const CMP: u8 = 0x3B;
pub(crate) const LEA: u8 = 0x8D;

/// Where a jump inside a function goes.
#[derive(Clone, Copy)]
enum Mark {
    /// A jump (`cc`: conditional) to a mark; its length depends on the distance.
    Jump { cc: Option<u8>, to: u32 },
    /// The place marks refer to.
    Here(u32),
    /// `call` or, if `tail`, `jmp` to another function or a runtime routine.
    Call { to: Label, tail: bool },
    /// A conditional jump to a label outside the function.
    Far { cc: u8, to: Label },
    /// Padding up to a multiple of 16, or more in front of a loop that ends at mark `end`
    /// (`NONE`: no loop); see [`padding`].
    Align { end: u32 },
    /// `jmp [index * 8 + table]`, with the table's entries.
    Table { index: u8, table: u32 },
}

/// One function's code: bytes, and between them the jumps, whose encoding depends on
/// their distance.
#[derive(Default)]
struct Body {
    code: Vec<u8>,
    marks: Vec<(usize, Mark)>,
    /// The targets of each jump table.
    tables: Vec<Vec<u32>>,
    labels: u32,
}

impl Code for Body {
    fn put(&mut self, b: &[u8]) {
        self.code.extend_from_slice(b);
    }
}

/// Recommended no-operations of 1 to 9 bytes.
const NOPS: [&[u8]; 9] = [
    &[0x90],
    &[0x66, 0x90],
    &[0x0F, 0x1F, 0x00],
    &[0x0F, 0x1F, 0x40, 0x00],
    &[0x0F, 0x1F, 0x44, 0x00, 0x00],
    &[0x66, 0x0F, 0x1F, 0x44, 0x00, 0x00],
    &[0x0F, 0x1F, 0x80, 0x00, 0x00, 0x00, 0x00],
    &[0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00],
    &[0x66, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00],
];

/// Bytes in a cache line.
const LINE: u64 = 64;

/// The size of the largest loops worth more padding than up to a multiple of 16.
const MAX_ALIGNED: u64 = 256;

/// The bytes to skip at address `here` before a loop of `size` bytes (0: no loop). A loop
/// starts at a multiple of 16, and touches no more cache lines than it must if it is small:
/// the seven instructions of a matrix product's inner loop take 5 cycles across two lines
/// and 3 cycles in one (Zen 1).
fn padding(here: u64, size: u64) -> u64 {
    let least = here.wrapping_neg() % 16;
    let line = (here + least) % LINE;
    if (1..=MAX_ALIGNED).contains(&size) && (line + size).div_ceil(LINE) > size.div_ceil(LINE) {
        here.wrapping_neg() % LINE
    } else {
        least
    }
}

fn pad(asm: &mut Asm, mut n: usize) {
    while n > 0 {
        let k = n.min(9);
        asm.bytes(NOPS[k - 1]);
        n -= k;
    }
}

/// The bytes `m` stands for at address `here`.
fn length(m: &Mark, long: bool, here: u64, size: u64) -> u64 {
    match m {
        Mark::Jump { .. } if !long => 2,
        Mark::Jump { cc: None, .. } | Mark::Call { .. } => 5,
        Mark::Jump { cc: Some(_), .. } | Mark::Far { .. } => 6,
        Mark::Here(_) => 0,
        Mark::Align { .. } => padding(here, size),
        Mark::Table { index, .. } => 7 + u64::from(*index >= 8),
    }
}

impl Body {
    fn label(&mut self) -> u32 {
        self.labels += 1;
        self.labels - 1
    }

    fn mark(&mut self, m: Mark) {
        self.marks.push((self.code.len(), m));
    }

    fn jmp(&mut self, to: u32) {
        self.mark(Mark::Jump { cc: None, to });
    }

    fn jcc(&mut self, cc: u8, to: u32) {
        self.mark(Mark::Jump { cc: Some(cc), to });
    }

    fn bind(&mut self, l: u32) {
        self.mark(Mark::Here(l));
    }

    /// Appends the function to `asm`, whose first byte is at address `origin`, with every
    /// jump in its shortest form.
    fn flush(self, asm: &mut Asm, origin: u64) {
        let start = origin + asm.code.len() as u64;
        let mut long = vec![false; self.marks.len()];
        let mut at = vec![0u64; self.labels as usize];
        let mut positions = vec![start; self.marks.len()];
        // The padding depends on the loops' sizes, so those come first, from a layout that
        // takes them as 0. They stay what they are then: only the last jump out of a loop
        // may still get longer.
        let mut sizes = vec![0u64; self.marks.len()];
        let loops = self.marks.iter().any(|(_, m)| matches!(m, Mark::Align { end } if *end != NONE));
        for sized in [false, true] {
            if sized && !loops {
                break;
            }
            if sized {
                for (i, (_, m)) in self.marks.iter().enumerate() {
                    if let Mark::Align { end } = m {
                        if *end != NONE {
                            sizes[i] = at[*end as usize] - (positions[i] + padding(positions[i], 0));
                        }
                    }
                }
            }
            loop {
                // Addresses, given which jumps are long.
                let mut extra = 0u64;
                for (i, (p, m)) in self.marks.iter().enumerate() {
                    let here = start + *p as u64 + extra;
                    positions[i] = here;
                    if let Mark::Here(l) = m {
                        at[*l as usize] = here;
                    }
                    extra += length(m, long[i], here, sizes[i]);
                }
                let mut changed = false;
                for (i, (_, m)) in self.marks.iter().enumerate() {
                    if let (Mark::Jump { to, .. }, false) = (m, long[i]) {
                        let d = at[*to as usize].wrapping_sub(positions[i] + 2) as i64;
                        if i8::try_from(d).is_err() {
                            long[i] = true;
                            changed = true;
                        }
                    }
                }
                // Jumps only get longer, so this ends.
                if !changed {
                    break;
                }
            }
        }
        // The tables follow the code; their addresses are needed inside it.
        let mut table = match (self.marks.last(), positions.last()) {
            (Some((p, m)), Some(here)) => {
                let i = self.marks.len() - 1;
                here + length(m, long[i], *here, sizes[i]) + (self.code.len() - p) as u64
            }
            _ => start + self.code.len() as u64,
        };
        table += table.wrapping_neg() % 8;
        let mut table_at = Vec::with_capacity(self.tables.len());
        for t in &self.tables {
            table_at.push(table);
            table += 8 * t.len() as u64;
        }
        let mut done = 0;
        for (i, (p, m)) in self.marks.iter().enumerate() {
            asm.bytes(&self.code[done..*p]);
            done = *p;
            let here = origin + asm.code.len() as u64;
            match *m {
                Mark::Jump { cc, to } => {
                    let to = at[to as usize];
                    match (long[i], cc) {
                        (false, cc) => {
                            let d = to.wrapping_sub(here + 2) as i8;
                            asm.bytes(&[cc.map_or(0xEB, |c| 0x70 | c), d as u8]);
                        }
                        (true, None) => {
                            asm.bytes(&[0xE9]);
                            asm.bytes(&(to.wrapping_sub(here + 5) as i32).to_le_bytes());
                        }
                        (true, Some(c)) => {
                            asm.bytes(&[0x0F, 0x80 | c]);
                            asm.bytes(&(to.wrapping_sub(here + 6) as i32).to_le_bytes());
                        }
                    }
                }
                Mark::Here(_) => {}
                Mark::Call { to, tail: false } => asm.call(to),
                Mark::Call { to, tail: true } => asm.jmp(to),
                Mark::Far { cc, to } => asm.jcc(cc, to),
                Mark::Align { .. } => pad(asm, padding(here, sizes[i]) as usize),
                Mark::Table { index, table } => {
                    let to = table_at[table as usize] as i32;
                    enc(asm, false, false, &[0xFF], 4, Rm::M { base: None, index: Some((index, 3)), disp: to });
                }
            }
        }
        asm.bytes(&self.code[done..]);
        if !self.tables.is_empty() {
            while !(origin + asm.code.len() as u64).is_multiple_of(8) {
                asm.bytes(&[0xCC]);
            }
            for t in self.tables.iter().flatten() {
                asm.bytes(&at[*t as usize].to_le_bytes());
            }
        }
    }
}

// ---------------------------------------------------------------------------------------
// Code generation

/// A source operand after allocation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Src {
    R(u8),
    /// `[rsp + disp]`
    M(i32),
    I(i64),
}

impl Src {
    fn rm(self) -> Rm {
        match self {
            Src::R(r) => Rm::R(r),
            Src::M(d) => stack(d),
            Src::I(_) => unreachable!("a constant has no address"),
        }
    }
}

#[derive(Clone, Copy)]
struct Runtime {
    /// Output and the outside world.
    io: Labels,
    /// Whether output may be held back, so that it must be written out at the end.
    prints: bool,
    grow: Label,
    fill: Label,
    fault: Label,
    /// Ends the program for lack of memory; only where memory is used.
    no_memory: Option<Label>,
}

struct Gen<'a> {
    a: Body,
    f: &'a Fun,
    alloc: Alloc,
    func_labels: &'a [Label],
    rt: Runtime,
    /// Slots of the outgoing area at `rsp`; the spill slots follow.
    out: u32,
    /// Callee-saved registers to restore, in push order.
    saved: Vec<u8>,
    /// Next entry of `alloc.brief`.
    brief: usize,
    /// Registers of spilled operands of the current instruction.
    now: Vec<Brief>,
    /// The label of each block, after skipping blocks that only jump on.
    label: Vec<u32>,
    /// Where the prologue goes if not to the start.
    prologue_at: B,
    /// Blocks before the prologue: they return without an epilogue.
    bare: Vec<bool>,
    /// Registers moves may borrow when they hold nothing.
    scratch: u16,
    /// The comparison (`test` and the operands of a [`Cond`]) the flags come from.
    flags: Option<(bool, Op, Op)>,
}

type Move = (Src, Src);

fn in_reg(s: Src) -> u8 {
    match s {
        Src::R(r) => r,
        other => unreachable!("{:?} needs a register", other),
    }
}

impl Gen<'_> {
    fn slot(&self, s: u32) -> i32 {
        8 * (self.out + s) as i32
    }

    /// Bytes from `rsp` (after the prologue) to the return address.
    fn frame(&self) -> i32 {
        8 * (self.out + self.alloc.slots + self.saved.len() as u32) as i32
    }

    /// Where a value lives between instructions.
    fn home(&self, op: Op) -> Src {
        match op {
            Op::I(v) => Src::I(v),
            Op::V(v) => match self.alloc.loc[v as usize] {
                Loc::R(r) => Src::R(r),
                Loc::S(s) => Src::M(self.slot(s)),
                Loc::K(k) => Src::I(k),
                // Only for a vreg nothing reads; its value does not matter.
                Loc::None => Src::I(0),
            },
        }
    }

    /// Where the current instruction finds an operand.
    fn src(&self, op: Op) -> Src {
        if let Op::V(v) = op {
            if let Some(b) = self.now.iter().find(|b| b.v == v && !b.result) {
                return Src::R(b.reg);
            }
        }
        self.home(op)
    }

    fn reg(&self, op: Op) -> u8 {
        in_reg(self.src(op))
    }

    /// The register for the current instruction's result, or `None` if nothing reads it.
    fn dst(&self, v: V) -> Option<u8> {
        if let Some(b) = self.now.iter().find(|b| b.v == v && b.result) {
            return Some(b.reg);
        }
        match self.home(Op::V(v)) {
            Src::R(r) => Some(r),
            _ => None,
        }
    }

    fn rm(&self, m: Addr) -> Rm {
        let base = if m.base == Op::I(0) { None } else { Some(self.reg(m.base)) };
        let index = if m.index == Op::I(0) { None } else { Some((self.reg(m.index), m.shift)) };
        Rm::M { base, index, disp: m.disp as i32 }
    }

    fn heap(&self, m: Addr) -> Rm {
        match self.rm(m) {
            Rm::M { base: None, index: None, disp } => Rm::Abs(disp + HEAP),
            Rm::M { base, index, disp } => Rm::M { base, index, disp: disp + HEAP },
            other => other,
        }
    }

    /// `mov r, src`
    fn load(&mut self, r: u8, src: Src, keep_flags: bool) {
        match src {
            Src::I(v) => mov_r_imm(&mut self.a, r, v, keep_flags),
            other => mov_r_rm(&mut self.a, r, other.rm()),
        }
    }

    /// `mov dst, src` for any two places; `free` are registers it may overwrite.
    fn mov(&mut self, dst: Src, src: Src, free: u16) {
        match (dst, src) {
            _ if dst == src => {}
            (Src::R(r), s) => self.load(r, s, false),
            (m, Src::R(s)) => mov_rm_r(&mut self.a, m.rm(), s),
            (Src::M(d), Src::I(v)) => match i32::try_from(v) {
                Ok(small) => {
                    enc(&mut self.a, true, false, &[0xC7], 0, stack(d));
                    self.a.put(&small.to_le_bytes());
                }
                Err(_) => {
                    for (at, half) in [(d, v as u32), (d + 4, (v >> 32) as u32)] {
                        enc(&mut self.a, false, false, &[0xC7], 0, stack(at));
                        self.a.put(&half.to_le_bytes());
                    }
                }
            },
            (Src::M(d), Src::M(s)) if free != 0 => {
                let r = free.trailing_zeros() as u8;
                mov_r_rm(&mut self.a, r, stack(s));
                mov_rm_r(&mut self.a, stack(d), r);
            }
            (Src::M(d), Src::M(s)) => {
                // `push` reads its operand before it moves `rsp`, `pop` writes after.
                enc(&mut self.a, false, false, &[0xFF], 6, stack(s));
                enc(&mut self.a, false, false, &[0x8F], 0, stack(d));
            }
            (Src::I(_), _) => unreachable!("a constant is no destination"),
        }
    }

    /// Exchanges two places.
    fn swap(&mut self, x: Src, y: Src) {
        match (x, y) {
            (Src::R(r), other) | (other, Src::R(r)) => enc(&mut self.a, true, false, &[0x87], r, other.rm()),
            (Src::M(d), Src::M(e)) => {
                enc(&mut self.a, false, false, &[0xFF], 6, stack(d));
                enc(&mut self.a, false, false, &[0xFF], 6, stack(e + 8));
                enc(&mut self.a, false, false, &[0x8F], 0, stack(d + 8));
                enc(&mut self.a, false, false, &[0x8F], 0, stack(e));
            }
            _ => unreachable!("constants are not in cycles"),
        }
    }

    /// Does all of `moves` (destination, source) at once. `free` are registers that hold
    /// nothing before or after (those among the moves are left out here).
    fn moves(&mut self, moves: impl IntoIterator<Item = Move>, mut free: u16) {
        let mut pending: Vec<Move> = moves.into_iter().filter(|(d, s)| d != s).collect();
        free &= self.scratch;
        for (d, s) in &pending {
            for x in [d, s] {
                if let Src::R(r) = x {
                    free &= !(1 << r);
                }
            }
        }
        while !pending.is_empty() {
            let ready = (0..pending.len()).find(|&i| pending.iter().all(|(_, s)| *s != pending[i].0));
            match ready {
                Some(i) => {
                    let (d, s) = pending.remove(i);
                    self.mov(d, s, free);
                }
                None => {
                    // Only cycles are left: put one value in place, the other out of the way.
                    let (d, s) = pending.remove(0);
                    self.swap(d, s);
                    for (_, x) in &mut pending {
                        if *x == d {
                            *x = s;
                        } else if *x == s {
                            *x = d;
                        }
                    }
                    pending.retain(|(d, s)| d != s);
                }
            }
        }
    }

    /// Where slot `i` of this function's incoming arguments (or results) lives.
    fn incoming(&self, i: usize) -> Src {
        match ARG_REGS.get(i) {
            Some(r) => Src::R(*r),
            None => Src::M(self.frame() + 8 + 8 * (i - ARG_REGS.len()) as i32),
        }
    }

    fn prologue(&mut self) {
        for r in self.saved.clone() {
            if r >= 8 {
                self.a.put(&[0x41]);
            }
            self.a.put(&[0x50 | (r & 7)]); // push r
        }
        let bytes = self.slot(self.alloc.slots);
        if bytes > 0 {
            alu_imm(&mut self.a, 5, Rm::R(RSP), bytes);
        }
    }

    fn epilogue(&mut self) {
        let bytes = self.slot(self.alloc.slots);
        if bytes > 0 {
            alu_imm(&mut self.a, 0, Rm::R(RSP), bytes);
        }
        for r in self.saved.clone().into_iter().rev() {
            if r >= 8 {
                self.a.put(&[0x41]);
            }
            self.a.put(&[0x58 | (r & 7)]); // pop r
        }
    }

    /// Sets the flags for `c`; returns the x86 condition, or the outcome if it is known.
    fn compare(&mut self, c: Cond) -> Result<u8, bool> {
        if let Some(b) = c.known() {
            return Err(b);
        }
        let (mut sa, mut sb, mut cc) = (self.src(c.a), self.src(c.b), c.cc);
        if let Src::I(_) = sa {
            std::mem::swap(&mut sa, &mut sb);
            cc = cc.swap();
        }
        let same = self.flags.replace((c.test, c.a, c.b)) == self.flags;
        match (c.test, sa, sb) {
            // An earlier comparison left the flags as they are.
            _ if same => {}
            (true, _, Src::I(k)) => {
                match sa {
                    // The low half decides if the mask has no bits above it.
                    Src::R(r) if (0..128).contains(&k) => {
                        enc(&mut self.a, false, true, &[0xF6], 0, Rm::R(r));
                        self.a.put(&[k as u8]);
                    }
                    _ => {
                        enc(&mut self.a, k < 0 || !matches!(sa, Src::R(_)), false, &[0xF7], 0, sa.rm());
                        self.a.put(&(k as i32).to_le_bytes());
                    }
                }
            }
            (true, _, Src::R(r)) => enc(&mut self.a, true, false, &[0x85], r, sa.rm()),
            (false, Src::R(r), Src::I(0)) => enc(&mut self.a, true, false, &[0x85], r, Rm::R(r)),
            (false, _, Src::I(k)) => alu_imm(&mut self.a, 7, sa.rm(), k as i32),
            (false, _, Src::R(r)) => enc(&mut self.a, true, false, &[0x39], r, sa.rm()),
            (_, _, Src::M(_)) => unreachable!("the second operand of a comparison has a register"),
        }
        Ok(cc as u8)
    }

    fn inst(&mut self, i: &Inst, number: u32) {
        match i {
            Inst::Bin { op, dst, a, b } => {
                let Some(d) = self.dst(*dst) else { return };
                self.bin(*op, d, self.src(*a), self.src(*b));
            }
            Inst::BinMem { op, dst, a, addr } => {
                let Some(d) = self.dst(*dst) else { return };
                let m = self.heap(*addr);
                let sa = self.src(*a);
                self.load(d, sa, false);
                self.alu(*op, d, m);
            }
            Inst::Div { rem, dst, a, b } => {
                let Some(d) = self.dst(*dst) else { return };
                self.div(*rem, d, self.src(*a), self.src(*b).rm());
            }
            Inst::MulHi { dst, a, k } => {
                let Some(d) = self.dst(*dst) else { return };
                let rm = self.src(*a).rm();
                mov_r_imm(&mut self.a, RAX, *k, false);
                enc(&mut self.a, true, false, &[0xF7], 5, rm); // imul rm (rdx:rax)
                mov_r_rm(&mut self.a, d, Rm::R(RDX));
            }
            Inst::Lea { dst, addr } => {
                let Some(d) = self.dst(*dst) else { return };
                let m = self.rm(*addr);
                enc(&mut self.a, true, false, &[LEA], d, m);
            }
            Inst::Set { dst, cond } => {
                let Some(d) = self.dst(*dst) else { return };
                match self.compare(*cond) {
                    Err(v) => mov_r_imm(&mut self.a, d, i64::from(v), false),
                    Ok(cc) => {
                        enc(&mut self.a, false, d >= 4, &[0x0F, 0x90 | cc], 0, Rm::R(d)); // setcc d8
                        enc(&mut self.a, false, d >= 4, &[0x0F, 0xB6], d, Rm::R(d)); // movzx d32, d8
                    }
                }
            }
            Inst::Select { dst, cond, t, f } => {
                let Some(d) = self.dst(*dst) else { return };
                let (t, f) = (self.src(*t), self.src(*f));
                match self.compare(*cond) {
                    Err(b) => self.load(d, if b { t } else { f }, false),
                    Ok(cc) if t == Src::R(d) => enc(&mut self.a, true, false, &[0x0F, 0x40 | (cc ^ 1)], d, f.rm()),
                    Ok(cc) => {
                        self.load(d, f, true);
                        enc(&mut self.a, true, false, &[0x0F, 0x40 | cc], d, t.rm());
                    }
                }
            }
            Inst::Const { dst, val } => {
                if let Some(d) = self.dst(*dst) {
                    mov_r_imm(&mut self.a, d, *val, false);
                }
            }
            Inst::Copy { dst, src } => {
                if let Some(d) = self.dst(*dst) {
                    let s = self.src(*src);
                    self.load(d, s, false);
                }
            }
            Inst::Load { wide, dst, addr } => {
                let Some(d) = self.dst(*dst) else { return };
                let m = self.heap(*addr);
                if *wide {
                    enc(&mut self.a, true, false, &[0x8B], d, m);
                } else {
                    enc(&mut self.a, false, false, &[0x0F, 0xB6], d, m); // movzx d32, byte
                }
            }
            Inst::Store { wide, addr, val } => {
                let m = self.heap(*addr);
                match (self.src(*val), *wide) {
                    (Src::I(v), true) => {
                        enc(&mut self.a, true, false, &[0xC7], 0, m);
                        self.a.put(&(v as i32).to_le_bytes());
                    }
                    (Src::I(v), false) => {
                        enc(&mut self.a, false, false, &[0xC6], 0, m);
                        self.a.put(&[v as u8]);
                    }
                    (s, true) => enc(&mut self.a, true, false, &[0x89], in_reg(s), m),
                    (s, false) => enc(&mut self.a, false, true, &[0x88], in_reg(s), m),
                }
            }
            Inst::Update { op, addr, val } => {
                let m = self.heap(*addr);
                let ext = alu_number(*op);
                match self.src(*val) {
                    Src::I(k) => alu_imm(&mut self.a, ext, m, k as i32),
                    s => enc(&mut self.a, true, false, &[ext << 3 | 1], in_reg(s), m),
                }
            }
            Inst::Check { wide, addr } => {
                let r = self.reg(*addr);
                enc(&mut self.a, true, false, &[CMP], r, if *wide { SIZE_7 } else { SIZE });
                let to = self.rt.fault;
                self.a.mark(Mark::Far { cc: CC_AE, to });
            }
            Inst::MemSize { dst } => {
                if let Some(d) = self.dst(*dst) {
                    mov_r_rm(&mut self.a, d, SIZE);
                }
            }
            Inst::Call { func, args, rets } => {
                let to = |i: usize, skip: usize| match ARG_REGS.get(i) {
                    Some(r) => Src::R(*r),
                    None => Src::M(8 * (skip + i - ARG_REGS.len()) as i32),
                };
                let moves: Vec<Move> = args.iter().enumerate().map(|(i, a)| (to(i, 0), self.home(*a))).collect();
                self.moves(moves, self.alloc.free_at(4 * number));
                self.a.mark(Mark::Call { to: self.func_labels[*func as usize], tail: false });
                let skip = args.len().saturating_sub(ARG_REGS.len());
                let moves: Vec<Move> = rets
                    .iter()
                    .enumerate()
                    .filter(|(_, r)| self.alloc.loc[**r as usize] != Loc::None)
                    .map(|(j, r)| (self.home(Op::V(*r)), to(j, skip)))
                    .collect();
                self.moves(moves, self.alloc.free_at(4 * number + 2));
            }
            Inst::Rt { f, args, ret } => {
                let moves: Vec<Move> = args.iter().zip(x86rt::SYS_REGS).map(|(a, r)| (Src::R(r), self.home(*a))).collect();
                self.moves(moves, self.alloc.free_at(4 * number));
                let to = match f {
                    RtFn::Print => self.rt.io.print_i64,
                    RtFn::Grow => self.rt.grow,
                    RtFn::PrintBytes => self.rt.io.print_bytes,
                    RtFn::Fill => self.rt.fill,
                    RtFn::Sys(op) => self.rt.io.sys(*op),
                };
                self.a.mark(Mark::Call { to, tail: false });
                if let Some(r) = ret.filter(|r| self.alloc.loc[*r as usize] != Loc::None) {
                    self.mov(self.home(Op::V(r)), Src::R(RAX), 0);
                }
            }
        }
    }

    /// `d = d op rm`, for all but the shifts.
    fn alu(&mut self, op: BinOp, d: u8, rm: Rm) {
        let opcode: &[u8] = match op {
            BinOp::Add => &[ADD],
            BinOp::Sub => &[SUB],
            BinOp::Mul => &[0x0F, 0xAF],
            BinOp::And => &[0x23],
            BinOp::Or => &[0x0B],
            BinOp::Xor => &[0x33],
            BinOp::Shl | BinOp::ShrU | BinOp::ShrS => unreachable!("shifts are encoded apart"),
        };
        enc(&mut self.a, true, false, opcode, d, rm);
    }

    fn bin(&mut self, op: BinOp, d: u8, mut a: Src, mut b: Src) {
        if op.is_shift() {
            let ext = match op {
                BinOp::Shl => 4,
                BinOp::ShrU => 5,
                _ => 7,
            };
            if let Src::I(k) = b {
                self.load(d, a, false);
                if (op, k & 63) == (BinOp::Shl, 1) {
                    return enc(&mut self.a, true, false, &[ADD], d, Rm::R(d));
                }
                enc(&mut self.a, true, false, &[0xC1], ext, Rm::R(d));
                return self.a.put(&[(k & 63) as u8]);
            }
            // The processor takes the count modulo 64, too. The allocator keeps `a` and `d`
            // out of rcx.
            self.load(RCX, b, false);
            self.load(d, a, false);
            return enc(&mut self.a, true, false, &[0xD3], ext, Rm::R(d));
        }
        if op.commutes() && (matches!(a, Src::I(_)) || (b == Src::R(d) && a != b)) {
            std::mem::swap(&mut a, &mut b);
        }
        // Three-operand forms.
        if let (BinOp::Add, Src::R(x)) = (op, a) {
            if x != d {
                match b {
                    Src::I(c) => return enc(&mut self.a, true, false, &[LEA], d, based(x, c as i32)),
                    Src::R(y) => return enc(&mut self.a, true, false, &[LEA], d, Rm::M { base: Some(x), index: Some((y, 0)), disp: 0 }),
                    Src::M(_) => {}
                }
            }
        }
        if let (BinOp::Mul, Src::I(c)) = (op, b) {
            if let Src::I(x) = a {
                return mov_r_imm(&mut self.a, d, x.wrapping_mul(c), false);
            }
            let small = i8::try_from(c);
            enc(&mut self.a, true, false, &[if small.is_ok() { 0x6B } else { 0x69 }], d, a.rm());
            return match small {
                Ok(s) => self.a.put(&[s as u8]),
                Err(_) => self.a.put(&(c as i32).to_le_bytes()),
            };
        }
        if (op, a) == (BinOp::Sub, Src::I(0)) && !matches!(b, Src::I(_)) {
            self.load(d, b, false);
            return enc(&mut self.a, true, false, &[0xF7], 3, Rm::R(d)); // neg d
        }
        self.load(d, a, false);
        match b {
            Src::I(c) => {
                alu_imm(&mut self.a, alu_number(op), Rm::R(d), c as i32)
            }
            other => self.alu(op, d, other.rm()),
        }
    }

    /// Division by a variable. The 64-bit instruction takes several times as long as the
    /// 32-bit one, which gives the same answer when both operands are below 2^32.
    fn div(&mut self, rem: bool, d: u8, a: Src, b: Rm) {
        let (wide, narrow, done) = (self.a.label(), self.a.label(), self.a.label());
        self.load(RAX, a, false);
        mov_r_rm(&mut self.a, RDX, b);
        enc(&mut self.a, true, false, &[0x0B], RDX, Rm::R(RAX)); // or rdx, rax
        enc(&mut self.a, true, false, &[0xC1], 5, Rm::R(RDX)); // shr rdx, 32
        self.a.put(&[32]);
        self.a.jcc(CC_E, narrow);
        // `MIN / -1` would trap.
        self.a.bind(wide);
        let general = self.a.label();
        alu_imm(&mut self.a, 7, b, -1); // cmp b, -1
        self.a.jcc(CC_NE, general);
        if rem {
            mov_r_imm(&mut self.a, RDX, 0, false);
        } else {
            enc(&mut self.a, true, false, &[0xF7], 3, Rm::R(RAX)); // neg rax
        }
        self.a.jmp(done);
        self.a.bind(general);
        self.a.put(&[0x48, 0x99]); // cqo
        enc(&mut self.a, true, false, &[0xF7], 7, b); // idiv b
        self.a.jmp(done);
        self.a.bind(narrow);
        // edx is zero; the upper halves of the results are cleared.
        enc(&mut self.a, false, false, &[0xF7], 6, b); // div b32
        self.a.bind(done);
        mov_r_rm(&mut self.a, d, Rm::R(if rem { RDX } else { RAX }));
    }

    /// The values passed along a jump, as moves that do something.
    fn edge_moves(&self, args: &[Op], params: &[V]) -> Vec<Move> {
        params
            .iter()
            .zip(args)
            .filter(|(p, _)| self.alloc.loc[**p as usize] != Loc::None)
            .map(|(p, a)| (self.home(Op::V(*p)), self.home(*a)))
            .filter(|(d, s)| d != s)
            .collect()
    }

    /// Loads the spilled operands of instruction `number`.
    fn begin(&mut self, number: u32) {
        self.now.clear();
        while let Some(b) = self.alloc.brief.get(self.brief).copied() {
            if b.number != number {
                break;
            }
            self.brief += 1;
            if !b.result {
                let s = self.home(Op::V(b.v));
                self.load(b.reg, s, true);
            }
            self.now.push(b);
        }
    }

    /// Stores the spilled results.
    fn end(&mut self) {
        for i in 0..self.now.len() {
            let b = self.now[i];
            if b.result {
                let d = self.home(Op::V(b.v));
                self.mov(d, Src::R(b.reg), 0);
            }
        }
    }

    /// `aligned`: which blocks to align, each with the last block of the loop it starts, or
    /// `NONE` if it starts none.
    fn generate(&mut self, cfg: &Cfg, order: &[B], aligned: &[Option<B>]) {
        // The marks behind the last blocks of aligned loops.
        let mut ends = vec![NONE; self.f.blocks.len()];
        // What the flags hold at the end of each block.
        let mut flags = vec![None; self.f.blocks.len()];
        if !self.bare[0] {
            self.prologue();
        }
        let moves: Vec<Move> = self
            .f
            .params
            .iter()
            .enumerate()
            .filter(|(_, p)| self.alloc.loc[**p as usize] != Loc::None)
            .map(|(i, p)| (self.home(Op::V(*p)), self.incoming(i)))
            .collect();
        self.moves(moves, self.alloc.free_at(0));
        for (k, &b) in order.iter().enumerate() {
            if let Some(last) = aligned[b as usize] {
                let end = if last == NONE { NONE } else { self.a.label() };
                if last != NONE {
                    ends[last as usize] = end;
                }
                self.a.mark(Mark::Align { end });
            }
            if self.label[b as usize] != b {
                continue; // Nothing goes here.
            }
            self.a.bind(b);
            self.flags = match cfg.preds[b as usize] {
                [p] => flags[p as usize],
                _ => None,
            };
            if self.bare[0] && self.prologue_at == b {
                self.prologue();
                self.flags = None;
            }
            let block = &self.f.blocks[b as usize];
            let start = self.alloc.start[b as usize];
            for (i, inst) in block.insts.iter().enumerate() {
                let number = start + 1 + i as u32;
                self.begin(number);
                self.inst(inst, number);
                self.end();
                // Moves leave the flags alone, except for zeroing a register.
                let kept = match inst {
                    Inst::Load { .. } | Inst::Store { .. } | Inst::Lea { .. } => true,
                    Inst::Const { val, .. } => *val != 0,
                    Inst::Copy { src, .. } => !matches!(self.src(*src), Src::I(_)),
                    Inst::Select { cond, .. } | Inst::Set { cond, .. } => cond.known().is_none(),
                    _ => false,
                };
                if !kept {
                    self.flags = None;
                }
            }
            let number = start + 1 + block.insts.len() as u32;
            self.begin(number);
            // The label of what follows in the code; blocks that only jump on count as
            // their target.
            let next = order[k + 1..].iter().find(|n| self.label[**n as usize] == **n).copied().unwrap_or(NONE);
            self.term(&block.term, number, next, self.bare[b as usize]);
            if let Term::Br { .. } = block.term {
                flags[b as usize] = self.flags;
            }
            if ends[b as usize] != NONE {
                self.a.bind(ends[b as usize]);
            }
        }
    }

    fn term(&mut self, t: &Term, number: u32, next: B, bare: bool) {
        match t {
            Term::Jmp(e) => {
                let moves = self.edge_moves(&e.args, &self.f.blocks[e.to as usize].params);
                self.moves(moves, self.alloc.free_at(4 * number));
                let to = self.label[e.to as usize];
                if to != next {
                    self.a.jmp(to);
                }
            }
            Term::Br { cond, t, f } => {
                let (t, f) = (self.label[t.to as usize], self.label[f.to as usize]);
                match self.compare(*cond) {
                    Err(b) => {
                        let to = if b { t } else { f };
                        if to != next {
                            self.a.jmp(to);
                        }
                    }
                    Ok(cc) if t == next => self.a.jcc(cc ^ 1, f),
                    Ok(cc) => {
                        self.a.jcc(cc, t);
                        if f != next {
                            self.a.jmp(f);
                        }
                    }
                }
            }
            Term::Switch { v, edges, exact } => {
                let to: Vec<u32> = edges.iter().map(|e| self.label[e.to as usize]).collect();
                let v = match self.src(*v) {
                    Src::I(k) => return self.a.jmp(to[(k as u64).min(to.len() as u64 - 1) as usize]),
                    s => in_reg(s),
                };
                if let ([x, y, z], true) = (&to[..], *exact) {
                    alu_imm(&mut self.a, 7, Rm::R(v), 1);
                    self.a.jcc(CC_E, *y);
                    self.a.jcc(CC_L, *x);
                    if *z != next {
                        self.a.jmp(*z);
                    }
                    return;
                }
                if !exact {
                    alu_imm(&mut self.a, 7, Rm::R(v), to.len() as i32 - 1);
                    self.a.jcc(CC_AE, to[to.len() - 1]);
                }
                let table = self.a.tables.len() as u32;
                self.a.tables.push(to);
                self.a.mark(Mark::Table { index: v, table });
            }
            Term::Ret(vals) => {
                let base = self.f.params.len().max(ARG_REGS.len());
                let moves: Vec<Move> = vals
                    .iter()
                    .enumerate()
                    .map(|(j, v)| {
                        let to = if j < ARG_REGS.len() { self.incoming(j) } else { self.incoming(base + j - ARG_REGS.len()) };
                        (to, self.home(*v))
                    })
                    .collect();
                self.moves(moves, self.alloc.free_at(4 * number));
                if !bare {
                    self.epilogue();
                }
                self.a.put(&[0xC3]);
            }
            Term::Tail { func, args } => {
                let moves: Vec<Move> = args.iter().zip(ARG_REGS).map(|(a, r)| (Src::R(r), self.home(*a))).collect();
                self.moves(moves, self.alloc.free_at(4 * number));
                if !bare {
                    self.epilogue();
                }
                self.a.mark(Mark::Call { to: self.func_labels[*func as usize], tail: true });
            }
            Term::Exit(Op::I(134)) if self.rt.no_memory.is_some() => {
                let to = self.rt.no_memory.expect("just checked");
                self.a.mark(Mark::Call { to, tail: true });
            }
            Term::Exit(code) => {
                let s = self.home(*code);
                self.load(RDI, s, false);
                if self.rt.prints {
                    self.a.mark(Mark::Call { to: self.rt.io.quit, tail: true });
                } else {
                    exit(&mut self.a);
                }
            }
        }
    }
}

/// `exit_group(edi)`
fn exit(a: &mut impl Code) {
    a.put(&[0xB8, 0xE7, 0x00, 0x00, 0x00]); // mov eax, 231 (exit_group)
    a.put(&[0x0F, 0x05]); // syscall
    a.put(&[0x0F, 0x0B]); // ud2
}

// ---------------------------------------------------------------------------------------
// Program

/// The simplified and inlined functions, `None` for those no longer called, and the order
/// to generate them in (callees first).
struct Module {
    funs: Vec<Option<Fun>>,
    order: Vec<usize>,
    effects: Vec<Effects>,
}

fn call_sites(f: &Fun, mut g: impl FnMut(u32)) {
    for b in &f.blocks {
        for i in &b.insts {
            if let Inst::Call { func, .. } = i {
                g(*func);
            }
        }
        if let Term::Tail { func, .. } = &b.term {
            g(*func);
        }
    }
}

fn middle(program: &Program, validated: &Validated, options: &Options) -> Result<Module, BackendError> {
    let n = program.funcs.len();
    let mut funs = Vec::with_capacity(n);
    for (i, func) in program.funcs.iter().enumerate() {
        let f = mir::build(program, &validated.layout, FuncId(i as u32), func, options.bounds_checks).map_err(|e| in_func(program, i, e))?;
        funs.push(Some(f));
    }
    let mut calls = vec![0; n];
    let mut succ: Vec<Vec<u32>> = vec![Vec::new(); n];
    for (i, f) in funs.iter().enumerate() {
        if let Some(f) = f {
            call_sites(f, |g| {
                calls[g as usize] += 1;
                succ[i].push(g);
            });
        }
    }
    let total: usize = funs.iter().flatten().map(Fun::size).sum();
    let mut recursive = vec![false; n];
    let comps = opt::sccs(&succ);
    for comp in &comps {
        let cyclic = comp.len() > 1 || succ[comp[0]].contains(&(comp[0] as u32));
        comp.iter().for_each(|f| recursive[*f] = cyclic);
    }
    let mut effects = vec![mopt::ANY_EFFECT; n];
    let mut inl =
        Inliner { bodies: vec![None; n], sizes: vec![0; n], calls, recursive, budget: [4 * total + 4_000, total + 4_000], main: program.main.0 };
    let order: Vec<usize> = comps.into_iter().flatten().collect();
    for &i in &order {
        let mut f = funs[i].take().expect("each function is in one component");
        let mut calls = false;
        call_sites(&f, |_| calls = true);
        if calls {
            mopt::tidy(&mut f, &effects);
            inl.inline(&mut f, i);
        }
        mopt::simplify(&mut f, &effects);
        effects[i] = mopt::summarize(&f, &effects);
        inl.sizes[i] = f.size();
        inl.bodies[i] = Some(f);
    }
    // What main still reaches.
    let mut funs = inl.bodies;
    let mut reached = vec![false; n];
    let mut work = vec![program.main.0];
    while let Some(f) = work.pop() {
        if !std::mem::replace(&mut reached[f as usize], true) {
            if let Some(f) = &funs[f as usize] {
                call_sites(f, |g| work.push(g));
            }
        }
    }
    for (f, r) in funs.iter_mut().zip(&reached) {
        if !r {
            *f = None;
        }
    }
    Ok(Module { funs, order: order.into_iter().filter(|i| reached[*i]).collect(), effects })
}

fn in_func(program: &Program, i: usize, e: BackendError) -> BackendError {
    BackendError { kind: e.kind, message: format!("function {} ({}): {}", i, program.funcs[i].name, e.message) }
}

pub(crate) fn emit(program: &Program, validated: &Validated, options: &Options) -> Result<Vec<u8>, BackendError> {
    mopt::start_checks();
    let uses = validated.uses;
    let mut module = middle(program, validated, options)?;
    let mut asm = Asm::default();
    let func_labels: Vec<Label> = program.funcs.iter().map(|_| asm.label()).collect();
    let abort_134 = asm.label();
    let rt = Runtime {
        io: Labels::new(&mut asm),
        prints: uses.prints(),
        grow: asm.label(),
        fill: asm.label(),
        fault: asm.label(),
        no_memory: uses.memory.then_some(abort_134),
    };
    let (on_fault, end_of_handler) = (asm.label(), asm.label());
    let segment = x86rt::segment(&uses, uses.memory);
    let origin = x86::code_address(segment.is_some());

    emit_handle_faults(&mut asm, on_fault, end_of_handler);
    x86rt::emit_ignore_sigpipe(&mut asm, &uses);
    if uses.memory {
        emit_memory_setup(&mut asm, abort_134);
    }
    // _start: main's result comes back in rdi, the exit status argument.
    asm.call(func_labels[program.main.0 as usize]);
    x86rt::emit_quit(&mut asm, &uses, &rt.io);

    x86rt::emit_runtime(&mut asm, &uses, &rt.io, Place::Fixed, rt.fault);
    emit_fault_handler(&mut asm, on_fault, end_of_handler, &uses, &rt.io);
    if uses.memory {
        asm.bind(abort_134);
        x86rt::emit_call_flush(&mut asm, &uses, &rt.io);
        emit_complain(&mut asm, b"out of memory\n");
        asm.bytes(&[0xBF, 0x86, 0x00, 0x00, 0x00]); // mov edi, 134
        exit(&mut asm);
        asm.bind(rt.fault);
        x86rt::emit_call_flush(&mut asm, &uses, &rt.io);
        asm.bytes(&[0x0F, 0x0B]); // ud2
    }
    if uses.grow {
        asm.bind(rt.grow);
        emit_grow(&mut asm, abort_134);
    }
    if uses.fill {
        asm.bind(rt.fill);
        let size = |asm: &mut Asm| mov_r_rm(asm, RAX, SIZE);
        let base = |asm: &mut Asm| enc(asm, true, false, &[LEA], RDI, based(RDI, HEAP));
        x86::emit_fill(&mut asm, rt.fault, size, base);
    }

    // The registers a call to each function destroys: everything it may, until its code
    // is there.
    let mut destroys = vec![CALLER_SAVED; program.funcs.len()];
    for &i in &module.order {
        let mut f = module.funs[i].take().expect("reached functions are kept");
        let frame = mopt::finish(&mut f, &module.effects, options.bounds_checks, ARG_REGS.len());
        let here = origin + asm.code.len() as u64;
        pad(&mut asm, padding(here, 0) as usize);
        asm.bind(func_labels[i]);
        function(&f, frame, &mut destroys, i, &func_labels, rt, &mut asm, origin).map_err(|e| in_func(program, i, e))?;
        if asm.code.len() as u64 > MAX_PROGRAM_BYTES {
            return Err(BackendError::limit("the optimised program exceeds the code size limit"));
        }
    }
    // Functions no longer called have no code; nothing refers to them either.
    let code = asm.finish()?;
    Ok(x86::elf_with_bss(&code, segment))
}

/// The edge (0 or 1) that `t` rarely takes: where two values are equal, as in the tests for
/// one character after another, or a number is negative. Equality with 0 or 1 says nothing,
/// that is how flags and variants are tested.
fn unlikely(t: &Term) -> Option<usize> {
    let Term::Br { cond: Cond { test: false, cc, b, .. }, .. } = t else { return None };
    match (cc, b) {
        (Cc::E | Cc::Ne, Op::I(0 | 1)) => None,
        (Cc::E, _) | (Cc::L, Op::I(0)) => Some(0),
        (Cc::Ne, _) | (Cc::Ge, Op::I(0)) => Some(1),
        _ => None,
    }
}

/// How often a block runs relative to its function's entry, as far as loops and
/// [`unlikely`] tell.
fn frequencies(f: &Fun, cfg: &Cfg) -> Vec<u64> {
    // How many unlikely branches lead to a block, at least.
    let mut rare = vec![0u32; f.blocks.len()];
    for &b in &cfg.rpo[1..] {
        rare[b as usize] = match cfg.preds[b as usize] {
            [p] => {
                let t = &f.blocks[p as usize].term;
                rare[p as usize] + u32::from(unlikely(t).is_some_and(|i| t.edges().nth(i).is_some_and(|e| e.to == b)))
            }
            ref preds => preds.iter().filter(|p| cfg.index[**p as usize] < cfg.index[b as usize]).map(|p| rare[*p as usize]).min().unwrap_or(0),
        };
    }
    f.blocks
        .iter()
        .enumerate()
        .map(|(b, block)| {
            // Blocks that end the program run at most once.
            if matches!(block.term, Term::Exit(_)) {
                1
            } else {
                8u64.pow(cfg.depth[b].min(7) + 1) >> (2 * rare[b]).min(3)
            }
        })
        .collect()
}

/// The order of the code: reverse postorder where, of two successors, the one that leaves
/// more loops comes later, and then the one that is [`unlikely`].
fn layout(f: &Fun, cfg: &Cfg) -> Vec<B> {
    let mut seen = vec![false; f.blocks.len()];
    let mut post = Vec::with_capacity(f.blocks.len());
    let succ = |b: B| -> Vec<B> {
        let t = &f.blocks[b as usize].term;
        let rare = unlikely(t);
        let mut s: Vec<(B, bool)> = t.edges().enumerate().map(|(i, e)| (e.to, rare == Some(i))).collect();
        // Visited first is placed last.
        let cold = |b: B| matches!(f.blocks[b as usize].term, Term::Exit(_));
        s.reverse();
        s.sort_by_key(|(t, rare)| (!cold(*t), cfg.depth[*t as usize], !rare));
        s.into_iter().map(|(t, _)| t).collect()
    };
    seen[0] = true;
    let mut stack = vec![(0, succ(0), 0)];
    while let Some((b, s, i)) = stack.last_mut() {
        if *i < s.len() {
            let t = s[*i];
            *i += 1;
            if !seen[t as usize] {
                seen[t as usize] = true;
                stack.push((t, succ(t), 0));
            }
        } else {
            post.push(*b);
            stack.pop();
        }
    }
    post.reverse();
    post
}

#[allow(clippy::too_many_arguments)]
fn function(
    f: &Fun,
    frame: Option<B>,
    destroys: &mut [u16],
    index: usize,
    func_labels: &[Label],
    rt: Runtime,
    asm: &mut Asm,
    origin: u64,
) -> Result<(), BackendError> {
    let cfg = Cfg::new(f);
    let order = layout(f, &cfg);
    let freq = frequencies(f, &cfg);
    let destroyed = |i: &Inst| match i {
        // Passing arguments and results writes their registers, too.
        Inst::Call { func, args, rets } => {
            ARG_REGS.iter().take(args.len().max(rets.len())).fold(destroys[*func as usize], |m, r| m | 1 << r)
        }
        _ => CALLER_SAVED,
    };
    let alloc = allocate(f, &cfg, &order, &freq, &destroyed);

    let mut out = 0usize;
    // Registers the code writes besides the allocated ones.
    let mut writes = alloc.used;
    for i in f.blocks.iter().flat_map(|b| &b.insts) {
        match i {
            Inst::Call { args, rets, .. } => {
                let stack = |n: usize| n.saturating_sub(ARG_REGS.len());
                out = out.max(stack(args.len()) + stack(rets.len()));
                writes |= destroyed(i);
            }
            Inst::Rt { .. } => writes |= CALLER_SAVED,
            Inst::Div { .. } | Inst::MulHi { .. } => writes |= 1 << RAX | 1 << RDX,
            Inst::Bin { op, .. } if op.is_shift() => writes |= 1 << RCX,
            _ => {}
        }
    }
    for b in &f.blocks {
        match &b.term {
            Term::Ret(vals) => ARG_REGS.iter().take(vals.len()).for_each(|r| writes |= 1 << r),
            Term::Tail { func, args } => {
                writes |= destroys[*func as usize];
                ARG_REGS.iter().take(args.len()).for_each(|r| writes |= 1 << r);
            }
            _ => {}
        }
    }
    // Moves from one stack slot to another borrow registers.
    if alloc.slots > 0 || out > 0 || f.params.len() > ARG_REGS.len() {
        writes |= CALLER_SAVED;
    }
    let saved: Vec<u8> = CALLEE_SAVED.iter().copied().filter(|r| alloc.used & (1 << r) != 0).collect();
    let slots = out as u64 + u64::from(alloc.slots) + saved.len() as u64;
    if slots > MAX_FRAME_SLOTS {
        return Err(BackendError::limit("stack frame too large for the optimising x86 backend"));
    }

    // The prologue goes to `frame` if nothing before it needs the stack or a callee-saved
    // register.
    let mut bare = vec![false; f.blocks.len()];
    if let Some(at) = frame.filter(|_| f.params.len() <= ARG_REGS.len()) {
        let saved_mask = saved.iter().fold(0u16, |m, r| m | 1 << r);
        let plain = |v: V| match alloc.loc[v as usize] {
            Loc::R(r) => saved_mask & (1 << r) == 0,
            Loc::S(_) => false,
            Loc::None | Loc::K(_) => true,
        };
        let outside: Vec<B> = cfg.rpo.iter().copied().filter(|b| !cfg.dominates(at, *b)).collect();
        // The parameters of the block itself are passed before the prologue runs.
        let mut ok = f.params.iter().chain(&f.blocks[at as usize].params).all(|p| plain(*p));
        ok &= !alloc.brief.iter().any(|b| saved_mask & (1 << b.reg) != 0);
        for &b in &outside {
            let block = &f.blocks[b as usize];
            ok &= block.params.iter().all(|p| plain(*p));
            block.insts.iter().for_each(|i| {
                i.uses(|v| ok &= plain(v));
                i.defs(|v| ok &= plain(v));
            });
            block.term.uses(|v| ok &= plain(v));
            ok &= !matches!(&block.term, Term::Ret(vals) if vals.len() > ARG_REGS.len());
        }
        if ok {
            outside.iter().for_each(|b| bare[*b as usize] = true);
        }
    }

    // A block without instructions whose jump needs no moves is never entered: its
    // predecessors go to where it goes.
    let mut gen = Gen {
        a: Body { labels: f.blocks.len() as u32, ..Body::default() },
        f,
        alloc,
        func_labels,
        rt,
        out: out as u32,
        saved,
        brief: 0,
        now: Vec::new(),
        label: (0..f.blocks.len() as B).collect(),
        prologue_at: frame.unwrap_or(NONE),
        bare,
        scratch: CALLER_SAVED,
        flags: None,
    };
    let skipped: Vec<Option<B>> = f
        .blocks
        .iter()
        .enumerate()
        .map(|(b, block)| match &block.term {
            Term::Jmp(e) if b != 0 && Some(b as B) != frame && block.insts.is_empty() && e.to != b as B => {
                gen.edge_moves(&e.args, &f.blocks[e.to as usize].params).is_empty().then_some(e.to)
            }
            _ => None,
        })
        .collect();
    for (b, label) in gen.label.iter_mut().enumerate() {
        let mut to = b;
        // A cycle of such blocks is an endless loop; stop anywhere in it.
        for _ in 0..f.blocks.len().min(64) {
            match skipped[to] {
                Some(t) => to = t as usize,
                None => break,
            }
        }
        *label = to as B;
    }
    // Every label in use must be bound: a block that stands for others stands for itself.
    for b in 0..f.blocks.len() {
        let to = gen.label[b] as usize;
        if gen.label[to] != to as B {
            gen.label[b] = b as B;
        }
    }
    // Innermost loops start at an aligned address.
    let mut aligned = vec![None; f.blocks.len()];
    let mut innermost = vec![true; cfg.loops.len()];
    for lp in cfg.loops.iter().filter(|lp| lp.parent != NONE) {
        innermost[lp.parent as usize] = false;
    }
    let mut place = vec![0; f.blocks.len()];
    for (k, b) in order.iter().enumerate() {
        place[*b as usize] = k;
    }
    let real = |gen: &Gen, b: B| gen.label[b as usize] == b;
    for (lp, _) in cfg.loops.iter().zip(&innermost).filter(|(lp, inner)| **inner && real(&gen, lp.header)) {
        aligned[lp.header as usize] = lp.blocks.iter().copied().filter(|b| real(&gen, *b)).max_by_key(|b| place[*b as usize]);
    }
    // So are the targets of a jump table in a loop.
    for &b in cfg.rpo.iter().filter(|b| cfg.depth[**b as usize] > 0) {
        if let Term::Switch { edges, .. } = &f.blocks[b as usize].term {
            for e in edges {
                let to = gen.label[e.to as usize];
                if real(&gen, to) {
                    aligned[to as usize].get_or_insert(NONE);
                }
            }
        }
    }
    gen.generate(&cfg, &order, &aligned);
    gen.a.flush(asm, origin);
    destroys[index] = writes & CALLER_SAVED;
    Ok(())
}

// ---------------------------------------------------------------------------------------
// Runtime

/// The bytes at the top of the stack that the signal handler runs on. What the kernel saves
/// there takes up to 11 KiB on processors with the largest registers.
const HANDLER_STACK: i32 = 16 << 10;

/// How far from the stack pointer an access is taken to be one to the stack.
const NEAR_STACK: i32 = 64 << 10;

/// Has the kernel call `handler` on the first `SIGSEGV`, and `end` when that returns. The
/// handler needs a stack of its own, as the usual reason is that the stack is full.
pub(crate) fn emit_handle_faults(asm: &mut Asm, handler: Label, end: Label) {
    alu_imm(asm, 5, Rm::R(RSP), HANDLER_STACK); // sub rsp, HANDLER_STACK
    mov_r_rm(asm, RAX, Rm::R(RSP));
    // sigaltstack(&{ rax, 0, HANDLER_STACK }, NULL)
    asm.bytes(&[0x68]); // push HANDLER_STACK
    asm.bytes(&HANDLER_STACK.to_le_bytes());
    asm.bytes(&[0x6A, 0x00]); // push 0
    asm.bytes(&[0x50]); // push rax
    mov_r_rm(asm, RDI, Rm::R(RSP));
    mov_r_imm(asm, RSI, 0, false);
    mov_r_imm(asm, RAX, 131, false); // sigaltstack
    asm.bytes(&[0x0F, 0x05]); // syscall
    // rt_sigaction(SIGSEGV, &{ handler, flags, end, no signals }, NULL, 8)
    asm.bytes(&[0x6A, 0x00]); // push 0
    asm.address(RAX, end);
    asm.bytes(&[0x50]); // push rax
    // SA_SIGINFO | SA_ONSTACK | SA_RESTORER | SA_RESETHAND
    mov_r_imm(asm, RAX, 0x8C00_0004, false);
    asm.bytes(&[0x50]); // push rax
    asm.address(RAX, handler);
    asm.bytes(&[0x50]); // push rax
    mov_r_imm(asm, RDI, 11, false); // SIGSEGV
    mov_r_rm(asm, RSI, Rm::R(RSP));
    mov_r_imm(asm, RDX, 0, false);
    mov_r_imm(asm, R10, 8, false);
    mov_r_imm(asm, RAX, 13, false); // rt_sigaction
    asm.bytes(&[0x0F, 0x05]); // syscall
    alu_imm(asm, 0, Rm::R(RSP), 7 * 8); // add rsp, 56
}

/// `handler(rdi = signal, rsi = siginfo_t *, rdx = ucontext_t *)`: writes out what is held
/// back, and says so if the stack is full. Either way the access is then tried again, and the signal, no longer handled, ends
/// the program as it would have at first.
pub(crate) fn emit_fault_handler(asm: &mut Asm, handler: Label, end: Label, uses: &crate::check::Uses, io: &Labels) {
    asm.bind(handler);
    // The interrupted registers come back from the ucontext_t, so any may be used here.
    mov_r_rm(asm, RBX, Rm::R(RSI));
    mov_r_rm(asm, RBP, Rm::R(RDX));
    x86rt::emit_call_flush(asm, uses, io);
    mov_r_rm(asm, RAX, based(RBX, 16)); // si_addr
    enc(asm, true, false, &[SUB], RAX, based(RBP, 160)); // the interrupted rsp
    alu_imm(asm, 0, Rm::R(RAX), NEAR_STACK);
    alu_imm(asm, 7, Rm::R(RAX), 2 * NEAR_STACK);
    asm.jcc(CC_A, end);
    emit_complain(asm, b"stack overflow: the recursion is too deep\n");
    asm.bytes(&[0xC3]); // ret, to `end`
    asm.bind(end);
    mov_r_imm(asm, RAX, 15, false); // rt_sigreturn
    asm.bytes(&[0x0F, 0x05]); // syscall
}

/// `write(2, message, its length)`
pub(crate) fn emit_complain(asm: &mut Asm, message: &[u8]) {
    let (text, after) = (asm.label(), asm.label());
    mov_r_imm(asm, RDI, 2, false);
    asm.address(RSI, text);
    mov_r_imm(asm, RDX, message.len() as i64, false);
    mov_r_imm(asm, RAX, 1, false); // write
    asm.bytes(&[0x0F, 0x05]); // syscall
    asm.jmp(after);
    asm.bind(text);
    asm.bytes(message);
    asm.bind(after);
}

/// `mmap(HEAP, rbx, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE |
/// MAP_FIXED_NOREPLACE, -1, 0)`; sets the zero flag if it worked.
fn emit_reserve(asm: &mut Asm) {
    mov_r_imm(asm, RDI, i64::from(HEAP), false);
    mov_r_rm(asm, RSI, Rm::R(RBX));
    mov_r_imm(asm, RDX, 0, false); // PROT_NONE
    mov_r_imm(asm, R10, 0x104022, false);
    mov_r_imm(asm, R8, -1, false);
    mov_r_imm(asm, R9, 0, false);
    mov_r_imm(asm, RAX, 9, false); // mmap
    asm.bytes(&[0x0F, 0x05]); // syscall
    alu_imm(asm, 7, Rm::R(RAX), HEAP); // cmp rax, HEAP
}

/// Reserves and commits the initial memory and fills in the state.
fn emit_memory_setup(asm: &mut Asm, abort_134: Label) {
    let (attempt, got, done) = (asm.label(), asm.label(), asm.label());
    let initial = INITIAL_MEMORY as i32;
    mov_r_imm(asm, RBX, x86::RESERVE as i64, false);
    asm.bind(attempt);
    emit_reserve(asm);
    asm.jcc(CC_E, got);
    asm.bytes(&[0x48, 0xD1, 0xEB]); // shr rbx, 1
    alu_imm(asm, 7, Rm::R(RBX), initial);
    asm.jcc(CC_B, abort_134);
    asm.jmp(attempt);
    asm.bind(got);
    // Limited: give half back, so the stack and the kernel keep room.
    mov_r_imm(asm, RCX, x86::RESERVE as i64, false);
    enc(asm, true, false, &[CMP], RBX, Rm::R(RCX));
    asm.jcc(CC_E, done);
    alu_imm(asm, 7, Rm::R(RBX), 2 * initial);
    asm.jcc(CC_B, done);
    mov_r_imm(asm, RDI, i64::from(HEAP), false);
    mov_r_rm(asm, RSI, Rm::R(RBX));
    mov_r_imm(asm, RAX, 11, false); // munmap
    asm.bytes(&[0x0F, 0x05]); // syscall
    asm.bytes(&[0x48, 0xD1, 0xEB]); // shr rbx, 1
    emit_reserve(asm);
    asm.jcc(CC_NE, abort_134);
    asm.bind(done);
    // A wish the kernel may ignore: huge pages for the parts that are large enough.
    mov_r_imm(asm, RDI, i64::from(HEAP), false);
    mov_r_rm(asm, RSI, Rm::R(RBX));
    mov_r_imm(asm, RDX, 14, false); // MADV_HUGEPAGE
    mov_r_imm(asm, RAX, 28, false); // madvise
    asm.bytes(&[0x0F, 0x05]); // syscall
    mov_r_imm(asm, RDI, i64::from(HEAP), false);
    mov_r_imm(asm, RSI, INITIAL_MEMORY, false);
    mov_r_imm(asm, RDX, 3, false); // PROT_READ | PROT_WRITE
    mov_r_imm(asm, RAX, 10, false); // mprotect
    asm.bytes(&[0x0F, 0x05]); // syscall
    enc(asm, true, false, &[0x85], RAX, Rm::R(RAX)); // test rax, rax
    asm.jcc(CC_NE, abort_134);
    mov_rm_r(asm, RESERVED, RBX);
    for (place, v) in [(COMMITTED, initial), (SIZE, initial), (SIZE_7, initial - 7)] {
        enc(asm, true, false, &[0xC7], 0, place);
        asm.bytes(&v.to_le_bytes());
    }
}

/// `grow(rdi = n) -> rax`: the old size. Clobbers only caller-saved registers.
fn emit_grow(asm: &mut Asm, abort_134: Label) {
    let (done, set_size) = (asm.label(), asm.label());
    mov_r_rm(asm, RAX, SIZE);
    enc(asm, true, false, &[0x85], RDI, Rm::R(RDI)); // test rdi, rdi
    asm.jcc(CC_E, done);
    asm.jcc(CC_S, abort_134);
    mov_r_rm(asm, RCX, RESERVED);
    enc(asm, true, false, &[SUB], RCX, Rm::R(RAX)); // room left
    enc(asm, true, false, &[CMP], RDI, Rm::R(RCX));
    asm.jcc(CC_A, abort_134);
    enc(asm, true, false, &[LEA], R8, Rm::M { base: Some(RAX), index: Some((RDI, 0)), disp: 0 }); // new size
    mov_r_rm(asm, R10, COMMITTED);
    enc(asm, true, false, &[CMP], R8, Rm::R(R10));
    asm.jcc(CC_BE, set_size);
    enc(asm, true, false, &[LEA], RSI, based(R8, x86::COMMIT_CHUNK - 1));
    alu_imm(asm, 4, Rm::R(RSI), -x86::COMMIT_CHUNK); // and rsi, -CHUNK
    mov_r_rm(asm, R9, Rm::R(RSI)); // new committed size
    enc(asm, true, false, &[SUB], RSI, Rm::R(R10)); // length to commit
    enc(asm, true, false, &[LEA], RDI, based(R10, HEAP));
    mov_r_imm(asm, RDX, 3, false); // PROT_READ | PROT_WRITE
    mov_r_imm(asm, RAX, 10, false); // mprotect
    asm.bytes(&[0x0F, 0x05]); // syscall (preserves r8, r9)
    enc(asm, true, false, &[0x85], RAX, Rm::R(RAX));
    asm.jcc(CC_NE, abort_134);
    mov_rm_r(asm, COMMITTED, R9);
    asm.bind(set_size);
    mov_r_rm(asm, RAX, SIZE);
    mov_rm_r(asm, SIZE, R8);
    enc(asm, true, false, &[LEA], RCX, based(R8, -7));
    mov_rm_r(asm, SIZE_7, RCX);
    asm.bind(done);
    asm.bytes(&[0xC3]);
}

#[cfg(test)]
mod tests {
    use super::*;

    fn bytes(f: impl FnOnce(&mut Asm)) -> Vec<u8> {
        let mut a = Asm::default();
        f(&mut a);
        a.code
    }

    #[test]
    fn encodes_addressing_forms() {
        // mov rax, [rsp + 8]
        assert_eq!(bytes(|a| mov_r_rm(a, RAX, stack(8))), [0x48, 0x8B, 0x44, 0x24, 0x08]);
        // mov r9, [r15 + r13 * 8 + 0x100]
        assert_eq!(
            bytes(|a| mov_r_rm(a, R9, Rm::M { base: Some(R15), index: Some((R13, 3)), disp: 0x100 })),
            [0x4F, 0x8B, 0x8C, 0xEF, 0x00, 0x01, 0x00, 0x00]
        );
        // mov rax, [rcx * 4 + 0x20000000]
        assert_eq!(
            bytes(|a| mov_r_rm(a, RAX, Rm::M { base: None, index: Some((RCX, 2)), disp: 0x2000_0000 })),
            [0x48, 0x8B, 0x04, 0x8D, 0x00, 0x00, 0x00, 0x20]
        );
        // lea rcx, [rbp + 0]  (rbp needs a displacement)
        assert_eq!(bytes(|a| enc(a, true, false, &[LEA], RCX, based(RBP, 0))), [0x48, 0x8D, 0x4D, 0x00]);
        // lea rcx, [r12 + 4]  (r12 needs a SIB)
        assert_eq!(bytes(|a| enc(a, true, false, &[LEA], RCX, based(R12, 4))), [0x49, 0x8D, 0x4C, 0x24, 0x04]);
        // mov [abs 0x1FFFF000], rbx
        assert_eq!(bytes(|a| mov_rm_r(a, RESERVED, RBX)), [0x48, 0x89, 0x1C, 0x25, 0x00, 0xF0, 0xFF, 0x1F]);
        // mov byte [r15 + rsi], sil needs a REX prefix
        assert_eq!(
            bytes(|a| enc(a, false, true, &[0x88], RSI, Rm::M { base: Some(R15), index: Some((RSI, 0)), disp: 0 })),
            [0x41, 0x88, 0x34, 0x37]
        );
        // mov r10, imm: zero-extending, sign-extending and 64-bit forms
        assert_eq!(bytes(|a| mov_r_imm(a, R10, 5, false)), [0x41, 0xBA, 5, 0, 0, 0]);
        assert_eq!(bytes(|a| mov_r_imm(a, RCX, -1, false)), [0x48, 0xC7, 0xC1, 0xFF, 0xFF, 0xFF, 0xFF]);
        assert_eq!(bytes(|a| mov_r_imm(a, R8, 0, false)), [0x45, 0x31, 0xC0]);
        assert_eq!(bytes(|a| mov_r_imm(a, R8, 0, true)), [0x41, 0xB8, 0, 0, 0, 0]);
    }

    #[test]
    fn small_loops_touch_as_few_cache_lines_as_they_can() {
        for before in 0..130 {
            for size in [1, 20, 61, 62, 63, 64, 120, 126, 127, 200, 254, 300] {
                let mut body = Body { labels: 1, ..Body::default() };
                body.put(&vec![0x90; before]);
                let end = body.label();
                body.mark(Mark::Align { end });
                body.bind(0);
                body.put(&vec![0xCC; size]);
                body.jcc(0x5, 0);
                body.bind(end);
                body.put(&[0xC3]);
                let mut asm = Asm::default();
                let origin = 0x40_0100;
                body.flush(&mut asm, origin);
                let start = asm.code.iter().position(|b| *b == 0xCC).unwrap();
                let whole = asm.code.len() - 1 - start;
                assert_eq!(asm.code.last(), Some(&0xC3));
                assert_eq!((origin as usize + start) % 16, 0);
                let lines = (origin as usize + start + whole).div_ceil(64) - (origin as usize + start) / 64;
                if whole <= 256 {
                    assert_eq!(lines, whole.div_ceil(64), "{size} bytes after {before}");
                }
                // The jump back reaches the first byte of the loop.
                let jump = &asm.code[start + size..asm.code.len() - 1];
                let back = if jump.len() == 2 { i64::from(jump[1] as i8) } else { i64::from(i32::from_le_bytes(jump[2..].try_into().unwrap())) };
                assert_eq!(back, -(whole as i64));
            }
        }
    }
}
