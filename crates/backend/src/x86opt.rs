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
//! that loops are contiguous and (after `mopt::rotate`) end with their only taken branch, or
//! begin with their end where most turns stop early ([`place::turn_loops`]).
//! Of two paths in one loop the likelier one follows ([`unlikely`]). Innermost loops and the
//! targets of jump tables in loops start at a multiple of 16 bytes,
//! small loops where they touch few cache lines ([`padding`]). Jumps are two bytes
//! where the target is close.
//!
//! # Calling convention
//!
//! The first six argument slots that are integers are passed in `rdi rsi rcx r8 r9 r10`
//! (`ARG_REGS`), the first eight that are floats in `xmm0`-`xmm7`, and results are returned
//! in the same registers ([`crate::ra::Machine::places`]). The others use the stack: the caller
//! reserves, at `rsp` when it calls, the argument slots that are left, 8 bytes each, and after
//! them the result slots; the callee reads and writes them above its return address.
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
//! `brk` has nothing else there. A library is in a process that uses such addresses itself: there everything is as
//! far from its place here as the base of the segment register `gs` says, see `x86c.rs`.) Its size and the reserved and committed byte counts live
//! in a small writable segment just below. The range asks for huge pages, which the
//! kernel uses once the heap has grown past 2 MiB, until `large.rs` sees that there are none.
//!
//! With `Options::bounds_checks` each access first compares its address with the size in
//! that segment, unless the address is a constant in the initial memory or an equal check
//! dominates it (the memory never shrinks); a failed check executes `ud2`, as in
//! `x86.rs`. Without, loads and stores are plain.
//!
//! # Threads
//!
//! `Par`, `Spawn` and the operations that synchronise are calls of the routines in
//! `x86par.rs` ([`RtFn::Thread`]). Those that may let another thread run first
//! ([`Routine::synchronises`](crate::x86par::Routine::synchronises)) count as writing all memory and growing it, so no load is
//! moved across them or replaced by what was read before. A call that another thread may make
//! has no arguments in registers: they are stored in a record, and a stub for the function
//! loads them. A program without any of these has the same code as before there were threads.
//!
//! # Floating point
//!
//! Floats are in the `xmm` registers, one in the low half of each, and all of these a call may
//! destroy. The instructions are those of SSE2, which every x86-64 processor has: rounding to
//! a whole number, saturating conversion, `FMin` and `FMax` take several
//! ([`Gen::round`], [`Gen::float_to_int`], [`Gen::min_max`]). Constants are in a pool behind each
//! function's code. `ucomisd` sets the flags as for an unsigned comparison and, for a NaN, all
//! of them, so the orders are tested with "above" ([`Test`]).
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

use crate::a64twins;
use crate::check::Validated;
use crate::freq::{self, Asks};
use crate::limits::{MAX_FRAME_SLOTS, MAX_PROGRAM_BYTES};
use crate::middle::{call_sites, each_of, in_func, middle, ENOUGH};
use crate::mir::{min_max, Addr, BinOp, Cc, Cfg, Class, Cond, ConvOp, Elem, FBinOp, FUnOp, Fun, Inst, Op, RtFn, Term, WideOp, B, NONE, V};
use crate::mopt::{self, Traits};
use crate::near;
use crate::passes::{self, Compared, Passed};
use crate::ra::*;
use crate::simd::lanewise::{self, Has};
use crate::single::SingleOp;
use crate::stack::{self, Frames, Made, Native, Nested, StackUse};
use crate::state::x86 as state;
use crate::told::{self, Told};
use crate::x86::{self, Asm, Label, System};
use crate::x86par::{self, Around, Records, Threads};
use crate::x86rt::{self, Labels};
use crate::{foreign, large, slp, split, symbols, vector, x86bsd, x86c, x86mac, x86win, BackendError, Options, Vectors};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Mutex, PoisonError};
use vow_core::workers::{self, Results};
use vow_ir::Program;

pub(crate) mod lanes;
mod place;
pub(crate) mod tails;
mod upper;

const CC_AE: u8 = 0x3;
pub(crate) const CC_B: u8 = 0x2;
pub(crate) const CC_E: u8 = 0x4;
pub(crate) const CC_NE: u8 = 0x5;
const CC_BE: u8 = 0x6;
pub(crate) const CC_A: u8 = 0x7;
const CC_S: u8 = 0x8;
const CC_O: u8 = 0x0;
const CC_P: u8 = 0xA;
const CC_NP: u8 = 0xB;
const CC_L: u8 = 0xC;

/// The linear memory's address: above the largest program (`MAX_PROGRAM_BYTES` from
/// 0x40_0000), low enough for `mopt::disp_ok` displacements to fit in 31 bits with it.
pub(crate) const HEAP: i32 = 0x2000_0000;
/// Bytes of address space reserved, bytes committed, the size, and the size minus 7. These and all other words in the writable page
/// below the memory are in the table of `state.rs`; `x86rt.rs` keeps the output buffer in front of that page.
pub(crate) const RESERVED: Rm = Rm::Abs(state::RESERVED);
pub(crate) const COMMITTED: Rm = Rm::Abs(state::COMMITTED);
pub(crate) const SIZE: Rm = Rm::Abs(state::SIZE);
pub(crate) const SIZE_7: Rm = Rm::Abs(state::SIZE_7);
/// Whether the heap still asks for large pages: see `large.rs`.
const WISH: Rm = Rm::Abs(state::WISH);

/// The sign bit of a float.
const SIGN: u64 = 1 << 63;

// ---------------------------------------------------------------------------------------
// Encoding

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Rm {
    R(u8),
    /// `[base + (index << shift) + disp]`
    M {
        base: Option<u8>,
        index: Option<(u8, u8)>,
        disp: i32,
    },
    /// The same in the linear memory, in a library relative to `gs` ([`Code::gs`]).
    Heap {
        base: Option<u8>,
        index: Option<(u8, u8)>,
        disp: i32,
    },
    /// An absolute 32-bit address, in a library relative to `gs`, too.
    Abs(i32),
    /// An entry of the function's pool of constants ([`Body::constant`]).
    Pool(u32),
}

fn stack(disp: i32) -> Rm {
    Rm::M { base: Some(RSP), index: None, disp }
}

pub(crate) fn based(base: u8, disp: i32) -> Rm {
    Rm::M { base: Some(base), index: None, disp }
}

/// Where the memory and the state are.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum Reach {
    /// At the addresses that the code has for them.
    #[default]
    Fixed,
    /// As far from there as the segment register `gs` says: in a library for Linux (`x86c.rs`).
    Gs,
    /// `r15` has the real address of [`HEAP`]: on Windows, which has a page of its own at 2 GiB, and `gs` for itself.
    /// An access has room for one more register only ([`one_register`]), and no function changes `r15`.
    R15,
}

/// Code under construction: the program's `Asm`, or one function's.
pub(crate) trait Code {
    fn put(&mut self, b: &[u8]);

    /// The four bytes that say where entry `k` of the pool is, relative to what follows them.
    fn put_pool(&mut self, k: u32);

    /// The bytes of another instruction follow, from its prefix on.
    fn begins(&mut self) {}

    /// [`Body::vex`]
    fn vex(&self) -> Option<bool> {
        None
    }

    /// How instructions reach the memory and the state.
    fn reach(&self) -> Reach;

    fn gs(&self) -> bool {
        self.reach() == Reach::Gs
    }

    /// Whether they are where the system found room for them, relative to `r15` ([`Reach::R15`]).
    fn r15(&self) -> bool {
        self.reach() == Reach::R15
    }

    /// Whether this is the code of a function of the program. That has no pointers: what it reads and writes is the memory,
    /// the state, its stack and its constants.
    fn no_pointers(&self) -> bool {
        false
    }
}

impl Code for Asm {
    fn put(&mut self, b: &[u8]) {
        self.bytes(b)
    }

    fn put_pool(&mut self, _: u32) {
        unreachable!("only functions have a pool of constants")
    }

    fn reach(&self) -> Reach {
        if self.windows.is_some() {
            Reach::R15
        } else if x86c::is_library(self) {
            Reach::Gs
        } else {
            Reach::Fixed
        }
    }
}

/// The prefix for an operand, which stands in front of those that say what the registers are. `address`: the instruction
/// only computes where the operand is, which is without `gs`.
///
/// Nothing but a library would show that an access to the memory lacks it, so it is an error of the compiler in any program
/// if one in a function does not say what it is.
///
/// The operand is the one to encode: another one where the memory is relative to `r15`.
fn segment(a: &mut impl Code, rm: Rm, address: bool) -> Rm {
    if let Rm::M { base, .. } = rm {
        assert!(address || !a.no_pointers() || base == Some(RSP), "an access to the memory has to be an `Rm::Heap`: {rm:?}");
    }
    if a.gs() && matches!(rm, Rm::Heap { .. } | Rm::Abs(_)) {
        assert!(!address, "the address of {rm:?} is not that in the process");
        a.put(&[0x65]);
    }
    if !a.r15() {
        return rm;
    }
    match rm {
        Rm::Abs(at) => based(R15, at - HEAP),
        Rm::Heap { base: None, index, disp } => Rm::M { base: Some(R15), index, disp: disp - HEAP },
        Rm::Heap { base: Some(b), index: None, disp } => Rm::M { base: Some(R15), index: Some((b, 0)), disp: disp - HEAP },
        Rm::Heap { .. } => panic!("an address of two registers beside r15: {rm:?}"),
        other => other,
    }
}

/// `[rex] opcode modrm [sib] [disp]` with `reg` in the ModRM reg field. If an immediate follows a
/// constant from the pool, [`Body::imm`] writes it.
pub(crate) fn enc(a: &mut impl Code, w: bool, byte_regs: bool, opcode: &[u8], reg: u8, rm: Rm) {
    a.begins();
    let rm = segment(a, rm, opcode == [LEA]);
    let (x, b) = match rm {
        // The numbers of the registers for floats have one bit more.
        Rm::R(r) => (0, (r >> 3) & 1),
        Rm::M { base, index, .. } | Rm::Heap { base, index, .. } => (index.map_or(0, |i| i.0 >> 3), base.map_or(0, |b| b >> 3)),
        Rm::Abs(_) | Rm::Pool(_) => (0, 0),
    };
    let rex = 0x40 | (u8::from(w) << 3) | (((reg >> 3) & 1) << 2) | (x << 1) | b;
    if rex != 0x40 || byte_regs {
        a.put(&[rex]);
    }
    a.put(opcode);
    modrm(a, reg, rm);
}

/// `mov r, [r + disp]`, where `r` is a pointer. The only one that the code of a function has is that to the block of its
/// thread, and a library has no threads.
pub(crate) fn follow(a: &mut impl Code, r: u8, disp: i32) {
    assert!(!a.gs(), "a pointer in a library");
    a.put(&[0x48 | (r >> 3) << 2 | r >> 3, 0x8B]);
    modrm(a, r, based(r, disp));
}

/// `modrm [sib] [disp]`
fn modrm(a: &mut impl Code, reg: u8, rm: Rm) {
    let reg = (reg & 7) << 3;
    match rm {
        Rm::R(r) => a.put(&[0xC0 | reg | (r & 7)]),
        Rm::Abs(d) => {
            a.put(&[0x04 | reg, 0x25]);
            a.put(&d.to_le_bytes());
        }
        Rm::Pool(k) => {
            a.put(&[0x05 | reg]);
            a.put_pool(k);
        }
        Rm::M { base: None, index, disp } | Rm::Heap { base: None, index, disp } => {
            let (i, s) = index.map_or((4, 0), |(i, s)| (i & 7, s));
            a.put(&[0x04 | reg, (s << 6) | (i << 3) | 5]);
            a.put(&disp.to_le_bytes());
        }
        Rm::M { base: Some(base), index, disp } | Rm::Heap { base: Some(base), index, disp } => {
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

/// Whether `r` is a register for floats.
fn is_float(r: u8) -> bool {
    r >= XMM0
}

/// An instruction with a VEX prefix: which of the older ones it has the meaning of (0: none, 1: 66, 2: F3, 3: F2),
/// its table (1: 0F, 2: 0F 38, 3: 0F 3A) and its number there.
#[derive(Clone, Copy)]
pub(crate) struct Form(pub(crate) u8, pub(crate) u8, pub(crate) u8);

/// `vex opcode modrm`. `v`: the first of two sources, or 0 if there is one only. `wide`: 32 bytes. `w`: with
/// 64-bit integers.
#[allow(clippy::too_many_arguments)]
pub(crate) fn vex(a: &mut impl Code, wide: bool, w: bool, Form(pp, map, op): Form, reg: u8, v: u8, rm: Rm) {
    a.begins();
    let rm = segment(a, rm, false);
    let (x, b) = match rm {
        Rm::R(r) => (0, (r >> 3) & 1),
        Rm::M { base, index, .. } | Rm::Heap { base, index, .. } => (index.map_or(0, |i| i.0 >> 3), base.map_or(0, |b| b >> 3)),
        Rm::Abs(_) | Rm::Pool(_) => (0, 0),
    };
    let not = |bit: u8| (bit & 1) ^ 1;
    let last = (!v & 15) << 3 | u8::from(wide) << 2 | pp;
    if x == 0 && b == 0 && !w && map == 1 {
        a.put(&[0xC5, not(reg >> 3) << 7 | last]);
    } else {
        a.put(&[0xC4, not(reg >> 3) << 7 | not(x) << 6 | not(b) << 5 | map, u8::from(w) << 7 | last]);
    }
    a.put(&[op]);
    modrm(a, reg, rm);
}

/// `prefix [rex] 0F opcode modrm`, a float instruction. `w`: with a 64-bit integer. In code with VEX
/// prefixes it is the one of these that does the same.
fn sse(a: &mut impl Code, prefix: u8, w: bool, opcode: u8, reg: u8, rm: Rm) {
    if a.vex().is_some() {
        let pp = [0, 0x66, 0xF3, 0xF2].iter().position(|p| *p == prefix).expect("a prefix") as u8;
        let v = match (opcode, rm) {
            // A shift by a constant: `reg` is a part of its number.
            (0x71..=0x73, Rm::R(r)) => r,
            // Moves, conversions to integers, comparisons that set the flags, and what makes a whole register of another.
            (0x10 | 0x11 | 0x28 | 0x2C | 0x2E | 0x6E | 0x7E, _) => 0,
            (0x51 | 0x5A, _) if matches!(prefix, 0 | 0x66) => 0,
            _ => reg,
        };
        return vex(a, false, w, Form(pp, 1, opcode), reg, v, rm);
    }
    a.begins();
    if prefix != 0 {
        a.put(&[prefix]);
    }
    enc(a, w, false, &[0x0F, opcode], reg, rm);
}

/// The prefix of instructions on one 64-bit float.
const SD: u8 = 0xF2;
/// The same for a binary32 number.
const SS: u8 = 0xF3;
/// The same for two 64-bit floats.
const PD: u8 = 0x66;
const UCOMISD: (u8, u8) = (0x66, 0x2E);
const UNPCKLPD: u8 = 0x14;
const ANDPS: u8 = 0x54;
const ORPS: u8 = 0x56;
const XORPS: u8 = 0x57;

/// `mov r, rm` for registers of both kinds: the bits as they are.
pub(crate) fn mov_r_rm(a: &mut impl Code, r: u8, rm: Rm) {
    match (is_float(r), rm) {
        _ if rm == Rm::R(r) => {}
        // All of what is in it, whatever that is.
        (true, Rm::R(s)) if is_float(s) && a.vex() == Some(true) => vex(a, true, false, Form(0, 1, 0x28), r, 0, rm),
        (true, Rm::R(s)) if is_float(s) => sse(a, 0, false, 0x28, r, rm), // movaps
        (true, Rm::R(_)) => sse(a, 0x66, true, 0x6E, r, rm),              // movq xmm, r64
        (true, _) => sse(a, SD, false, 0x10, r, rm),                      // movsd
        (false, Rm::R(s)) if is_float(s) => sse(a, 0x66, true, 0x7E, s, Rm::R(r)), // movq r64, xmm
        _ => enc(a, true, false, &[0x8B], r, rm),
    }
}

/// `mov rm, r`
pub(crate) fn mov_rm_r(a: &mut impl Code, rm: Rm, r: u8) {
    match rm {
        Rm::R(d) => mov_r_rm(a, d, Rm::R(r)),
        _ if is_float(r) => sse(a, SD, false, 0x11, r, rm),
        _ => enc(a, true, false, &[0x89], r, rm),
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
pub(crate) const SUB: u8 = 0x2B;
pub(crate) const CMP: u8 = 0x3B;
pub(crate) const LEA: u8 = 0x8D;

/// Where a jump inside a function goes.
#[derive(Clone, Copy)]
pub(crate) enum Mark {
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
    /// Where a jump table is, relative to the end of these four bytes: for a library, whose code may be anywhere.
    TableAt(u32),
    /// Where an entry of the pool is, relative to the end of the instruction, which has so many
    /// bytes more after these four.
    Pool(u32, u8),
    /// On Windows, which wants to know where it can find the return address: from here on it is as before the prologue,
    /// as the prologue that starts here leaves it, or as it is behind that.
    Stack(Stack),
}

/// [`Mark::Stack`]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Stack {
    Bare,
    Prologue,
    Framed,
}

/// One function's code: bytes, and between them the jumps, whose encoding depends on
/// their distance.
#[derive(Default)]
pub(crate) struct Body {
    code: Vec<u8>,
    marks: Vec<(usize, Mark)>,
    /// The targets of each jump table.
    tables: Vec<Vec<u32>>,
    labels: u32,
    /// The constants the code reads, of 8, 16 or 32 bytes: the first ones of each.
    pool: Vec<([u64; 4], usize)>,
    /// All instructions on the registers for floats have a VEX prefix, for a processor with AVX2.
    /// `Some(true)`: some of these registers may hold 32 bytes here (`x86opt/lanes.rs`), so copies are of all of them.
    vex: Option<bool>,
    /// [`Code::reach`]
    pub(crate) reach: Reach,
    /// Its registers may hold pointers, as those of a vector loop do where the memory is relative to `r15`.
    pub(crate) pointers: bool,
    /// Where the last instruction begins, for a mistake on purpose.
    #[cfg(debug_assertions)]
    last: usize,
    /// Where each instruction begins in the code of one of the graph, for the same. `None`: this is no such code.
    #[cfg(debug_assertions)]
    begun: Option<Vec<usize>>,
    /// The instructions of the prologue, by where each one ends in it, for [`Mark::Stack`].
    steps: Vec<(u8, x86win::Step)>,
}

impl Code for Body {
    fn put(&mut self, b: &[u8]) {
        // As in `Asm::bytes`: only Windows has this reach.
        assert!(self.reach != Reach::R15 || b != [0x0F, 0x05], "a `syscall` in a program for Windows");
        self.code.extend_from_slice(b);
    }

    fn put_pool(&mut self, k: u32) {
        self.mark(Mark::Pool(k, 0));
    }

    #[cfg(debug_assertions)]
    fn begins(&mut self) {
        // Not again behind a prefix.
        if !matches!(self.code[self.last.min(self.code.len())..], [0x66 | 0xF2 | 0xF3]) {
            self.last = self.code.len();
            let last = self.last;
            self.begun.iter_mut().for_each(|all| all.push(last));
        }
    }

    fn vex(&self) -> Option<bool> {
        self.vex
    }

    fn reach(&self) -> Reach {
        self.reach
    }

    fn no_pointers(&self) -> bool {
        !self.pointers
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
        Mark::Pool(..) | Mark::TableAt(_) => 4,
        Mark::Jump { cc: Some(_), .. } | Mark::Far { .. } => 6,
        Mark::Here(_) | Mark::Stack(_) => 0,
        Mark::Align { .. } => padding(here, size),
        Mark::Table { index, .. } => 7 + u64::from(*index >= 8),
    }
}

impl Body {
    /// The immediate byte at the end of an instruction whose operand may be in the pool.
    fn imm(&mut self, k: u8) {
        if let Some((at, Mark::Pool(_, after))) = self.marks.last_mut() {
            if *at == self.code.len() {
                *after += 1;
            }
        }
        self.code.push(k);
    }

    pub(crate) fn label(&mut self) -> u32 {
        self.labels += 1;
        self.labels - 1
    }

    pub(crate) fn mark(&mut self, m: Mark) {
        self.marks.push((self.code.len(), m));
    }

    /// The place of a float in the pool.
    fn constant(&mut self, bits: u64) -> Rm {
        self.pooled([bits, 0, 0, 0], 8)
    }

    /// The place of 16 bytes that hold `bits` twice, for the operations on whole registers.
    fn mask(&mut self, bits: u64) -> Rm {
        self.pooled([bits, bits, 0, 0], 16)
    }

    /// The place of the first `bytes` of `bits`; the rest is 0.
    pub(crate) fn pooled(&mut self, bits: [u64; 4], bytes: usize) -> Rm {
        let entry = (bits, bytes);
        let k = self.pool.iter().position(|e| *e == entry).unwrap_or_else(|| {
            self.pool.push(entry);
            self.pool.len() - 1
        });
        Rm::Pool(k as u32)
    }

    pub(crate) fn jmp(&mut self, to: u32) {
        self.mark(Mark::Jump { cc: None, to });
    }

    pub(crate) fn jcc(&mut self, cc: u8, to: u32) {
        #[cfg(debug_assertions)]
        if self.begun.is_some() && crate::faults::here(crate::faults::Fault::Jump) {
            return;
        }
        self.mark(Mark::Jump { cc: Some(cc), to });
    }

    pub(crate) fn bind(&mut self, l: u32) {
        self.mark(Mark::Here(l));
    }

    /// Appends the function to `asm`, whose first byte is at address `origin`, with every
    /// jump in its shortest form.
    /// Returns the address of each mark.
    pub(crate) fn flush(self, asm: &mut Asm, origin: u64) -> Vec<u64> {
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
        // Behind them the constants, the wide ones first.
        let mut pool_at = vec![0; self.pool.len()];
        for size in [32, 16, 8] {
            if self.pool.iter().any(|e| e.1 == size) {
                table += table.wrapping_neg() % size as u64;
            }
            for (at, _) in pool_at.iter_mut().zip(&self.pool).filter(|(_, e)| e.1 == size) {
                *at = table;
                table += size as u64;
            }
        }
        let mut done = 0;
        // Where the stack last changed.
        let mut since = (asm.code.len(), Stack::Bare);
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
                Mark::Stack(s) => {
                    x86win::region(asm, since, &self.steps);
                    since = (asm.code.len(), s);
                }
                Mark::Call { to, tail: false } => asm.call(to),
                Mark::Call { to, tail: true } => asm.jmp(to),
                Mark::Far { cc, to } => asm.jcc(cc, to),
                Mark::Align { .. } => pad(asm, padding(here, sizes[i]) as usize),
                Mark::Table { index, table } => {
                    assert!(self.reach == Reach::Fixed, "the address of a table in code that may be anywhere");
                    let to = table_at[table as usize] as i32;
                    let by = if planted!(Entry) { 2 } else { 3 };
                    enc(asm, false, false, &[0xFF], 4, Rm::M { base: None, index: Some((index, by)), disp: to });
                }
                Mark::TableAt(k) => asm.bytes(&(table_at[k as usize].wrapping_sub(here + 4) as i32).to_le_bytes()),
                Mark::Pool(k, after) => asm.bytes(&(pool_at[k as usize].wrapping_sub(here + 4 + u64::from(after)) as i32).to_le_bytes()),
            }
        }
        asm.bytes(&self.code[done..]);
        x86win::region(asm, since, &self.steps);
        let fill = |asm: &mut Asm, to: u64| {
            while !(origin + asm.code.len() as u64).is_multiple_of(to) {
                asm.bytes(&[0xCC]);
            }
        };
        if !self.tables.is_empty() {
            fill(asm, 8);
            for (table, base) in self.tables.iter().zip(&table_at) {
                // In code that may be anywhere an entry is how far its target is from the table.
                let base = if self.reach == Reach::Fixed { 0 } else { *base };
                table.iter().for_each(|t| asm.bytes(&at[*t as usize].wrapping_sub(base).to_le_bytes()));
            }
        }
        for size in [32, 16, 8] {
            let entries = || self.pool.iter().zip(&pool_at).filter(|(e, _)| e.1 == size);
            if entries().next().is_some() {
                fill(asm, size as u64);
            }
            for ((bits, _), at) in entries() {
                debug_assert_eq!(*at, origin + asm.code.len() as u64);
                bits[..size / 8].iter().for_each(|b| asm.bytes(&b.to_le_bytes()));
            }
        }
        at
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
    /// A float by its bits.
    F(u64),
    /// This word of the secret. Never a destination.
    Secret(u8),
    /// Two words from `[rsp + disp]` on. They are never part of an `M`.
    W(i32),
    /// Four of them.
    Q(i32),
    /// Two words that are constants. Never a destination.
    P(u64, u64),
}

impl Src {
    fn rm(self) -> Rm {
        match self {
            Src::R(r) => Rm::R(r),
            Src::M(d) | Src::W(d) | Src::Q(d) => stack(d),
            Src::Secret(k) => x86rt::secret(k),
            Src::I(_) | Src::F(_) | Src::P(..) => unreachable!("a constant has no address"),
        }
    }
}

/// What to test after a comparison: x86 conditions.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Test {
    One(u8),
    /// Either holds.
    Either(u8, u8),
    Both(u8, u8),
}

/// Code for the unlikely values of a conversion or a rounding, away from the likely path.
struct Far {
    from: u32,
    back: u32,
    dst: u8,
    x: u8,
    /// `FToI64` of a NaN or a number out of range. Otherwise a rounding that leaves the value
    /// as it is.
    to_int: bool,
}

#[derive(Clone, Copy)]
struct Runtime {
    /// Output and the outside world.
    io: Labels,
    /// Whether output may be held back, or C has something to do at the end: the program ends through `quit`.
    prints: bool,
    /// Whether the program is for macOS.
    mac: bool,
    /// Where its memory is. If that is not fixed, neither is its code, and its stack is touched before it is used:
    /// a library, or a program for Windows.
    reach: Reach,
    grow: Label,
    fill: Label,
    fault: Label,
    /// Ends the program for lack of memory; only where memory is used.
    no_memory: Option<Label>,
    /// Ends the program with the message at `rdi`: a sum did not fit.
    overflow: Label,
    /// Only in a program with threads.
    threads: Option<Threads>,
}

const VZEROUPPER: &[u8] = &[0xC5, 0xF8, 0x77];

struct Gen<'a> {
    a: Body,
    f: &'a Fun,
    alloc: Alloc,
    func_labels: &'a [Label],
    kernels: &'a vector::x86::Kernels,
    rt: Runtime,
    /// Slots of the outgoing area at `rsp`; the spill slots follow.
    out: u32,
    /// Callee-saved registers to restore, in push order.
    saved: Vec<u8>,
    /// Next entry of `alloc.brief`.
    brief: usize,
    /// The next entry of `alloc.saves`.
    saves: usize,
    /// Registers of spilled operands of the current instruction.
    now: Vec<Brief>,
    /// The label of each block, after skipping blocks that only jump on.
    label: Vec<u32>,
    /// Where the prologue goes if not to the start.
    prologue_at: B,
    /// Blocks before the prologue: they return without an epilogue.
    bare: Vec<bool>,
    /// Where the upper halves of the registers for floats are cleared, in a function that uses them.
    upper: upper::Upper,
    /// The block whose code is being made.
    at: B,
    /// Registers moves may borrow when they hold nothing.
    scratch: Set,
    /// The comparison (`test` and the operands of a [`Cond`]) the flags come from.
    flags: Option<(bool, Op, Op)>,
    /// What goes behind the last block.
    far: Vec<Far>,
    /// For the validator, if it is asked.
    told: Option<Told<u32>>,
    /// Then also where the register that `Term::Exit` needs is loaded.
    loaded: Option<u32>,
    /// Where sums that do not fit go, and their messages; behind that.
    stopping: Vec<(u32, i64)>,
}

type Move = (Src, Src);

fn told_place(s: Src) -> vow_validate::Place {
    use vow_validate::Place;
    match s {
        Src::R(r) => Place::Reg(r),
        Src::M(at) | Src::W(at) | Src::Q(at) => Place::Stack(at.into()),
        Src::I(k) => Place::Const([k as u64, 0]),
        Src::F(k) => Place::Const([k, 0]),
        Src::P(x, y) => Place::Const([x, y]),
        Src::Secret(k) => Place::Secret(k),
    }
}
/// The bytes behind the end of the stack that code uses without a call.
const BEHIND: i32 = 128;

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
            Op::F(x) => Src::F(x),
            Op::V(v) => self.place(self.alloc.loc[v as usize], self.f.class(v)),
        }
    }

    fn place(&self, l: Loc, class: Class) -> Src {
        match l {
            Loc::R(r) => Src::R(r),
            Loc::S(s) if class == Class::Pair => Src::W(self.slot(s)),
            Loc::S(s) if class == Class::Quad => Src::Q(self.slot(s)),
            Loc::S(s) => Src::M(self.slot(s)),
            Loc::K(k) => Src::I(k),
            Loc::F(x) => Src::F(x),
            Loc::Secret(k) => Src::Secret(k),
            Loc::P(x, y) => Src::P(x, y),
            // Only for a vreg nothing reads; its value does not matter.
            Loc::None => Src::I(0),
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
            Rm::M { base, index, disp } => Rm::Heap { base, index, disp: disp + HEAP },
            other => other,
        }
    }

    /// A float operand as an instruction takes it.
    fn frm(&mut self, s: Src) -> Rm {
        match s {
            Src::F(bits) => self.a.constant(bits),
            Src::I(k) => self.a.constant(k as u64),
            Src::P(x, y) => self.a.pooled([x, y, 0, 0], 16),
            other => other.rm(),
        }
    }

    /// `mov r, src`
    fn load(&mut self, r: u8, src: Src, keep_flags: bool) {
        match src {
            Src::F(0) | Src::I(0) if is_float(r) => sse(&mut self.a, 0, false, XORPS, r, Rm::R(r)),
            Src::F(k) if is_float(r) => {
                let m = self.a.constant(k);
                mov_r_rm(&mut self.a, r, m);
            }
            // What defines a result that nothing reads may be anything.
            Src::I(k) if is_float(r) => self.load(r, Src::F(k as u64), keep_flags),
            Src::F(k) => mov_r_imm(&mut self.a, r, k as i64, keep_flags),
            Src::I(v) => mov_r_imm(&mut self.a, r, v, keep_flags),
            Src::P(0, 0) => sse(&mut self.a, 0, false, XORPS, r, Rm::R(r)),
            Src::Q(d) => vex(&mut self.a, true, false, Form(0, 1, 0x10), r, 0, stack(d)), // vmovups
            Src::W(_) | Src::P(..) => {
                let m = self.frm(src);
                sse(&mut self.a, 0, false, 0x10, r, m); // movups
            }
            #[cfg(debug_assertions)]
            Src::M(d) if crate::faults::here(crate::faults::Fault::Load) => mov_r_rm(&mut self.a, r, stack(d + 8)),
            other => mov_r_rm(&mut self.a, r, other.rm()),
        }
    }

    /// `mov dst, src` for any two places; `free` are registers it may overwrite.
    fn mov(&mut self, dst: Src, src: Src, free: Set) {
        match (dst, src) {
            _ if dst == src => {}
            (Src::R(r), s) => self.load(r, s, false),
            (Src::W(d), Src::R(s)) => sse(&mut self.a, 0, false, 0x11, s, stack(d)), // movups
            (Src::W(d), Src::W(e)) => {
                self.mov(Src::M(d), Src::M(e), free);
                self.mov(Src::M(d + 8), Src::M(e + 8), free);
            }
            (Src::Q(d), Src::R(s)) => vex(&mut self.a, true, false, Form(0, 1, 0x11), s, 0, stack(d)), // vmovups
            (Src::Q(d), Src::Q(e)) => {
                self.mov(Src::W(d), Src::W(e), free);
                self.mov(Src::W(d + 16), Src::W(e + 16), free);
            }
            (Src::W(d), Src::P(x, y)) => {
                self.mov(Src::M(d), Src::I(x as i64), free);
                self.mov(Src::M(d + 8), Src::I(y as i64), free);
            }
            (m, Src::R(s)) => mov_rm_r(&mut self.a, m.rm(), s),
            (m, Src::F(k)) => self.mov(m, Src::I(k as i64), free),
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
            (Src::M(d), Src::M(_) | Src::Secret(_)) if free & CALLER_SAVED_INT != 0 => {
                let r = free.trailing_zeros() as u8;
                mov_r_rm(&mut self.a, r, src.rm());
                mov_rm_r(&mut self.a, stack(d), r);
            }
            (Src::M(d), Src::M(_) | Src::Secret(_)) => {
                // `push` reads its operand before it moves `rsp`, `pop` writes after.
                enc(&mut self.a, false, false, &[0xFF], 6, src.rm());
                enc(&mut self.a, false, false, &[0x8F], 0, stack(d));
            }
            (Src::I(_) | Src::F(_) | Src::Secret(_) | Src::P(..), _) => unreachable!("a constant is no destination"),
            (Src::W(_) | Src::Q(_), _) | (_, Src::W(_) | Src::Q(_) | Src::P(..)) => unreachable!("a pair and a single number"),
        }
    }

    /// Exchanges two places. Returns whether it did: only two of one kind hold what may be in the other.
    fn swap(&mut self, x: Src, y: Src) -> bool {
        match (x, y) {
            (Src::R(r), Src::R(s)) if is_float(r) && is_float(s) => {
                for (r, s) in [(r, s), (s, r), (r, s)] {
                    match self.a.vex {
                        Some(true) => vex(&mut self.a, true, false, Form(0, 1, XORPS), r, r, Rm::R(s)),
                        _ => sse(&mut self.a, 0, false, XORPS, r, Rm::R(s)),
                    }
                }
            }
            (Src::R(r), _) | (_, Src::R(r)) if is_float(r) => return false,
            (Src::R(r), other @ (Src::R(_) | Src::M(_))) | (other @ Src::M(_), Src::R(r)) => {
                enc(&mut self.a, true, false, &[0x87], r, other.rm())
            }
            (Src::W(d), Src::W(e)) => {
                self.swap(Src::M(d), Src::M(e));
                self.swap(Src::M(d + 8), Src::M(e + 8));
            }
            (Src::Q(d), Src::Q(e)) => {
                self.swap(Src::W(d), Src::W(e));
                self.swap(Src::W(d + 16), Src::W(e + 16));
            }
            (Src::M(d), Src::M(e)) => {
                enc(&mut self.a, false, false, &[0xFF], 6, stack(d));
                enc(&mut self.a, false, false, &[0xFF], 6, stack(e + 8));
                enc(&mut self.a, false, false, &[0x8F], 0, stack(d + 8));
                enc(&mut self.a, false, false, &[0x8F], 0, stack(e));
            }
            _ => return false,
        }
        true
    }

    /// Puts what is in `d` out of the way for the moves that read it. A register for floats may hold a pair, and
    /// then all of it is needed. It goes behind the end of the stack, where signals leave 128 bytes as they are
    /// and the `push` in [`Gen::mov`] uses the first 8.
    /// The stack pointer is `lowered` by so much.
    fn aside(&mut self, d: Src, pending: &mut [Move], lowered: i32, free: Set) {
        let at = lowered - 64;
        // As much of it as there may be, and of that what goes to `to`: a register may be the place of any.
        let all = self.a.vex == Some(true);
        let size = |x: Src| match x {
            Src::Q(_) => 4,
            Src::R(r) if is_float(r) => {
                if all {
                    4
                } else {
                    2
                }
            }
            Src::W(_) => 2,
            _ => 1,
        };
        let place = |n: u8| match n {
            4 => Src::Q(at),
            2 => Src::W(at),
            _ => Src::M(at),
        };
        self.mov(place(size(d)), d, free);
        for (to, x) in pending.iter_mut().filter(|(_, x)| *x == d) {
            *x = place(size(d).min(size(*to)));
        }
    }

    /// Does all of `moves` (destination, source) at once. `free` are registers that hold
    /// nothing before or after (those among the moves are left out here).
    fn moves(&mut self, moves: impl IntoIterator<Item = Move>, mut free: Set) {
        // Whether the stack pointer is lower while a value is out of the way.
        let mut lowered = false;
        let mut pending: Vec<Move> = moves.into_iter().filter(|(d, s)| d != s).collect();
        #[cfg(debug_assertions)]
        if crate::faults::moves(&mut pending) {
            return pending.into_iter().for_each(|(d, s)| self.mov(d, s, 0));
        }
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
                    // Only cycles are left: put one value in place, the other out of the way. A cycle ends
                    // before the next one begins.
                    let (d, s) = pending[0];
                    if !self.swap(d, s) {
                        if self.rt.reach == Reach::R15 && !lowered {
                            // On Windows nothing behind the end of the stack is safe.
                            lowered = true;
                            enc(&mut self.a, true, false, &[LEA], RSP, stack(-BEHIND));
                            for x in pending.iter_mut().flat_map(|(d, s)| [d, s]) {
                                if let Src::M(at) | Src::W(at) | Src::Q(at) = x {
                                    *at += BEHIND;
                                }
                            }
                            continue;
                        }
                        self.aside(d, &mut pending, if lowered { BEHIND } else { 0 }, free);
                        continue;
                    }
                    pending.remove(0);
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
        if lowered {
            enc(&mut self.a, true, false, &[LEA], RSP, stack(BEHIND));
        }
    }

    /// The jump to entry `index` of a table in code that may be loaded anywhere. It needs a register for the address.
    fn jump_anywhere(&mut self, index: u8, table: u32, free: Set) {
        let free = free & self.scratch & CALLER_SAVED_INT & !(1 << index);
        let (r, kept) = if free == 0 { (if index == RAX { RCX } else { RAX }, true) } else { (free.trailing_zeros() as u8, false) };
        if kept {
            self.a.put(&[0x50 | r]); // push r
        }
        self.a.put(&[0x48 | (r >> 3) << 2, LEA, (r & 7) << 3 | 5]); // lea r, [rip + table]
        self.a.mark(Mark::TableAt(table));
        // add r, [r + index * 8]: from the code, not from the memory.
        self.a.put(&[0x48 | (r >> 3) << 2 | (index >> 3) << 1 | r >> 3, 0x03]);
        let by = if planted!(Entry) { 2 } else { 3 };
        modrm(&mut self.a, r, Rm::M { base: Some(r), index: Some((index, by)), disp: 0 });
        if kept {
            self.a.put(&[0x48, 0x87, 0x04 | r << 3, 0x24]); // xchg r, [rsp]
            self.a.put(&[0xC3]);
        } else {
            enc(&mut self.a, false, false, &[0xFF], 4, Rm::R(r));
        }
    }

    /// Where an incoming argument is, or a result with `skip` stack slots before it goes.
    fn incoming(&self, p: Place, skip: usize) -> Src {
        match p {
            Place::Reg(r) => Src::R(r),
            Place::Stack(i) => Src::M(self.frame() + 8 + 8 * (skip as i32 + i as i32)),
        }
    }

    fn prologue(&mut self) {
        let bytes = self.slot(self.alloc.slots);
        if self.rt.reach == Reach::R15 {
            // First, so that what follows is as short as Windows wants a prologue to be.
            self.a.put(&x86c::touches(self.frame()));
            self.stands(Stack::Prologue);
        }
        let start = self.a.code.len();
        for r in self.saved.clone() {
            if r >= 8 {
                self.a.put(&[0x41]);
            }
            self.a.put(&[0x50 | (r & 7)]); // push r
            self.a.steps.push(((self.a.code.len() - start) as u8, x86win::Step::Push(r)));
        }
        if bytes > 0 {
            if self.rt.reach == Reach::Gs {
                self.a.put(&x86c::touches(bytes));
            }
            alu_imm(&mut self.a, 5, Rm::R(RSP), bytes);
            self.a.steps.push(((self.a.code.len() - start) as u8, x86win::Step::Lower(bytes)));
        }
    }

    /// How the stack is from here on ([`Mark::Stack`]).
    fn stands(&mut self, s: Stack) {
        if self.rt.reach == Reach::R15 {
            self.a.mark(Mark::Stack(s));
        }
    }

    fn epilogue(&mut self) {
        let bytes = self.slot(self.alloc.slots);
        #[cfg(debug_assertions)]
        let bytes = if bytes > 0 && crate::faults::here(crate::faults::Fault::Frame) { bytes - 8 } else { bytes };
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
    fn compare(&mut self, c: Cond) -> Result<Test, bool> {
        if let Some(b) = c.known() {
            return Err(b ^ planted!(Side));
        }
        if c.cc.float() {
            #[cfg(debug_assertions)]
            let c = crate::faults::floats(c);
            return Ok(self.compare_floats(c));
        }
        let (mut sa, mut sb, mut cc) = (self.src(c.a), self.src(c.b), c.cc);
        if let Src::I(_) = sa {
            std::mem::swap(&mut sa, &mut sb);
            cc = cc.swap();
        }
        let before = self.flags.replace((c.test, c.a, c.b));
        let same = before == self.flags || before.is_some_and(|(test, _, b)| (test, b) == (c.test, c.b)) && planted!(Stale);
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
            (_, _, Src::M(_) | Src::F(_) | Src::Secret(_) | Src::W(_) | Src::Q(_) | Src::P(..)) => {
                unreachable!("the second operand of a comparison has a register")
            }
        }
        Ok(Test::One(cc as u8))
    }

    /// `ucomisd b, a`: "above" is `a < b`, and not true for a NaN.
    fn compare_floats(&mut self, c: Cond) -> Test {
        let key = Some((false, c.a, c.b));
        let symmetric = matches!(c.cc, Cc::FEq | Cc::FNe) && self.flags == Some((false, c.b, c.a));
        if self.flags != key && !symmetric {
            let (x, rm) = (self.reg(c.b), self.src(c.a));
            let rm = self.frm(rm);
            sse(&mut self.a, UCOMISD.0, false, UCOMISD.1, x, rm);
            self.flags = key;
        }
        match c.cc {
            Cc::FLt => Test::One(CC_A),
            Cc::FNlt => Test::One(CC_BE),
            Cc::FLe => Test::One(CC_AE),
            Cc::FNle => Test::One(CC_B),
            // Only a NaN is not equal to itself.
            Cc::FEq if c.a == c.b => Test::One(CC_NP),
            Cc::FNe if c.a == c.b => Test::One(CC_P),
            Cc::FEq => Test::Both(CC_E, CC_NP),
            _ => Test::Either(CC_NE, CC_P),
        }
    }

    /// Jumps to `t` if the test holds and to `f` if not; `next` is the block that follows.
    fn branch(&mut self, test: Test, t: u32, f: u32, next: u32) {
        match test {
            Test::Both(x, y) => self.branch(Test::Either(x ^ 1, y ^ 1), f, t, next),
            Test::One(cc) if t == next => self.a.jcc(cc ^ 1, f),
            Test::Either(x, y) if t == next => {
                self.a.jcc(x, t);
                self.a.jcc(y ^ 1, f);
            }
            _ => {
                match test {
                    Test::One(cc) => self.a.jcc(cc, t),
                    Test::Either(x, y) | Test::Both(x, y) => {
                        self.a.jcc(x, t);
                        self.a.jcc(y, t);
                    }
                }
                if f != next {
                    self.a.jmp(f);
                }
            }
        }
    }

    /// `d = d op rm`, one instruction, for one number (`SD`) or two (`PD`). Its `Min` and `Max`
    /// give the second operand if the two are not ordered.
    /// `d = a op rm`. `rm` is not `d`, unless `a` is as well or the operands can be exchanged and `a` is `d`.
    fn fop(&mut self, op: FBinOp, d: u8, a: Src, rm: Rm, prefix: u8) {
        let opcode = match op {
            FBinOp::Add => 0x58,
            FBinOp::Mul => 0x59,
            FBinOp::Sub => 0x5C,
            FBinOp::Min => 0x5D,
            FBinOp::Div => 0x5E,
            FBinOp::Max => 0x5F,
        };
        self.three(prefix, opcode, d, a, rm);
    }

    /// `d = a op rm` for an instruction on registers for floats. With VEX prefix it is one instruction that leaves
    /// `a` where it is; without one, `a` is copied first.
    fn three(&mut self, prefix: u8, opcode: u8, d: u8, a: Src, rm: Rm) {
        match a {
            Src::R(r) if is_float(r) && self.a.vex.is_some() => {
                let pp = [0, 0x66, 0xF3, 0xF2].iter().position(|p| *p == prefix).expect("a prefix") as u8;
                vex(&mut self.a, false, false, Form(pp, 1, opcode), d, r, rm);
            }
            _ => {
                self.load(d, a, true);
                sse(&mut self.a, prefix, false, opcode, d, rm);
            }
        }
    }

    /// Of two numbers with 64 bits (`SD`) or 32 (`SS`).
    fn fbin(&mut self, op: FBinOp, d: u8, mut a: Src, mut b: Src, prefix: u8) {
        if matches!(op, FBinOp::Min | FBinOp::Max) {
            return self.min_max(op, d, a, b, prefix);
        }
        if op.commutes() && b == Src::R(d) && a != b {
            std::mem::swap(&mut a, &mut b);
        }
        let b = self.frm(b);
        self.fop(op, d, a, b, prefix);
    }

    fn single(&mut self, op: SingleOp, d: u8, a: Src, b: Src) {
        let own = Rm::R(d);
        match op {
            SingleOp::Bin(op) => self.fbin(op, d, a, b, SS),
            SingleOp::Pick(more) => {
                let b = self.frm(b);
                self.fop(if more { FBinOp::Max } else { FBinOp::Min }, d, a, b, SS);
            }
            SingleOp::Un(FUnOp::Sqrt) => {
                self.load(d, a, true);
                sse(&mut self.a, SS, false, 0x51, d, own);
            }
            SingleOp::Un(op) => {
                // The three numbers beside it mean nothing.
                let sign = SIGN >> 32;
                let (opcode, bits) = if op == FUnOp::Neg { (XORPS, sign) } else { (ANDPS, sign - 1) };
                let m = self.a.mask(bits);
                self.three(0, opcode, d, a, m);
            }
            SingleOp::Zip => {
                // `Inst::operands` asks for a register.
                self.three(0, 0x14, d, a, Rm::R(in_reg(b))); // unpcklps
            }
            SingleOp::Shorten | SingleOp::Lengthen => {
                self.load(d, a, true);
                let from = if op == SingleOp::Shorten { SD } else { SS };
                sse(&mut self.a, from, false, 0x5A, d, own); // cvtsd2ss, cvtss2sd
            }
        }
    }

    /// `FMin` and `FMax`: the instruction in both orders, which gives two different results
    /// only for zeros and NaNs. `d` is not the register of an operand.
    ///
    /// The bits of two zeros or a NaN and another value or-ed together are the smaller zero
    /// or a NaN. For the larger one: let the results be `x` and `y`. If they are the same,
    /// `x ^ y` is 0 and `(x | 0) - 0 = x`; for two zeros that is `-0 - (-0) = 0`, and with a
    /// NaN `x | (x ^ y) = x | y` is one.
    fn min_max(&mut self, op: FBinOp, d: u8, a: Src, b: Src, prefix: u8) {
        let (ra, rb) = (self.frm(a), self.frm(b));
        self.fop(op, d, a, rb, prefix);
        self.fop(op, FTEMP, b, ra, prefix);
        let (d, t) = (Rm::R(d), FTEMP);
        let Rm::R(r) = d else { unreachable!() };
        if op == FBinOp::Min {
            sse(&mut self.a, 0, false, ORPS, r, Rm::R(t));
        } else {
            sse(&mut self.a, 0, false, XORPS, t, d);
            sse(&mut self.a, 0, false, ORPS, r, Rm::R(t));
            self.fop(FBinOp::Sub, r, Src::R(r), Rm::R(t), prefix);
        }
    }

    fn fun(&mut self, op: FUnOp, d: u8, a: Src) {
        match op {
            FUnOp::Sqrt => {
                self.load(d, a, true);
                sse(&mut self.a, SD, false, 0x51, d, Rm::R(d));
            }
            FUnOp::Abs => {
                let m = self.a.mask(!SIGN);
                self.three(0, ANDPS, d, a, m);
            }
            FUnOp::Neg => {
                let m = self.a.mask(SIGN);
                self.three(0, XORPS, d, a, m);
            }
            FUnOp::Narrow => {
                self.load(d, a, true);
                sse(&mut self.a, SD, false, 0x5A, d, Rm::R(d)); // cvtsd2ss
                sse(&mut self.a, SS, false, 0x5A, d, Rm::R(d)); // cvtss2sd
            }
            _ => self.round(op, d, in_reg(a)),
        }
    }

    /// Rounding to a whole number, without the instruction that SSE4.1 has for it. `d` is not
    /// `x`. A value that has no fraction, being too large, or is a NaN stays as it is; the
    /// others go through an integer or, for `Nearest`, through a sum with 2^52, whose last
    /// place is 1. The sign of the operand is put on the result for the sake of `-0.0`.
    ///
    /// A processor with AVX2 has that instruction, which gives the same.
    fn round(&mut self, op: FUnOp, d: u8, x: u8) {
        if self.a.vex.is_some() {
            vex(&mut self.a, false, false, Form(1, 3, 0x0B), d, x, Rm::R(x)); // vroundsd
                                                                              // Without the exception for a number that was not whole; that is not looked at anyway.
            return self.a.imm(match op {
                FUnOp::Nearest => 8,
                FUnOp::Floor => 9,
                FUnOp::Ceil => 10,
                _ => 11,
            });
        }
        let (from, back) = (self.a.label(), self.a.label());
        if op == FUnOp::Nearest {
            let all = self.a.mask(!SIGN);
            sse(&mut self.a, 0, false, 0x28, d, all); // movaps
            sse(&mut self.a, 0, false, ANDPS, d, Rm::R(x));
            let limit = self.a.constant(f64::to_bits(4_503_599_627_370_496.0));
            sse(&mut self.a, UCOMISD.0, false, UCOMISD.1, d, limit);
            self.a.jcc(CC_AE, from);
            self.fop(FBinOp::Add, d, Src::R(d), limit, SD);
            self.fop(FBinOp::Sub, d, Src::R(d), limit, SD);
        } else {
            sse(&mut self.a, SD, true, 0x2C, RAX, Rm::R(x)); // cvttsd2si rax, x
            alu_imm(&mut self.a, 7, Rm::R(RAX), 1); // overflows for `i64::MIN` only
            self.a.jcc(CC_O, from);
            self.int_to_float(d, Rm::R(RAX));
            if op != FUnOp::Trunc {
                // One too many or too few: the mask of a comparison picks 1.0 or 0.0.
                let (low, high, fix) = if op == FUnOp::Floor { (x, d, FBinOp::Sub) } else { (d, x, FBinOp::Add) };
                mov_r_rm(&mut self.a, FTEMP, Rm::R(low));
                sse(&mut self.a, SD, false, 0xC2, FTEMP, Rm::R(high)); // cmpltsd
                self.a.put(&[1]);
                let one = self.a.mask(f64::to_bits(1.0));
                sse(&mut self.a, 0, false, ANDPS, FTEMP, one);
                self.fop(fix, d, Src::R(d), Rm::R(FTEMP), SD);
            }
        }
        let sign = self.a.mask(SIGN);
        sse(&mut self.a, 0, false, 0x28, FTEMP, sign); // movaps
        sse(&mut self.a, 0, false, ANDPS, FTEMP, Rm::R(x));
        sse(&mut self.a, 0, false, ORPS, d, Rm::R(FTEMP));
        self.a.bind(back);
        self.far.push(Far { from, back, dst: d, x, to_int: false });
    }

    /// Of the instructions of the machine that were written last for one of the graph one is missing, or is there twice.
    #[cfg(debug_assertions)]
    fn wrong_steps(&mut self) {
        use crate::faults::{here, Fault};
        let begun = self.a.begun.take().unwrap_or_default();
        let ends = begun.iter().skip(1).copied().chain([self.a.code.len()]);
        for (from, to) in begun.iter().copied().zip(ends).filter(|(from, to)| begun.len() > 1 && from < to) {
            if here(Fault::Missing) {
                self.a.code[from..to].fill(0x90);
                self.a.marks.retain(|(at, m)| !(from..=to).contains(at) || !matches!(m, Mark::Pool(..)));
            }
        }
        // A label is no part of an instruction.
        let marked = |from| self.a.marks.iter().rev().take_while(|(at, _)| *at >= from).any(|(_, m)| !matches!(m, Mark::Here(_)));
        if let Some(from) = begun.last().filter(|from| !marked(**from)) {
            if *from < self.a.code.len() && here(Fault::Twice) {
                self.a.code.extend_from_within(*from..);
            }
        }
    }

    /// `cvtsi2sd d, rm`, which leaves the upper half of `d` alone; the zero makes it
    /// independent of what `d` held.
    fn int_to_float(&mut self, d: u8, rm: Rm) {
        sse(&mut self.a, 0, false, XORPS, d, Rm::R(d));
        sse(&mut self.a, SD, true, 0x2A, d, rm);
    }

    /// `FToI64`. The instruction gives `i64::MIN` for everything out of range.
    fn float_to_int(&mut self, d: u8, x: u8) {
        let (from, back) = (self.a.label(), self.a.label());
        sse(&mut self.a, SD, true, 0x2C, d, Rm::R(x)); // cvttsd2si
        alu_imm(&mut self.a, 7, Rm::R(d), 1);
        self.a.jcc(CC_O, from);
        self.a.bind(back);
        self.far.push(Far { from, back, dst: d, x, to_int: true });
    }

    /// The code [`Far`] describes.
    fn emit_far(&mut self) {
        #[cfg(debug_assertions)]
        (self.a.begun = Some(Vec::new()));
        for Far { from, back, dst, x, to_int } in std::mem::take(&mut self.far) {
            self.a.bind(from);
            if to_int {
                mov_r_imm(&mut self.a, dst, 0, false);
                sse(&mut self.a, UCOMISD.0, false, UCOMISD.1, x, Rm::R(x));
                self.a.jcc(CC_P, back);
                let zero = self.a.constant(0);
                sse(&mut self.a, UCOMISD.0, false, UCOMISD.1, x, zero);
                mov_r_imm(&mut self.a, dst, i64::MAX, true);
                self.a.jcc(CC_A, back);
                mov_r_imm(&mut self.a, dst, i64::MIN, true);
            } else {
                mov_r_rm(&mut self.a, dst, Rm::R(x));
            }
            self.a.jmp(back);
        }
        #[cfg(debug_assertions)]
        (self.a.begun = None);
        for (from, text) in std::mem::take(&mut self.stopping) {
            self.a.bind(from);
            mov_r_imm(&mut self.a, RDI, text, false);
            self.a.mark(Mark::Call { to: self.rt.overflow, tail: true });
        }
    }

    fn convert(&mut self, op: ConvOp, d: u8, a: Src) {
        match (op, a) {
            (ConvOp::FromInt, Src::I(k)) => self.load(d, Src::F(crate::float::from_i64(k)), true),
            (ConvOp::FromInt, a) => self.int_to_float(d, a.rm()),
            (ConvOp::ToInt, a) => self.float_to_int(d, in_reg(a)),
            (ConvOp::ToBits | ConvOp::FromBits, a) => self.load(d, a, true),
        }
    }

    /// Clears the upper halves of the registers, if something may be in them (`upper.rs`): before other code runs.
    fn clear_upper(&mut self) {
        if self.upper.used.get(self.at as usize) == Some(&true) {
            self.a.put(VZEROUPPER);
            self.whole(false);
        }
    }

    /// Whether registers hold 32 bytes from here on. If not, a copy of 32 bytes would undo the clearing: a processor may
    /// take the upper half as written although it is zero.
    fn whole(&mut self, yes: bool) {
        self.a.vex = self.a.vex.map(|_| yes);
    }

    /// A mark at this place.
    fn here(&mut self) -> u32 {
        let l = self.a.label();
        self.a.bind(l);
        l
    }

    /// `call` writes a call, whose operands and results are at these places.
    fn tell_call(&mut self, args: Vec<Src>, results: Vec<Src>, call: Mark) {
        if self.told.is_none() {
            return self.a.mark(call);
        }
        let from = self.here();
        self.a.mark(call);
        let to = self.here();
        let result = |s| if let Src::I(_) = s { vow_validate::Place::Nowhere } else { told_place(s) };
        let (args, results) = (args.into_iter().map(told_place).collect(), results.into_iter().map(result).collect());
        self.told.as_mut().expect("just looked").code(1, (from, to), args, results);
    }

    /// Where instruction `i` finds its operands, and where its results go.
    fn places(&self, i: &Inst) -> (vow_validate::List<vow_validate::Place>, vow_validate::List<vow_validate::Place>) {
        let args = told::operands(i, |o| told_place(self.src(o)));
        let result = |v| self.dst(v).map_or(vow_validate::Place::Nowhere, vow_validate::Place::Reg);
        (args, i.dst().into_iter().map(result).collect())
    }

    /// [`Gen::inst`], and what the validator has to know of it.
    fn told_inst(&mut self, i: &Inst, number: u32) {
        #[cfg(debug_assertions)]
        let changed = crate::faults::instruction(i);
        #[cfg(debug_assertions)]
        let made = changed.as_ref();
        #[cfg(not(debug_assertions))]
        let made = Some(i);
        if matches!(i, Inst::Call { .. } | Inst::Rt { .. } | Inst::Vector { .. }) {
            made.into_iter().for_each(|i| self.inst(i, number));
            return;
        }
        if told::only_moves(i) {
            self.inst(i, number);
            self.told.iter_mut().for_each(|t| t.moves(i));
            return;
        }
        if self.told.is_none() {
            return self.code_of(made, number);
        }
        let (args, results) = self.places(i);
        let from = self.here();
        self.code_of(made, number);
        let to = self.here();
        self.told.as_mut().expect("just looked").code(1, (from, to), args, results);
    }

    fn code_of(&mut self, i: Option<&Inst>, number: u32) {
        #[cfg(debug_assertions)]
        let first = self.a.code.len();
        #[cfg(debug_assertions)]
        (self.a.begun = Some(Vec::new()));
        i.into_iter().for_each(|i| self.inst(i, number));
        #[cfg(debug_assertions)]
        self.wrong_steps();
        #[cfg(debug_assertions)]
        if (first + 1..self.a.code.len()).contains(&self.a.last)
            && i.is_some_and(crate::faults::of_one_value)
            && crate::faults::here(crate::faults::Fault::Last)
        {
            let last = self.a.last;
            self.a.code[last..].fill(0x90);
            self.a.marks.retain(|(at, m)| *at < last || !matches!(m, Mark::Pool(..)));
        }
    }

    fn inst(&mut self, i: &Inst, number: u32) {
        if let Inst::Call { .. } | Inst::Rt { .. } | Inst::Vector { .. } = i {
            self.clear_upper();
        }
        match i {
            Inst::Bin { op, dst, a, b } => {
                let Some(d) = self.dst(*dst) else { return };
                self.bin(*op, d, self.src(*a), self.src(*b));
            }
            Inst::BinMem { op, dst, a, addr, text } => {
                let d = match self.dst(*dst) {
                    Some(d) => d,
                    None if text.is_none() => return,
                    None => RAX,
                };
                let m = self.heap(*addr);
                let sa = self.src(*a);
                self.load(d, sa, false);
                self.alu(*op, d, m);
                text.iter().for_each(|t| self.stops(*t));
            }
            Inst::Div { rem, dst, a, b } => {
                let Some(d) = self.dst(*dst) else { return };
                let narrow = self.f.narrow.contains(dst);
                self.div(*rem, narrow, d, self.src(*a), self.src(*b).rm());
            }
            Inst::MulHi { dst, a, k } => {
                let Some(d) = self.dst(*dst) else { return };
                let rm = self.src(*a).rm();
                mov_r_imm(&mut self.a, RAX, *k, false);
                enc(&mut self.a, true, false, &[0xF7], 5, rm); // imul rm (rdx:rax)
                mov_r_rm(&mut self.a, d, Rm::R(RDX));
            }
            Inst::MulHigh { dst, a, b } => {
                let Some(d) = self.dst(*dst) else { return };
                let rm = self.src(*b).rm();
                self.load(RAX, self.src(*a), false);
                enc(&mut self.a, true, false, &[0xF7], 4, rm); // mul rm (rdx:rax)
                mov_r_rm(&mut self.a, d, Rm::R(RDX));
            }
            Inst::DivWide { dst, high, low, by } => {
                let Some(d) = self.dst(*dst) else { return };
                let (high, low, rm) = (self.src(*high), self.src(*low), self.src(*by).rm());
                // Both move at once.
                match (high, low) {
                    (Src::R(RAX), Src::R(RDX)) => enc(&mut self.a, true, false, &[0x87], RAX, Rm::R(RDX)), // xchg rdx, rax
                    (_, Src::R(RDX)) => {
                        self.load(RAX, low, false);
                        self.load(RDX, high, false);
                    }
                    _ => {
                        self.load(RDX, high, false);
                        self.load(RAX, low, false);
                    }
                }
                enc(&mut self.a, true, false, &[0xF7], 6, rm); // div rm (rdx:rax)
                mov_r_rm(&mut self.a, d, Rm::R(RAX));
            }
            Inst::Ctz { dst, a, zero } => {
                debug_assert!(!zero, "`mopt::lower` takes the zero apart");
                let Some(d) = self.dst(*dst) else { return };
                let rm = self.src(*a).rm();
                // `tzcnt`, or on processors without it `bsf`: they differ for 0 only.
                self.a.begins();
                self.a.put(&[0xF3]);
                enc(&mut self.a, true, false, &[0x0F, 0xBC], d, rm);
            }
            Inst::Lea { dst, addr } => {
                let Some(d) = self.dst(*dst) else { return };
                let m = self.rm(*addr);
                let m = match m {
                    Rm::M { base, index, disp } if planted!(Reach) => Rm::M { base, index, disp: disp + 8 },
                    m => m,
                };
                enc(&mut self.a, true, false, &[LEA], d, m);
            }
            Inst::Set { dst, cond } => {
                let Some(d) = self.dst(*dst) else { return };
                match self.compare(*cond) {
                    Err(v) => mov_r_imm(&mut self.a, d, i64::from(v), false),
                    Ok(test) => {
                        let (Test::One(cc) | Test::Either(cc, _) | Test::Both(cc, _)) = test;
                        enc(&mut self.a, false, d >= 4, &[0x0F, 0x90 | cc], 0, Rm::R(d)); // setcc d8
                        if !planted!(Step) {
                            enc(&mut self.a, false, d >= 4, &[0x0F, if planted!(Part) { 0xB7 } else { 0xB6 }], d, Rm::R(d));
                            // movzx d32, d8
                        }
                        if test != Test::One(cc) {
                            // With a NaN the other half of the test decides.
                            let done = self.a.label();
                            self.a.jcc(CC_NP, done);
                            mov_r_imm(&mut self.a, d, i64::from(matches!(test, Test::Either(..))), true);
                            self.a.bind(done);
                        }
                    }
                }
            }
            Inst::Select { dst, cond, t, f } => {
                let Some(d) = self.dst(*dst) else { return };
                if let Some((op, a, b)) = min_max(*cond, *t, *f) {
                    let (a, b) = (self.src(a), self.src(b));
                    self.load(d, a, true);
                    let b = self.frm(b);
                    return self.fop(op, d, Src::R(d), b, SD);
                }
                let (t, f) = (self.src(*t), self.src(*f));
                match self.compare(*cond) {
                    Err(b) => self.load(d, if b { t } else { f }, false),
                    Ok(test @ (Test::Both(x, y) | Test::Either(x, y))) => {
                        // The two conditions under which the first value is replaced.
                        let (first, then, flip) = if matches!(test, Test::Either(..)) { (f, t, 0) } else { (t, f, 1) };
                        self.load(d, first, true);
                        for cc in [x ^ flip, y ^ flip] {
                            enc(&mut self.a, true, false, &[0x0F, 0x40 | cc], d, then.rm());
                        }
                    }
                    Ok(Test::One(cc)) if t == Src::R(d) => enc(&mut self.a, true, false, &[0x0F, 0x40 | (cc ^ 1)], d, f.rm()),
                    Ok(Test::One(cc)) => {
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
                if self.alloc.loc[*dst as usize] != Loc::None {
                    let free = self.alloc.free_at(4 * number + 2) & self.scratch;
                    self.mov(self.home(Op::V(*dst)), self.src(*src), free);
                }
            }
            Inst::Load { wide, dst, addr } => {
                let Some(d) = self.dst(*dst) else { return };
                let m = self.heap(*addr);
                if *wide {
                    mov_r_rm(&mut self.a, d, m);
                } else if planted!(Extend) {
                    enc(&mut self.a, true, false, &[0x0F, 0xBE], d, m); // movsx d64, byte
                } else {
                    enc(&mut self.a, false, false, &[0x0F, 0xB6], d, m); // movzx d32, byte
                }
            }
            Inst::Store { wide, addr, val } => {
                let m = self.heap(*addr);
                match (self.src(*val), *wide) {
                    (Src::I(v), true) => {
                        enc(&mut self.a, true, false, &[0xC7], if planted!(Field) { 4 } else { 0 }, m);
                        self.a.put(&(v as i32).to_le_bytes());
                    }
                    (Src::I(v), false) => {
                        enc(&mut self.a, false, false, &[0xC6], if planted!(Field) { 2 } else { 0 }, m);
                        self.a.put(&[v as u8]);
                    }
                    (s, true) => mov_rm_r(&mut self.a, m, in_reg(s)),
                    (s, false) => enc(&mut self.a, false, true, &[0x88], in_reg(s), m),
                }
            }
            Inst::LoadAs { elem, dst, addr } => {
                let m = self.heap(*addr);
                let Some(d) = self.dst(*dst) else { return };
                match elem {
                    Elem::U16 if planted!(Extend) => enc(&mut self.a, true, false, &[0x0F, 0xBF], d, m),
                    Elem::U32 if planted!(Extend) => enc(&mut self.a, true, false, &[0x63], d, m),
                    Elem::I8 if planted!(Extend) => enc(&mut self.a, false, false, &[0x0F, 0xB6], d, m),
                    Elem::I16 if planted!(Extend) => enc(&mut self.a, false, false, &[0x0F, 0xB7], d, m),
                    Elem::I32 if planted!(Extend) => enc(&mut self.a, false, false, &[0x8B], d, m),
                    Elem::U16 => enc(&mut self.a, false, false, &[0x0F, 0xB7], d, m), // movzx d32, word
                    Elem::U32 => enc(&mut self.a, false, false, &[0x8B], d, m),       // mov d32, dword
                    Elem::I8 => enc(&mut self.a, true, false, &[0x0F, 0xBE], d, m),   // movsx d64, byte
                    Elem::I16 => enc(&mut self.a, true, false, &[0x0F, 0xBF], d, m),  // movsx d64, word
                    Elem::I32 => enc(&mut self.a, true, false, &[0x63], d, m),        // movsxd d64, dword
                    Elem::F32 => {
                        sse(&mut self.a, 0, false, XORPS, d, Rm::R(d));
                        sse(&mut self.a, SS, false, 0x5A, d, m); // cvtss2sd
                    }
                    Elem::Single => sse(&mut self.a, SS, false, 0x10, d, m), // movss
                    Elem::Pair => sse(&mut self.a, 0, false, 0x10, d, m),    // movups
                    Elem::Quad => vex(&mut self.a, true, false, Form(0, 1, 0x10), d, 0, m),
                    Elem::U8 | Elem::Word | Elem::Length => unreachable!("an `Inst::Load`"),
                }
            }
            Inst::StoreAs { elem, addr, val } => {
                let m = self.heap(*addr);
                match (elem, self.src(*val)) {
                    (Elem::I16 | Elem::U16, s) => {
                        self.a.put(&[0x66]);
                        match s {
                            Src::I(v) => {
                                enc(&mut self.a, false, false, &[0xC7], 0, m);
                                self.a.put(&(v as i16).to_le_bytes());
                            }
                            s => enc(&mut self.a, false, false, &[0x89], in_reg(s), m),
                        }
                    }
                    (Elem::I32 | Elem::U32, Src::I(v)) => {
                        enc(&mut self.a, false, false, &[0xC7], 0, m);
                        self.a.put(&(v as i32).to_le_bytes());
                    }
                    (Elem::I32 | Elem::U32, s) => enc(&mut self.a, false, false, &[0x89], in_reg(s), m),
                    (Elem::Single, s) => sse(&mut self.a, SS, false, 0x11, in_reg(s), m), // movss
                    (Elem::Pair, s) => sse(&mut self.a, 0, false, 0x11, in_reg(s), m),    // movups
                    (Elem::Quad, s) => vex(&mut self.a, true, false, Form(0, 1, 0x11), in_reg(s), 0, m),
                    (Elem::F32, s) => {
                        if planted!(Step) {
                            return sse(&mut self.a, SS, false, 0x11, in_reg(s), m);
                        }
                        sse(&mut self.a, SD, false, 0x5A, FTEMP, Rm::R(in_reg(s))); // cvtsd2ss
                        sse(&mut self.a, SS, false, 0x11, FTEMP, m); // movss
                    }
                    (Elem::U8 | Elem::I8 | Elem::Word | Elem::Length, _) => unreachable!("an `Inst::Store`"),
                }
            }
            // A `mov` of an aligned word is whole, and in order with the others.
            Inst::LoadShared { dst, addr } => {
                let Some(d) = self.dst(*dst) else { return };
                let m = self.heap(*addr);
                mov_r_rm(&mut self.a, d, m);
            }
            Inst::StoreShared { addr, val } => {
                let m = self.heap(*addr);
                match self.src(*val) {
                    Src::I(v) => {
                        enc(&mut self.a, true, false, &[0xC7], 0, m);
                        self.a.put(&(v as i32).to_le_bytes());
                    }
                    s => mov_rm_r(&mut self.a, m, in_reg(s)),
                }
            }
            Inst::Update { op, addr, val, text } => {
                let m = self.heap(*addr);
                let ext = alu_number(*op);
                match self.src(*val) {
                    Src::I(k) => alu_imm(&mut self.a, ext, m, k as i32),
                    s => enc(&mut self.a, true, false, &[ext << 3 | 1], in_reg(s), m),
                }
                text.iter().for_each(|t| self.stops(*t));
            }
            Inst::Check { wide, addr } => {
                let r = self.reg(*addr);
                let end = if planted!(Word) {
                    RESERVED
                } else if *wide {
                    SIZE_7
                } else {
                    SIZE
                };
                enc(&mut self.a, true, false, &[CMP], r, end);
                let to = self.rt.fault;
                self.a.mark(Mark::Far { cc: if planted!(Limit) { CC_A } else { CC_AE }, to });
            }
            Inst::Exact { op, dst, a, b, text } if self.dst(*dst).is_some() => {
                let d = self.dst(*dst).expect("tested above");
                self.exact(*op, d, self.src(*a), self.src(*b));
                self.stops(*text);
            }
            // The test alone, also of a sum that nothing needs after all.
            Inst::Fits { op, a, b, text } | Inst::Exact { op, a, b, text, .. } => {
                let (a, b) = (self.src(*a), self.src(*b));
                match (op, b) {
                    (BinOp::Sub, Src::I(k)) => alu_imm(&mut self.a, 7, a.rm(), k as i32),
                    (BinOp::Sub, b) => enc(&mut self.a, true, false, &[CMP], in_reg(a), b.rm()),
                    _ => self.exact(*op, RAX, a, b),
                }
                self.stops(*text);
            }
            Inst::MemSize { dst } => {
                if let Some(d) = self.dst(*dst) {
                    mov_r_rm(&mut self.a, d, if planted!(Word) { RESERVED } else { SIZE });
                }
            }
            Inst::Secret { dst, word } => {
                if let Some(d) = self.dst(*dst) {
                    self.load(d, Src::Secret(*word), true);
                }
            }
            Inst::Arm { .. } => unreachable!("only made for ARM64"),
            Inst::Own { dst } => {
                if let Some(d) = self.dst(*dst) {
                    x86par::load_block(&mut self.a, self.rt.mac, d, x86par::OWN);
                }
            }
            Inst::Call { func, args, rets } => {
                let to = |p: Place, skip: usize| match p {
                    Place::Reg(r) => Src::R(r),
                    Place::Stack(i) => Src::M(8 * (skip as i32 + i as i32)),
                };
                let places = op_places(self.f, args);
                let skip = on_stack(&places);
                let moves: Vec<Move> = args.iter().zip(places).map(|(a, p)| (to(p, 0), self.home(*a))).collect();
                let given = moves.iter().map(|m| m.0).collect();
                self.moves(moves, self.alloc.free_at(4 * number));
                let results = self.needed(rets, v_places(self.f, rets).into_iter().map(|p| to(p, skip)));
                self.tell_call(given, results, Mark::Call { to: self.func_labels[*func as usize], tail: false });
                let moves: Vec<Move> = rets
                    .iter()
                    .zip(v_places(self.f, rets))
                    .filter(|(r, _)| self.alloc.loc[**r as usize] != Loc::None)
                    .map(|(r, p)| (self.home(Op::V(*r)), to(p, skip)))
                    .collect();
                self.moves(moves, self.alloc.free_at(4 * number + 2));
            }
            Inst::Vector { kernel, args, rets } => {
                let moves: Vec<Move> = args.iter().zip(VECTOR_ARGS).map(|(a, r)| (Src::R(r), self.home(*a))).collect();
                let given = moves.iter().map(|m| m.0).collect();
                self.moves(moves, self.alloc.free_at(4 * number));
                let results = self.needed(rets, vector_results(args.len(), rets.len()).map(Src::R));
                self.tell_call(given, results, Mark::Call { to: self.kernels.label(kernel), tail: false });
                let moves: Vec<Move> = rets
                    .iter()
                    .zip(vector_results(args.len(), rets.len()))
                    .filter(|(r, _)| self.alloc.loc[**r as usize] != Loc::None)
                    .map(|(r, at)| (self.home(Op::V(*r)), Src::R(at)))
                    .collect();
                self.moves(moves, self.alloc.free_at(4 * number + 2));
            }
            Inst::Rt { f, args, ret } => {
                let to = x86rt::SYS_REGS;
                #[cfg(debug_assertions)]
                let to = crate::faults::args(to, args.len());
                let moves: Vec<Move> = args.iter().zip(to).map(|(a, r)| (Src::R(r), self.home(*a))).collect();
                let given = moves.iter().map(|m| m.0).collect();
                self.moves(moves, self.alloc.free_at(4 * number));
                let to = match f {
                    RtFn::Print => self.rt.io.print_i64,
                    RtFn::Grow => self.rt.grow,
                    RtFn::PrintBytes => self.rt.io.print_bytes,
                    RtFn::Fill => self.rt.fill,
                    RtFn::Host(_) => unreachable!("validate_for rejects imports"),
                    RtFn::Fuel | RtFn::Turn => unreachable!("only made for Wasm"),
                    RtFn::Sys(op) => self.rt.io.sys(*op),
                    RtFn::Thread(r) => self.rt.threads.expect("a program with threads").label(*r),
                };
                let results = self.needed(ret.as_slice(), std::iter::once(Src::R(RAX)));
                self.tell_call(given, results, Mark::Call { to, tail: false });
                if let Some(r) = ret.filter(|r| self.alloc.loc[*r as usize] != Loc::None) {
                    self.mov(self.home(Op::V(r)), Src::R(RAX), 0);
                }
            }
            Inst::FBin { op, dst, a, b } => {
                let Some(d) = self.dst(*dst) else { return };
                self.fbin(*op, d, self.src(*a), self.src(*b), SD);
            }
            Inst::Single { op, dst, a, b } => {
                let Some(d) = self.dst(*dst) else { return };
                self.single(*op, d, self.src(*a), self.src(*b));
            }
            Inst::FBinMem { op, dst, a, addr } => {
                let Some(d) = self.dst(*dst) else { return };
                let m = self.heap(*addr);
                self.fop(*op, d, self.src(*a), m, SD);
            }
            Inst::FUn { op, dst, a } => {
                let Some(d) = self.dst(*dst) else { return };
                self.fun(*op, d, self.src(*a));
            }
            Inst::Conv { op, dst, a } => {
                let Some(d) = self.dst(*dst) else { return };
                self.convert(*op, d, self.src(*a));
            }
            Inst::FConst { dst, bits } => {
                if let Some(d) = self.dst(*dst) {
                    self.load(d, Src::F(*bits), true);
                }
            }
            Inst::Wide { op, dst, a, b } => {
                let Some(d) = self.dst(*dst) else { return };
                self.wide(*op, d, self.src(*a), self.src(*b));
            }
            Inst::Lanes { op, dst, args } => {
                let Some(d) = self.dst(*dst) else { return };
                self.lanes(*op, d, *args);
            }
        }
    }

    /// `d = op(a, b)` for pairs. Those among the operands have registers or are constants; none of
    /// these instructions touches the flags.
    fn wide(&mut self, op: WideOp, d: u8, mut a: Src, mut b: Src) {
        if op.commutes() && b == Src::R(d) && a != b {
            std::mem::swap(&mut a, &mut b);
        }
        match op {
            WideOp::Float(op @ (FBinOp::Min | FBinOp::Max)) => self.min_max(op, d, a, b, PD),
            WideOp::Float(op) => {
                let m = self.frm(b);
                self.fop(op, d, a, m, PD);
            }
            WideOp::Unary(FUnOp::Sqrt) => {
                let m = self.frm(a);
                sse(&mut self.a, PD, false, 0x51, d, m);
            }
            WideOp::Unary(op) => {
                let (opcode, m) = if op == FUnOp::Abs { (ANDPS, self.a.mask(!SIGN)) } else { (XORPS, self.a.mask(SIGN)) };
                self.three(0, opcode, d, a, m);
            }
            WideOp::Int(op) => {
                let opcode = match op {
                    BinOp::Add => 0xD4,
                    BinOp::Sub => 0xFB,
                    BinOp::And => 0xDB,
                    BinOp::Or => 0xEB,
                    BinOp::Xor => 0xEF,
                    _ => unreachable!("not made for pairs"),
                };
                let m = self.frm(b);
                self.three(0x66, opcode, d, a, m);
            }
            WideOp::Shift(op, by) => {
                self.load(d, a, true);
                let ext = if op == BinOp::Shl { 6 } else { 2 };
                sse(&mut self.a, 0x66, false, 0x73, ext, Rm::R(d)); // psllq, psrlq
                self.a.put(&[by]);
            }
            WideOp::Const(x, y) => self.load(d, Src::P(x, y), true),
            WideOp::Splat(_) => {
                self.load(d, a, true);
                sse(&mut self.a, 0x66, false, UNPCKLPD, d, Rm::R(d));
            }
            WideOp::Join(_) => {
                self.load(d, a, true);
                match b {
                    Src::R(r) if is_float(r) => sse(&mut self.a, 0x66, false, UNPCKLPD, d, b.rm()),
                    Src::R(_) => {
                        self.load(FTEMP, b, true);
                        sse(&mut self.a, 0x66, false, UNPCKLPD, d, Rm::R(FTEMP));
                    }
                    _ => {
                        let m = self.frm(b);
                        sse(&mut self.a, 0x66, false, 0x16, d, m); // movhpd
                    }
                }
            }
            WideOp::Lane(_, k) => match a {
                Src::W(at) => mov_r_rm(&mut self.a, d, stack(at + 8 * i32::from(k))),
                Src::P(x, y) => self.load(d, Src::F(if k == 0 { x } else { y }), true),
                _ if k == 0 => self.load(d, a, true),
                _ => {
                    let t = if is_float(d) { d } else { FTEMP };
                    self.load(t, a, true);
                    sse(&mut self.a, 0x66, false, 0x15, t, Rm::R(t)); // unpckhpd
                    self.load(d, Src::R(t), true);
                }
            },
            WideOp::Shuffle(x, y) => {
                self.load(d, a, true);
                let m = self.frm(b);
                sse(&mut self.a, 0x66, false, 0xC6, d, m); // shufpd
                self.a.imm(x | y << 1);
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
            BinOp::Shl | BinOp::ShrU | BinOp::ShrS | BinOp::Rotl | BinOp::Rotl32 => unreachable!("shifts are encoded apart"),
        };
        enc(&mut self.a, true, false, opcode, d, rm);
    }

    fn bin(&mut self, op: BinOp, d: u8, mut a: Src, mut b: Src) {
        if let (BinOp::Rotl32, Src::I(k)) = (op, b) {
            // `mov d32, a32` also when it is the same register: it clears the high half, which only
            // a rotation by more than 0 does by itself.
            let k = (k & 31) as u8;
            if k == 0 || a != Src::R(d) {
                enc(&mut self.a, false, false, &[0x8B], d, a.rm());
            }
            if k != 0 {
                enc(&mut self.a, false, false, &[0xC1], 0, Rm::R(d)); // rol d32, k
                self.a.put(&[k]);
            }
            return;
        }
        if op.is_shift() {
            let ext = match op {
                BinOp::Rotl => 0,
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
                    Src::M(_) | Src::F(_) | Src::Secret(_) | Src::W(_) | Src::Q(_) | Src::P(..) => {}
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
            Src::I(c) => alu_imm(&mut self.a, alu_number(op), Rm::R(d), c as i32),
            other => self.alu(op, d, other.rm()),
        }
    }

    /// `bin` in a form that says in the overflow flag whether the result is the exact one. `b` is not in `d` for `Sub`.
    fn exact(&mut self, op: BinOp, d: u8, mut a: Src, mut b: Src) {
        if op.commutes() && (matches!(a, Src::I(_)) || (b == Src::R(d) && a != b)) {
            std::mem::swap(&mut a, &mut b);
        }
        match (op, a, b) {
            (BinOp::Mul, Src::R(_) | Src::M(_), Src::I(_)) => self.bin(op, d, a, b),
            (_, a, Src::I(c)) => {
                debug_assert!(i32::try_from(c).is_ok(), "a constant for a register");
                self.load(d, a, false);
                if op == BinOp::Mul {
                    return self.bin(op, d, Src::R(d), b);
                }
                alu_imm(&mut self.a, alu_number(op), Rm::R(d), c as i32);
            }
            (_, a, b) => {
                self.load(d, a, false);
                self.alu(op, d, b.rm());
            }
        }
    }

    /// Ends the program with the message at `text` if the last instruction overflowed.
    fn stops(&mut self, text: i64) {
        #[cfg(debug_assertions)]
        let Some(text) = crate::faults::message(text) else {
            return;
        };
        let from = self.a.label();
        self.a.jcc(CC_O, from);
        self.stopping.push((from, text));
    }

    /// Division by a variable. The 64-bit instruction takes several times as long as the
    /// 32-bit one, which gives the same answer when both operands are below 2^32. `short`: they are.
    fn div(&mut self, rem: bool, short: bool, d: u8, a: Src, b: Rm) {
        if short {
            self.load(RAX, a, false);
            mov_r_imm(&mut self.a, RDX, 0, false);
            enc(&mut self.a, false, false, &[0xF7], 6, b); // div b32
            return mov_r_rm(&mut self.a, d, Rm::R(if rem { RDX } else { RAX }));
        }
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
        if !planted!(Step) {
            self.a.put(&[0x48, 0x99]); // cqo
        }
        enc(&mut self.a, true, false, &[0xF7], 7, b); // idiv b
        self.a.jmp(done);
        self.a.bind(narrow);
        // edx is zero; the upper halves of the results are cleared.
        enc(&mut self.a, false, false, &[0xF7], 6, b); // div b32
        self.a.bind(done);
        mov_r_rm(&mut self.a, d, Rm::R(if rem { RDX } else { RAX }));
    }

    /// The places of those results that something reads; the others have none ([`Loc::None`]).
    fn needed(&self, rets: &[V], places: impl Iterator<Item = Src>) -> Vec<Src> {
        rets.iter().zip(places).map(|(r, p)| if self.alloc.loc[*r as usize] == Loc::None { Src::I(0) } else { p }).collect()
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
        let mut framed = !self.bare[0];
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
            .zip(v_places(self.f, &self.f.params))
            .filter(|(p, _)| self.alloc.loc[**p as usize] != Loc::None)
            .map(|(p, at)| (self.home(Op::V(*p)), self.incoming(at, 0)))
            .collect();
        // No parameter has 32 bytes.
        self.whole(false);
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
                framed = true;
            } else if framed == self.bare[b as usize] {
                framed = !framed;
                self.stands(if framed { Stack::Framed } else { Stack::Bare });
            }
            self.at = b;
            self.told.iter_mut().for_each(|t| t.begin(b));
            let used = self.upper.used.get(b as usize) == Some(&true);
            self.whole(used);
            if self.upper.clears.get(b as usize) == Some(&true) {
                self.a.put(VZEROUPPER);
            }
            let block = &self.f.blocks[b as usize];
            let start = self.alloc.start[b as usize];
            for (i, inst) in block.insts.iter().enumerate() {
                let number = start + 1 + i as u32;
                self.begin(number);
                // Registers that a call destroys: their values are on the stack meanwhile.
                let first = self.saves;
                while let Some(Save { reg, kind, at, .. }) = self.alloc.saves.get(self.saves).copied().filter(|s| s.number == number) {
                    if let Loc::S(_) = at {
                        self.mov(self.place(at, kind), Src::R(reg), 0);
                    }
                    self.saves += 1;
                }
                self.told_inst(inst, number);
                self.whole(used);
                for s in first..self.saves {
                    let Save { reg, kind, at, .. } = self.alloc.saves[s];
                    self.load(reg, self.place(at, kind), false);
                }
                self.end();
                // Moves leave the flags alone, except for zeroing a register.
                let kept = match inst {
                    Inst::Load { .. } | Inst::Store { .. } | Inst::Lea { .. } | Inst::Secret { .. } => true,
                    Inst::LoadAs { .. } | Inst::StoreAs { .. } | Inst::LoadShared { .. } | Inst::StoreShared { .. } => true,
                    Inst::Const { val, .. } => *val != 0,
                    Inst::Copy { src, .. } => !matches!(self.src(*src), Src::I(_)),
                    Inst::Select { cond, .. } | Inst::Set { cond, .. } => cond.known().is_none(),
                    Inst::FBin { .. } | Inst::FBinMem { .. } | Inst::FConst { .. } => true,
                    Inst::FUn { op, .. } => matches!(op, FUnOp::Sqrt | FUnOp::Abs | FUnOp::Neg | FUnOp::Narrow),
                    Inst::Conv { op, .. } => *op != ConvOp::ToInt,
                    Inst::Wide { .. } | Inst::Single { .. } => true,
                    Inst::Lanes { op, .. } => lanes::keeps_flags(*op),
                    _ => false,
                };
                if !kept {
                    self.flags = None;
                }
                // These leave the flags as `test dst, dst` would.
                if let Inst::Bin { op: BinOp::And | BinOp::Or | BinOp::Xor, dst, .. } = inst {
                    self.flags = Some((false, Op::V(*dst), Op::I(0)));
                }
            }
            let number = start + 1 + block.insts.len() as u32;
            self.begin(number);
            // The label of what follows in the code; blocks that only jump on count as
            // their target.
            let next = order[k + 1..].iter().find(|n| self.label[**n as usize] == **n).copied().unwrap_or(NONE);
            self.told_term(&block.term, number, next, self.bare[b as usize]);
            if let Term::Br { .. } = block.term {
                flags[b as usize] = self.flags;
            }
            if ends[b as usize] != NONE {
                self.a.bind(ends[b as usize]);
            }
        }
        self.whole(false);
        self.emit_far();
    }

    /// [`Gen::term`], and what the validator has to know of it.
    fn told_term(&mut self, t: &Term, number: u32, next: B, bare: bool) {
        if self.told.is_none() {
            return self.term(t, number, next, bare);
        }
        let mut args = vow_validate::List::default();
        match t {
            Term::Br { .. } | Term::Switch { .. } => t.own_ops(|o, _| args.push(told_place(self.src(o)))),
            Term::Exit(Op::I(134)) if self.rt.no_memory.is_some() => args.push(told_place(Src::I(134))),
            Term::Exit(_) => args.push(told_place(Src::R(RDI))),
            _ => {}
        }
        let from = self.here();
        self.term(t, number, next, bare);
        let from = self.loaded.take().unwrap_or(from);
        let to = self.here();
        self.told.as_mut().expect("just looked").code(1, (from, to), args, Default::default());
    }

    fn term(&mut self, t: &Term, number: u32, next: B, bare: bool) {
        if let Term::Ret(_) | Term::Tail { .. } | Term::Exit(_) = t {
            self.clear_upper();
        }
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
                    Ok(test) => self.branch(test, t, f, next),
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
                if !exact && !planted!(Unbounded) {
                    alu_imm(&mut self.a, 7, Rm::R(v), to.len() as i32 - 1 + 2 * i32::from(planted!(Bound)));
                    self.a.jcc(if planted!(Signed) { CC_L ^ 1 } else { CC_AE }, to[to.len() - 1]);
                }
                let table = self.a.tables.len() as u32;
                self.a.tables.push(to);
                if self.a.reach != Reach::Fixed {
                    return self.jump_anywhere(v, table, self.alloc.free_at(4 * number));
                }
                self.a.mark(Mark::Table { index: v, table });
            }
            Term::Ret(vals) => {
                let skip = on_stack(&v_places(self.f, &self.f.params));
                let places = op_places(self.f, vals);
                let moves: Vec<Move> = vals.iter().zip(places).map(|(v, p)| (self.incoming(p, skip), self.home(*v))).collect();
                self.moves(moves, self.alloc.free_at(4 * number));
                if !bare {
                    self.epilogue();
                }
                self.a.put(&[0xC3]);
            }
            Term::Tail { func, args } => {
                // All of them are in registers (`mopt::tail_calls`).
                let moves: Vec<Move> =
                    args.iter().zip(op_places(self.f, args)).map(|(a, p)| (self.incoming(p, 0), self.home(*a))).collect();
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
                self.loaded = self.told.is_some().then(|| self.here());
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

/// A function on its way to code, and what it is for a processor with AVX2 if that is another one. Each with the block that may
/// have the prologue ([`mopt::complete`]).
struct Versions {
    number: usize,
    f: (Fun, Option<B>),
    wide: Option<(Fun, Option<B>)>,
}

/// The code of a function, which is at no address yet.
struct Compiled {
    body: Body,
    told: Option<Told<u32>>,
    /// What was compared of the passes.
    passed: Option<Passed>,
    /// The function before its passes and what they were for, if it takes something for granted of others.
    was: Mutex<Option<(Box<Fun>, Has)>>,
    /// Which blocks have code, if `told` is there.
    has_code: Vec<bool>,
    /// The registers that a call of it destroys.
    destroys: Set,
    /// What it does about memory.
    asks: Asks,
    /// The bytes of its frame without the return address.
    on_stack: u64,
    frame: Made,
    /// The numbers of the loops in vector instructions that it calls.
    loops: Vec<u32>,
}

/// Why a function has no code.
#[derive(Debug)]
enum Stopped {
    /// The validator cannot follow its passes. It may have fewer.
    Passes(BackendError),
    /// Anything else, a mistake in the code of the machine too, which would only be hidden by another try.
    Code(BackendError),
}

impl From<BackendError> for Stopped {
    fn from(e: BackendError) -> Stopped {
        Stopped::Code(e)
    }
}

/// What callers know of a function: what it does about memory, and the registers that it destroys.
fn known_of(versions: &[Compiled]) -> (Asks, Set) {
    (versions.last().map_or(Asks::Never, |c| c.asks), versions.iter().fold(0, |all, c| all | c.destroys))
}

/// The executable, or the library that `options` describe.
pub(crate) fn emit(
    program: &Program,
    validated: &Validated,
    options: &Options,
    system: System,
    nested: &Nested,
) -> Result<Native, BackendError> {
    passes::with_promises(|untold| emit_told(program, validated, options, system, nested, untold))
}

/// `untold`: [`passes::with_promises`].
fn emit_told(
    program: &Program,
    validated: &Validated,
    options: &Options,
    system: System,
    nested: &Nested,
    untold: passes::Untold,
) -> Result<Native, passes::Failed> {
    let (mac, windows, bsd) = (system.mac(), matches!(system, System::Windows(_)), matches!(system, System::FreeBsd(_)));
    let library = options.library.as_ref();
    mopt::start_checks();
    symbols::restart();
    let uses = validated.uses;
    let mut records = Records::new(program, &validated.layout);
    if mac.is_some() {
        records.handler = crate::a64rt::HANDLER_STACK as i32;
    }
    let vectors = if options.bounds_checks { Vectors::Off } else { options.vectors };
    let traits =
        Traits { pairs: vectors != Vectors::Off, told: options.validate, untold, ..Traits::x86(options.bounds_checks, ARG_REGS.len()) };
    let mut module = middle(program, validated, &records, &traits, &[program.main.0], options.workers)?;
    // On Windows a vector loop has one register less for what it is given.
    let detect = vector::run(&mut module, vector::x86_isas(vectors), vector::MAX_ARGS - usize::from(windows), options.workers)?;
    #[cfg(debug_assertions)]
    crate::faults::quiet(&mut module.effects);
    // A function with operations on vectors, or with four numbers that go the same way, has a second
    // body, for processors with AVX2; or its only one is for them.
    let only = vectors == Vectors::Avx2;
    let first = if only { Has::Avx2 } else { Has::Sse2 };
    let workers = options.workers.for_work(module.funs.iter().flatten().map(Fun::size).sum(), ENOUGH);
    let ready = each_of(&mut module, options.workers, |f, effects| {
        let mut wide = (vectors == Vectors::Auto && lanewise::any(f)).then(|| f.clone());
        let begin = |f: &mut Fun, has: Has| {
            if a64twins::run(f) {
                mopt::check(f, "twins");
            }
            mopt::begin(f, effects, &Traits { has, ..traits });
        };
        begin(f, first);
        if let Some(wide) = &mut wide {
            begin(wide, Has::Avx2);
        }
        if matches!(vectors, Vectors::Auto | Vectors::Avx2) {
            if let Some(plan) = slp::four::plan(wide.as_ref().unwrap_or(f), effects.len()) {
                let wide = if only { &mut *f } else { wide.get_or_insert_with(|| f.clone()) };
                slp::apply(wide, plan);
                mopt::check(wide, "four at a time");
            }
        }
        let complete = |f: &mut Fun, has: Has| mopt::complete(f, effects, &Traits { has, ..traits });
        let wide = wide.map(|mut f| {
            let frame = complete(&mut f, Has::Avx2);
            (f, frame)
        });
        (complete(f, first), wide)
    })?;
    let ready: Vec<Versions> = ready.into_iter().map(|(number, f, (frame, wide))| Versions { number, f: (f, frame), wide }).collect();
    let detect = detect || only || ready.iter().any(|v| v.wide.is_some());
    let mut asm = Asm::default();
    asm.anywhere = crate::library::is_lent_memory(program);
    if let System::Windows(settings) = system {
        x86win::start(&mut asm, &uses, settings, program.initial_memory(), library.is_some());
    }
    if let System::FreeBsd(settings) = system {
        x86bsd::start(&mut asm, &uses, settings);
    }
    if program.calls_c() || mac.is_some() {
        x86c::start(&mut asm, program, (false, mac.is_some()), library);
    }
    if let Some(settings) = mac {
        x86mac::start(&mut asm, &uses, settings);
    }
    let mut func_labels: Vec<Label> = program.funcs.iter().map(|_| asm.label()).collect();
    let abort_134 = asm.label();
    let threads = (uses.threads() || uses.sync).then(|| Threads::new(&mut asm));
    if let (Some(t), false) = (&threads, records.targets.is_empty()) {
        func_labels.push(t.run);
    }
    let first_stub = func_labels.len();
    func_labels.extend((0..foreign::stubs(program)).map(|_| asm.label()));
    let rt = Runtime {
        io: Labels::new(&mut asm, threads.is_some()),
        prints: uses.prints() || uses.holds() || uses.foreign || mac.is_some() || windows || bsd,
        mac: mac.is_some(),
        reach: asm.reach(),
        grow: asm.label(),
        fill: asm.label(),
        fault: asm.label(),
        no_memory: uses.memory.then_some(abort_134),
        overflow: asm.label(),
        threads,
    };
    let threads = threads.as_ref();
    let around = Around { uses: &uses, io: &rt.io, place: x86rt::Place::Fixed, fault: rt.fault, handler: true, records: &records };
    let (on_fault, end_of_handler) = (asm.label(), asm.label());
    let mut data = Vec::new();
    let segment = x86rt::segment(&uses, uses.memory || uses.crypt() || uses.secret != 0 || threads.is_some());
    let origin = if windows {
        x86win::ORIGIN
    } else if bsd {
        x86bsd::ORIGIN
    } else if asm.foreign.is_some() {
        x86c::code_address(&asm, segment.is_some())
    } else {
        x86::code_address(segment.is_some())
    };

    if library.is_some() {
        x86c::setup(&mut asm, &uses, &rt.io, uses.memory.then(|| program.initial_memory()));
    } else {
        emit_handle_faults(&mut asm, on_fault, end_of_handler, threads.is_some());
        if nested.main > 0 {
            emit_main_stack(&mut asm, nested.main);
        }
        x86rt::emit_ignore_sigpipe(&mut asm, &uses);
    }
    if uses.memory {
        if mac.is_some() {
            x86mac::memory_setup(&mut asm, x86rt::Place::Fixed, abort_134, program.initial_memory());
        } else if windows {
            x86win::memory_setup(&mut asm, x86rt::Place::Fixed, program.initial_memory());
        } else if bsd {
            x86bsd::memory_setup(&mut asm, x86rt::Place::Fixed, abort_134, program.initial_memory());
        } else {
            emit_memory_setup(&mut asm, abort_134, program.initial_memory());
        }
        data = x86::emit_data(&mut asm, program, |asm, at| address(asm, RDI, i64::from(HEAP) + at));
    }
    x86rt::emit_draw_secret(&mut asm, &uses);
    if uses.crypt() {
        crate::crypt::x86::emit_detect(&mut asm);
    }
    if detect {
        vector::x86::emit_detect(&mut asm);
    }
    if only {
        let found = asm.label();
        enc(&mut asm, false, false, &[0x80], 7, vector::x86::AVX2); // cmp byte [AVX2], 0
        asm.bytes(&[0]);
        asm.jcc(CC_NE, found);
        emit_complain(&mut asm, b"this program was built for a processor with AVX2, and this one has none\n");
        asm.bytes(&[0xBF, 0x86, 0x00, 0x00, 0x00]); // mov edi, 134
        x86rt::emit_exit(&mut asm);
        asm.bind(found);
    }
    if let Some(t) = threads {
        x86par::emit_start(&mut asm, t, &around);
    }
    if uses.foreign {
        x86c::call_start(&mut asm, threads.is_some());
    }
    if library.is_some() {
        x86c::end_of_setup(&mut asm);
    } else {
        // _start: main's result comes back in rdi, the exit status argument.
        asm.call(func_labels[program.main.0 as usize]);
        x86rt::emit_quit(&mut asm, &uses, &rt.io);
    }

    x86rt::emit_runtime(&mut asm, &uses, &rt.io, x86rt::Place::Fixed, rt.fault, threads);
    if let Some(t) = threads {
        x86par::emit_runtime(&mut asm, t, &around);
    }
    if library.is_none() {
        emit_fault_handler(&mut asm, on_fault, end_of_handler, &uses, &rt.io, threads);
    }
    if uses.memory {
        asm.bind(abort_134);
        x86rt::emit_call_flush_alone(&mut asm, &uses, &rt.io, threads);
        emit_complain(&mut asm, b"out of memory\n");
        asm.bytes(&[0xBF, 0x86, 0x00, 0x00, 0x00]); // mov edi, 134
        x86rt::emit_exit(&mut asm);
        asm.bind(rt.fault);
        x86rt::emit_call_flush(&mut asm, &uses, &rt.io, threads);
        x86rt::emit_stop(&mut asm);
    }
    if uses.stops {
        asm.bind(rt.overflow);
        x86rt::emit_overflow(&mut asm, &uses, &rt.io, x86rt::Place::Fixed, threads);
    }
    if uses.grow {
        let grow = threads.map_or(rt.grow, |t| x86par::emit_grow(&mut asm, t, &around, rt.grow));
        asm.bind(grow);
        emit_grow(&mut asm);
    }
    if uses.fill {
        asm.bind(rt.fill);
        let size = |asm: &mut Asm| mov_r_rm(asm, RAX, SIZE);
        let base = |asm: &mut Asm| {
            enc(asm, true, false, &[LEA], RDI, based(RDI, HEAP));
            x86c::moved(asm, RDI);
        };
        x86::emit_fill(&mut asm, rt.fault, size, base);
    }

    let mut kernels = vector::x86::Kernels::default();
    for v in &ready {
        [Some(&v.f), v.wide.as_ref()].into_iter().flatten().for_each(|(f, _)| {
            kernels.add(f, &mut asm);
            // If it is made once more, nothing may be missing.
            f.before.iter().for_each(|b| kernels.add(b.fun(), &mut asm));
        });
    }
    let mut frames = Frames::new(program, first_stub);
    let name = |i: usize| program.funcs.get(i).map_or("run", |f| &f.name);
    let effects = &module.effects[..];
    // Where each function is in the order, which has nearly all functions before their callers.
    let mut place = vec![usize::MAX; func_labels.len()];
    module.order.iter().enumerate().for_each(|(k, i)| place[*i] = k);
    let callees = |v: &Versions| {
        let mut all = Vec::new();
        [Some(&v.f), v.wide.as_ref()].into_iter().flatten().for_each(|(f, _)| {
            call_sites(f, |g| all.push(g as usize));
            f.before.iter().for_each(|b| call_sites(b.fun(), |g| all.push(g as usize)));
        });
        all
    };
    let callees: Vec<Vec<usize>> = ready.iter().map(callees).collect();
    let results = Results::new(ready.len(), 0, |k| callees[k].iter().map(|g| place[*g]));
    // Each is taken by the one thread that makes its code.
    let ready: Vec<Mutex<Option<Versions>>> = ready.into_iter().map(|v| Mutex::new(Some(v))).collect();
    // The registers a call to each function destroys, and what it does about memory. A function knows it of those that come before it.
    // Of others, and of itself, it takes that they destroy everything they may, so that this does not depend on who is ready first.
    // The bytes of all code so far. When they are too many nothing else is made, and that is the error, whatever else there is.
    let total = AtomicU64::new(0);
    let unknown = || (vec![Asks::Never; func_labels.len()], vec![CALLER_SAVED; func_labels.len()]);
    // One version of the function `i`, of `f`, whose passes are through, or of what it was before them. `known` is said of all functions.
    let version = |i: usize, f: Result<(Fun, Option<B>), Box<Fun>>, has: Has, known: (&[Asks], &[Set])| -> Result<Compiled, BackendError> {
        let vex = |f: &Fun| (has == Has::Avx2).then(|| (0..f.nv).any(|v| f.class(v) == Class::Quad));
        let name = options.validate.then(|| name(i));
        let around = (known.0, known.1, &frames);
        let once = |was: &Fun, fewer: u8| {
            passes::once_more(|| {
                let mut f = was.with(fewer);
                let frame = mopt::finish(&mut f, effects, &Traits { has, fewer, ..traits });
                let wide = vex(&f);
                function(f, frame, wide, options.bounds_checks, around, &func_labels, &kernels, rt, name)
            })
        };
        let (was, mut code) = match f {
            Ok((f, frame)) => {
                let (was, wide) = (passes::before(&f), vex(&f));
                (was.map(Box::new), function(f, frame, wide, options.bounds_checks, around, &func_labels, &kernels, rt, name))
            }
            Err(was) => {
                let code = once(&was, 0);
                (Some(was), code)
            }
        };
        // What cannot be followed is made with less. If that is another program, too, there is none.
        let mut why = Vec::new();
        for fewer in 1..=passes::LAST {
            let (Some(was), Err(Stopped::Passes(e))) = (&was, &code) else { break };
            why.push(passes::why(e));
            code = once(was, fewer);
            if let Ok(code) = &mut code {
                code.passed.iter_mut().for_each(|p| p.with_fewer(why.clone()));
            }
        }
        let mut code = code.map_err(|(Stopped::Passes(e) | Stopped::Code(e))| in_func(program, i, e))?;
        if code.passed.as_ref().is_some_and(Passed::was_told) {
            code.was = Mutex::new(was.map(|f| (f, has)));
        }
        Ok(code)
    };
    let make = |(asks, destroys): &mut (Vec<Asks>, Vec<Set>), k: usize, made: &Results<Result<Vec<Compiled>, BackendError>>| {
        let Versions { number: i, f, wide } = ready[k].lock().unwrap_or_else(PoisonError::into_inner).take()?;
        let versions = [Some((f, first)), wide.map(|f| (f, Has::Avx2))];
        for &g in &callees[k] {
            (asks[g], destroys[g]) = (Asks::Never, CALLER_SAVED);
            if place[g] < k {
                match made.get(place[g])? {
                    Ok(codes) => (asks[g], destroys[g]) = known_of(codes),
                    Err(e) => return Some(Err(e.clone())),
                }
            }
        }
        (asks[i], destroys[i]) = (Asks::Never, CALLER_SAVED);
        let mut codes = Vec::with_capacity(2);
        for (f, has) in versions.into_iter().flatten() {
            match version(i, Ok(f), has, (&asks[..], &destroys[..])) {
                Ok(code) => {
                    // The second version knows this of the first one, which it stands for.
                    asks[i] = code.asks;
                    codes.push(code);
                }
                Err(e) => return Some(Err(e)),
            }
        }
        let bytes = codes.iter().map(|c| c.body.code.len() as u64).sum();
        (total.fetch_add(bytes, Ordering::Relaxed) + bytes <= MAX_PROGRAM_BYTES).then_some(Ok(codes))
    };
    let made = workers::run(workers, results, unknown, make);
    let too_large = || passes::Failed::from(BackendError::limit("the optimised program exceeds the code size limit"));
    if total.into_inner() > MAX_PROGRAM_BYTES {
        return Err(too_large());
    }
    let mut made: Vec<Vec<Compiled>> = made.all().ok_or_else(crate::panicked)?.into_iter().collect::<Result<_, _>>()?;
    let compared = if options.validate {
        let passed = made.iter_mut().flatten().map(|c| c.passed.take()).collect();
        let mut again = |i: usize| {
            let k = place[i];
            let (mut asks, mut destroys) = unknown();
            for &g in callees[k].iter().filter(|g| place[**g] < k) {
                (asks[g], destroys[g]) = known_of(&made[place[g]]);
            }
            (asks[i], destroys[i]) = (Asks::Never, CALLER_SAVED);
            let mut codes = Vec::with_capacity(2);
            for old in &mut made[k] {
                let was = old.was.get_mut().unwrap_or_else(PoisonError::into_inner).take();
                let Some((mut f, has)) = was else { return Ok(None) };
                f.knows_nothing();
                let code = version(i, Err(f), has, (&asks[..], &destroys[..]))?;
                asks[i] = code.asks;
                codes.push(code);
            }
            // Its callers have been made, and keep in registers what it did not destroy.
            if known_of(&codes).1 & !known_of(&made[k]).1 != 0 {
                return Ok(None);
            }
            let passed = codes.iter_mut().map(|c| c.passed.take()).collect();
            made[k] = codes;
            Ok(Some(passed))
        };
        passes::settle(program, passed, options.workers, &mut again)?
    } else {
        Compared::NOTHING
    };
    let not_compared = compared.unknown;
    let mut told = Vec::new();
    // Of those that were known for making a function once more some may be left out.
    let mut called: Vec<u32> = Vec::new();
    for (&i, codes) in module.order.iter().zip(made) {
        let second = (codes.len() > 1).then(|| asm.label());
        for (k, code) in codes.into_iter().enumerate() {
            let here = origin + asm.code.len() as u64;
            pad(&mut asm, padding(here, 0) as usize);
            let begin = asm.code.len();
            asm.bind(second.filter(|_| k == 1).unwrap_or(func_labels[i]));
            let start = origin + asm.code.len() as u64;
            if let (Some(to), 0) = (second, k) {
                enc(&mut asm, false, false, &[0x80], 7, vector::x86::AVX2); // cmp byte [AVX2], 0
                asm.bytes(&[0]);
                if !planted!(Unasked) {
                    asm.jcc(if planted!(Unable) { CC_E } else { CC_NE }, to);
                }
            }
            let marks = code.body.flush(&mut asm, origin);
            called.extend(&code.loops);
            if let Some(t) = code.told {
                let block = |b: B| code.has_code[b as usize].then(|| marks[b as usize]);
                told.push(t.finish(i as u32, start, |l| marks[l as usize], block));
            }
            frames.join(i, code.frame);
            symbols::function(program, i, begin, asm.code.len(), code.on_stack);
        }
        if asm.code.len() as u64 > MAX_PROGRAM_BYTES {
            return Err(too_large());
        }
    }
    let loops = kernels.routines();
    frames.kernels = kernels.emit(&called, &mut asm, origin);
    if uses.foreign {
        x86c::code(&mut asm, program, &module.imports, &func_labels, first_stub, rt.io.quit);
    }
    if mac.is_some() {
        x86mac::routines(&mut asm, &uses, &records, threads.map(|t| (t, &around)));
    }
    if windows {
        x86win::routines(&mut asm, &uses, &rt.io, threads.map(|t| (t, &around)));
    }
    if bsd {
        x86bsd::routines(&mut asm);
    }
    // Functions no longer called have no code; nothing refers to them either.
    x86::emit_data_bytes(&mut asm, program, &data, origin);
    if options.validate {
        let ends = [rt.fault, rt.io.quit, abort_134];
        let gs = asm.gs();
        let counts = (options.counts, options.workers);
        let exits = [(rt.io.quit, None), (abort_134, Some(134))];
        let leaves: Vec<Label> = loops.iter().map(|l| l.0).collect();
        let label = |f| match f {
            RtFn::Print => Some(rt.io.print_i64),
            RtFn::Grow => Some(rt.grow),
            RtFn::PrintBytes => Some(rt.io.print_bytes),
            RtFn::Fill => Some(rt.fill),
            RtFn::Sys(op) => Some(rt.io.sys(op)),
            RtFn::Thread(r) => rt.threads.map(|t| t.label(r)),
            RtFn::Host(_) | RtFn::Fuel | RtFn::Turn => None,
        };
        let mut routines = told::routines(label, &x86rt::SYS_REGS, RAX);
        routines.extend(told::loops(loops));
        let stubs = told::stubs(program, &validated.layout, &X86, first_stub, &func_labels[first_stub..]);
        asm.watch = Some(Box::new(move |at, code| {
            let addresses = |all: &[Label]| all.iter().filter_map(|l| Some(origin + at(*l)?)).collect();
            told::check(
                counts,
                &vow_validate::Image {
                    arch: vow_validate::Arch::X86_64,
                    origin,
                    code,
                    functions: told,
                    ends: addresses(&ends),
                    exits: exits.into_iter().filter_map(|(l, status)| Some((origin + at(l)?, status))).collect(),
                    routines: told::placed(routines, |l| Some(origin + at(l)?)),
                    leaves: addresses(&leaves),
                    stubs: told::placed(stubs, |l| Some(origin + at(l)?)),
                    overflow: at(rt.overflow).map(|l| (origin + l, RDI)),
                    always: if windows { vec![R15] } else { Vec::new() },
                    below: if windows { 0 } else { 128 },
                    secret: if windows { (Some(R15), i64::from(x86rt::SECRET) - i64::from(HEAP)) } else { (None, x86rt::SECRET.into()) },
                    secret_words: vow_ir::SECRET_WORDS,
                    memory: if windows { (Some(R15), 0) } else { (None, HEAP.into()) },
                    gs,
                    runtime: runtime_words(mac.is_some(), windows),
                },
                compared,
            )
        }));
    }
    let need = crate::StackUse { not_compared, ..nested.need(&frames, program, routines(&asm, library.is_some())) };
    emit_thread_stack(&mut asm, &need, threads);
    if windows {
        return Ok((x86win::finish(asm, &need, library)?, need));
    }
    if bsd {
        let segment = x86bsd::segment(&asm);
        return Ok((x86bsd::executable(&asm.finish()?, segment), need));
    }
    if let Some(library) = library {
        return Ok((x86c::finish_library(asm, library)?, need));
    }
    if asm.foreign.is_some() {
        return Ok((x86c::finish(asm, segment, uses.memory, need.for_main())?, need));
    }
    let code = asm.finish()?;
    Ok((x86::elf_with_bss(&code, segment), need))
}

/// Where the validator finds the words of the runtime that code of the program reads itself, as [`SIZE`] and
/// `x86par::load_block` say it.
fn runtime_words(mac: bool, windows: bool) -> vow_validate::Runtime {
    use vow_validate::{From, Hop, Segment};
    let word = |at: i32| if windows { told::word(From::Reg(R15), (at - HEAP).into()) } else { told::word(From::Nothing, at.into()) };
    let own = i64::from(x86par::OWN);
    let last = Hop { from: From::Last, disp: own, bytes: 8, segment: None };
    let near = |segment, from, disp| Hop { from, disp, bytes: 8, segment: Some(segment) };
    vow_validate::Runtime {
        size: word(state::SIZE),
        size_7: word(state::SIZE_7),
        own: match (mac, windows) {
            (true, _) => vec![near(Segment::Gs, From::Nothing, x86mac::BLOCK.into()), last],
            (_, true) => [word(state::SLOT), vec![near(Segment::Gs, From::Last, 0), last]].concat(),
            _ => vec![near(Segment::Fs, From::Nothing, own)],
        },
        processor: word(state::AVX2).into_iter().map(|h| Hop { bytes: 1, ..h }).collect(),
    }
}

/// The edge (0 or 1) that `t` rarely takes: where two values are equal, as in the tests for
/// one character after another, or a number is negative. Equality with 0 or 1 says nothing,
/// that is how flags and variants are tested.
pub(crate) fn unlikely(t: &Term) -> Option<usize> {
    let Term::Br { cond: Cond { test: false, cc, b, .. }, .. } = t else { return None };
    match (cc, b) {
        (Cc::E | Cc::Ne, Op::I(0 | 1)) => None,
        (Cc::E, _) | (Cc::L | Cc::Le, Op::I(0)) => Some(0),
        (Cc::Ne, _) | (Cc::Ge | Cc::G, Op::I(0)) => Some(1),
        _ => None,
    }
}

/// The order of the code: reverse postorder where, of two successors, the one that leaves
/// more loops comes later, and then the one that is [`unlikely`]. The blocks marked `rare` are
/// at the end.
pub(crate) fn layout(f: &Fun, cfg: &Cfg) -> Vec<B> {
    let mut seen = vec![false; f.blocks.len()];
    let mut post = Vec::with_capacity(f.blocks.len());
    let succ = |b: B| -> Vec<B> {
        let t = &f.blocks[b as usize].term;
        let rare = unlikely(t);
        let seldom = |b: B| f.blocks[b as usize].rare;
        let mut s: Vec<(B, bool)> = t.edges().enumerate().map(|(i, e)| (e.to, rare == Some(i) || seldom(e.to) && !seldom(b))).collect();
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
    // What is there for long runs only does not stand between the blocks of the loops around it.
    let (mut order, late): (Vec<B>, Vec<B>) = post.into_iter().partition(|b| !f.blocks[*b as usize].rare);
    order.extend(late);
    order
}

/// Puts the blocks that make room in a container behind all others, so that a loop which fills one jumps over nothing.
pub(crate) fn rooms_last(order: &mut Vec<B>, rooms: &[bool]) {
    if !rooms.is_empty() {
        let (mut first, late): (Vec<B>, Vec<B>) = order.iter().partition(|b| !rooms[**b as usize]);
        first.extend(late);
        *order = first;
    }
}

#[allow(clippy::too_many_arguments)]
fn function(
    mut f: Fun,
    frame: Option<B>,
    vex: Option<bool>,
    bounds_checks: bool,
    // What is known of the functions that it calls.
    (asks, destroys, frames): (&[Asks], &[Set], &Frames),
    func_labels: &[Label],
    kernels: &vector::x86::Kernels,
    rt: Runtime,
    // For the validator, which is told something if this is there.
    name: Option<&str>,
) -> Result<Compiled, Stopped> {
    let cfg = Cfg::new(&f);
    let mut order = layout(&f, &cfg);
    let (freq, rooms) = freq::with_rooms(&f, &cfg, asks);
    rooms_last(&mut order, &rooms);
    place::turn_loops(&f, &cfg, &freq, &mut order);
    let its_asks = freq::of_function(&f, &cfg, &freq, asks);
    if rt.reach == Reach::R15 {
        one_register(&mut f);
    } else if !bounds_checks && f.before.as_ref().is_none_or(|b| !b.only_needed()) {
        near::run(&mut f, &cfg, &freq);
    }
    let f = &f;
    // `f` is not the function above once values have other names: it knows which of those are floats.
    #[cfg(debug_assertions)]
    let unnamed = crate::faults::here(crate::faults::Fault::Names).then_some(f);
    let destroyed = |f: &Fun, i: &Inst| match i {
        // Passing arguments and results writes their registers, too.
        Inst::Call { func, args, rets } => {
            // The upper halves are cleared before it.
            let halves = if vex == Some(true) { 0xFFFF << XMM0 } else { 0 };
            #[cfg(debug_assertions)]
            let f = unnamed.unwrap_or(f);
            destroys[*func as usize] | halves | registers(&op_places(f, args)) | registers(&v_places(f, rets))
        }
        Inst::Vector { args, .. } => VECTOR_ARGS[..args.len()].iter().fold(vector::x86::CLOBBERS, |m, r| m | 1 << r),
        _ => CALLER_SAVED,
    };
    let machine = if rt.reach == Reach::R15 { &X86_WITHOUT_R15 } else { &X86 };
    let passed = passes::check(f, &cfg, machine, true).map_err(Stopped::Passes)?;
    let loops = f.blocks.iter().flat_map(|b| &b.insts).filter_map(|i| match i {
        Inst::Vector { kernel, .. } => Some(kernels.number(kernel)),
        _ => None,
    });
    let loops = loops.collect();
    let told = name.map(|name| Told::new(f, &cfg, machine, name.to_owned(), true, &|k| kernels.number(k)));
    #[allow(unused_mut)]
    let (mut named, mut alloc) = split::allocate(f, &cfg, &order, &freq, frame, machine, &destroyed);
    #[cfg(debug_assertions)]
    crate::faults::allocation(&mut alloc, named.as_mut(), f.nv, machine);
    #[cfg(debug_assertions)]
    crate::faults::code(&mut named, f, false);
    let f = named.as_ref().unwrap_or(f);

    let mut out = 0usize;
    // Registers the code writes besides the allocated ones.
    let mut writes = alloc.used;
    for i in f.blocks.iter().flat_map(|b| &b.insts) {
        match i {
            Inst::Call { args, rets, .. } => {
                out = out.max(on_stack(&op_places(f, args)) + on_stack(&v_places(f, rets)));
                writes |= destroyed(f, i);
            }
            Inst::Vector { .. } => writes |= destroyed(f, i),
            Inst::Rt { .. } => writes |= CALLER_SAVED,
            // Also a sum whose result nothing reads (`ra::tested_only`).
            Inst::Fits { .. } | Inst::Exact { .. } | Inst::BinMem { text: Some(_), .. } => writes |= 1 << RAX,
            Inst::Div { .. } | Inst::DivWide { .. } | Inst::MulHi { .. } | Inst::MulHigh { .. } => writes |= 1 << RAX | 1 << RDX,
            Inst::Bin { op, .. } if op.is_shift() => writes |= 1 << RCX,
            Inst::FBin { op: FBinOp::Min | FBinOp::Max, .. } | Inst::StoreAs { elem: Elem::F32, .. } | Inst::Wide { .. } => {
                writes |= 1 << FTEMP
            }
            Inst::Lanes { op, args, .. } => writes |= lanes::clobbers(*op, args),
            Inst::Single { op, .. } if op.twice() => writes |= 1 << FTEMP,
            Inst::FUn { op, .. } if !matches!(op, FUnOp::Sqrt | FUnOp::Abs | FUnOp::Neg | FUnOp::Narrow) => writes |= 1 << FTEMP | 1 << RAX,
            _ => {}
        }
    }
    for b in &f.blocks {
        match &b.term {
            Term::Ret(vals) => writes |= registers(&op_places(f, vals)),
            Term::Tail { func, args } => writes |= destroys[*func as usize] | registers(&op_places(f, args)),
            Term::Switch { .. } if rt.reach != Reach::Fixed => writes |= CALLER_SAVED_INT,
            _ => {}
        }
    }
    // Moves from one stack slot to another borrow registers.
    let stack_params = on_stack(&v_places(f, &f.params)) > 0;
    if alloc.slots > 0 || out > 0 || stack_params {
        writes |= CALLER_SAVED_INT;
    }
    // Those that vector loops use are among the ones written here.
    let used = alloc.used | writes & !CALLER_SAVED;
    #[cfg(debug_assertions)]
    let used = used & CALLER_SAVED | crate::faults::fewer(crate::faults::Fault::Kept, used & !CALLER_SAVED);
    let saved: Vec<u8> = CALLEE_SAVED.iter().copied().filter(|r| used & (1 << r) != 0).collect();
    let slots = out as u64 + u64::from(alloc.slots) + saved.len() as u64;
    if slots > MAX_FRAME_SLOTS {
        return Err(BackendError::limit("stack frame too large for the optimising x86 backend").into());
    }
    let its_frame = frames.made(8 * slots + 8, f);

    // The prologue goes to `frame` if nothing before it needs the stack or a callee-saved
    // register.
    let mut bare = vec![false; f.blocks.len()];
    if let Some(at) = frame.filter(|_| !stack_params) {
        let saved_mask = saved.iter().fold(0, |m: Set, r| m | 1 << r);
        let plain = |v: V| match alloc.loc[v as usize] {
            Loc::R(r) => saved_mask & (1 << r) == 0,
            Loc::S(_) => false,
            Loc::None | Loc::K(_) | Loc::F(_) | Loc::Secret(_) | Loc::P(..) => true,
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
                ok &= !matches!(i, Inst::Vector { .. }) || saved_mask & destroyed(f, i) == 0;
            });
            block.term.uses(|v| ok &= plain(v));
            ok &= !matches!(&block.term, Term::Ret(vals) if on_stack(&op_places(f, vals)) > 0);
        }
        if ok {
            outside.iter().for_each(|b| bare[*b as usize] = true);
        }
    }

    // A block without instructions whose jump needs no moves is never entered: its
    // predecessors go to where it goes.
    let mut gen = Gen {
        a: Body { labels: f.blocks.len() as u32, vex, reach: rt.reach, ..Body::default() },
        f,
        alloc,
        func_labels,
        kernels,
        rt,
        out: out as u32,
        saved,
        brief: 0,
        saves: 0,
        now: Vec::new(),
        label: (0..f.blocks.len() as B).collect(),
        prologue_at: frame.unwrap_or(NONE),
        bare,
        upper: upper::Upper::default(),
        at: 0,
        scratch: CALLER_SAVED,
        flags: None,
        far: Vec::new(),
        told,
        loaded: None,
        stopping: Vec::new(),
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
    if vex == Some(true) {
        gen.upper = upper::find(f, &cfg, &gen.label);
    }
    let real = |gen: &Gen, b: B| gen.label[b as usize] == b;
    for (lp, _) in cfg.loops.iter().zip(&innermost).filter(|(lp, inner)| **inner && real(&gen, lp.header)) {
        let blocks = || lp.blocks.iter().copied().filter(|b| real(&gen, *b));
        if let Some(first) = blocks().min_by_key(|b| place[*b as usize]) {
            aligned[first as usize] = blocks().max_by_key(|b| place[*b as usize]);
        }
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
    let has_code = told::with_code(&order, &gen.label);
    let destroys = writes & CALLER_SAVED;
    #[cfg(debug_assertions)]
    let destroys = crate::faults::fewer(crate::faults::Fault::Destroyed, destroys);
    Ok(Compiled {
        body: gen.a,
        told: gen.told,
        passed,
        was: Mutex::default(),
        has_code,
        destroys,
        asks: its_asks,
        on_stack: 8 * slots,
        frame: its_frame,
        loops,
    })
}

/// For [`Reach::R15`]: no access to the memory has an address of two registers. A sum that several
/// accesses of a block have is computed once.
fn one_register(f: &mut Fun) {
    for b in 0..f.blocks.len() {
        let insts = std::mem::take(&mut f.blocks[b].insts);
        let mut out = Vec::with_capacity(insts.len());
        let mut sums: Vec<((Op, Op, u8), V)> = Vec::new();
        for mut i in insts {
            if let Some(a) = near::access(&mut i).filter(|a| a.base != Op::I(0) && a.index != Op::I(0)) {
                let key = (a.base, a.index, a.shift);
                let sum = match sums.iter().find(|(k, _)| *k == key) {
                    Some((_, v)) => *v,
                    None => {
                        let dst = f.fresh();
                        out.push(Inst::Lea { dst, addr: Addr { disp: 0, ..*a } });
                        sums.push((key, dst));
                        dst
                    }
                };
                *a = Addr { base: Op::V(sum), index: Op::I(0), shift: 0, disp: a.disp };
            }
            out.push(i);
        }
        f.blocks[b].insts = out;
    }
    mopt::check(f, "one register");
}

// ---------------------------------------------------------------------------------------
// Runtime

/// The bytes at the top of the stack that the signal handler runs on. What the kernel saves
/// there takes up to 11 KiB on processors with the largest registers.
pub(crate) const HANDLER_STACK: i32 = 16 << 10;

/// How far from the stack pointer an access is taken to be one to the stack.
const NEAR_STACK: i32 = 64 << 10;

/// Has the kernel call `handler` on the first `SIGSEGV`, and `end` when that returns. The
/// handler needs a stack of its own, as the usual reason is that the stack is full.
///
/// With `threads`, `SIGSEGV` stays handled until the handler ends: a second thread may be about to
/// have the same fault, and must not end the program before the first has said why.
pub(crate) fn emit_handle_faults(asm: &mut Asm, handler: Label, end: Label, threads: bool) {
    if asm.windows.is_some() {
        return; // `x86win.rs` has done it.
    }
    if x86mac::is_mac(asm) {
        return x86mac::handle_faults(asm, handler, threads);
    }
    if asm.bsd.is_some() {
        return x86bsd::handle_faults(asm, handler, threads);
    }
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
    mov_r_imm(asm, RAX, if threads { 0x0C00_0004 } else { 0x8C00_0004 }, false);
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

/// What the runtime takes below a function that calls it, once its code is there. In a `library` and on macOS it calls functions of the system or
/// of C.
pub(crate) fn routines(asm: &Asm, library: bool) -> u64 {
    if asm.windows.is_some() {
        x86win::needs(asm)
    } else if asm.bsd.is_some() {
        x86bsd::needs(asm)
    } else if library || x86mac::is_mac(asm) {
        stack::ROUTINES_SYSTEM
    } else {
        stack::ROUTINES_X86
    }
}

/// Behind the program: how much stack each thread but the first needs, or 0.
pub(crate) fn emit_thread_stack(asm: &mut Asm, need: &StackUse, threads: Option<&Threads>) {
    if let Some(t) = threads {
        asm.bind(t.stack);
        asm.bytes(&need.for_the_code());
    }
}

/// Goes on with a stack of `size` bytes of its own for `main`, which needs as much, if the system may give less: the arguments and the environment have a quarter of what it gives, or less.
/// If there is no room for one, all stays as it is.
pub(crate) fn emit_main_stack(asm: &mut Asm, size: u64) {
    let stay = asm.label();
    mov_r_imm(asm, RBX, size as i64, false);
    alu_imm(asm, 5, Rm::R(RSP), 16);
    mov_r_imm(asm, RDI, 3, false); // RLIMIT_STACK
    mov_r_rm(asm, RSI, Rm::R(RSP));
    mov_r_imm(asm, RAX, 97, false); // getrlimit
    x86mac::kernel(asm, 97);
    mov_r_rm(asm, RAX, based(RSP, 0));
    alu_imm(asm, 0, Rm::R(RSP), 16);
    enc(asm, true, false, &[0xD1], 5, Rm::R(RAX)); // shr rax, 1
    enc(asm, true, false, &[CMP], RBX, Rm::R(RAX));
    asm.jcc(CC_BE, stay);
    mov_r_imm(asm, RDI, 0, false);
    enc(asm, true, false, &[LEA], RSI, based(RBX, x86par::GUARD));
    mov_r_imm(asm, RDX, 0, false); // PROT_NONE
    mov_r_imm(asm, R10, 0x4022, false); // MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE
    mov_r_imm(asm, R8, -1, false);
    mov_r_imm(asm, R9, 0, false);
    mov_r_imm(asm, RAX, 9, false); // mmap
    x86mac::kernel(asm, 9);
    alu_imm(asm, 7, Rm::R(RAX), -4096);
    asm.jcc(CC_A, stay);
    enc(asm, true, false, &[LEA], RDI, based(RAX, x86par::GUARD));
    mov_r_rm(asm, RSI, Rm::R(RBX));
    mov_r_imm(asm, RDX, 3, false); // PROT_READ | PROT_WRITE
    mov_r_imm(asm, RAX, 10, false); // mprotect
    x86mac::kernel(asm, 10);
    enc(asm, true, false, &[0x85], RAX, Rm::R(RAX));
    asm.jcc(CC_NE, stay);
    enc(asm, true, false, &[LEA], RSP, Rm::M { base: Some(RDI), index: Some((RBX, 0)), disp: 0 });
    asm.bind(stay);
}

/// `handler(rdi = signal, rsi = siginfo_t *, rdx = ucontext_t *)`: writes out what is held
/// back, and says so if the stack is full. Either way the signal then comes once more, no longer handled, and ends the program as it
/// would have at first. (The access alone, which is tried again, would not do: a signal that somebody sent has none.)
pub(crate) fn emit_fault_handler(
    asm: &mut Asm,
    handler: Label,
    end: Label,
    uses: &crate::check::Uses,
    io: &Labels,
    threads: Option<&Threads>,
) {
    if asm.windows.is_some() {
        return;
    }
    if x86mac::is_mac(asm) {
        return x86mac::fault_handler(asm, handler, uses, io, threads);
    }
    if asm.bsd.is_some() {
        return x86bsd::fault_handler(asm, handler, uses, io, threads);
    }
    asm.bind(handler);
    // The interrupted registers come back from the ucontext_t, so any may be used here.
    mov_r_rm(asm, RBX, Rm::R(RSI));
    mov_r_rm(asm, RBP, Rm::R(RDX));
    x86rt::emit_call_flush_alone(asm, uses, io, threads);
    mov_r_rm(asm, RAX, based(RBX, 16)); // si_addr
    enc(asm, true, false, &[SUB], RAX, based(RBP, 160)); // the interrupted rsp
    alu_imm(asm, 0, Rm::R(RAX), NEAR_STACK);
    alu_imm(asm, 7, Rm::R(RAX), 2 * NEAR_STACK);
    let other = asm.label();
    asm.jcc(CC_A, other);
    emit_complain(asm, b"stack overflow: the recursion is too deep\n");
    asm.bind(other);
    if threads.is_some() {
        // rt_sigaction(SIGSEGV, &{ SIG_DFL, 0, 0, no signals }, NULL, 8)
        asm.bytes(&[0x6A, 0x00, 0x6A, 0x00, 0x6A, 0x00, 0x6A, 0x00]); // push 0, four times
        mov_r_imm(asm, RDI, 11, false);
        mov_r_rm(asm, RSI, Rm::R(RSP));
        mov_r_imm(asm, RDX, 0, false);
        mov_r_imm(asm, R10, 8, false);
        mov_r_imm(asm, RAX, 13, false);
        asm.bytes(&[0x0F, 0x05]); // syscall
        alu_imm(asm, 0, Rm::R(RSP), 32);
    }
    // kill(getpid(), SIGSEGV), which waits until the handler has returned
    mov_r_imm(asm, RAX, 39, false);
    asm.bytes(&[0x0F, 0x05]); // syscall
    mov_r_rm(asm, RDI, Rm::R(RAX));
    mov_r_imm(asm, RSI, 11, false);
    mov_r_imm(asm, RAX, 62, false);
    asm.bytes(&[0x0F, 0x05]); // syscall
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
    mov_r_imm(asm, RAX, 1, false);
    x86mac::kernel(asm, 1); // write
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

/// `r` = the pointer to what is at `at`, an address as the code has it.
pub(crate) fn address(asm: &mut Asm, r: u8, at: i64) {
    if asm.r15() {
        return enc(asm, true, false, &[LEA], r, based(R15, (at - i64::from(HEAP)) as i32));
    }
    mov_r_imm(asm, r, at, false);
    x86c::moved(asm, r);
}

/// Reserves and commits the initial memory and fills in the state.
fn emit_memory_setup(asm: &mut Asm, abort_134: Label, initial: i64) {
    let initial = initial as i32;
    // In a library it is reserved, and rbx says how much.
    if !asm.gs() {
        reserve(asm, abort_134, initial);
    }
    // A wish the kernel may ignore: huge pages for the parts that are large enough.
    address(asm, RDI, i64::from(HEAP));
    mov_r_rm(asm, RSI, Rm::R(RBX));
    mov_r_imm(asm, RDX, 14, false); // MADV_HUGEPAGE
    mov_r_imm(asm, RAX, 28, false); // madvise
    asm.bytes(&[0x0F, 0x05]); // syscall
    address(asm, RDI, i64::from(HEAP));
    mov_r_imm(asm, RSI, i64::from(initial), false);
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

/// Reserves `rbx` bytes, as many as there may be.
fn reserve(asm: &mut Asm, abort_134: Label, initial: i32) {
    let (attempt, got, done) = (asm.label(), asm.label(), asm.label());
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
}

/// `grow(rdi = n) -> rax`: the old size, or -1 where there is no more memory. Clobbers only caller-saved registers.
fn emit_grow(asm: &mut Asm) {
    let (done, set_size, refused) = (asm.label(), asm.label(), asm.label());
    mov_r_rm(asm, RAX, SIZE);
    enc(asm, true, false, &[0x85], RDI, Rm::R(RDI)); // test rdi, rdi
    asm.jcc(CC_E, done);
    asm.jcc(CC_S, refused);
    mov_r_rm(asm, RCX, RESERVED);
    enc(asm, true, false, &[SUB], RCX, Rm::R(RAX)); // room left
    enc(asm, true, false, &[CMP], RDI, Rm::R(RCX));
    asm.jcc(CC_A, refused);
    enc(asm, true, false, &[LEA], R8, Rm::M { base: Some(RAX), index: Some((RDI, 0)), disp: 0 }); // new size
    mov_r_rm(asm, R10, COMMITTED);
    enc(asm, true, false, &[CMP], R8, Rm::R(R10));
    asm.jcc(CC_BE, set_size);
    let ahead = !x86mac::is_mac(asm) && asm.windows.is_none() && asm.bsd.is_none();
    let (commit, failed) = (asm.label(), asm.label());
    // How much more than needed: a part of the size, so that this happens seldom, and pages of 2 MB fit in. What nobody touches costs nothing.
    mov_r_imm(asm, RSI, 0, false);
    if ahead {
        let little = asm.label();
        mov_r_rm(asm, RSI, Rm::R(R8));
        asm.bytes(&[0x48, 0xC1, 0xEE, large::AHEAD_SHIFT]); // shr rsi, 2
        alu_imm(asm, 7, Rm::R(RSI), large::MOST_AHEAD);
        asm.jcc(CC_BE, little);
        mov_r_imm(asm, RSI, large::MOST_AHEAD.into(), false);
        asm.bind(little);
    }
    asm.bind(commit);
    let rounded = Rm::M { base: Some(R8), index: Some((RSI, 0)), disp: x86::COMMIT_CHUNK - 1 };
    enc(asm, true, false, &[LEA], RSI, rounded);
    alu_imm(asm, 4, Rm::R(RSI), -x86::COMMIT_CHUNK); // and rsi, -CHUNK
    if ahead {
        let inside = asm.label();
        enc(asm, true, false, &[CMP], RSI, RESERVED);
        asm.jcc(CC_BE, inside);
        mov_r_rm(asm, RSI, RESERVED);
        asm.bind(inside);
    }
    mov_r_rm(asm, R9, Rm::R(RSI)); // new committed size
    enc(asm, true, false, &[SUB], RSI, Rm::R(R10)); // length to commit
    enc(asm, true, false, &[LEA], RDI, based(R10, HEAP));
    x86c::moved(asm, RDI);
    mov_r_imm(asm, RDX, 3, false); // PROT_READ | PROT_WRITE
    mov_r_imm(asm, RAX, 10, false);
    x86mac::kernel(asm, 10); // mprotect (preserves r8, r9, and on Linux r10)
    enc(asm, true, false, &[0x85], RAX, Rm::R(RAX));
    asm.jcc(CC_NE, if ahead { failed } else { refused });
    mov_rm_r(asm, COMMITTED, R9);
    if ahead {
        large::look(asm, WISH, RESERVED);
        asm.jmp(set_size);
        // A system that counts what is promised may still have what is needed.
        asm.bind(failed);
        enc(asm, true, false, &[LEA], RSI, based(R8, x86::COMMIT_CHUNK));
        enc(asm, true, false, &[CMP], R9, Rm::R(RSI));
        asm.jcc(CC_B, refused);
        mov_r_imm(asm, RSI, 0, false);
        asm.jmp(commit);
    }
    asm.bind(set_size);
    mov_r_rm(asm, RAX, SIZE);
    mov_rm_r(asm, SIZE, R8);
    enc(asm, true, false, &[LEA], RCX, based(R8, -7));
    mov_rm_r(asm, SIZE_7, RCX);
    asm.bind(done);
    asm.bytes(&[0xC3]);
    asm.bind(refused);
    mov_r_imm(asm, RAX, -1, false);
    asm.bytes(&[0xC3]);
}

#[cfg(test)]
mod tests {
    use super::*;
    #[cfg(any(debug_assertions, all(target_os = "linux", target_arch = "x86_64")))]
    use crate::mir::Edge;

    fn bytes(f: impl FnOnce(&mut Asm)) -> Vec<u8> {
        let mut a = Asm::default();
        f(&mut a);
        a.code
    }

    /// In a library every operand in the memory and the state has the prefix for `gs`, in front of `rex` and `vex`.
    #[test]
    fn a_library_reaches_its_memory_through_gs() {
        const HERE: Rm = Rm::Heap { base: Some(R9), index: None, disp: 0x10 };
        let here = |gs: bool, f: &dyn Fn(&mut Body)| {
            let mut b = Body { reach: if gs { Reach::Gs } else { Reach::Fixed }, ..Body::default() };
            f(&mut b);
            b.code
        };
        type Make = dyn Fn(&mut Body);
        let cases: [(&Make, &[u8], &[u8]); 5] = [
            (&|b| mov_r_rm(b, RAX, HERE), &[], &[0x49, 0x8B, 0x41, 0x10]),
            (&|b| mov_r_rm(b, XMM0, HERE), &[0xF2], &[0x41, 0x0F, 0x10, 0x41, 0x10]),
            (&|b| mov_r_rm(b, RAX, RESERVED), &[], &[0x48, 0x8B, 0x04, 0x25, 0, 0xF0, 0xFF, 0x1F]),
            (&|b| vex(b, true, false, Form(0, 1, 0x28), XMM0, 0, HERE), &[], &[0xC4, 0xC1, 0x7C, 0x28, 0x41, 0x10]),
            (&|b| vex(b, true, false, Form(0, 1, 0x28), XMM0, 0, RESERVED), &[], &[0xC5, 0xFC, 0x28, 0x04, 0x25, 0, 0xF0, 0xFF, 0x1F]),
        ];
        for (f, first, rest) in cases {
            assert_eq!(here(false, f), [first, rest].concat());
            assert_eq!(here(true, f), [first, &[0x65], rest].concat());
        }
        // The stack and what C points to are where they are.
        let other: &Make = &|b| mov_r_rm(b, RAX, based(RSP, 0x10));
        assert_eq!(here(true, other), here(false, other));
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
        assert_eq!(bytes(|a| follow(a, R9, 8)), [0x4D, 0x8B, 0x49, 0x08]);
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

    /// `rip` is the end of the instruction, which an immediate is a part of.
    #[test]
    fn constants_are_found_with_and_without_an_immediate() {
        for immediates in 0..2 {
            let mut body = Body::default();
            body.put(&[0x90; 3]);
            let m = body.pooled([0x1122_3344_5566_7788, 0x99AA_BBCC_DDEE_FF00, 0, 0], 16);
            sse(&mut body, 0x66, false, 0xC6, XMM0, m);
            (0..immediates).for_each(|_| body.imm(1));
            body.put(&[0xC3]);
            let mut asm = Asm::default();
            let origin = 0x40_0100;
            body.flush(&mut asm, origin);
            // 3 bytes, a prefix, two of opcode, ModRM, and then the distance.
            let far = i32::from_le_bytes(asm.code[7..11].try_into().unwrap()) as usize;
            let end = 11 + immediates;
            assert_eq!(asm.code[end], 0xC3);
            assert_eq!(asm.code[end + far..][..8], 0x1122_3344_5566_7788u64.to_le_bytes());
            assert_eq!((origin as usize + end + far) % 16, 0);
        }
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
                let back =
                    if jump.len() == 2 { i64::from(jump[1] as i8) } else { i64::from(i32::from_le_bytes(jump[2..].try_into().unwrap())) };
                assert_eq!(back, -(whole as i64));
            }
        }
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    /// A function of diamonds one after the other that ends the program with 0 if its values are what the
    /// operations say. There are more values than registers, and many instructions that only move one. Few
    /// comparisons take turns, so that the flags of one are often still there for the next.
    fn moving(seed: u64) -> Fun {
        let mut state = seed;
        let mut below = move |n: usize| {
            state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut x = state;
            x = (x ^ x >> 30).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            x = (x ^ x >> 27).wrapping_mul(0x94D0_49BB_1331_11EB);
            ((x ^ x >> 31) % n as u64) as usize
        };
        const NUMBERS: [i64; 8] = [0, 0, 1, -1, 5, i32::MAX as i64, 1 << 40, i64::MIN];
        let mut f = Fun::default();
        let mut insts = Vec::new();
        // What is known everywhere, with its value.
        let mut all: Vec<(V, i64)> = Vec::new();
        for _ in 0..6 + below(20) {
            let (k, v) = (f.fresh(), f.fresh());
            let (x, more) = (NUMBERS[below(8)], below(9) as i64);
            insts.push(Inst::Const { dst: k, val: x });
            insts.push(Inst::Bin { op: BinOp::Add, dst: v, a: Op::V(k), b: Op::I(more) });
            all.push((v, x.wrapping_add(more)));
        }
        let conds: Vec<(Cond, bool)> = (0..2)
            .map(|_| {
                let ((a, x), (b, y)) = (all[below(all.len())], all[below(all.len())]);
                let cc = [Cc::L, Cc::E, Cc::Ge, Cc::Ne][below(4)];
                (Cond::cmp(cc, Op::V(a), Op::V(b)), cc.eval(x, y))
            })
            .collect();
        for _ in 0..4 + below(6) {
            // Both ways compute the same number of values; the block after them gets those of the way taken.
            let (cond, holds) = conds[below(2)];
            let here = f.blocks.len() as B;
            let to = |to: B| Edge { to, args: Vec::new() };
            f.add_block(Vec::new(), std::mem::take(&mut insts), Term::Br { cond, t: to(here + 1), f: to(here + 2) });
            let mut taken = Vec::new();
            let width = 1 + below(3);
            for way in [true, false] {
                let (mut insts, mut known) = (Vec::new(), all.clone());
                for _ in 0..width + below(8) {
                    let dst = f.fresh();
                    let ((a, x), (b, y)) = (known[below(known.len())], known[below(known.len())]);
                    let k = NUMBERS[below(6)];
                    let (inst, val) = match below(8) {
                        0..=2 => (Inst::Copy { dst, src: Op::V(a) }, x),
                        3 | 4 => (Inst::Copy { dst, src: Op::I(k) }, k),
                        5 => (Inst::Const { dst, val: k }, k),
                        6 => {
                            let (cond, holds) = conds[below(2)];
                            (Inst::Set { dst, cond }, i64::from(holds))
                        }
                        _ => (Inst::Bin { op: BinOp::Sub, dst, a: Op::V(a), b: Op::V(b) }, x.wrapping_sub(y)),
                    };
                    insts.push(inst);
                    known.push((dst, val));
                }
                let args = known[known.len() - width..].iter().map(|(v, _)| Op::V(*v)).collect();
                f.add_block(Vec::new(), insts, Term::Jmp(Edge { to: here + 3, args }));
                if way == holds {
                    taken = known[known.len() - width..].iter().map(|(_, x)| *x).collect();
                }
            }
            let params: Vec<V> = taken.iter().map(|_| f.fresh()).collect();
            all.extend(params.iter().copied().zip(taken));
            // The block that the next one of the loop fills, or the last one.
            let mut sum = (f.fresh(), 7i64);
            insts.push(Inst::Copy { dst: sum.0, src: Op::I(7) });
            for k in 0..3 {
                let (v, x) = all[below(all.len())];
                let (m, dst) = (f.fresh(), f.fresh());
                insts.push(Inst::Bin { op: BinOp::Mul, dst: m, a: Op::V(sum.0), b: Op::I(31 + k) });
                insts.push(Inst::Bin { op: BinOp::Add, dst, a: Op::V(m), b: Op::V(v) });
                sum = (dst, sum.1.wrapping_mul(31 + k).wrapping_add(x));
            }
            all.push(sum);
            f.add_block(params, std::mem::take(&mut insts), Term::Jmp(Edge { to: here + 4, args: Vec::new() }));
        }
        // Every value counts.
        let mut sum = (f.fresh(), 7i64);
        insts.push(Inst::Const { dst: sum.0, val: 7 });
        for (v, x) in &all {
            let (m, dst) = (f.fresh(), f.fresh());
            insts.push(Inst::Bin { op: BinOp::Mul, dst: m, a: Op::V(sum.0), b: Op::I(31) });
            insts.push(Inst::Bin { op: BinOp::Xor, dst, a: Op::V(m), b: Op::V(*v) });
            sum = (dst, sum.1.wrapping_mul(31) ^ x);
        }
        let want = f.fresh();
        insts.push(Inst::Const { dst: want, val: sum.1 });
        let end = f.blocks.len() as B;
        let to = |to: B| Edge { to, args: Vec::new() };
        let same = Cond::cmp(Cc::E, Op::V(sum.0), Op::V(want));
        f.add_block(Vec::new(), insts, Term::Br { cond: same, t: to(end + 1), f: to(end + 2) });
        f.add_block(Vec::new(), Vec::new(), Term::Exit(Op::I(0)));
        f.add_block(Vec::new(), Vec::new(), Term::Exit(Op::I(1)));
        f
    }

    #[cfg(any(debug_assertions, all(target_os = "linux", target_arch = "x86_64")))]
    fn validates(code: &[u8], functions: Vec<vow_validate::Compiled>) -> Result<(), BackendError> {
        told::check(
            (None, crate::Workers::default()),
            &vow_validate::Image {
                arch: vow_validate::Arch::X86_64,
                origin: x86::code_address(false),
                code,
                functions,
                ends: Vec::new(),
                exits: Vec::new(),
                routines: Vec::new(),
                leaves: Vec::new(),
                stubs: Vec::new(),
                overflow: None,
                always: Vec::new(),
                below: 128,
                secret: (None, x86rt::SECRET.into()),
                secret_words: vow_ir::SECRET_WORDS,
                memory: (None, HEAP.into()),
                gs: false,
                runtime: runtime_words(false, false),
            },
            vow_validate::passes::Compared::NOTHING,
        )
    }

    /// The code of these functions, the first one at the start, and what the validator is told of them.
    #[cfg(any(debug_assertions, all(target_os = "linux", target_arch = "x86_64")))]
    fn compiled(all: Vec<Fun>) -> (Vec<u8>, Vec<vow_validate::Compiled>) {
        let mut asm = Asm::default();
        let labels: Vec<Label> = all.iter().map(|_| asm.label()).collect();
        let rt = Runtime {
            io: Labels::new(&mut asm, false),
            prints: false,
            mac: false,
            reach: Reach::Fixed,
            grow: asm.label(),
            fill: asm.label(),
            fault: asm.label(),
            no_memory: None,
            overflow: asm.label(),
            threads: None,
        };
        let kernels = vector::x86::Kernels::default();
        let frames = Frames::of(all.len());
        let origin = x86::code_address(false);
        let (mut asks, mut destroys, mut told) = (vec![Asks::Never; all.len()], vec![CALLER_SAVED; all.len()], Vec::new());
        for (k, f) in all.into_iter().enumerate() {
            asm.bind(labels[k]);
            let start = origin + asm.code.len() as u64;
            let around = (&asks[..], &destroys[..], &frames);
            let code = function(f, None, None, false, around, &labels, &kernels, rt, Some("test")).unwrap();
            let marks = code.body.flush(&mut asm, origin);
            let block = |b: B| code.has_code[b as usize].then(|| marks[b as usize]);
            told.push(code.told.unwrap().finish(k as u32, start, |l| marks[l as usize], block));
            (asks[k], destroys[k]) = (code.asks, code.destroys);
        }
        (asm.finish().unwrap(), told)
    }

    /// The first function gives back the first of `ARGS` floats, and writes no register. The second one makes as many in
    /// each turn of a loop. Behind an inner loop that needs `many` others it passes them to the first function, while `across`
    /// more are in use.
    #[cfg(debug_assertions)]
    fn passing_floats(many: V, across: V) -> Vec<Fun> {
        const ARGS: V = 6;
        let to = |to: B| Edge { to, args: Vec::new() };
        let place = |v: V| Addr::of(Op::I(i64::from(v) * 8));
        let load = |v: V| Inst::Load { wide: true, dst: v, addr: place(v) };
        let store = |v: V| Inst::Store { wide: true, addr: place(v), val: Op::V(v) };
        let mut first = Fun::default();
        first.params = (0..ARGS).map(|_| first.fresh()).collect();
        first.params.clone().into_iter().for_each(|v| first.set_class(v, Class::Float));
        first.add_block(Vec::new(), Vec::new(), Term::Ret(vec![Op::V(0)]));
        let mut f = Fun::default();
        (0..ARGS + many + across + 1).for_each(|_| {
            let v = f.fresh();
            f.set_class(v, Class::Float);
        });
        let n = f.fresh();
        let again = Cond::cmp(Cc::L, Op::V(n), Op::I(9));
        let (ours, others) = (0..ARGS, ARGS..ARGS + many);
        let (more, result) = (others.end..others.end + across, others.end + across);
        f.add_block(Vec::new(), vec![Inst::Load { wide: true, dst: n, addr: place(n) }], Term::Jmp(to(1)));
        f.add_block(
            Vec::new(),
            ours.clone().map(load).chain(ours.clone().flat_map(|v| [store(v), store(v), store(v)])).collect(),
            Term::Jmp(to(2)),
        );
        f.add_block(Vec::new(), others.clone().map(load).collect(), Term::Jmp(to(3)));
        let inner = others.flat_map(|v| [store(v), store(v)]).collect();
        f.add_block(Vec::new(), inner, Term::Br { cond: again, t: to(3), f: to(4) });
        let mut last: Vec<Inst> = more.clone().map(load).collect();
        last.push(Inst::Call { func: 0, args: ours.map(Op::V).collect(), rets: vec![result] });
        last.extend(more.chain([result]).map(store));
        f.add_block(Vec::new(), last, Term::Br { cond: again, t: to(1), f: to(5) });
        f.add_block(Vec::new(), Vec::new(), Term::Ret(Vec::new()));
        vec![first, f]
    }

    /// What a call destroys depends on which of its arguments are floats. The allocator once asked that of the function
    /// that did not know the values with other names. No program of the tests is compiled in another way because of that.
    #[cfg(debug_assertions)]
    #[test]
    fn a_call_that_was_asked_about_with_the_old_names_is_refused() {
        use crate::faults::{with, Fault, EVERYWHERE};
        for across in 1..12 {
            let make = |at| with(Fault::Names, at, || compiled(passing_floats(16, across))).0;
            let (right, told) = make(usize::MAX);
            validates(&right, told).unwrap_or_else(|e| panic!("{across}: {e}"));
            let (wrong, told) = make(EVERYWHERE);
            let e = validates(&wrong, told).expect_err("the call destroys a value that is needed after it");
            assert!(e.kind == crate::ErrorKind::Miscompiled && e.message.contains("is not in xmm1 here"), "{across}: {e}");
        }
    }

    /// Moves between places of all kinds, and comparisons whose flags are used again: what random programs
    /// seldom have, because the passes before leave few of either.
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    #[test]
    fn moves_change_nothing_else() {
        let dir = std::env::temp_dir().join(format!("vow-moves-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        for seed in 0..400 {
            let f = moving(seed);
            mopt::check(&f, "moves");
            let (code, told) = compiled(vec![f]);
            validates(&code, told).unwrap_or_else(|e| panic!("seed {seed}: {e}"));
            let file = dir.join(format!("{seed}"));
            std::fs::write(&file, x86::elf_with_bss(&code, None)).unwrap();
            std::fs::set_permissions(&file, std::os::unix::fs::PermissionsExt::from_mode(0o755)).unwrap();
            // A process that another test starts at this moment has the file open for writing until it runs
            // its own program.
            let status = loop {
                match std::process::Command::new(&file).status() {
                    Err(e) if e.kind() == std::io::ErrorKind::ExecutableFileBusy => std::thread::yield_now(),
                    other => break other.unwrap(),
                }
            };
            assert_eq!(status.code(), Some(0), "seed {seed}: {}", file.display());
        }
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    #[should_panic(expected = "a `syscall` in a program for Windows")]
    fn a_function_calls_only_libraries() {
        Body::default().put(&[0x0F, 0x05]);
        Body { reach: Reach::R15, ..Body::default() }.put(&[0x0F, 0x05]);
    }
}
