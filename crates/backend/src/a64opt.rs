//! The ARM64 code generator, for macOS and Linux, with and without optimisation.
//!
//! # Pipeline
//!
//! With `Options { optimize: true }` a function takes the same way as for x86-64: the graph of
//! `mir.rs`, the passes of `middle.rs` and `mopt.rs`, then those of `a64low.rs`, which give it
//! the forms of this processor, then registers (`ra.rs`), and this file writes the instructions.
//!
//! Without optimisation no other emitter takes over, as `x86.rs` does for x86-64. The graph as it is
//! built from the program goes through `a64low.rs` (which has to be there) and to the same allocator
//! and emitter. Every access then has a bounds check. This way is also the last resort for a
//! program over a limit of the optimising passes; it has none itself, so every program that
//! `validate` accepts has code. The reference for both is the interpreter.
//!
//! # Calling convention
//!
//! The first eight argument slots that are integers are passed in `x0`-`x7`, the first eight
//! that are floats in `v0`-`v7`, and results are returned in the same registers. The others
//! use the stack: the caller reserves, at `sp` when it calls, the argument slots that are
//! left, 8 bytes each, and after them the result slots. A function gives `x19`-`x27` and the lower halves
//! of `v8`-`v15` back as it got them. A call to a function whose code is there already
//! destroys only what that code (and what it calls) writes.
//!
//! | | |
//! |---|---|
//! | `x16`, `x17`, `v31` | the emitter's, between two instructions of the graph |
//! | `x18` | never touched: it belongs to the system on macOS |
//! | `x28` | the address of the linear memory, in the whole program |
//! | `x29` | what belongs to the thread (`a64par.rs`); 0 in a program without threads. There are no frame records |
//! | `x30` | the return address; a function that calls saves it |
//!
//! `sp` is always a multiple of 16, which the processor insists on.
//!
//! Frames, from `sp` up: outgoing arguments and results, spill slots, saved registers. If some paths
//! return before the first call, the prologue moves behind them when they need nothing it
//! provides.
//!
//! # Linear memory
//!
//! It is reserved at the start, wherever the system puts it, and never moves. In front of it is a
//! page with its size and the secret ([`SIZE`] and so on), so one instruction reads them.
//! With bounds checks each access first compares its address with the size; one that lies
//! outside ends the program with `SIGILL`, as on x86-64. In the same code a divisor is compared with
//! 0, and ends it with `SIGFPE`: the instruction itself would give 0.
//!
//! # Order in memory
//!
//! ARM64 may reorder loads and stores that x86-64 keeps in order. What is generated from a program needs no order
//! besides that of its own thread: no other one touches what it touches, until one of the operations that
//! synchronise, which are calls into `a64par.rs`. Those have the order in their instructions.

use crate::a64::neon::{self, Bits, Pick, V3, VF2, VF3};
use crate::a64::{self, Asm, Cc as Flag, Else, Label, Logic, Mem, Reach, Shift, Step, F1, F2, LR, SP, X16, X17, ZR};
use crate::a64low::{self, mem, ArmOp, ARM64, CALLEE_SAVED, FTEMP, LOST, MEMORY};
use crate::a64rt::{self, Labels, Os};
use crate::a64twins;
use crate::check::Validated;
use crate::freq::{self, Asks};
use crate::library::{self, Library};
use crate::limits::MAX_PROGRAM_BYTES;
use crate::middle::{each_of, in_func, middle};
use crate::mir::{self, Addr, BinOp, Cc, Cfg, Class, Cond, ConvOp, Elem, FBinOp, FUnOp, Fun, Inst, Op, RtFn, Term, WideOp, B, NONE, V};
use crate::mopt::{self, Traits};
use crate::passes::{self, Compared, Passed};
use crate::ra::{allocate, on_stack, registers, Alloc, Brief, Loc, Place, Save, Set};
use crate::recent::Recent;
use crate::single::SingleOp;
use crate::stack::{self, Frames, Native, Nested};
use crate::told::{self, Told};
use crate::vector::arm::{self, Kernels};
use crate::x86opt::{layout, rooms_last};
use crate::x86par::Records;
use crate::x86win::arm64::unwind::{self, Pieces};
use crate::x86win::arm64::{self, Windows};
use crate::{a64c, a64par, foreign, vector, BackendError, Counts, Options, Vectors, Workers};
use vow_ir::{FuncId, Program};

mod lanes;

/// What is in front of the memory, relative to its address.
pub(crate) use crate::state::arm::{COMMITTED, RESERVED, SECRET, SIZE, SIZE_7, WISH};

/// The most bytes of code without the optimising passes. `validate` keeps programs below
/// `MAX_PROGRAM_BYTES` by what the plain code for x86-64 takes at most; with four times that, a
/// program it accepts is not refused here.
const MOST_PLAIN: u64 = 4 * MAX_PROGRAM_BYTES;

/// The most bytes of slots in a frame of optimised code, as on x86-64.
const MAX_FRAME: u64 = 8 * crate::limits::MAX_FRAME_SLOTS;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Src {
    R(u8),
    /// `[sp + offset]`
    M(i64),
    /// The same for a pair: 16 bytes.
    W(i64),
    I(i64),
    /// A float by its bits.
    F(u64),
    /// Two numbers, the first one in the lower half. Never a destination.
    P(u64, u64),
    /// This word of the secret. Never a destination.
    Secret(u8),
}

struct Gen<'a> {
    a: &'a mut Asm,
    f: &'a Fun,
    alloc: Alloc,
    func_labels: &'a [Label],
    rt: &'a Labels,
    kernels: &'a Kernels,
    /// The labels of the blocks.
    blocks: Label,
    /// Whether accesses and divisors are checked.
    checks: bool,
    frame: Frame,
    /// Next entry of `alloc.brief`.
    brief: usize,
    /// Next entry of `alloc.saves`.
    saves: usize,
    /// Registers of spilled operands of the current instruction.
    now: Vec<Brief>,
    /// The label of each block, after skipping blocks that only jump on.
    label: Vec<B>,
    /// Where the prologue goes if not to the start.
    prologue_at: B,
    /// Blocks before the prologue: they return without an epilogue.
    bare: Vec<bool>,
    /// The comparison (`test` and the operands of a [`Cond`]) the flags come from.
    flags: Option<(bool, Op, Op)>,
    /// The tables of jumps, which go behind the last block.
    tables: Vec<(Label, Vec<B>)>,
    /// For the validator, if it is asked.
    told: Option<Told<Label>>,
    /// Then also where the register that `Term::Exit` needs is loaded.
    loaded: Option<Label>,
    /// Where sums that do not fit go, and their messages.
    stopping: Vec<(Label, i64)>,
    /// On Windows: what it has to know of the frame.
    pieces: Option<Pieces>,
}

fn told_place(s: Src) -> vow_validate::Place {
    use vow_validate::Place;
    match s {
        Src::R(r) => Place::Reg(r),
        Src::M(at) | Src::W(at) => Place::Stack(at),
        Src::I(k) => Place::Const([k as u64, 0]),
        Src::F(k) => Place::Const([k, 0]),
        Src::P(x, y) => Place::Const([x, y]),
        Src::Secret(k) => Place::Secret(k),
    }
}

/// The frame of a function: `sp` is a multiple of 16.
struct Frame {
    /// The registers to save, in pairs of one kind.
    saved: Vec<(u8, Option<u8>)>,
    /// The bytes below the saved registers: `out` slots and the spill slots.
    slots: i64,
    /// Where the spill slots start: behind the outgoing slots at `sp`.
    spilled: i64,
    /// The registers in `saved`.
    restored: Set,
    /// Whether there are outgoing slots.
    calls: bool,
    /// For Windows, whose tables know of pairs of registers only if one is the next of the other.
    windows: bool,
}

impl Frame {
    /// `spilled` slots, of which those from `pairs` on are at multiples of 16.
    fn new(mut saved: Set, out: usize, spilled: u32, pairs: u32, windows: bool) -> Frame {
        let mut list = Vec::new();
        if windows {
            // `x19` and `x20`, .. `x27` and `x28`, `v8` and `v9`, .. `v14` and `v15`: both, if one of them.
            const FIRSTS: Set = 0b01_0101_0101 << 19 | 0b0101_0101 << (a64::V0 + 8);
            let some = (saved | saved >> 1) & FIRSTS;
            saved |= some | some << 1;
        }
        for kind in [0..32, 32..64] {
            let some: Vec<u8> = kind.filter(|r| saved & 1 << r != 0).collect();
            list.extend(some.chunks(2).map(|c| (c[0], c.get(1).copied())));
        }
        let start = out as i64 + if pairs < spilled { (out as i64 + i64::from(pairs)) & 1 } else { 0 };
        Frame {
            saved: list,
            slots: (8 * (start + i64::from(spilled)) + 15) & -16,
            spilled: 8 * start,
            restored: saved,
            calls: out > 0,
            windows,
        }
    }

    fn save_area(&self) -> i64 {
        16 * self.saved.len() as i64
    }

    /// Bytes from `sp` (after the prologue) to what the caller has there.
    fn size(&self) -> i64 {
        self.slots + self.save_area()
    }

    /// Whether one instruction can make room for the whole frame while it saves two registers:
    /// then these are at the bottom, and the slots above them.
    fn at_once(&self) -> bool {
        // (The epilogue adds what the prologue subtracts, and the largest offset is 504.)
        let described = |(_, other): &(u8, Option<u8>)| !self.windows || other.is_some() || unwind::alone_first(self.size());
        !self.calls && self.slots > 0 && self.saved.first().is_some_and(described) && a64::pair_offset(self.size())
    }

    fn slot(&self, s: u32) -> i64 {
        self.spilled + 8 * i64::from(s) + if self.at_once() { self.save_area() } else { 0 }
    }
}

type Move = (Src, Src);

fn in_reg(s: Src) -> u8 {
    match s {
        Src::R(r) => r,
        Src::I(0) => ZR,
        other => unreachable!("{:?} needs a register", other),
    }
}

fn shift_of(op: BinOp) -> Shift {
    match op {
        BinOp::Shl => Shift::Lsl,
        BinOp::ShrU => Shift::Lsr,
        BinOp::ShrS => Shift::Asr,
        _ => Shift::Ror,
    }
}

/// The flags of `cmp` or `fcmp` that say `cc`. After `fcmp` a NaN sets C and V only.
fn flag_of(cc: Cc) -> Flag {
    match cc {
        Cc::E | Cc::FEq => Flag::Eq,
        Cc::Ne | Cc::FNe => Flag::Ne,
        Cc::L => Flag::Lt,
        Cc::Ge => Flag::Ge,
        Cc::Le => Flag::Le,
        Cc::G => Flag::Gt,
        Cc::UL => Flag::Lo,
        Cc::UGe => Flag::Hs,
        Cc::ULe => Flag::Ls,
        Cc::UG => Flag::Hi,
        Cc::FLt => Flag::Mi,
        Cc::FNlt => Flag::Pl,
        Cc::FLe => Flag::Ls,
        Cc::FNle => Flag::Hi,
    }
}

impl Gen<'_> {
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
            Loc::S(s) if class == Class::Pair => Src::W(self.frame.slot(s)),
            Loc::S(s) => Src::M(self.frame.slot(s)),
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

    /// A load or store of `r` at `[sp + at]`. Destroys `x17` if that is far away.
    fn stack(&mut self, load: bool, r: u8, at: i64) {
        self.stack_of(load, if a64::is_float(r) { Mem::D } else { Mem::X }, r, at);
    }

    /// The same for what `m` says.
    fn stack_of(&mut self, load: bool, m: Mem, r: u8, at: i64) {
        if a64::offset(m, at) {
            return self.a.put(a64::access(load, m, r, SP, at));
        }
        // (`Mem::Q` is only at multiples of 16.)
        let low = at & 0x7FF8;
        if a64::add_imm((at - low) as u64).is_some() {
            self.a.put(a64::addsub_imm(false, false, X17, SP, (at - low) as u64));
        } else {
            self.a.mov_imm(X17, at - low);
            self.a.put(a64::addsub_sp(false, X17, SP, X17));
        }
        self.a.put(a64::access(load, m, r, X17, low));
    }

    /// `r` = `src`, for a register of floats all of it. Leaves the flags alone.
    fn load(&mut self, r: u8, src: Src) {
        match src {
            Src::R(s) if s == r => {}
            Src::R(s) => self.a.put(match (a64::is_float(r), a64::is_float(s)) {
                (false, false) => a64::mov(r, s),
                (true, true) => neon::mov(r, s),
                (true, false) => a64::from_bits(r, s),
                (false, true) => a64::to_bits(r, s),
            }),
            // What defines a result that nothing reads may be anything.
            Src::F(0) | Src::I(0) if a64::is_float(r) => self.a.put(a64::fzero(r)),
            Src::I(k) if a64::is_float(r) => self.load(r, Src::F(k as u64)),
            Src::F(k) if a64::is_float(r) => match a64::fmov_imm(k) {
                Some(imm) => self.a.put(a64::fmov(r, imm)),
                None => self.a.constant(r, k),
            },
            Src::F(k) => self.a.mov_imm(r, k as i64),
            Src::I(k) => self.a.mov_imm(r, k),
            // A load of one number clears the upper half.
            Src::P(x, 0) => self.load(r, Src::F(x)),
            Src::P(x, y) => match neon::constant(r, x).filter(|_| x == y) {
                Some(word) => self.a.put(word),
                None => self.a.constants(r, [x, y]),
            },
            #[cfg(debug_assertions)]
            Src::M(at) if crate::faults::here(crate::faults::Fault::Load) => self.stack(true, r, at + 8),
            Src::M(at) => self.stack(true, r, at),
            Src::W(at) => self.stack_of(true, Mem::Q, r, at),
            Src::Secret(k) => self.a.put(a64::load(Mem::X, r, MEMORY, SECRET + 8 * i64::from(k))),
        }
    }

    /// `dst` = `src` for any two places. Destroys `x16` and `x17` at most.
    fn mov(&mut self, dst: Src, src: Src) {
        match (dst, src) {
            _ if dst == src => {}
            (Src::R(r), s) => self.load(r, s),
            (Src::M(at), Src::R(s)) => self.stack(false, s, at),
            (Src::M(at), Src::I(0) | Src::F(0)) => self.stack(false, ZR, at),
            (Src::M(at), s) => {
                self.load(X16, s);
                self.stack(false, X16, at);
            }
            (Src::W(at), Src::R(s)) => self.stack_of(false, Mem::Q, s, at),
            // In halves: a cycle of moves may use the register for floats.
            (Src::W(at), Src::W(from)) => {
                self.mov(Src::M(at), Src::M(from));
                self.mov(Src::M(at + 8), Src::M(from + 8));
            }
            (Src::W(at), Src::P(x, y)) => {
                self.mov(Src::M(at), Src::I(x as i64));
                self.mov(Src::M(at + 8), Src::I(y as i64));
            }
            (Src::W(_), _) => unreachable!("not a pair"),
            (Src::I(_) | Src::F(_) | Src::P(..) | Src::Secret(_), _) => unreachable!("a constant is no destination"),
        }
    }

    /// Does all of `moves` (destination, source) at once. Destroys only the registers of the emitter.
    fn moves(&mut self, moves: impl IntoIterator<Item = Move>) {
        let mut pending: Vec<Move> = moves.into_iter().filter(|(d, s)| d != s).collect();
        #[cfg(debug_assertions)]
        if crate::faults::moves(&mut pending) {
            return pending.into_iter().for_each(|(d, s)| self.mov(d, s));
        }
        while !pending.is_empty() {
            let ready = (0..pending.len()).find(|&i| pending.iter().all(|(_, s)| *s != pending[i].0));
            if let Some(i) = ready {
                let (d, s) = pending.remove(i);
                self.mov(d, s);
                continue;
            }
            // Only cycles are left: what is in one place goes out of the way. A cycle ends before the
            // next one begins, so one register does for all.
            let d = pending[0].0;
            self.load(FTEMP, d);
            pending.iter_mut().filter(|(_, s)| *s == d).for_each(|(_, s)| *s = Src::R(FTEMP));
        }
    }

    /// Where an incoming argument is, or a result with `skip` stack slots before it goes.
    fn incoming(&self, p: Place, skip: usize) -> Src {
        match p {
            Place::Reg(r) => Src::R(r),
            Place::Stack(i) => Src::M(self.frame.size() + 8 * (skip as i64 + i64::from(i))),
        }
    }

    fn save(&mut self, load: bool, k: usize, at: i64, step: Step) {
        let (r, s) = self.frame.saved[k];
        match s {
            Some(s) => self.a.put(a64::pair(load, r, s, SP, at, step)),
            None if step == Step::None => self.stack(load, r, at),
            // The second place stays empty. (A pair with itself must not be loaded.)
            None if load => {
                self.stack(true, r, 0);
                self.a.add_imm(SP, SP, at);
            }
            None => {
                let zero = if a64::is_float(r) { r } else { ZR };
                self.a.put(a64::pair(false, r, zero, SP, at, step));
            }
        }
    }

    /// Makes room for the slots. The stack ends with [`a64par::GUARD`] bytes that cannot be touched, so
    /// that nothing steps over them: a frame that could, which only the plain code has, touches what it takes.
    fn make_room(&mut self) {
        let mut left = self.frame.slots;
        let step = if self.a.on_any_stack { library::STEP } else { MAX_FRAME as i64 };
        while left > step {
            self.a.add_imm(SP, SP, -step);
            self.a.put(a64::store(Mem::X, ZR, SP, 0));
            left -= step;
        }
        self.a.add_imm(SP, SP, -left);
    }

    /// What each instruction of [`Gen::prologue`] did, or what those of [`Gen::epilogue`] undo.
    fn steps(&self, epilogue: bool) -> Vec<unwind::Code> {
        let frame = &self.frame;
        let whole = frame.at_once();
        let area = if whole { frame.size() } else { frame.save_area() };
        let slots = if whole { 0 } else { frame.slots };
        let save = |k: usize| {
            let (r, other) = frame.saved[k];
            unwind::saved(r, other.is_some(), if k == 0 { area } else { 16 * k as i64 }, k == 0)
        };
        if epilogue {
            let mut steps = unwind::raised(slots as u64);
            steps.extend((1..frame.saved.len()).rev().map(save));
            match frame.saved.first() {
                // It is loaded, and then the stack pointer is raised.
                Some((r, None)) => {
                    steps.push(unwind::saved(*r, false, 0, false));
                    steps.extend(unwind::raised(area as u64));
                }
                Some(_) => steps.push(save(0)),
                None => {}
            }
            return steps;
        }
        let mut save: Vec<unwind::Code> = (0..frame.saved.len()).map(save).collect();
        let steps = if slots == 0 { 0 } else { (slots - 1) / library::STEP };
        for _ in 0..steps {
            save.extend(unwind::lowered(library::STEP as u64));
            save.push(unwind::NOTHING.to_vec());
        }
        save.extend(unwind::lowered((slots - steps * library::STEP) as u64));
        save
    }

    fn prologue(&mut self) {
        if let Some(pieces) = &mut self.pieces {
            pieces.begin(self.a, true);
        }
        let first = self.a.len();
        self.lower();
        let written = (self.a.len() - first) / 4;
        debug_assert!(self.pieces.as_ref().is_none_or(|p| p.prologue.len() as u64 == written), "a code for each instruction");
    }

    fn lower(&mut self) {
        let n = self.frame.saved.len();
        if n == 0 {
            return self.make_room();
        }
        let first = if self.frame.at_once() { self.frame.size() } else { self.frame.save_area() };
        self.save(false, 0, -first, Step::Before);
        for k in 1..n {
            self.save(false, k, 16 * k as i64, Step::None);
        }
        if !self.frame.at_once() {
            self.make_room();
        }
    }

    /// Undoes the prologue, unless there was none (`bare`), and leaves the function: to `to`, or to its caller.
    fn leave(&mut self, bare: bool, to: Option<Label>) {
        if !bare {
            self.epilogue();
            if let Some(pieces) = &mut self.pieces {
                pieces.leave(self.a);
            }
        }
        match to {
            Some(to) => self.a.jump(to),
            None => self.a.put(a64::RET),
        }
        if !bare && self.pieces.is_some() {
            let steps = self.steps(true);
            self.pieces.iter_mut().for_each(|p| p.end(self.a, Some(steps.clone())));
        }
    }

    fn epilogue(&mut self) {
        let n = self.frame.saved.len();
        #[cfg(debug_assertions)]
        let short = if crate::faults::here(crate::faults::Fault::Frame) { 16 } else { 0 };
        #[cfg(not(debug_assertions))]
        let short = 0;
        if n == 0 {
            return self.a.add_imm(SP, SP, self.frame.slots - short);
        }
        let first = if self.frame.at_once() {
            self.frame.size() - short
        } else {
            self.a.add_imm(SP, SP, self.frame.slots);
            self.frame.save_area()
        };
        for k in (1..n).rev() {
            self.save(true, k, 16 * k as i64, Step::None);
        }
        self.save(true, 0, first, Step::After);
    }

    /// Sets the flags for `c`; returns what they have to say, or the outcome if it is known.
    fn compare(&mut self, c: Cond) -> Result<Flag, bool> {
        if let Some(known) = a64low::known(c) {
            return Err(known ^ planted!(Side));
        }
        #[cfg(debug_assertions)]
        let c = crate::faults::floats(c);
        let key = (c.test, c.a, c.b);
        let stale = self.flags.is_some_and(|(test, a, b)| a != c.a && (test, b) == (c.test, c.b));
        if self.flags != Some(key) && !(stale && planted!(Stale)) {
            self.flags = Some(key);
            let a = self.reg(c.a);
            let word = match self.src(c.b) {
                b if c.cc.float() => match b {
                    Src::F(_) => a64::fcmp_zero(a),
                    b => a64::fcmp(a, in_reg(b)),
                },
                Src::I(0) => a64::cmp_imm(a, 0),
                Src::I(k) if c.test => a64::logic_imm(Logic::Ands, ZR, a, k as u64),
                // With minus the constant the flags are the same, except for 0.
                Src::I(k) => a64::addsub_imm(k >= 0, true, ZR, a, k.unsigned_abs()),
                b if c.test => a64::logic(Logic::Ands, false, ZR, a, in_reg(b), Shift::Lsl, 0),
                b => a64::cmp(a, in_reg(b)),
            };
            self.a.put(word);
        }
        // `tst` clears the carry, which a comparison with 0 sets.
        Ok(flag_of(match c.cc {
            Cc::ULe if c.test => Cc::E,
            Cc::UG if c.test => Cc::Ne,
            cc => cc,
        }))
    }

    fn to(&self, b: B) -> Label {
        self.blocks.after(b as usize)
    }

    /// Goes to `t` if `c` holds, else to `f`; `next` is what follows in the code.
    fn branch(&mut self, c: Cond, t: B, f: B, next: B) {
        let known = |me: &mut Self, b: B| {
            if b != next {
                me.a.jump(me.to(b));
            }
        };
        if t == f {
            return known(self, t);
        }
        let (c, t, f) = if t == next { (c.negate(), f, t) } else { (c, t, f) };
        let to = self.to(t);
        let one_bit = |k: i64| (k as u64).is_power_of_two().then_some(k.trailing_zeros() as u8);
        let (zero, set) = (matches!(c.cc, Cc::E), matches!(c.cc, Cc::Ne));
        let fresh = self.flags != Some((c.test, c.a, c.b)) && a64low::known(c).is_none() && !c.cc.float();
        // One instruction for both, where the flags do not hold the comparison already.
        let short = match self.src(c.b) {
            _ if !fresh => None,
            Src::I(0) if !c.test => match c.cc {
                Cc::E | Cc::Ne => Some((None, set)),
                Cc::L | Cc::Ge => Some((Some(63), c.cc == Cc::L)),
                _ => None,
            },
            Src::I(k) if c.test && (zero || set) => one_bit(k).map(|bit| (Some(bit), set)),
            b if c.test && (zero || set) && b == self.src(c.a) => Some((None, set)),
            _ => None,
        };
        match short {
            Some((None, set)) => {
                let r = self.reg(c.a);
                if set {
                    self.a.jump_not_zero(r, to)
                } else {
                    self.a.jump_zero(r, to)
                }
            }
            Some((Some(bit), set)) => {
                let r = self.reg(c.a);
                self.a.jump_bit(set, r, bit, to);
            }
            None => match self.compare(c) {
                Err(b) => return known(self, if b { t } else { f }),
                Ok(flag) => self.a.jump_if(flag, to),
            },
        }
        known(self, f);
    }

    /// `d` = `a op b`, where the constants are those the instructions can hold.
    fn bin(&mut self, op: BinOp, d: u8, a: Src, b: Src) {
        let word = match (op, b) {
            (BinOp::Add | BinOp::Sub, Src::I(k)) => {
                let (sub, size) = ((op == BinOp::Sub) != (k < 0), k.unsigned_abs());
                match a {
                    // The number of the zero register is the stack pointer's here.
                    Src::I(0) => return self.a.mov_imm(d, if sub { size.wrapping_neg() } else { size } as i64),
                    a if k == 0 => return self.load(d, a),
                    a => a64::addsub_imm(sub, false, d, in_reg(a), size),
                }
            }
            (BinOp::Add | BinOp::Sub, b) => a64::addsub(op == BinOp::Sub, false, d, in_reg(a), in_reg(b), Shift::Lsl, 0),
            (BinOp::Mul, b) => a64::madd(false, d, in_reg(a), in_reg(b), ZR),
            (BinOp::And, Src::I(0)) => a64::mov(d, ZR),
            (BinOp::Or | BinOp::Xor, Src::I(0)) => return self.load(d, a),
            (BinOp::Xor, Src::I(-1)) => a64::logic(Logic::Orr, true, d, ZR, in_reg(a), Shift::Lsl, 0),
            (BinOp::And | BinOp::Or | BinOp::Xor, b) => {
                let op = logic_of(op);
                match b {
                    Src::I(k) => a64::logic_imm(op, d, in_reg(a), k as u64),
                    b => a64::logic(op, false, d, in_reg(a), in_reg(b), Shift::Lsl, 0),
                }
            }
            (BinOp::Rotl, Src::I(k)) => a64::shift_imm(Shift::Ror, d, in_reg(a), (64 - (k & 63) as u8) % 64),
            (BinOp::Rotl, b) => {
                // Only the count modulo 64 matters.
                self.a.put(a64::sub(X16, ZR, in_reg(b)));
                a64::shift_by(Shift::Ror, d, in_reg(a), X16)
            }
            (BinOp::Rotl32, Src::I(k)) => a64::rotate_half(d, in_reg(a), (32 - (k & 31) as u8) % 32),
            (BinOp::Rotl32, _) => unreachable!("only made with constants"),
            (_, Src::I(k)) => a64::shift_imm(shift_of(op), d, in_reg(a), (k & 63) as u8),
            // The processor takes the count modulo 64, too.
            (_, b) => a64::shift_by(shift_of(op), d, in_reg(a), in_reg(b)),
        };
        self.a.put(word);
    }

    /// `bin`, or only its test, and the end of the program with the message at `text` if the result is not the exact one.
    fn exact(&mut self, op: BinOp, d: Option<u8>, a: Src, b: Src, text: i64) {
        self.flags = None;
        let unless = if op == BinOp::Mul {
            let (a, b, low) = (in_reg(a), in_reg(b), d.unwrap_or(X17));
            self.a.put(a64::smulh(X16, a, b));
            self.a.put(a64::madd(false, low, a, b, ZR));
            // The high half is nothing but the sign of the low one.
            self.a.put(a64::addsub(true, true, ZR, X16, low, Shift::Asr, 63));
            Flag::Ne
        } else {
            let (sub, d) = (op == BinOp::Sub, d.unwrap_or(ZR));
            let word = match (a, b) {
                // The number of the zero register is the stack pointer's in the form with a constant.
                (Src::R(a), Src::I(k)) => a64::addsub_imm(sub != (k < 0), true, d, a, k.unsigned_abs()),
                (a, Src::I(k)) => {
                    self.a.mov_imm(X16, k);
                    a64::addsub(sub, true, d, in_reg(a), X16, Shift::Lsl, 0)
                }
                (a, b) => a64::addsub(sub, true, d, in_reg(a), in_reg(b), Shift::Lsl, 0),
            };
            self.a.put(word);
            Flag::Vs
        };
        #[cfg(debug_assertions)]
        let Some(text) = crate::faults::message(text) else {
            return;
        };
        let from = self.a.label();
        self.stopping.push((from, text));
        self.a.jump_if(unless, from);
    }

    /// A load or store of `t`. The address is absolute and in a form that `a64low.rs` made.
    fn access(&mut self, load: bool, m: Mem, t: u8, at: &Addr) {
        let base = self.reg(at.base);
        self.a.put(match at.index {
            Op::V(_) => a64::access_at(load, m, t, base, self.reg(at.index), at.shift != 0),
            _ => a64::access(load, m, t, base, at.disp),
        });
    }

    /// `d` = `t` if the flags say `flag`, else `f`.
    fn select(&mut self, d: u8, t: Src, f: Src, flag: Flag) {
        self.a.put(match (t, f) {
            (t, f) if a64::is_float(d) => a64::fselect(d, in_reg(t), in_reg(f), flag),
            (t, Src::I(1)) => a64::select(Else::Inc, d, in_reg(t), ZR, flag),
            (t, Src::I(-1)) => a64::select(Else::Inv, d, in_reg(t), ZR, flag),
            (Src::I(1), f) => a64::select(Else::Inc, d, in_reg(f), ZR, flag.negate()),
            (Src::I(-1), f) => a64::select(Else::Inv, d, in_reg(f), ZR, flag.negate()),
            (t, f) => a64::select(Else::Same, d, in_reg(t), in_reg(f), flag),
        });
    }

    fn arm(&mut self, op: ArmOp, d: u8, args: &[Op; 4]) {
        let [a, b, c, e] = *args;
        let word = match op {
            ArmOp::Memory => return,
            ArmOp::Pointer => match self.src(b) {
                Src::I(k) => return self.a.add_imm(d, self.reg(a), k),
                b => a64::add(d, self.reg(a), in_reg(b)),
            },
            ArmOp::MulAdd | ArmOp::MulSub => a64::madd(op == ArmOp::MulSub, d, self.reg(a), self.reg(b), self.reg(c)),
            ArmOp::MulHigh => a64::smulh(d, self.reg(a), self.reg(b)),
            ArmOp::Shifted { op: op @ (BinOp::Add | BinOp::Sub), shift, by, .. } => {
                let address = op == BinOp::Add && shift == Shift::Lsl && by > 0;
                let by = if address && planted!(Reach) { by - 1 } else { by };
                a64::addsub(op == BinOp::Sub, false, d, self.reg(a), self.reg(b), shift, by)
            }
            ArmOp::Shifted { op, not, shift, by } => a64::logic(logic_of(op), not, d, self.reg(a), self.reg(b), shift, by),
            ArmOp::Extract { signed, from, width } => a64::extract(signed, d, self.reg(a), from, width),
            ArmOp::Insert { signed, to, width } => a64::insert_zero(signed, d, self.reg(a), to, width),
            ArmOp::Choose { test, cc, other } => {
                let flag = self.compare(Cond { test, cc, a, b }).expect("`legalize` decides what is known");
                a64::select(other, d, self.reg(c), self.reg(e), flag)
            }
        };
        self.a.put(word);
    }

    /// A label at this place.
    fn here(&mut self) -> Label {
        let l = self.a.label();
        self.a.bind(l);
        l
    }

    /// `call`, whose operands and results are at these places. A result that nothing reads has none.
    fn tell_call(&mut self, args: Vec<Src>, rets: &[V], places: impl Iterator<Item = Src>, to: Label) {
        if self.told.is_none() {
            return self.a.call(to);
        }
        let from = self.here();
        self.a.call(to);
        let to = self.here();
        let place = |(r, p): (&V, Src)| match self.alloc.loc[*r as usize] {
            Loc::None => vow_validate::Place::Nowhere,
            _ => told_place(p),
        };
        let results = rets.iter().zip(places).map(place).collect();
        self.told.as_mut().expect("just looked").code(1, (from, to), args.into_iter().map(told_place).collect(), results);
    }

    /// Where instruction `i` finds its operands, and where its results go.
    fn places(&self, i: &Inst) -> (vow_validate::List<vow_validate::Place>, vow_validate::List<vow_validate::Place>) {
        let args = told::operands(i, |o| told_place(self.src(o)));
        let result = |v| self.dst(v).map_or(vow_validate::Place::Nowhere, vow_validate::Place::Reg);
        (args, i.dst().into_iter().map(result).collect())
    }

    /// [`Gen::inst`], and what the validator has to know of it.
    fn told_inst(&mut self, i: &Inst) {
        #[cfg(debug_assertions)]
        let changed = crate::faults::instruction(i);
        #[cfg(debug_assertions)]
        let made = changed.as_ref();
        #[cfg(not(debug_assertions))]
        let made = Some(i);
        if matches!(i, Inst::Call { .. } | Inst::Rt { .. } | Inst::Vector { .. }) {
            made.into_iter().for_each(|i| self.inst(i));
            return;
        }
        if told::only_moves(i) {
            self.inst(i);
            self.told.iter_mut().for_each(|t| t.moves(i));
            return;
        }
        if self.told.is_none() {
            return self.code_of(made);
        }
        let (args, results) = self.places(i);
        let from = self.here();
        self.code_of(made);
        let to = self.here();
        self.told.as_mut().expect("just looked").code(1, (from, to), args, results);
    }

    fn code_of(&mut self, i: Option<&Inst>) {
        #[cfg(debug_assertions)]
        let first = self.a.words();
        #[cfg(debug_assertions)]
        (self.a.within = true);
        i.into_iter().for_each(|i| self.inst(i));
        #[cfg(debug_assertions)]
        (self.a.within = false);
        #[cfg(debug_assertions)]
        self.a.wrong_steps(first);
        #[cfg(debug_assertions)]
        if self.a.words() > first + 1 && i.is_some_and(crate::faults::of_one_value) && crate::faults::here(crate::faults::Fault::Last) {
            self.a.forget_last();
        }
    }

    /// [`Gen::pair`], and what the validator has to know of it: the two are one step.
    fn told_pair(&mut self, i: &Inst, j: &Inst, number: u32, recent: impl FnOnce(&Addr) -> bool) -> bool {
        if self.told.is_none() {
            return self.pair(i, j, number, recent);
        }
        let from = self.here();
        if !self.pair(i, j, number, recent) {
            return false;
        }
        let to = self.here();
        // Neither has a spilled operand, so `now` must not be asked.
        self.now.clear();
        let ((mut args, mut results), second) = (self.places(i), self.places(j));
        second.0.iter().for_each(|p| args.push(*p));
        second.1.iter().for_each(|p| results.push(*p));
        self.told.as_mut().expect("just looked").code(2, (from, to), args, results);
        true
    }

    /// [`Gen::term`], and what the validator has to know of it.
    fn told_term(&mut self, t: &Term, next: B, bare: bool) {
        if self.told.is_none() {
            return self.term(t, next, bare);
        }
        let mut args = vow_validate::List::default();
        match t {
            Term::Br { .. } | Term::Switch { .. } => t.own_ops(|o, _| args.push(told_place(self.src(o)))),
            Term::Exit(Op::I(134)) if self.rt.ends_134.is_some() => args.push(told_place(Src::I(134))),
            Term::Exit(_) => args.push(told_place(Src::R(0))),
            _ => {}
        }
        let from = self.here();
        self.term(t, next, bare);
        let from = self.loaded.take().unwrap_or(from);
        let to = self.here();
        self.told.as_mut().expect("just looked").code(1, (from, to), args, Default::default());
    }

    fn inst(&mut self, i: &Inst) {
        // Where the result goes; an instruction whose result nothing reads does nothing, except
        // that a division by zero ends the program, and a sum that does not fit.
        let d = match i.dst().map(|v| self.dst(v)) {
            Some(None) => {
                match i {
                    Inst::Div { b, .. } if self.checks => {
                        let b = self.reg(*b);
                        self.a.jump_zero(b, self.rt.no_divisor);
                    }
                    Inst::Exact { op, a, b, text, .. } => self.exact(*op, None, self.src(*a), self.src(*b), *text),
                    _ => {}
                }
                return;
            }
            Some(Some(d)) => d,
            None => ZR,
        };
        match i {
            Inst::Bin { op, a, b, .. } => self.bin(*op, d, self.src(*a), self.src(*b)),
            Inst::Arm { op, args, .. } => self.arm(*op, d, args),
            Inst::Div { rem, a, b, .. } => {
                let (a, b) = (self.reg(*a), self.reg(*b));
                if self.checks {
                    self.a.jump_zero(b, self.rt.no_divisor);
                }
                if *rem {
                    self.a.put(a64::sdiv(X16, a, b));
                    self.a.put(a64::madd(true, d, X16, b, a));
                } else {
                    self.a.put(a64::sdiv(d, a, b));
                }
            }
            Inst::MulHigh { a, b, .. } => self.a.put(a64::umulh(d, self.reg(*a), self.reg(*b))),
            Inst::Ctz { a, .. } => self.a.puts(a64::zeros_below(d, self.reg(*a))),
            Inst::Set { cond, .. } => match self.compare(*cond) {
                Err(v) => self.a.mov_imm(d, i64::from(v)),
                Ok(flag) => self.a.put(a64::cset(d, flag)),
            },
            Inst::Select { cond, t, f, .. } => {
                let (t, f) = (self.src(*t), self.src(*f));
                match self.compare(*cond) {
                    Err(b) => self.load(d, if b { t } else { f }),
                    Ok(flag) => self.select(d, t, f, flag),
                }
            }
            Inst::Const { val, .. } => self.a.mov_imm(d, *val),
            Inst::FConst { bits, .. } => self.load(d, Src::F(*bits)),
            Inst::Copy { src, .. } => self.load(d, self.src(*src)),
            Inst::Load { wide, addr, .. } => {
                let class = if a64::is_float(d) { Class::Float } else { Class::Int };
                let m = mem(Elem::of(*wide), class, true);
                self.access(true, m, d, addr);
            }
            Inst::LoadAs { elem, addr, .. } => {
                let m = match mem(*elem, Class::Int, true) {
                    Mem::Sb if planted!(Extend) => Mem::B,
                    Mem::H if planted!(Extend) => Mem::Sh,
                    Mem::W if planted!(Extend) => Mem::Sw,
                    Mem::Sh if planted!(Extend) => Mem::H,
                    Mem::Sw if planted!(Extend) => Mem::W,
                    m => m,
                };
                self.access(true, m, d, addr);
                if *elem == Elem::F32 && !planted!(Step) {
                    self.a.put(a64::widen(d, d));
                }
            }
            Inst::Store { wide, addr, val } => {
                let r = self.reg(*val);
                let class = if a64::is_float(r) { Class::Float } else { Class::Int };
                self.access(false, mem(Elem::of(*wide), class, false), r, addr);
            }
            Inst::StoreAs { elem, addr, val } => {
                let mut r = self.reg(*val);
                if *elem == Elem::F32 && !planted!(Step) {
                    self.a.put(a64::float1(F1::Narrow, FTEMP, r));
                    r = FTEMP;
                }
                self.access(false, mem(*elem, Class::Int, false), r, addr);
            }
            Inst::LoadShared { addr, .. } => self.access(true, a64low::SHARED, d, addr),
            Inst::StoreShared { addr, val } => {
                let r = self.reg(*val);
                self.access(false, a64low::SHARED, r, addr);
            }
            Inst::Check { wide, addr } => {
                let end = if planted!(Word) {
                    RESERVED
                } else if *wide {
                    SIZE_7
                } else {
                    SIZE
                };
                self.a.put(a64::load(Mem::X, X16, MEMORY, end));
                self.a.put(a64::cmp(self.reg(*addr), X16));
                self.flags = None;
                self.a.jump_if(if planted!(Limit) { Flag::Hi } else { Flag::Hs }, self.rt.fault);
            }
            Inst::Fits { op, a, b, text } => self.exact(*op, None, self.src(*a), self.src(*b), *text),
            Inst::Exact { op, a, b, text, .. } => self.exact(*op, Some(d), self.src(*a), self.src(*b), *text),
            Inst::MemSize { .. } => self.a.put(a64::load(Mem::X, d, MEMORY, if planted!(Word) { RESERVED } else { SIZE })),
            Inst::Secret { word, .. } => self.load(d, Src::Secret(*word)),
            Inst::Call { func, args, rets } => {
                let to = |p: Place, skip: usize| match p {
                    Place::Reg(r) => Src::R(r),
                    Place::Stack(i) => Src::M(8 * (skip as i64 + i64::from(i))),
                };
                let places = ARM64.op_places(self.f, args);
                let skip = on_stack(&places);
                let moves: Vec<Move> = args.iter().zip(places).map(|(a, p)| (to(p, 0), self.home(*a))).collect();
                let given = moves.iter().map(|m| m.0).collect();
                self.moves(moves);
                let results = ARM64.v_places(self.f, rets).into_iter().map(|p| to(p, skip));
                self.tell_call(given, rets, results, self.func_labels[*func as usize]);
                let moves: Vec<Move> = rets
                    .iter()
                    .zip(ARM64.v_places(self.f, rets))
                    .filter(|(r, _)| self.alloc.loc[**r as usize] != Loc::None)
                    .map(|(r, p)| (self.home(Op::V(*r)), to(p, skip)))
                    .collect();
                self.moves(moves);
                self.flags = None;
            }
            Inst::Rt { f, args, ret } => {
                let to = [0, 1, 2, 3, 4, 5];
                #[cfg(debug_assertions)]
                let to = crate::faults::args(to, args.len());
                let moves: Vec<Move> = args.iter().zip(to).map(|(a, r)| (Src::R(r), self.home(*a))).collect();
                let given = moves.iter().map(|m| m.0).collect();
                self.moves(moves);
                let to = match f {
                    RtFn::Print => self.rt.print_i64,
                    RtFn::Grow => self.rt.grow,
                    RtFn::PrintBytes => self.rt.print_bytes,
                    RtFn::Fill => self.rt.fill,
                    RtFn::Sys(op) => self.rt.sys(*op),
                    RtFn::Thread(r) => self.rt.threads.expect("the program has threads").label(*r),
                    RtFn::Host(_) => unreachable!("`validate_for` rejects imports"),
                    RtFn::Fuel | RtFn::Turn => unreachable!("only made for Wasm"),
                };
                self.tell_call(given, ret.as_slice(), std::iter::once(Src::R(0)), to);
                if let Some(r) = ret.filter(|r| self.alloc.loc[*r as usize] != Loc::None) {
                    self.mov(self.home(Op::V(r)), Src::R(0));
                }
                self.flags = None;
            }
            Inst::FBin { op, a, b, .. } => {
                self.a.put(a64::float2(two_floats(*op), d, self.reg(*a), self.reg(*b)));
            }
            Inst::FUn { op, a, .. } => {
                let a = self.reg(*a);
                self.a.put(a64::float1(one_float(*op), d, a));
                if *op == FUnOp::Narrow {
                    self.a.put(a64::widen(d, d));
                }
            }
            Inst::Single { op, a, b, .. } => {
                let a = self.reg(*a);
                let word = match op {
                    SingleOp::Bin(op) => a64::short(a64::float2(two_floats(*op), d, a, self.reg(*b))),
                    SingleOp::Un(op) => a64::short(a64::float1(one_float(*op), d, a)),
                    SingleOp::Shorten => a64::float1(F1::Narrow, d, a),
                    SingleOp::Lengthen => a64::widen(d, a),
                    SingleOp::Zip => neon::zip_low(d, a, self.reg(*b)),
                    SingleOp::Pick(more) => {
                        let b = self.reg(*b);
                        let (x, y) = if *more { (b, a) } else { (a, b) };
                        self.a.put(a64::short(a64::fcmp(x, y)));
                        self.flags = None;
                        a64::short(a64::fselect(d, a, b, Flag::Mi))
                    }
                };
                self.a.put(word);
            }
            Inst::Conv { op, a, .. } => {
                let a = self.reg(*a);
                self.a.put(match op {
                    ConvOp::FromInt => a64::from_int(d, a),
                    ConvOp::ToInt => a64::to_int(d, a),
                    ConvOp::ToBits => a64::to_bits(d, a),
                    ConvOp::FromBits => a64::from_bits(d, a),
                });
            }
            Inst::DivWide { .. } => unreachable!("only made for x86-64"),
            Inst::MulHi { .. } | Inst::Lea { .. } => unreachable!("`legalize` takes them apart"),
            Inst::BinMem { .. } | Inst::FBinMem { .. } | Inst::Update { .. } => unreachable!("only made for x86-64"),
            Inst::Own { .. } => self.a.put(a64::load(Mem::X, d, a64par::BLOCK, a64par::OWN)),
            Inst::Vector { kernel, args, rets } => {
                let moves: Vec<Move> = args.iter().zip(0..).map(|(a, r)| (Src::R(r), self.home(*a))).collect();
                let given = moves.iter().map(|m| m.0).collect();
                self.moves(moves);
                self.tell_call(given, rets, arm::results(args.len(), rets.len()).map(Src::R), self.kernels.label(kernel));
                let moves: Vec<Move> = rets
                    .iter()
                    .zip(arm::results(args.len(), rets.len()))
                    .filter(|(v, _)| self.alloc.loc[**v as usize] != Loc::None)
                    .map(|(v, r)| (self.home(Op::V(*v)), Src::R(r)))
                    .collect();
                self.moves(moves);
                self.flags = None;
            }
            Inst::Wide { op, a, b, .. } => self.wide(*op, d, self.src(*a), self.src(*b)),
            Inst::Lanes { op, args, .. } => {
                let args = args.map(|a| match a {
                    Op::V(_) => lanes::Arg::R(self.reg(a)),
                    Op::I(k) => lanes::Arg::Count(k),
                    Op::F(_) => unreachable!("folded"),
                });
                self.a.puts(lanes::lanes(*op, d, args));
            }
        }
    }

    /// `d = op(a, b)` for pairs. All operands are in registers, or 0, but for a pair of which one number is taken.
    fn wide(&mut self, op: WideOp, d: u8, a: Src, b: Src) {
        match (op, a) {
            (WideOp::Const(x, y), _) => self.load(d, Src::P(x, y)),
            (WideOp::Lane(_, k), Src::W(at)) => self.load(d, Src::M(at + 8 * i64::from(k))),
            (WideOp::Lane(_, k), Src::P(x, y)) => self.load(d, Src::F(if k == 0 { x } else { y })),
            _ => self.a.puts(wide(op, d, in_reg(a), if op.two() { in_reg(b) } else { ZR })),
        }
    }

    /// Two loads, or two stores, of words next to each other, in one instruction. `false`: they
    /// are not that, or `recent` is true for the lower address of two loads.
    fn pair(&mut self, i: &Inst, j: &Inst, number: u32, recent: impl FnOnce(&Addr) -> bool) -> bool {
        // Neither has an operand that is spilled.
        if self.alloc.brief.get(self.brief).is_some_and(|b| b.number <= number + 1) {
            return false;
        }
        let (Some((x, Elem::Word)), Some((y, Elem::Word))) = (i.access(), j.access()) else { return false };
        let near = x.base == y.base && matches!((x.index, y.index), (Op::I(_), Op::I(_)));
        let (load, r, s) = match (i, j) {
            (Inst::Load { dst: r, .. }, Inst::Load { dst: s, .. }) => {
                let (Some(r), Some(s)) = (self.dst(*r), self.dst(*s)) else { return false };
                // The first must not change the address of the second.
                if r == s || r == self.reg(y.base) {
                    return false;
                }
                (true, r, s)
            }
            (Inst::Store { val: r, .. }, Inst::Store { val: s, .. }) => (false, self.reg(*r), self.reg(*s)),
            _ => return false,
        };
        // The zero register goes with integers only.
        let ((low, r), (high, s)) = if x.disp < y.disp { ((x.disp, r), (y.disp, s)) } else { ((y.disp, s), (x.disp, r)) };
        if !near || high - low != 8 || !a64::pair_offset(low) || a64::is_float(r) != a64::is_float(s) {
            return false;
        }
        if load && recent(if x.disp < y.disp { x } else { y }) {
            return false;
        }
        let base = self.reg(x.base);
        #[cfg(debug_assertions)]
        let (r, s) = if r != s && crate::faults::here(crate::faults::Fault::Pair) { (s, r) } else { (r, s) };
        self.a.put(a64::pair(load, r, s, base, low, Step::None));
        true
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
                self.load(b.reg, self.home(Op::V(b.v)));
            }
            self.now.push(b);
        }
    }

    /// Stores the registers that the call `number` destroys while something needs what is in them. Behind it they
    /// are read again: which entries of `alloc.saves` these are.
    fn save_around(&mut self, number: u32) -> std::ops::Range<usize> {
        let first = self.saves;
        while let Some(Save { reg, kind, at, .. }) = self.alloc.saves.get(self.saves).copied().filter(|s| s.number == number) {
            // A constant is made again.
            if let Loc::S(_) = at {
                self.mov(self.place(at, kind), Src::R(reg));
            }
            self.saves += 1;
        }
        first..self.saves
    }

    /// Stores the spilled results.
    fn end(&mut self) {
        for i in 0..self.now.len() {
            let b = self.now[i];
            if b.result {
                self.mov(self.home(Op::V(b.v)), Src::R(b.reg));
            }
        }
    }

    fn generate(&mut self, cfg: &Cfg, freq: &[u64], order: &[B], aligned: &[bool]) {
        let mut recent = Recent::new(self.f, cfg, freq);
        // What the flags hold at the end of each block.
        let mut flags = vec![None; self.f.blocks.len()];
        if !self.bare[0] {
            self.prologue();
        }
        let moves: Vec<Move> = self
            .f
            .params
            .iter()
            .zip(ARM64.v_places(self.f, &self.f.params))
            .filter(|(p, _)| self.alloc.loc[**p as usize] != Loc::None)
            .map(|(p, at)| (self.home(Op::V(*p)), self.incoming(at, 0)))
            .collect();
        self.moves(moves);
        for (k, &b) in order.iter().enumerate() {
            if self.label[b as usize] != b {
                continue; // Nothing goes here.
            }
            if aligned[b as usize] {
                self.a.align(LOOP_ALIGNMENT);
            }
            self.a.bind(self.to(b));
            self.told.iter_mut().for_each(|t| t.begin(b));
            self.flags = match cfg.preds[b as usize] {
                [p] => flags[p as usize],
                _ => None,
            };
            if self.bare[0] && self.prologue_at == b {
                self.prologue();
            }
            if let Some(pieces) = &mut self.pieces {
                match self.bare[b as usize] {
                    true => pieces.end(self.a, None),
                    false => pieces.begin(self.a, false),
                }
            }
            let block = &self.f.blocks[b as usize];
            let start = self.alloc.start[b as usize];
            let mut i = 0;
            while let Some(inst) = block.insts.get(i) {
                let number = start + 1 + i as u32;
                i += 1;
                let f = self.f;
                let known = |low: &Addr| recent.as_mut().is_some_and(|r| r.stored(f, cfg, freq, b, i - 1, low));
                if block.insts.get(i).is_some_and(|next| self.told_pair(inst, next, number, known)) {
                    i += 1;
                    continue;
                }
                self.begin(number);
                let saves = self.save_around(number);
                self.told_inst(inst);
                for s in saves {
                    let Save { reg, kind, at, .. } = self.alloc.saves[s];
                    self.load(reg, self.place(at, kind));
                }
                self.end();
            }
            let number = start + 1 + block.insts.len() as u32;
            self.begin(number);
            // What follows in the code; blocks that only jump on count as their target.
            let next = order[k + 1..].iter().find(|n| self.label[**n as usize] == **n).copied().unwrap_or(NONE);
            self.told_term(&block.term, next, self.bare[b as usize]);
            if let Term::Br { .. } = block.term {
                flags[b as usize] = self.flags;
            }
        }
        for (table, to) in std::mem::take(&mut self.tables) {
            self.a.bind(table);
            for b in to {
                self.a.distance(self.to(b), table);
            }
        }
        for (from, text) in std::mem::take(&mut self.stopping) {
            self.a.bind(from);
            self.a.mov_imm(0, text);
            self.a.jump(self.rt.overflow);
        }
    }

    fn term(&mut self, t: &Term, next: B, bare: bool) {
        match t {
            Term::Jmp(e) => {
                let moves = self.edge_moves(&e.args, &self.f.blocks[e.to as usize].params);
                self.moves(moves);
                let to = self.label[e.to as usize];
                if to != next {
                    self.a.jump(self.to(to));
                }
            }
            Term::Br { cond, t, f } => {
                let (t, f) = (self.label[t.to as usize], self.label[f.to as usize]);
                self.branch(*cond, t, f, next);
            }
            Term::Switch { v, edges, exact } => {
                let to: Vec<B> = edges.iter().map(|e| self.label[e.to as usize]).collect();
                let v = match self.src(*v) {
                    Src::I(k) => {
                        let to = to[(k as u64).min(to.len() as u64 - 1) as usize];
                        return if to != next {
                            self.a.jump(self.to(to))
                        };
                    }
                    s => in_reg(s),
                };
                if let ([x, y, z], true) = (&to[..], *exact) {
                    self.a.put(a64::cmp_imm(v, 1));
                    self.a.jump_if(Flag::Eq, self.to(*y));
                    self.a.jump_if(Flag::Lo, self.to(*x));
                    if *z != next {
                        self.a.jump(self.to(*z));
                    }
                    return;
                }
                let last = to.len() as u64 - 1;
                if !exact && !planted!(Unbounded) {
                    if a64::add_imm(last + 2).is_some() && planted!(Bound) {
                        self.a.put(a64::cmp_imm(v, last + 2));
                    } else if a64::add_imm(last).is_some() {
                        self.a.put(a64::cmp_imm(v, last));
                    } else {
                        self.a.mov_imm(X16, last as i64);
                        self.a.put(a64::cmp(v, X16));
                    }
                    self.a.jump_if(if planted!(Signed) { Flag::Ge } else { Flag::Hs }, self.to(to[last as usize]));
                }
                let table = self.a.label();
                self.a.address(X17, table);
                let wide = if planted!(Extend) { Mem::W } else { Mem::Sw };
                self.a.put(a64::access_at(true, wide, X16, X17, v, !planted!(Entry)));
                self.a.put(a64::add(X16, X17, X16));
                self.a.put(a64::br(X16));
                self.tables.push((table, to));
            }
            Term::Ret(vals) => {
                let skip = on_stack(&ARM64.v_places(self.f, &self.f.params));
                let places = ARM64.op_places(self.f, vals);
                let moves: Vec<Move> = vals.iter().zip(places).map(|(v, p)| (self.incoming(p, skip), self.home(*v))).collect();
                self.moves(moves);
                self.leave(bare, None);
            }
            Term::Tail { func, args } => {
                // All of them are in registers (`mopt::tail_calls`).
                let places = ARM64.op_places(self.f, args);
                let moves: Vec<Move> = args.iter().zip(places).map(|(a, p)| (self.incoming(p, 0), self.home(*a))).collect();
                self.moves(moves);
                self.leave(bare, Some(self.func_labels[*func as usize]));
            }
            // The status for a lack of memory: the program says so, whoever asked for it.
            Term::Exit(Op::I(134)) if self.rt.ends_134.is_some() => self.a.jump(self.rt.ends_134.expect("just looked")),
            Term::Exit(code) => {
                self.load(0, self.home(*code));
                self.loaded = self.told.is_some().then(|| self.here());
                self.a.jump(self.rt.abort);
            }
        }
    }
}

/// `d = op(a, b)` for pairs, but for constants. What is not a pair is a float in the lower half of a register, or an
/// integer in a general one.
fn wide(op: WideOp, d: u8, a: u8, b: u8) -> Vec<u32> {
    /// The logarithm of the bytes of a lane.
    const D: u8 = 3;
    let one = match op {
        WideOp::Float(op) => {
            // As for one number: `fmin` and `fmax` give a NaN if there is one, and -0 is less than 0.
            let op = match op {
                FBinOp::Add => VF3::Add,
                FBinOp::Sub => VF3::Sub,
                FBinOp::Mul => VF3::Mul,
                FBinOp::Div => VF3::Div,
                FBinOp::Min => VF3::Min,
                FBinOp::Max => VF3::Max,
            };
            neon::float3(op, true, d, a, b)
        }
        WideOp::Unary(FUnOp::Sqrt) => neon::float2(VF2::Sqrt, true, d, a),
        WideOp::Unary(FUnOp::Abs) => neon::float2(VF2::Abs, true, d, a),
        WideOp::Unary(FUnOp::Neg) => neon::float2(VF2::Neg, true, d, a),
        WideOp::Int(BinOp::Add) => neon::three(V3::Add, D, d, a, b),
        WideOp::Int(BinOp::Sub) => neon::three(V3::Sub, D, d, a, b),
        WideOp::Int(BinOp::And) => neon::bits(Bits::And, d, a, b),
        WideOp::Int(BinOp::Or) => neon::bits(Bits::Or, d, a, b),
        WideOp::Int(BinOp::Xor) => neon::bits(Bits::Xor, d, a, b),
        WideOp::Shift(BinOp::Shl, by) => neon::shl(D, d, a, by),
        // `ushr` has no form for 0.
        WideOp::Shift(BinOp::ShrU, 0) | WideOp::Lane(Class::Float, 0) => neon::mov(d, a),
        WideOp::Shift(BinOp::ShrU, by) => neon::shr(false, D, d, a, by),
        WideOp::Splat(Class::Int) => neon::dup(D, d, a),
        WideOp::Splat(_) => neon::pick(Pick::Even, D, d, a, a),
        WideOp::Join(Class::Int) => return vec![a64::from_bits(d, a), neon::ins(D, d, 1, b)],
        WideOp::Join(_) | WideOp::Shuffle(0, 0) => neon::pick(Pick::Even, D, d, a, b),
        WideOp::Lane(Class::Int, 0) => a64::to_bits(d, a),
        WideOp::Lane(Class::Int, _) => neon::upper(d, a),
        WideOp::Lane(..) => neon::upper_float(d, a),
        WideOp::Shuffle(1, 1) => neon::pick(Pick::Odd, D, d, a, b),
        WideOp::Shuffle(1, _) => neon::ext(d, a, b, 8),
        // One half of each stays where it is.
        WideOp::Shuffle(..) if d == b => neon::ins_lane(D, d, 0, a, 0),
        WideOp::Shuffle(..) => return [neon::mov(d, a), neon::ins_lane(D, d, 1, b, 1)][usize::from(d == a)..].to_vec(),
        WideOp::Unary(_) | WideOp::Int(_) | WideOp::Shift(..) | WideOp::Const(..) => unreachable!("not made for pairs"),
    };
    // A move to where it is already.
    if a64::is_float(d) && one == neon::mov(d, d) {
        Vec::new()
    } else {
        vec![one]
    }
}

/// Where the innermost loops start: at a multiple of so many bytes.
const LOOP_ALIGNMENT: u32 = 16;

fn two_floats(op: FBinOp) -> F2 {
    match op {
        FBinOp::Add => F2::Add,
        FBinOp::Sub => F2::Sub,
        FBinOp::Mul => F2::Mul,
        FBinOp::Div => F2::Div,
        FBinOp::Min => F2::Min,
        FBinOp::Max => F2::Max,
    }
}

/// `Narrow`: to 32 bits only.
fn one_float(op: FUnOp) -> F1 {
    match op {
        FUnOp::Sqrt => F1::Sqrt,
        FUnOp::Abs => F1::Abs,
        FUnOp::Neg => F1::Neg,
        FUnOp::Floor => F1::Down,
        FUnOp::Ceil => F1::Up,
        FUnOp::Trunc => F1::Zero,
        FUnOp::Nearest => F1::Nearest,
        FUnOp::Narrow => F1::Narrow,
    }
}

fn logic_of(op: BinOp) -> Logic {
    match op {
        BinOp::And => Logic::And,
        BinOp::Or => Logic::Orr,
        BinOp::Xor => Logic::Eor,
        _ => unreachable!("not a logical operation"),
    }
}

/// The code of `f`, function `index`, at its label. `destroys` has what a call to each function
/// destroys. `limit`: whether a frame may be over the limit.
#[allow(clippy::too_many_arguments)]
fn function(
    f: &Fun,
    split: Option<B>,
    (asks, destroys, frames): (&mut [Asks], &mut [Set], &mut Frames),
    index: usize,
    func_labels: &[Label],
    rt: &Labels,
    kernels: &Kernels,
    asm: &mut Asm,
    checks: bool,
    limit: bool,
    // Where the pieces go that Windows has to know.
    mut windows: Option<&mut Windows>,
    // Its name, if the validator is to be told of the function.
    tell: Option<&str>,
) -> Result<Option<Tale>, BackendError> {
    let cfg = Cfg::new(f);
    let mut order = layout(f, &cfg);
    let (freq, rooms) = freq::with_rooms(f, &cfg, asks);
    rooms_last(&mut order, &rooms);
    asks[index] = freq::of_function(f, &cfg, &freq, asks);
    // `f` is not the function above once values have other names: it knows which of those are floats.
    #[cfg(debug_assertions)]
    let unnamed = crate::faults::here(crate::faults::Fault::Names).then_some(f);
    let destroyed = |f: &Fun, i: &Inst| match i {
        // Passing arguments and results writes their registers, too.
        Inst::Call { func, args, rets } => {
            #[cfg(debug_assertions)]
            let f = unnamed.unwrap_or(f);
            destroys[*func as usize] | registers(&ARM64.op_places(f, args)) | registers(&ARM64.v_places(f, rets))
        }
        Inst::Vector { args, .. } => arm::CLOBBERS | ((1 << args.len()) - 1),
        _ => LOST,
    };
    let told = tell.map(|name| Told::new(f, &cfg, &ARM64, name.to_owned(), checks, &|k| kernels.number(k)));
    // `limit` is off for programs that are not optimised.
    #[allow(unused_mut)]
    let (mut named, mut alloc) = match limit {
        true => crate::split::allocate(f, &cfg, &order, &freq, split, &ARM64, &destroyed),
        false => (None, allocate(f, &cfg, &order, &freq, &ARM64, &destroyed)),
    };
    #[cfg(debug_assertions)]
    crate::faults::allocation(&mut alloc, named.as_mut(), f.nv, &ARM64);
    #[cfg(debug_assertions)]
    crate::faults::code(&mut named, f, true);
    let f = named.as_ref().unwrap_or(f);

    let mut out = 0usize;
    // Registers the code writes besides the allocated ones.
    let mut writes = alloc.used;
    let calls = |i: &Inst| matches!(i, Inst::Call { .. } | Inst::Rt { .. } | Inst::Vector { .. });
    for i in f.blocks.iter().flat_map(|b| &b.insts).filter(|i| calls(i)) {
        writes |= destroyed(f, i);
        if let Inst::Call { args, rets, .. } = i {
            out = out.max(on_stack(&ARM64.op_places(f, args)) + on_stack(&ARM64.v_places(f, rets)));
        }
    }
    for b in &f.blocks {
        match &b.term {
            Term::Ret(vals) => writes |= registers(&ARM64.op_places(f, vals)),
            Term::Tail { func, args } => writes |= destroys[*func as usize] | registers(&ARM64.op_places(f, args)),
            _ => {}
        }
    }
    let called = f.blocks.iter().flat_map(|b| &b.insts).any(calls);
    let mut saved = alloc.used & CALLEE_SAVED;
    #[cfg(debug_assertions)]
    (saved = crate::faults::fewer(crate::faults::Fault::Kept, saved));
    if called {
        saved |= 1 << LR;
    }
    let frame = Frame::new(saved, out, alloc.slots, alloc.pair_slots, windows.is_some());
    if limit && frame.slots as u64 > MAX_FRAME {
        return Err(BackendError::limit("stack frame too large for the optimising ARM64 backend"));
    }
    // The upper half of a register that is only saved because of the one beside it is lost, too, when the lower one is loaded again.
    writes |= frame.restored;
    frames.add(index, frame.size() as u64, f);

    // The prologue goes to `split` if nothing before it needs the stack or a register that is saved.
    let mut bare = vec![false; f.blocks.len()];
    if let Some(at) = split.filter(|_| on_stack(&ARM64.v_places(f, &f.params)) == 0) {
        let plain = |v: V| match alloc.loc[v as usize] {
            Loc::R(r) => saved & (1 << r) == 0,
            Loc::S(_) => false,
            Loc::None | Loc::K(_) | Loc::F(_) | Loc::Secret(_) | Loc::P(..) => true,
        };
        let outside: Vec<B> = cfg.rpo.iter().copied().filter(|b| !cfg.dominates(at, *b)).collect();
        // The parameters of the block itself are passed before the prologue runs.
        let mut ok = f.params.iter().chain(&f.blocks[at as usize].params).all(|p| plain(*p));
        ok &= !alloc.brief.iter().any(|b| saved & (1 << b.reg) != 0);
        for &b in &outside {
            let block = &f.blocks[b as usize];
            ok &= block.params.iter().all(|p| plain(*p));
            block.insts.iter().for_each(|i| {
                i.uses(|v| ok &= plain(v));
                i.defs(|v| ok &= plain(v));
                ok &= !calls(i);
            });
            block.term.uses(|v| ok &= plain(v));
            ok &= !matches!(&block.term, Term::Ret(vals) if on_stack(&ARM64.op_places(f, vals)) > 0);
        }
        if ok {
            outside.iter().for_each(|b| bare[*b as usize] = true);
        }
    }

    // A block without instructions whose jump needs no moves is never entered: its
    // predecessors go to where it goes.
    let blocks = asm.labels(f.blocks.len());
    let mut gen = Gen {
        a: asm,
        f,
        alloc,
        func_labels,
        rt,
        kernels,
        blocks,
        checks,
        frame,
        brief: 0,
        saves: 0,
        now: Vec::new(),
        label: (0..f.blocks.len() as B).collect(),
        prologue_at: split.unwrap_or(NONE),
        bare,
        flags: None,
        tables: Vec::new(),
        told,
        loaded: None,
        stopping: Vec::new(),
        pieces: None,
    };
    if windows.is_some() {
        gen.pieces = Some(Pieces::new(gen.steps(false), false));
    }
    let skipped: Vec<Option<B>> = f
        .blocks
        .iter()
        .enumerate()
        .map(|(b, block)| match &block.term {
            Term::Jmp(e) if b != 0 && Some(b as B) != split && block.insts.is_empty() && e.to != b as B => {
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
    let mut aligned = vec![false; f.blocks.len()];
    let mut innermost = vec![limit; cfg.loops.len()];
    for lp in cfg.loops.iter().filter(|lp| lp.parent != NONE) {
        innermost[lp.parent as usize] = false;
    }
    for (lp, _) in cfg.loops.iter().zip(&innermost).filter(|(_, inner)| **inner) {
        aligned[lp.header as usize] = true;
    }
    gen.generate(&cfg, &freq, &order, &aligned);
    if let (Some(w), Some(pieces)) = (&mut windows, gen.pieces.take()) {
        w.unwind.extend(pieces.done(gen.a));
    }
    destroys[index] = writes & LOST;
    #[cfg(debug_assertions)]
    (destroys[index] = crate::faults::fewer(crate::faults::Fault::Destroyed, destroys[index]));
    let has_code = told::with_code(&order, &gen.label);
    Ok(gen.told.map(|told| Tale { told, number: index as u32, start: func_labels[index], blocks, has_code }))
}

/// What the validator needs of a function whose code is written, but has no address yet.
struct Tale {
    told: Told<Label>,
    number: u32,
    start: Label,
    blocks: Label,
    has_code: Vec<bool>,
}

impl Tale {
    fn compiled(self, at: &dyn Fn(Label) -> Option<u64>) -> vow_validate::Compiled {
        let place = |l| at(l).expect("the label is in the code");
        let block = |b: B| self.has_code[b as usize].then(|| place(self.blocks.after(b as usize)));
        self.told.finish(self.number, place(self.start), place, block)
    }
}

/// What differs between two ways to make a program.
#[derive(Clone, Copy)]
pub(crate) struct Way {
    pub(crate) os: Os,
    pub(crate) reach: Reach,
    /// The most bytes the memory may grow to, if there is a limit besides the system's.
    pub(crate) most_memory: Option<u64>,
    /// `Options::deletes_itself`.
    pub(crate) deletes_itself: bool,
    /// `Options::validate`.
    pub(crate) validate: bool,
    /// `Options::counts`.
    pub(crate) counts: Option<&'static Counts>,
    /// `Options::workers`.
    pub(crate) workers: Workers,
    /// The program is a library (`library.rs`).
    pub(crate) library: bool,
    /// The linear memory and its size, if it is not where the register `MEMORY` points: in the routines that `x86mac.rs` translates.
    pub(crate) memory: Option<(i64, i64)>,
    /// `shuffle` is an instruction ([`crate::keeps_vectors`]).
    pub(crate) shuffle: bool,
}

/// An executable that does what `program` does, optimised.
pub(crate) fn emit(program: &Program, validated: &Validated, options: &Options, way: Way, nested: &Nested) -> Result<Native, BackendError> {
    passes::with_promises(|untold| emit_told(program, validated, options, way, nested, untold))
}

/// `untold`: [`passes::with_promises`].
fn emit_told(
    program: &Program,
    validated: &Validated,
    options: &Options,
    way: Way,
    nested: &Nested,
    untold: passes::Untold,
) -> Result<Native, passes::Failed> {
    mopt::start_checks();
    // With bounds checks a loop has more than one exit in each turn, and stays as it is.
    let vectors = if options.bounds_checks { Vectors::Off } else { options.vectors };
    let traits = Traits { pairs: vectors != Vectors::Off, told: options.validate, untold, ..Traits::arm64(options.bounds_checks) };
    let records = Records::new(program, &validated.layout);
    let mut module = middle(program, validated, &records, &traits, &[program.main.0], options.workers)?;
    vector::run(&mut module, vector::arm64_isas(vectors), vector::MAX_ARGS, options.workers)?;
    #[cfg(debug_assertions)]
    crate::faults::quiet(&mut module.effects);
    let make = |f: &mut Fun, effects: &[mopt::Effects]| {
        let mut split = mopt::finish(f, effects, &traits);
        let mut passed = passes::check(f, &Cfg::new(f), &ARM64, options.bounds_checks);
        let was = passed.as_ref().map_or(true, |p| p.as_ref().is_some_and(Passed::was_told)).then(|| passes::before(f)).flatten();
        // What cannot be followed is made with less. If that is another program, too, there is none.
        let mut why = Vec::new();
        for fewer in 1..=passes::LAST {
            let (Some(was), Err(e)) = (&was, &passed) else { break };
            why.push(passes::why(e));
            *f = was.with(fewer);
            split = passes::once_more(|| mopt::finish(f, effects, &Traits { fewer, ..traits }));
            passed = passes::check(f, &Cfg::new(f), &ARM64, options.bounds_checks);
            if let Ok(passed) = &mut passed {
                passed.iter_mut().for_each(|p| p.with_fewer(why.clone()));
            }
        }
        (split, passed, was)
    };
    let functions = each_of(&mut module, options.workers, |f, effects| {
        if a64twins::run(f) {
            mopt::check(f, "twins");
        }
        make(f, effects)
    })?;
    let mut passed = Vec::with_capacity(functions.len());
    let mut taken = Vec::with_capacity(functions.len());
    let mut before: Vec<Option<Fun>> = Vec::with_capacity(functions.len());
    for (i, f, (split, compared, was)) in functions {
        passed.push(compared.map_err(|e| in_func(program, i, e))?);
        taken.push((i, f, split));
        before.push(was);
    }
    let mut again = |i: usize| {
        let k = taken.iter().position(|(j, ..)| *j == i).expect("a function that was made");
        let Some(mut f) = before[k].take() else { return Ok(None) };
        f.knows_nothing();
        let (split, passed, _) = passes::once_more(|| make(&mut f, &module.effects));
        let passed = passed.map_err(|e| in_func(program, i, e))?;
        taken[k] = (i, f, split);
        Ok(Some(vec![passed]))
    };
    let compared = if options.validate { passes::settle(program, passed, options.workers, &mut again)? } else { Compared::NOTHING };
    let functions = taken.into_iter().map(Ok);
    let way = (way, options.library.as_ref());
    Ok(executable(program, validated, way, (options.bounds_checks, true), (&records, nested, compared), &module.imports, functions)?)
}

/// The same without optimisation, for every program that `validate` accepts.
pub(crate) fn emit_plain(
    program: &Program,
    validated: &Validated,
    way: Way,
    library: Option<&Library>,
    nested: &Nested,
) -> Result<Native, BackendError> {
    mopt::start_checks();
    let records = Records::new(program, &validated.layout);
    let layout = &validated.layout;
    let funcs = program.funcs.iter().enumerate();
    let built =
        funcs.map(|(i, func)| (i, mir::build_plain(program, layout, &records, FuncId(i as u32), func).map_err(|e| in_func(program, i, e))));
    let run = (!records.targets.is_empty()).then(|| (program.funcs.len(), mir::build_run(program, layout, &records, usize::MAX)));
    let functions = built.chain(run).map(|(i, f)| {
        let mut f = f?;
        mopt::compact(&mut f);
        a64low::pointers(&mut f);
        a64low::legalize(&mut f);
        mopt::split_edges(&mut f);
        mopt::compact(&mut f);
        mopt::check(&f, "plain");
        Ok((i, f, None))
    });
    let imports: Vec<usize> = (0..foreign::stubs(program)).collect();
    let way = Way { shuffle: false, ..way };
    executable(program, validated, (way, library), (true, false), (&records, nested, Compared::NOTHING), &imports, functions)
}

type Made = Result<(usize, Fun, Option<B>), BackendError>;

#[allow(clippy::too_many_arguments)]
fn executable(
    program: &Program,
    validated: &Validated,
    (way, library): (Way, Option<&Library>),
    (checks, optimized): (bool, bool),
    // What was compared of the passes comes last.
    (records, nested, compared): (&Records, &Nested, Compared),
    // The functions of C that are called.
    imports: &[usize],
    functions: impl Iterator<Item = Made>,
) -> Result<Native, BackendError> {
    let limit = if optimized { MAX_PROGRAM_BYTES } else { MOST_PLAIN };
    let not_compared = compared.unknown;
    crate::symbols::restart();
    let mut asm = Asm::new(way.reach);
    asm.on_any_stack = way.library || way.os == Os::Windows;
    let mut func_labels: Vec<Label> = program.funcs.iter().map(|_| asm.label()).collect();
    let mut runtime = a64rt::Runtime::new(&mut asm, way, &validated.uses, checks, records);
    runtime.anywhere = crate::library::is_lent_memory(program);
    runtime.foreign.of_c.shared = library.is_some_and(|l| l.kind == crate::library::Kind::Shared);
    // `run` comes behind the program's functions.
    func_labels.extend(runtime.labels.threads.filter(|_| !records.targets.is_empty()).map(|t| t.run));
    let first_stub = func_labels.len();
    func_labels.extend((0..foreign::stubs(program)).map(|_| asm.label()));
    runtime.start(&mut asm, program, func_labels[program.main.0 as usize], nested.main);
    let labels = runtime.labels;
    // The registers a call to each function destroys: everything it may, until its code
    // is there.
    let mut destroys = vec![LOST; func_labels.len()];
    // Those that ask the system for memory (`freq::asks`).
    let mut asks = vec![Asks::Never; func_labels.len()];
    // The routines for loops in vector instructions.
    let mut kernels = Kernels::default();
    let mut tales = Vec::new();
    let mut frames = Frames::new(program, first_stub);
    for made in functions {
        let (i, f, split) = made?;
        asm.align(if optimized { 16 } else { 4 });
        asm.bind(func_labels[i]);
        let start = asm.len();
        kernels.add(&f, &mut asm);
        let name = way.validate.then(|| program.funcs.get(i).map_or("run", |f| &f.name));
        let made = (&mut asks[..], &mut destroys[..], &mut frames);
        let tale =
            function(&f, split, made, i, &func_labels, &labels, &kernels, &mut asm, checks, optimized, runtime.windows.as_mut(), name)
                .map_err(|e| in_func(program, i, e))?;
        tales.extend(tale);
        crate::symbols::function(program, i, start as usize, asm.len() as usize, 0);
        if asm.len() > limit {
            return Err(BackendError::limit("the program exceeds the code size limit"));
        }
    }
    if way.validate {
        let loops = kernels.routines();
        let leaves: Vec<Label> = loops.iter().map(|l| l.0).collect();
        let label = |f| match f {
            RtFn::Print => Some(labels.print_i64),
            RtFn::Grow => Some(labels.grow),
            RtFn::PrintBytes => Some(labels.print_bytes),
            RtFn::Fill => Some(labels.fill),
            RtFn::Sys(op) => Some(labels.sys(op)),
            RtFn::Thread(r) => labels.threads.map(|t| t.label(r)),
            RtFn::Host(_) | RtFn::Fuel | RtFn::Turn => None,
        };
        let mut routines = told::routines(label, &[0, 1, 2, 3, 4, 5], 0);
        routines.extend(told::loops(loops));
        let exits = [(Some(labels.abort), None), (labels.ends_134, Some(134))];
        let stubs = told::stubs(program, &validated.layout, &ARM64, first_stub, &func_labels[first_stub..]);
        let ends = [Some(labels.fault), Some(labels.no_divisor), Some(labels.abort), labels.ends_134];
        asm.watch = Some(Box::new(move |at, origin, code| {
            told::check(
                (way.counts, way.workers),
                &vow_validate::Image {
                    arch: vow_validate::Arch::Arm64,
                    origin,
                    code,
                    functions: tales.into_iter().map(|t| t.compiled(at)).collect(),
                    ends: ends.into_iter().flatten().filter_map(at).collect(),
                    exits: exits.into_iter().filter_map(|(l, status)| Some((at(l?)?, status))).collect(),
                    routines: told::placed(routines, at),
                    leaves: leaves.into_iter().filter_map(at).collect(),
                    stubs: told::placed(stubs, at),
                    overflow: at(labels.overflow).map(|l| (l, 0)),
                    always: vec![MEMORY, crate::a64par::BLOCK],
                    below: 0,
                    secret: (Some(MEMORY), SECRET),
                    secret_words: vow_ir::SECRET_WORDS,
                    memory: (None, 0),
                    gs: false,
                    runtime: {
                        let word = |r, at| told::word(vow_validate::From::Reg(r), at);
                        let own = word(crate::a64par::BLOCK, crate::a64par::OWN);
                        vow_validate::Runtime { size: word(MEMORY, SIZE), size_7: word(MEMORY, SIZE_7), own, processor: Vec::new() }
                    },
                },
                compared,
            )
        }));
    }
    kernels.emit(&mut asm);
    if program.calls_c() {
        a64c::code(&mut runtime, &mut asm, program, imports, &func_labels, first_stub);
        if asm.len() > limit {
            return Err(BackendError::limit("the program exceeds the code size limit"));
        }
    }
    // Functions no longer called have no code; nothing refers to them either.
    // The functions of C that the code of a library calls itself need as much as those of macOS.
    let linux = way.os == Os::Linux && library.is_none();
    let routines = if way.os == Os::Windows {
        arm64::routines(&mut runtime, &mut asm);
        arm64::needs(&runtime)
    } else if linux {
        stack::ROUTINES_ARM64
    } else {
        stack::ROUTINES_SYSTEM
    };
    let need = stack::StackUse { not_compared, ..nested.need(&frames, program, routines) };
    let bytes = runtime.finish(asm, limit, library, &need)?;
    Ok((bytes, need))
}

#[cfg(test)]
#[path = "a64opt/tests.rs"]
mod tests;
