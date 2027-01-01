//! Register allocation for the graphs of `mir.rs`.
//!
//! The blocks are numbered in the order the code will have: block `b` starts at number
//! `start[b]`, its instructions follow one by one, its terminator comes last. Number `n`
//! covers the positions `4n..4n + 4`: operands are read at `4n`, registers an instruction
//! destroys are taken at `4n + 1`, results appear at `4n + 2` (see [`Until`] for operands
//! that are needed longer). A live range is a list of half-open position intervals, exact
//! per block, so values that are never live together share a register even when their
//! first definitions and last uses interleave.
//!
//! 1. Live ranges, from the uses of each vreg back to its definition.
//! 2. Coalescing: a block parameter and an argument passed for it become one *class* when
//!    their ranges do not overlap, those on the most frequent edges first. No move is
//!    needed between members of a class. (`Copy` instructions stay: `mopt::split_frame`
//!    made them to let a value change its register.)
//! 3. Assignment: classes in the order of uses per length, weighted by loop depth. Each
//!    takes a free register, preferably one a neighbouring instruction wants (a call's
//!    argument register, the first operand of a two-operand instruction). If none is
//!    free it may take the register of classes that are cheaper to keep in memory, all
//!    together; otherwise it is itself spilled. A register that calls destroy will do as well,
//!    if they are rare: the value is stored in front of each of them and read again behind it
//!    ([`Save`]), which costs less than leaving it in memory.
//! 4. A spilled class lives in a stack slot. Instructions that accept a memory operand use
//!    the slot; for the others the operand gets a register for just that instruction
//!    (`Alloc::brief`), which always succeeds as such ranges outrank all others.
//!    A constant is recomputed instead of being kept in a slot.
//!
//! Integers and floats have registers of their own ([`Class`](crate::mir::Class)); the
//! numbers from [`XMM0`] on are those of floats and of pairs. Everything above holds for all, and
//! integers and floats share spill slots. Pairs have others, so that two places on the stack are the
//! same or do not touch.

use crate::a64low;
use crate::mir::{BinOp, Cfg, Class as Kind, Elem, FBinOp, FUnOp, Fun, Inst, Lists, Map, Op, Term, Until, WideOp, B, NONE, V};
use std::collections::{BTreeMap, BinaryHeap};

pub(crate) const RAX: u8 = 0;
pub(crate) const RCX: u8 = 1;
pub(crate) const RDX: u8 = 2;
pub(crate) const RBX: u8 = 3;
pub(crate) const RSP: u8 = 4;
pub(crate) const RBP: u8 = 5;
pub(crate) const RSI: u8 = 6;
pub(crate) const RDI: u8 = 7;
pub(crate) const R8: u8 = 8;
pub(crate) const R9: u8 = 9;
pub(crate) const R10: u8 = 10;
pub(crate) const R11: u8 = 11;
pub(crate) const R12: u8 = 12;
pub(crate) const R13: u8 = 13;
pub(crate) const R14: u8 = 14;
pub(crate) const R15: u8 = 15;
/// The first of the sixteen registers for floats.
pub(crate) const XMM0: u8 = 16;
/// What the longer sequences of float instructions use for themselves.
pub(crate) const FTEMP: u8 = XMM0 + 15;
/// All registers of the machine that has the most: a set of them is a [`Set`].
const REGS: usize = 64;

/// A set of registers, one bit each.
pub(crate) type Set = u64;

/// What the allocation has to know about the machine. Registers have the numbers of the
/// emitter; no register has the same number as one of the other kind.
pub(crate) struct Machine {
    /// The registers for integers and those for floats, in the order they are tried.
    pub(crate) ints: &'static [u8],
    pub(crate) floats: &'static [u8],
    /// Where the first slots of a call's arguments, and of its results, travel.
    pub(crate) int_args: &'static [u8],
    pub(crate) float_args: &'static [u8],
    /// Instructions have the forms of ARM64: what each reads, writes and prefers is said by
    /// `a64low.rs`, and nothing but a move takes an operand from the stack.
    pub(crate) arm64: bool,
    /// Every register that a call may destroy.
    pub(crate) lost: Set,
    /// The registers of which a call keeps the lower half only. If it destroys one, that is in the way of
    /// pairs and of nothing else.
    pub(crate) halves: Set,
}

pub(crate) static X86: Machine =
    Machine { ints: &ORDER, floats: &XMMS, int_args: &ARG_REGS, float_args: &FARG_REGS, arm64: false, lost: CALLER_SAVED, halves: 0 };
/// The same for code that has the address of the memory in `r15`.
pub(crate) static X86_WITHOUT_R15: Machine = Machine { ints: ORDER.split_at(ORDER.len() - 1).0, ..X86 };

/// Where the first argument slots and result slots of a call travel.
pub(crate) const ARG_REGS: [u8; 6] = [RDI, RSI, RCX, R8, R9, R10];
/// The same for slots that hold floats, which are counted apart.
const FARG_REGS: [u8; 8] = [XMM0, XMM0 + 1, XMM0 + 2, XMM0 + 3, XMM0 + 4, XMM0 + 5, XMM0 + 6, XMM0 + 7];
/// All registers for floats, in the order they are tried.
const XMMS: [u8; 16] = [
    XMM0,
    XMM0 + 1,
    XMM0 + 2,
    XMM0 + 3,
    XMM0 + 4,
    XMM0 + 5,
    XMM0 + 6,
    XMM0 + 7,
    XMM0 + 8,
    XMM0 + 9,
    XMM0 + 10,
    XMM0 + 11,
    XMM0 + 12,
    XMM0 + 13,
    XMM0 + 14,
    FTEMP,
];
/// All registers but `rsp`, in the order they are tried: a call may destroy the first nine.
const ORDER: [u8; 15] = [RAX, RCX, RDX, RSI, RDI, R8, R9, R10, R11, RBX, RBP, R12, R13, R14, R15];
pub(crate) const CALLEE_SAVED: [u8; 6] = [RBX, RBP, R12, R13, R14, R15];
/// The registers for integers a call may destroy, as a bit set.
pub(crate) const CALLER_SAVED_INT: Set = 1 << RAX | 1 << RCX | 1 << RDX | 1 << RSI | 1 << RDI | 1 << R8 | 1 << R9 | 1 << R10 | 1 << R11;
/// Every register a call may destroy, as a bit set: all for floats are among them.
pub(crate) const CALLER_SAVED: Set = CALLER_SAVED_INT | 0xFFFF << XMM0;

/// Where the operands of an `Inst::Vector` are: first those a call may destroy.
pub(crate) const VECTOR_ARGS: [u8; 13] = [RDI, RSI, RCX, R8, R9, R10, R11, RBX, RBP, R12, R13, R14, R15];

/// Where its results are: the number of turns done in `rax`, and each reduction where the
/// operand with its first value was, which are the last ones.
pub(crate) fn vector_results(args: usize, rets: usize) -> impl Iterator<Item = u8> {
    std::iter::once(RAX).chain((args + 1 - rets..args).map(|k| VECTOR_ARGS[k]))
}

/// Where a value passed to a call, or returned by it, travels.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Place {
    Reg(u8),
    /// The place on the stack, from 0.
    Stack(u32),
}

impl Machine {
    /// The places of values of these kinds: the first ones in the registers of their kind, the
    /// others on the stack in their order.
    pub(crate) fn places(&self, kinds: impl IntoIterator<Item = Kind>) -> Vec<Place> {
        let (mut ints, mut floats, mut stack) = (self.int_args.iter(), self.float_args.iter(), 0);
        let place = |k: Kind| {
            let reg = match k {
                Kind::Int => ints.next(),
                Kind::Float => floats.next(),
                Kind::Pair | Kind::Quad => unreachable!("no slot of a value is a pair"),
            };
            reg.map_or_else(
                || {
                    stack += 1;
                    Place::Stack(stack - 1)
                },
                |r| Place::Reg(*r),
            )
        };
        kinds.into_iter().map(place).collect()
    }

    /// [`Machine::places`] of the values `ops`.
    pub(crate) fn op_places(&self, f: &Fun, ops: &[Op]) -> Vec<Place> {
        self.places(ops.iter().map(|o| f.class_of(*o)))
    }

    /// [`Machine::places`] of the values of the vregs `vs`.
    pub(crate) fn v_places(&self, f: &Fun, vs: &[V]) -> Vec<Place> {
        self.places(vs.iter().map(|v| f.class(*v)))
    }
}

/// The registers among `places`, as a bit set.
pub(crate) fn registers(places: &[Place]) -> Set {
    places.iter().fold(0, |m, p| if let Place::Reg(r) = p { m | 1 << r } else { m })
}

/// How many of `places` are on the stack.
pub(crate) fn on_stack(places: &[Place]) -> usize {
    places.iter().filter(|p| matches!(p, Place::Stack(_))).count()
}

/// [`Machine::places`] of the values `ops` on x86-64.
pub(crate) fn op_places(f: &Fun, ops: &[Op]) -> Vec<Place> {
    X86.op_places(f, ops)
}

/// [`Machine::places`] on x86-64 of the values of the vregs `vs`.
pub(crate) fn v_places(f: &Fun, vs: &[V]) -> Vec<Place> {
    X86.v_places(f, vs)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Loc {
    /// Never read.
    None,
    R(u8),
    /// A spill slot; for a pair this one and the next.
    S(u32),
    /// A constant, recomputed at each use.
    K(i64),
    /// The same for a float.
    F(u64),
    /// This word of the secret: a constant that is in memory.
    Secret(u8),
    /// The same for a pair of constants.
    P(u64, u64),
}

/// A spilled operand (or result) in a register for one instruction.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Brief {
    pub(crate) number: u32,
    pub(crate) v: V,
    pub(crate) reg: u8,
    pub(crate) result: bool,
}

/// A register that a call destroys and whose value is needed after it: it is stored in front of
/// the call and read again behind it.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Save {
    pub(crate) number: u32,
    pub(crate) reg: u8,
    pub(crate) kind: Kind,
    /// Where the value is meanwhile. A constant is not stored.
    pub(crate) at: Loc,
}

pub(crate) struct Alloc {
    pub(crate) loc: Vec<Loc>,
    pub(crate) slots: u32,
    /// The first of the slots for pairs, two for each: they are the last ones but for those of quads, four for each.
    pub(crate) pair_slots: u32,
    /// Ordered by number.
    pub(crate) brief: Vec<Brief>,
    /// The same.
    pub(crate) saves: Vec<Save>,
    /// The number each block starts at.
    pub(crate) start: Vec<u32>,
    /// Registers in use, as a bit set (those only destroyed by calls not counted).
    pub(crate) used: Set,
    machine: &'static Machine,
    /// What occupies each register: start to (end, class).
    busy: Vec<BTreeMap<u32, (u32, u32)>>,
    fixed: Fixed,
}

/// What an instruction costs if it never runs, for the room it takes, where one that runs once for
/// each run of the function costs 4096. With 96 the code of a web server is 6% larger, and no program
/// measured is faster.
const SIZE: u64 = 128;

/// How often one loop of a function runs and how often another does is a guess that may be wrong by a
/// factor of thousands: what tables are made with may run once, and what then looks for something in a
/// text for each letter. So a value that is needed in one loop and is in the way of the calls in another costs
/// at most this part of an instruction for each turn of that one, or of a loop around it.
const SPARE: u64 = 8;

/// The registers instructions destroy: from, to, and which, as a bit set. In order.
struct Fixed {
    list: Vec<(u32, u32, Set)>,
    /// For each of them, if it is a call: how often it runs, and [`SIZE`]; otherwise `u64::MAX`.
    calls: Vec<u64>,
    /// The loop each is in, or `NONE`.
    loops: Vec<u32>,
    /// Those that any of them destroys.
    any: Set,
    /// [`Machine::lost`] and [`Machine::halves`].
    by_calls: Set,
    halves: Set,
}

impl Fixed {
    fn new(m: &Machine) -> Fixed {
        Fixed { list: Vec::new(), calls: Vec::new(), loops: Vec::new(), any: 0, by_calls: m.lost, halves: m.halves }
    }

    /// Of the registers `mask`, which something destroys, those in which a value of this kind is lost.
    fn lost(&self, mask: Set, kind: Kind) -> Set {
        if kind.vector() {
            mask
        } else {
            mask & !self.halves
        }
    }

    /// The registers in which a value of this kind is destroyed at some position in `segs`.
    fn within(&self, segs: &[(u32, u32)], kind: Kind) -> Set {
        let mut all = 0;
        for &(s, e) in segs {
            let first = self.list.partition_point(|f| f.1 <= s);
            for f in self.list[first..].iter().take_while(|f| f.0 < e) {
                all |= f.2;
                if all == self.any {
                    return self.lost(all, kind);
                }
            }
        }
        self.lost(all, kind)
    }

    /// The places in the list that destroy a value of this kind in `r` at some position in `segs`.
    fn of(&self, segs: &[(u32, u32)], r: u8, kind: Kind) -> impl Iterator<Item = usize> + '_ {
        let ranges: Vec<(usize, u32)> = segs.iter().map(|&(s, e)| (self.list.partition_point(|f| f.1 <= s), e)).collect();
        let within = move |(first, e): (usize, u32)| (first..self.list.len()).take_while(move |k| self.list[*k].0 < e);
        ranges.into_iter().flat_map(within).filter(move |k| self.lost(self.list[*k].2, kind) & 1 << r != 0)
    }

    /// For each register how often the calls run that destroy a value of this kind there in `segs`, or
    /// `u64::MAX` if something else does. `None` if all that calls destroy are destroyed more often than `most`.
    fn weights(&self, segs: &[(u32, u32)], kind: Kind, most: u64) -> Option<[u64; REGS]> {
        // Most calls destroy all of them.
        let mut every = 0u64;
        let mut own = [0u64; REGS];
        for &(s, e) in segs {
            let first = self.list.partition_point(|f| f.1 <= s);
            for (f, w) in self.list[first..].iter().zip(&self.calls[first..]).take_while(|(f, _)| f.0 < e) {
                let mut mask = self.lost(f.2, kind);
                if mask & self.by_calls == self.by_calls {
                    every = every.saturating_add(*w);
                    mask &= !self.by_calls;
                    if every > most {
                        return None;
                    }
                }
                while mask != 0 {
                    let r = mask.trailing_zeros() as usize;
                    own[r] = own[r].saturating_add(*w);
                    mask &= mask - 1;
                }
            }
        }
        (0..REGS).filter(|r| self.by_calls & 1 << r != 0).for_each(|r| own[r] = own[r].saturating_add(every));
        Some(own)
    }
}

impl Alloc {
    /// Registers that hold nothing at `position`, as a bit set.
    pub(crate) fn free_at(&self, position: u32) -> Set {
        let fixed = self.fixed.within(&[(position, position + 1)], Kind::Pair);
        let mut free = 0;
        for &r in self.machine.ints.iter().chain(self.machine.floats) {
            let taken = self.busy[r as usize].range(..=position).next_back().is_some_and(|(_, (e, _))| *e > position);
            if !taken && fixed & (1 << r) == 0 {
                free |= 1 << r;
            }
        }
        free
    }
}

type Segs = Vec<(u32, u32)>;

fn overlap(a: &Segs, b: &Segs) -> bool {
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        if a[i].1 <= b[j].0 {
            i += 1;
        } else if b[j].1 <= a[i].0 {
            j += 1;
        } else {
            return true;
        }
    }
    false
}

/// Sorts intervals and joins those that touch.
fn tidy(segs: &mut Segs) {
    segs.sort_unstable();
    let mut n = 0;
    for i in 0..segs.len() {
        if n > 0 && segs[n - 1].1 >= segs[i].0 {
            segs[n - 1].1 = segs[n - 1].1.max(segs[i].1);
        } else {
            segs[n] = segs[i];
            n += 1;
        }
    }
    segs.truncate(n);
}

/// The vregs of one location: a list from `first` to `last` linked by `Assigner::next`.
struct Class {
    first: V,
    last: V,
    members: u32,
    segs: Segs,
    cost: u64,
    /// The part of the cost that is for arguments of calls: these are moved anyway.
    passed: u64,
    reg: Option<u8>,
    evicted: u8,
    /// Where it is in its register, if that is not `segs`: a call destroys it in between.
    held: Option<Segs>,
    /// A single constant.
    constant: bool,
    kind: Kind,
    /// For the operand of one instruction only: which.
    brief: Option<(u32, V, bool)>,
}

#[derive(Clone, Copy)]
pub(crate) enum Hint {
    Reg(u8),
    /// The register of the class of this vreg.
    Same(V),
}

#[derive(Clone, Copy)]
struct Use {
    number: u32,
    until: Until,
    /// The instruction accepts the operand in memory, or a constant moved into place.
    memory: bool,
    /// It accepts a pair of constants in memory (which is aligned, as a spill slot is not).
    pooled: bool,
    /// The use is a move (a call's argument, a returned value, a jump's argument).
    moved: bool,
}

/// The fixed registers instruction `i` destroys, and until when they stay reserved.
fn clobbers(i: &Inst, m: &Machine, calls: &dyn Fn(&Inst) -> Set) -> (Set, Until) {
    match i {
        _ if m.arm64 => a64low::clobbers(i, calls),
        Inst::FBin { op: FBinOp::Min | FBinOp::Max, .. } | Inst::FUn { op: FUnOp::Nearest, .. } => (1 << FTEMP, Until::End),
        Inst::Single { op, .. } if op.twice() => (1 << FTEMP, Until::End),
        Inst::FUn { op: FUnOp::Floor | FUnOp::Ceil | FUnOp::Trunc, .. } => (1 << FTEMP | 1 << RAX, Until::End),
        Inst::Bin { op, b: Op::V(_), .. } if op.is_shift() => (1 << RCX, Until::End),
        Inst::Fits { op, .. } if *op != BinOp::Sub => (1 << RAX, Until::Clobber),
        Inst::Div { .. } | Inst::DivWide { .. } | Inst::MulHi { .. } | Inst::MulHigh { .. } => (1 << RAX | 1 << RDX, Until::Clobber),
        Inst::Call { .. } | Inst::Rt { .. } | Inst::Vector { .. } => (calls(i), Until::Clobber),
        Inst::StoreAs { elem: Elem::F32, .. } => (1 << FTEMP, Until::Clobber),
        Inst::Wide { op: WideOp::Float(FBinOp::Min | FBinOp::Max) | WideOp::Join(Kind::Int) | WideOp::Lane(Kind::Int, 1), .. } => {
            (1 << FTEMP, Until::End)
        }
        Inst::Lanes { op, args, .. } => (crate::x86opt::lanes::clobbers(*op, args), Until::End),
        _ => (0, Until::Start),
    }
}

/// The results of tested sums ([`Inst::tested_sum`]) that nothing reads. They get no register, and x86-64 computes the
/// sum in RAX for its test.
fn tested_only(f: &Fun, order: &[B]) -> Vec<V> {
    let insts = || order.iter().flat_map(|b| &f.blocks[*b as usize].insts);
    let mut unread: Vec<V> = insts().filter_map(Inst::tested_sum).collect();
    if unread.is_empty() {
        return unread;
    }
    let mut read = vec![false; f.nv as usize];
    insts().for_each(|i| i.uses(|v| read[v as usize] = true));
    order.iter().for_each(|b| f.blocks[*b as usize].term.uses(|v| read[v as usize] = true));
    unread.retain(|v| !read[*v as usize]);
    unread.sort_unstable();
    unread
}

/// Assigns locations. `order` is the order of the code, `calls` the registers a call
/// instruction destroys, `freq` how often each block runs relative to the entry.
pub(crate) fn allocate(f: &Fun, cfg: &Cfg, order: &[B], freq: &[u64], m: &'static Machine, calls: &dyn Fn(&Fun, &Inst) -> Set) -> Alloc {
    let calls = &|i: &Inst| calls(f, i);
    let nv = f.nv as usize;
    let mut start = vec![NONE; f.blocks.len()];
    let mut next = 0;
    for &b in order {
        start[b as usize] = next;
        next += f.blocks[b as usize].insts.len() as u32 + 2;
    }
    let unread = if m.arm64 { Vec::new() } else { tested_only(f, order) };
    // Definitions, uses and their weights.
    let mut def_pos = vec![NONE; nv];
    let mut def_block = vec![NONE; nv];
    let mut def_moved = vec![false; nv];
    let mut constant: Vec<Option<Loc>> = vec![None; nv];
    let mut uses: Vec<(V, (Use, B))> = Vec::with_capacity(2 * nv);
    let mut cost = vec![0u64; nv];
    let mut passed = vec![0u64; nv];
    let mut hints: Vec<(V, (Hint, u64))> = Vec::with_capacity(2 * nv);
    let mut fixed = Fixed::new(m);
    // Those that are always in the same register, which holds nothing else.
    let mut placed: Vec<(V, u8)> = Vec::new();
    let args_at = |p: Place| if let Place::Reg(r) = p { Some(Hint::Reg(r)) } else { None };
    for (p, at) in f.params.iter().zip(m.v_places(f, &f.params)) {
        def_pos[*p as usize] = 0;
        def_block[*p as usize] = 0;
        def_moved[*p as usize] = true;
        cost[*p as usize] += 1;
        if let Some(h) = args_at(at) {
            hints.push((*p, (h, 1)));
        }
    }
    for &b in order {
        let block = &f.blocks[b as usize];
        let w = freq[b as usize];
        let s = start[b as usize];
        for p in &block.params {
            def_pos[*p as usize] = 4 * s;
            def_block[*p as usize] = b;
            def_moved[*p as usize] = true;
            cost[*p as usize] += w;
        }
        for (k, i) in block.insts.iter().enumerate() {
            let number = s + 1 + k as u32;
            let moved = matches!(i, Inst::Call { .. } | Inst::Rt { .. } | Inst::Vector { .. });
            let pooled = !m.arm64 && matches!(i, Inst::Wide { op, .. } if !matches!(op, WideOp::Float(FBinOp::Min | FBinOp::Max)));
            let mut note = |o: Op, until: Until, memory: bool| {
                if let Op::V(v) = o {
                    uses.push((v, (Use { number, until, memory, pooled, moved }, b)));
                    cost[v as usize] += w;
                    passed[v as usize] += if moved {
                        w
                    } else if memory {
                        w / 2
                    } else {
                        0
                    };
                }
            };
            if m.arm64 {
                a64low::operands(i, note);
            } else {
                i.operands(&mut note);
            }
            if let Some(at) = a64low::home(i) {
                placed.push((i.dst().expect("a value"), at));
            }
            i.defs(|v| {
                def_pos[v as usize] = 4 * number + 2;
                def_block[v as usize] = b;
                def_moved[v as usize] = moved || !m.arm64 && matches!(i, Inst::Copy { .. });
                cost[v as usize] += w;
            });
            match i {
                Inst::Const { dst, val } => constant[*dst as usize] = Some(Loc::K(*val)),
                Inst::FConst { dst, bits } => constant[*dst as usize] = Some(Loc::F(*bits)),
                Inst::Secret { dst, word } => constant[*dst as usize] = Some(Loc::Secret(*word)),
                Inst::Wide { op: WideOp::Const(x, y), dst, .. } => constant[*dst as usize] = Some(Loc::P(*x, *y)),
                _ => {}
            }
            let (mask, until) = match i.tested_sum() {
                Some(dst) if unread.binary_search(&dst).is_ok() => (1 << RAX, Until::Clobber),
                _ => clobbers(i, m, calls),
            };
            if mask != 0 {
                fixed.list.push((4 * number + 1, 4 * number + until as u32, mask));
                fixed.calls.push(if moved { w + SIZE } else { u64::MAX });
                fixed.loops.push(cfg.loop_of[b as usize]);
                fixed.any |= mask;
            }
            let mut hint = |o: Op, h: Hint| {
                if let Op::V(v) = o {
                    hints.push((v, (h, w)));
                }
            };
            match i {
                _ if m.arm64 => a64low::hints(f, i, m, hint),
                Inst::Bin { op, dst, a, b } | Inst::Exact { op, dst, a, b, .. } => {
                    if let Op::V(x) = a {
                        hint(*a, Hint::Same(*dst));
                        hint(Op::V(*dst), Hint::Same(*x));
                    }
                    if let (true, Op::V(x)) = (op.commutes(), b) {
                        hint(*b, Hint::Same(*dst));
                        hint(Op::V(*dst), Hint::Same(*x));
                    }
                    if op.is_shift() {
                        hint(*b, Hint::Reg(RCX));
                    }
                }
                // The other way round it would pull a value of the blocks before the frame
                // into a register that has to be saved there.
                Inst::Copy { dst, src: Op::V(x) } => hint(Op::V(*dst), Hint::Same(*x)),
                Inst::FBin { op, dst, a, b } => {
                    for (o, tied) in [(a, true), (b, op.commutes())] {
                        if let (Op::V(x), true) = (o, tied) {
                            hint(*o, Hint::Same(*dst));
                            hint(Op::V(*dst), Hint::Same(*x));
                        }
                    }
                }
                Inst::FUn { dst, a: a @ Op::V(x), .. } => {
                    hint(*a, Hint::Same(*dst));
                    hint(Op::V(*dst), Hint::Same(*x));
                }
                Inst::BinMem { dst, a, .. } | Inst::FBinMem { dst, a, .. } => {
                    if let Op::V(x) = a {
                        hint(*a, Hint::Same(*dst));
                        hint(Op::V(*dst), Hint::Same(*x));
                    }
                }
                Inst::Single { op, dst, a, b } => {
                    for (o, tied) in [(a, true), (b, op.commutes())] {
                        if let (Op::V(x), true) = (o, tied) {
                            hint(*o, Hint::Same(*dst));
                            hint(Op::V(*dst), Hint::Same(*x));
                        }
                    }
                }
                Inst::Wide { op, dst, a, b } => {
                    for (o, tied) in [(a, true), (b, op.commutes())] {
                        if let (Op::V(x), true) = (o, tied) {
                            hint(*o, Hint::Same(*dst));
                            hint(Op::V(*dst), Hint::Same(*x));
                        }
                    }
                }
                Inst::Lanes { op, dst, args: [a, b, _] } if op.one_instruction() => {
                    for (o, tied) in [(a, true), (b, op.commutes())] {
                        if let (Op::V(x), true) = (o, tied) {
                            hint(*o, Hint::Same(*dst));
                            hint(Op::V(*dst), Hint::Same(*x));
                        }
                    }
                }
                Inst::Select { dst, t, f, .. } => {
                    for o in [t, f] {
                        if let Op::V(x) = o {
                            hint(*o, Hint::Same(*dst));
                            hint(Op::V(*dst), Hint::Same(*x));
                        }
                    }
                }
                Inst::Div { rem, dst, a, .. } => {
                    hint(*a, Hint::Reg(RAX));
                    hint(Op::V(*dst), Hint::Reg(if *rem { RDX } else { RAX }));
                }
                Inst::DivWide { dst, high, low, .. } => {
                    hint(*high, Hint::Reg(RDX));
                    hint(*low, Hint::Reg(RAX));
                    hint(Op::V(*dst), Hint::Reg(RAX));
                }
                Inst::MulHi { dst, .. } => hint(Op::V(*dst), Hint::Reg(RDX)),
                Inst::MulHigh { dst, a, .. } => {
                    hint(*a, Hint::Reg(RAX));
                    hint(Op::V(*dst), Hint::Reg(RDX));
                }
                Inst::Call { args, rets, .. } => {
                    args.iter().zip(op_places(f, args)).for_each(|(a, p)| args_at(p).into_iter().for_each(|h| hint(*a, h)));
                    rets.iter().zip(v_places(f, rets)).for_each(|(v, p)| args_at(p).into_iter().for_each(|h| hint(Op::V(*v), h)));
                }
                Inst::Vector { args, rets, .. } => {
                    args.iter().zip(VECTOR_ARGS).for_each(|(a, r)| hint(*a, Hint::Reg(r)));
                    rets.iter().zip(vector_results(args.len(), rets.len())).for_each(|(v, r)| hint(Op::V(*v), Hint::Reg(r)));
                }
                Inst::Rt { args, ret, .. } => {
                    args.iter().zip(crate::x86rt::SYS_REGS).for_each(|(a, r)| hint(*a, Hint::Reg(r)));
                    ret.iter().for_each(|v| hint(Op::V(*v), Hint::Reg(RAX)));
                }
                _ => {}
            }
        }
        let number = s + 1 + block.insts.len() as u32;
        let mut note = |o: Op, memory: bool, moved: bool| {
            if let Op::V(v) = o {
                uses.push((v, (Use { number, until: Until::Start, memory, pooled: false, moved }, b)));
                cost[v as usize] += w;
            }
        };
        let moved = matches!(block.term, Term::Ret(_) | Term::Tail { .. } | Term::Exit(_));
        block.term.own_ops(|o, memory| note(o, memory && (moved || !m.arm64), moved));
        block.term.edges().flat_map(|e| &e.args).for_each(|a| note(*a, true, true));
        if let Term::Ret(vals) | Term::Tail { args: vals, .. } = &block.term {
            for (v, p) in vals.iter().zip(m.op_places(f, vals)) {
                if let (Op::V(v), Some(h)) = (v, args_at(p)) {
                    hints.push((*v, (h, w)));
                }
            }
        }
    }

    let at_home: Vec<V> = placed.iter().map(|p| p.0).collect();
    uses.retain(|(v, _)| !at_home.contains(v));
    let uses = Lists::group(nv, || uses.iter().copied());
    let hints = Lists::group(nv, || hints.iter().copied());

    // Live ranges.
    let mut classes: Vec<Class> = Vec::with_capacity(nv);
    let mut class_of: Vec<u32> = vec![NONE; nv];
    let mut seen = vec![NONE; f.blocks.len()];
    let mut last = vec![0u32; f.blocks.len()];
    let block_end = |b: B| 4 * (start[b as usize] + 2 + f.blocks[b as usize].insts.len() as u32);
    let (mut inside, mut work): (Vec<B>, Vec<B>) = (Vec::new(), Vec::new());
    for v in 0..nv {
        if uses[v].is_empty() {
            continue;
        }
        let home = def_block[v];
        inside.clear();
        let mut home_end = def_pos[v];
        for &(u, b) in &uses[v] {
            let end = 4 * u.number + u.until as u32;
            if b == home {
                home_end = home_end.max(end);
                continue;
            }
            if seen[b as usize] != v as u32 {
                seen[b as usize] = v as u32;
                last[b as usize] = 0;
                inside.push(b);
                work.push(b);
            }
            last[b as usize] = last[b as usize].max(end);
        }
        // Live at the start of `b`, so at the end of every predecessor.
        while let Some(b) = work.pop() {
            for &p in &cfg.preds[b as usize] {
                if p == home {
                    home_end = block_end(p);
                    continue;
                }
                if seen[p as usize] != v as u32 {
                    seen[p as usize] = v as u32;
                    inside.push(p);
                    work.push(p);
                }
                last[p as usize] = block_end(p);
            }
        }
        let mut segs: Segs = Vec::with_capacity(inside.len() + 1);
        segs.push((def_pos[v], home_end.max(def_pos[v] + 1)));
        segs.extend(inside.iter().map(|b| (4 * start[*b as usize], last[*b as usize])));
        tidy(&mut segs);
        class_of[v] = classes.len() as u32;
        // A float constant is as well an operand in memory, and so is a secret.
        let pool = matches!(constant[v], Some(Loc::F(_) | Loc::Secret(_) | Loc::P(..)));
        classes.push(Class {
            first: v as V,
            last: v as V,
            members: 1,
            segs,
            cost: if pool { cost[v].div_ceil(4) } else { cost[v] },
            passed: if pool { passed[v] / 4 } else { passed[v] },
            reg: None,
            evicted: 0,
            held: None,
            constant: constant[v].is_some(),
            kind: f.class(v as V),
            brief: None,
        });
    }

    // Coalescing.
    let mut pairs: Vec<(std::cmp::Reverse<u64>, V, V)> = Vec::new();
    for &b in order {
        let block = &f.blocks[b as usize];
        let w = std::cmp::Reverse(freq[b as usize]);
        if let Term::Jmp(e) = &block.term {
            for (p, a) in f.blocks[e.to as usize].params.iter().zip(&e.args) {
                if let Op::V(a) = a {
                    pairs.push((w, *p, *a));
                }
            }
        }
    }
    let mut next_member: Vec<V> = vec![NONE; nv];
    pairs.sort_by_key(|p| p.0);
    for (_, x, y) in pairs {
        let (cx, cy) = (class_of[x as usize], class_of[y as usize]);
        if cx == cy || cx == NONE || cy == NONE || overlap(&classes[cx as usize].segs, &classes[cy as usize].segs) {
            continue;
        }
        let (keep, gone) = if classes[cx as usize].members >= classes[cy as usize].members { (cx, cy) } else { (cy, cx) };
        let old = &mut classes[gone as usize];
        let (first, last, members, cost, passed) = (old.first, old.last, std::mem::take(&mut old.members), old.cost, old.passed);
        let segs = std::mem::take(&mut old.segs);
        let mut v = first;
        while v != NONE {
            class_of[v as usize] = keep;
            v = next_member[v as usize];
        }
        let k = &mut classes[keep as usize];
        next_member[k.last as usize] = first;
        k.last = last;
        k.members += members;
        k.constant = false;
        k.segs.extend(segs);
        tidy(&mut k.segs);
        k.cost += cost;
        k.passed += passed;
    }

    let mut a = Assigner {
        cfg,
        freq,
        uses: &uses,
        def_block: &def_block,
        classes,
        class_of,
        next: next_member,
        hints,
        busy: vec![BTreeMap::new(); REGS],
        fixed,
        look: 0,
        seen: Vec::new(),
        queue: BinaryHeap::new(),
        used: 0,
        machine: m,
    };
    for c in 0..a.classes.len() as u32 {
        if a.classes[c as usize].members > 0 {
            a.enqueue(c);
        }
    }
    while let Some((_, _, std::cmp::Reverse(c))) = a.queue.pop() {
        if a.assign(c) {
            continue;
        }
        // Spill: a register only where an instruction needs one.
        let mut member = a.classes[c as usize].first;
        while member != NONE {
            let v = member;
            member = a.next[v as usize];
            let recompute = a.classes[c as usize].members == 1 && constant[v as usize].is_some();
            // Integer constants can take the place of a register only where they are moved,
            // floats and secrets have a place in memory.
            let immediate = recompute && matches!(constant[v as usize], Some(Loc::K(_)));
            let mut list: Vec<Use> = uses[v as usize].iter().map(|u| u.0).collect();
            list.sort_by_key(|u| u.number);
            let mut i = 0;
            while i < list.len() {
                let number = list[i].number;
                let (mut until, mut needed) = (0, false);
                while i < list.len() && list[i].number == number {
                    let u = list[i];
                    if !(u.moved || u.memory && !immediate || u.pooled && recompute) {
                        needed = true;
                    }
                    until = until.max(u.until as u32);
                    i += 1;
                }
                if needed {
                    a.brief((4 * number, 4 * number + until), (number, v, false), f.class(v));
                }
            }
            if !def_moved[v as usize] && !recompute {
                let number = def_pos[v as usize] / 4;
                a.brief((4 * number + 2, 4 * number + 4), (number, v, true), f.class(v));
            }
        }
    }

    // Slots, shared by classes that are never live together.
    let mut slots: Vec<Segs> = Vec::new();
    let mut pair_slots: Vec<Segs> = Vec::new();
    let mut quad_slots: Vec<Segs> = Vec::new();
    let mut loc = vec![Loc::None; nv];
    let mut brief = Vec::new();
    let mut saves = Vec::new();
    for c in &a.classes {
        if let (Some((number, v, result)), Some(reg)) = (c.brief, c.reg) {
            brief.push(Brief { number, v, reg, result });
            continue;
        }
        if c.members == 0 {
            continue;
        }
        let mut memory = || match constant[c.first as usize] {
            Some(k) if c.constant => k,
            _ => {
                let slots = match c.kind {
                    Kind::Int | Kind::Float => &mut slots,
                    Kind::Pair => &mut pair_slots,
                    Kind::Quad => &mut quad_slots,
                };
                let s = slots.iter().position(|s| !overlap(s, &c.segs)).unwrap_or_else(|| {
                    slots.push(Vec::new());
                    slots.len() - 1
                });
                slots[s].extend(&c.segs);
                tidy(&mut slots[s]);
                Loc::S(s as u32)
            }
        };
        let l = match c.reg {
            Some(r) => {
                if c.held.is_some() {
                    let at = memory();
                    let save = |k: usize| Save { number: a.fixed.list[k].0 / 4, reg: r, kind: c.kind, at };
                    saves.extend(a.fixed.of(&c.segs, r, c.kind).map(save));
                }
                Loc::R(r)
            }
            None => memory(),
        };
        let mut v = c.first;
        while v != NONE {
            loc[v as usize] = l;
            v = a.next[v as usize];
        }
    }
    placed.into_iter().for_each(|(v, r)| loc[v as usize] = Loc::R(r));
    // Those of the pairs are behind the others, and then come those of the quads.
    let (first_pair, first_quad) = (slots.len(), slots.len() + 2 * pair_slots.len());
    let behind = |l: &mut Loc, kind: Kind| {
        if let Loc::S(s) = l {
            *s = match kind {
                Kind::Int | Kind::Float => *s,
                Kind::Pair => first_pair as u32 + 2 * *s,
                Kind::Quad => first_quad as u32 + 4 * *s,
            };
        }
    };
    loc.iter_mut().zip(0..).for_each(|(l, v)| behind(l, f.class(v)));
    saves.iter_mut().for_each(|s| behind(&mut s.at, s.kind));
    saves.sort_by_key(|s| (s.number, s.reg));
    brief.sort_by_key(|b| (b.number, b.result, b.v));
    debug_assert!(a.nothing_lost(), "internal error: a register is destroyed while it holds a value");
    Alloc {
        loc,
        slots: (first_quad + 4 * quad_slots.len()) as u32,
        pair_slots: first_pair as u32,
        brief,
        saves,
        start,
        used: a.used,
        machine: m,
        busy: a.busy,
        fixed: a.fixed,
    }
}

struct Assigner<'a> {
    cfg: &'a Cfg,
    freq: &'a [u64],
    /// The uses of each vreg, and the block that defines it.
    uses: &'a Lists<(Use, B)>,
    def_block: &'a [B],
    classes: Vec<Class>,
    class_of: Vec<u32>,
    /// The next vreg of the same class.
    next: Vec<V>,
    hints: Lists<(Hint, u64)>,
    busy: Vec<BTreeMap<u32, (u32, u32)>>,
    fixed: Fixed,
    /// The number of the last look for conflicts, and of the last that met each class.
    look: u32,
    seen: Vec<u32>,
    /// (uses per length, cost, class)
    queue: BinaryHeap<(u64, u64, std::cmp::Reverse<u32>)>,
    used: Set,
    machine: &'static Machine,
}

/// How often a class may lose its register to others.
const MAX_EVICTIONS: u8 = 3;

impl Assigner<'_> {
    fn enqueue(&mut self, c: u32) {
        let class = &self.classes[c as usize];
        let length: u64 = class.segs.iter().map(|s| u64::from(s.1 - s.0)).sum();
        let density = class.cost.saturating_mul(1 << 16) / (length + 16);
        self.queue.push((density, class.cost, std::cmp::Reverse(c)));
    }

    /// Whether `class`, in a register that all calls destroy, is needed in each loop about as often as it
    /// is stored and read again there ([`SPARE`]).
    fn pays_in_each_loop(&self, class: &Class) -> bool {
        let times = if class.constant { 1 } else { 2 };
        let mut stored: Map<u32, u64> = Map::default();
        for &(s, e) in &class.segs {
            let first = self.fixed.list.partition_point(|f| f.1 <= s);
            for k in (first..self.fixed.list.len()).take_while(|k| self.fixed.list[*k].0 < e) {
                if self.fixed.calls[k] != u64::MAX && self.fixed.loops[k] != NONE {
                    *stored.entry(self.fixed.loops[k]).or_insert(0) += times * (self.fixed.calls[k] - SIZE);
                }
            }
        }
        for (&l, stored) in &mut stored {
            let mut turns = 0;
            let mut around = l;
            while around != NONE {
                let of = &self.cfg.loops[around as usize];
                turns = turns.max(self.freq[of.header as usize]);
                around = of.parent;
            }
            *stored = stored.saturating_sub(turns / SPARE);
        }
        stored.retain(|_, s| *s > 0);
        if stored.is_empty() {
            return true;
        }
        let mut needed = |b: B, w: u64| {
            let mut l = self.cfg.loop_of[b as usize];
            while l != NONE {
                if let Some(s) = stored.get_mut(&l) {
                    *s = s.saturating_sub(w);
                }
                l = self.cfg.loops[l as usize].parent;
            }
        };
        let mut v = class.first;
        while v != NONE {
            let b = self.def_block[v as usize];
            needed(b, self.freq[b as usize]);
            for &(u, b) in self.uses[v as usize].iter().filter(|(u, _)| !u.moved) {
                needed(b, self.freq[b as usize] / if u.memory { 2 } else { 1 });
            }
            v = self.next[v as usize];
        }
        stored.values().all(|s| *s == 0)
    }

    /// The classes in register `r` that are in the way of class `c`, and `sum` with what they cost, unless
    /// that is `most` or more, or `fits` does not hold for one of them. Gives up at the first that decides
    /// this: a register may hold thousands of values for one instruction each.
    fn conflicts(&mut self, r: u8, c: u32, mut sum: u64, most: Option<u64>, fits: impl Fn(&Class) -> bool) -> Option<(u64, Vec<u32>)> {
        let too_much = |sum: u64| most.is_some_and(|most| sum >= most);
        let busy = &self.busy[r as usize];
        self.look += 1;
        self.seen.resize(self.classes.len(), 0);
        let mut out: Vec<u32> = Vec::new();
        for &(s, e) in &self.classes[c as usize].segs {
            for (_, &(end, d)) in busy.range(..e).rev() {
                if end <= s {
                    break;
                }
                if std::mem::replace(&mut self.seen[d as usize], self.look) == self.look {
                    continue;
                }
                let class = &self.classes[d as usize];
                sum = sum.saturating_add(class.cost);
                if too_much(sum) || !fits(class) {
                    return None;
                }
                out.push(d);
            }
        }
        (!too_much(sum)).then_some((sum, out))
    }

    fn is_free(&self, r: u8, segs: &Segs) -> bool {
        let busy = &self.busy[r as usize];
        segs.iter().all(|&(s, e)| busy.range(..e).next_back().is_none_or(|(_, &(end, _))| end <= s))
    }

    /// No register holds a value where an instruction destroys it.
    fn nothing_lost(&self) -> bool {
        self.fixed.list.iter().all(|&(s, e, mask)| {
            let kept = |r: u8, c: u32| self.fixed.lost(mask, self.classes[c as usize].kind) & 1 << r == 0;
            let here = |r: u8| self.busy[r as usize].range(..e).rev().map(|(_, b)| *b).take_while(|b| b.0 > s);
            (0..REGS as u8).filter(|r| mask & 1 << r != 0).all(|r| here(r).all(|(_, c)| kept(r, c)))
        })
    }

    /// `destroyed`: something destroys `r` while `c` is needed.
    fn occupy(&mut self, c: u32, r: u8, destroyed: bool) {
        let class = &mut self.classes[c as usize];
        if destroyed {
            let mut held: Segs = Vec::with_capacity(class.segs.len() + 1);
            let mut calls = self.fixed.of(&class.segs, r, class.kind).map(|k| self.fixed.list[k]).peekable();
            for &(mut s, e) in &class.segs {
                while let Some((from, to, _)) = calls.next_if(|f| f.0 < e) {
                    if s < from {
                        held.push((s, from));
                    }
                    s = to;
                }
                if s < e {
                    held.push((s, e));
                }
            }
            class.held = Some(held);
        }
        for &(s, e) in class.held.as_ref().unwrap_or(&class.segs) {
            self.busy[r as usize].insert(s, (e, c));
        }
        class.reg = Some(r);
        self.used |= 1 << r;
    }

    fn release(&mut self, c: u32) {
        let class = &mut self.classes[c as usize];
        if let Some(r) = class.reg.take() {
            for (s, _) in class.held.as_ref().unwrap_or(&class.segs) {
                self.busy[r as usize].remove(s);
            }
            class.held = None;
        }
    }

    /// Finds a register for class `c`; `false` if it has to be spilled.
    fn assign(&mut self, c: u32) -> bool {
        let class = &self.classes[c as usize];
        let kind = class.kind;
        let mut order: Vec<u8> = match kind {
            Kind::Int => self.machine.ints.to_vec(),
            Kind::Float | Kind::Pair | Kind::Quad => self.machine.floats.to_vec(),
        };
        let mut score = [0u64; REGS];
        let mut v = class.first;
        while v != NONE {
            for &(h, w) in &self.hints[v as usize] {
                match h {
                    Hint::Reg(r) => score[r as usize] += 2 * w,
                    Hint::Same(v) => match self.class_of[v as usize] {
                        NONE => {}
                        d if d == c => {}
                        d => match self.classes[d as usize].reg {
                            Some(r) => score[r as usize] += 2 * w,
                            // Its turn comes later: a register that will still do for it.
                            None if kind != Kind::Int => {
                                let segs = &self.classes[d as usize].segs;
                                if !overlap(segs, &class.segs) {
                                    order.iter().filter(|r| self.is_free(**r, segs)).for_each(|r| score[*r as usize] += w);
                                }
                            }
                            None => {}
                        },
                    },
                }
            }
            v = self.next[v as usize];
        }
        order.sort_by_key(|r| std::cmp::Reverse(score[*r as usize]));
        let destroyed = self.fixed.within(&class.segs, kind);
        let allowed = |r: &u8| destroyed & (1 << *r) == 0;
        if let Some(r) = order.iter().copied().find(|r| allowed(r) && self.is_free(*r, &class.segs)) {
            self.occupy(c, r, false);
            return true;
        }
        // Take the register of cheaper classes, or one that calls destroy, or both, if together that
        // is cheaper. A call takes a store and a load, which are two instructions more, while many
        // uses of a value in memory are part of an instruction that is there anyway.
        let (cost, is_brief, constant, passed) = (class.cost, class.brief.is_some(), class.constant, class.passed);
        let weights = if is_brief { None } else { self.fixed.weights(&class.segs, kind, cost) };
        let weights = weights.filter(|_| self.pays_in_each_loop(class));
        let around = |r: u8| match &weights {
            _ if allowed(&r) => 0,
            Some(w) => w[r as usize].saturating_mul(if constant { 1 } else { 2 }).saturating_add(passed),
            None => u64::MAX,
        };
        let mut best: Option<(u64, u8, Vec<u32>)> = None;
        for r in order {
            let calls = around(r);
            if calls >= cost && !allowed(&r) {
                continue;
            }
            let most = best.as_ref().map(|b| b.0).or((!is_brief).then_some(cost));
            let fits = |d: &Class| d.brief.is_none() && (is_brief || d.evicted < MAX_EVICTIONS);
            if let Some((sum, list)) = self.conflicts(r, c, calls, most, fits) {
                best = Some((sum, r, list));
            }
        }
        let Some((_, r, list)) = best else {
            assert!(!is_brief, "internal error: no register for one instruction");
            return false;
        };
        for d in list {
            self.release(d);
            self.classes[d as usize].evicted += 1;
            self.enqueue(d);
        }
        self.occupy(c, r, destroyed & 1 << r != 0);
        true
    }

    /// A register for the operand (or result) `what` during `seg` only.
    fn brief(&mut self, seg: (u32, u32), what: (u32, V, bool), kind: Kind) {
        let c = self.classes.len() as u32;
        self.classes.push(Class {
            first: NONE,
            last: NONE,
            members: 0,
            segs: vec![seg],
            cost: u64::MAX,
            passed: 0,
            reg: None,
            evicted: 0,
            held: None,
            constant: false,
            kind,
            brief: Some(what),
        });
        let found = self.assign(c);
        debug_assert!(found);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{Addr, Cc, Cond, Edge};

    /// An operation on vectors that has FTEMP for itself writes it before it has read its vectors, such as the count of a shift.
    /// So none of them may be there: each keeps its register for longer than `Until::Start`.
    #[test]
    fn no_vector_is_where_an_operation_writes_first() {
        use crate::simd::lanewise::{Act, Lanewise};
        use vow_ir::{Simd, SimdOp};
        let own = [SimdOp::Load, SimdOp::Store, SimdOp::Get, SimdOp::Set, SimdOp::Not, SimdOp::Select];
        let ops = Simd::all().filter(|s| !own.contains(&s.op)).map(|s| Lanewise::ir(s.op, s.lanes, s.wide));
        let steps = Lanewise { act: Act::Steps, lanes: vow_ir::Lanes::U8, wide: false };
        let mut some = 0;
        for op in ops.chain([steps]) {
            let classes = op.classes().0;
            for constant in [false, true] {
                let mut args = [Op::V(1), Op::V(2), Op::V(3)];
                for (arg, class) in args.iter_mut().zip(classes) {
                    if class.is_none() || constant && class == Some(Kind::Int) {
                        *arg = Op::I(0);
                    }
                }
                let i = Inst::Lanes { op, dst: 4, args };
                let (mask, _) = clobbers(&i, &X86, &|_| 0);
                let mut at = classes.iter();
                i.operands(|o, until, _| {
                    let vector = matches!(at.next(), Some(Some(Kind::Pair | Kind::Quad)));
                    if vector && mask & 1 << FTEMP != 0 {
                        assert!(until >= Until::Clobber, "{o:?} of {i:?}");
                        some += 1;
                    }
                });
            }
        }
        assert!(some > 50, "{some}");
    }

    /// A call destroys all that calls destroy, a kernel behind it registers that calls keep as
    /// well: a value that is needed after both must not be in any of them.
    #[test]
    fn what_a_later_instruction_destroys_counts_too() {
        let mut fixed = Fixed::new(&X86);
        for (at, mask) in [(5, CALLER_SAVED), (9, 1 << RAX | 1 << RBX), (13, 1 << RBP)] {
            fixed.list.push((at, at + 2, mask));
            fixed.calls.push(1);
            fixed.any |= mask;
        }
        assert_eq!(fixed.within(&[(0, 8)], Kind::Int), CALLER_SAVED);
        assert_eq!(fixed.within(&[(0, 12)], Kind::Int), CALLER_SAVED | 1 << RBX);
        assert_eq!(fixed.within(&[(0, 8), (12, 20)], Kind::Int), CALLER_SAVED | 1 << RBP);
        assert_eq!(fixed.within(&[(0, 20)], Kind::Int), CALLER_SAVED | 1 << RBX | 1 << RBP);
        assert_eq!(fixed.within(&[(7, 9), (11, 13)], Kind::Int), 0);
        // By registers: how often calls destroy them, unless something else does.
        fixed.calls[2] = u64::MAX;
        let weights = fixed.weights(&[(0, 20)], Kind::Int, 10).expect("not too many calls");
        assert_eq!([RAX, RCX, RBX, RBP, R12].map(|r| weights[r as usize]), [2, 1, 1, u64::MAX, 0]);
        assert_eq!(fixed.of(&[(0, 8), (8, 20)], RAX, Kind::Int).collect::<Vec<_>>(), [0, 1]);
        fixed.calls[0] = 11;
        assert!(fixed.weights(&[(0, 20)], Kind::Int, 10).is_none());
    }

    /// Integers, a float and a float constant that a loop needs, and in it a division and a call that is made
    /// `often` times while the loop runs 32768 times.
    fn around_a_call(ints: V, often: u64, m: &'static Machine) -> Alloc {
        let mut f = Fun::default();
        f.params = (0..=ints).map(|k| f.fresh_of(if k < ints { Kind::Int } else { Kind::Float })).collect();
        let k = f.fresh_of(Kind::Float);
        let to = |to: B| Edge { to, args: Vec::new() };
        f.add_block(Vec::new(), vec![Inst::FConst { dst: k, bits: 1.5f64.to_bits() }], Term::Jmp(to(1)));
        let store = |v: V| Inst::Store { wide: true, addr: Addr::of(Op::I(64)), val: Op::V(v) };
        let mut insts: Vec<Inst> = (0..ints).map(store).collect();
        for _ in 0..4 {
            let dst = f.fresh_of(Kind::Float);
            insts.extend([Inst::FBin { op: FBinOp::Sub, dst, a: Op::V(k), b: Op::V(ints) }, store(dst)]);
        }
        f.add_block(Vec::new(), insts, Term::Br { cond: Cond::cmp(Cc::L, Op::V(0), Op::V(1)), t: to(2), f: to(3) });
        let div = Inst::Div { rem: false, dst: f.fresh(), a: Op::V(0), b: Op::V(1) };
        f.add_block(Vec::new(), vec![div, Inst::Call { func: 0, args: Vec::new(), rets: Vec::new() }], Term::Jmp(to(1)));
        f.add_block(Vec::new(), Vec::new(), Term::Ret(Vec::new()));
        let cfg = Cfg::new(&f);
        allocate(&f, &cfg, &[0, 1, 2, 3], &[4096, 32768, often, 4096], m, &|_, _| m.lost | m.halves)
    }

    #[test]
    fn values_are_stored_around_rare_calls_only() {
        let rare = around_a_call(8, 512, &X86);
        assert!(rare.loc[..10].iter().all(|l| matches!(l, Loc::R(_))), "{:?}", rare.loc);
        // Those that are in registers that calls keep are not stored, the constant is only read again.
        let stored = rare.saves.iter().filter(|s| matches!(s.at, Loc::S(_))).count();
        assert_eq!((stored, rare.saves.len()), (3, 4), "{:?}", rare.saves);
        assert!(rare.saves.iter().any(|s| matches!(s.at, Loc::F(_))));
        assert!(rare.saves.iter().all(|s| s.number == rare.saves[0].number && CALLER_SAVED & 1 << s.reg != 0));
        let often = around_a_call(8, 32768, &X86);
        assert_eq!(often.loc[..8].iter().filter(|l| matches!(l, Loc::S(_))).count(), 2, "{:?}", often.loc);
        assert!(often.saves.is_empty(), "{:?}", often.saves);
        // A division reads its operands after it has written to its registers: no value is there meanwhile.
        let many = around_a_call(16, 512, &X86);
        assert!(many.loc[..16].iter().all(|l| !matches!(l, Loc::R(RAX | RDX))), "{:?}", many.loc);
        assert_eq!(many.loc[..16].iter().filter(|l| matches!(l, Loc::S(_))).count(), 16 - (ORDER.len() - 2), "{:?}", many.loc);
    }

    /// A loop that needs many integers, and one in front of it that needs none of them and makes a call in
    /// `often` of its 256 turns. The one that needs them is thought to run far more often. How many
    /// registers are stored around the call.
    fn a_loop_that_only_calls(often: u64) -> usize {
        const INTS: V = 10;
        let mut f = Fun::default();
        f.params = (0..INTS).map(|_| f.fresh_of(Kind::Int)).collect();
        let jump = |to: B| Term::Jmp(Edge { to, args: Vec::new() });
        let either = |a: B, b: B| {
            let to = |to: B| Edge { to, args: Vec::new() };
            Term::Br { cond: Cond::cmp(Cc::L, Op::V(0), Op::I(7)), t: to(a), f: to(b) }
        };
        let store = |v: V| Inst::Store { wide: true, addr: Addr::of(Op::I(64)), val: Op::V(v) };
        f.add_block(Vec::new(), Vec::new(), jump(1));
        f.add_block(Vec::new(), Vec::new(), either(2, 5));
        // The loop with the call is 2, 3 and 4, the other one is 5.
        f.add_block(Vec::new(), Vec::new(), either(3, 4));
        f.add_block(Vec::new(), vec![Inst::Call { func: 0, args: Vec::new(), rets: Vec::new() }], jump(4));
        f.add_block(Vec::new(), Vec::new(), either(2, 5));
        f.add_block(Vec::new(), (0..INTS).map(store).collect(), either(5, 6));
        f.add_block(Vec::new(), Vec::new(), Term::Ret(Vec::new()));
        let freq = [4096, 4096, 256, often, 256, 1 << 20, 4096];
        let a = allocate(&f, &Cfg::new(&f), &[0, 1, 2, 3, 4, 5, 6], &freq, &X86, &|_, _| CALLER_SAVED);
        a.saves.len()
    }

    /// How often the two loops run is a guess, so a value must not cost much in one that does not need it.
    #[test]
    fn no_value_costs_much_in_a_loop_without_it() {
        assert_eq!(a_loop_that_only_calls(16), 4);
        assert_eq!(a_loop_that_only_calls(256), 0);
    }

    /// The same on ARM64, where calls keep nine registers for integers, and eight for floats.
    #[test]
    fn values_are_stored_around_rare_calls_on_arm64() {
        const M: &Machine = &a64low::ARM64;
        let rare = around_a_call(13, 512, M);
        assert!(rare.loc[..15].iter().all(|l| matches!(l, Loc::R(_))), "{:?}", rare.loc);
        assert!(
            rare.saves.iter().all(|s| matches!(s.at, Loc::S(_)) && s.kind == Kind::Int && M.lost & 1 << s.reg != 0),
            "{:?}",
            rare.saves
        );
        assert_eq!(rare.saves.len(), 13 - 9);
        let often = around_a_call(13, 32768, M);
        assert_eq!(often.loc[..13].iter().filter(|l| matches!(l, Loc::S(_))).count(), 13 - 9, "{:?}", often.loc);
        assert!(often.saves.is_empty(), "{:?}", often.saves);
    }

    /// Two floats and a pair that a loop needs, with a call in it that is made `often` times while the loop runs
    /// 32768 times, and destroys `calls`. Gives where the floats and the pair are.
    fn a_pair_around_a_call(often: u64, m: &'static Machine, calls: Set) -> (Alloc, [Loc; 3]) {
        let mut f = Fun::default();
        let [x, y] = [0; 2].map(|_| f.fresh_of(Kind::Float));
        f.params = vec![x, y];
        let (p, other) = (f.fresh_of(Kind::Pair), f.fresh_of(Kind::Pair));
        let to = |to: B| Edge { to, args: Vec::new() };
        let at = |disp: i64| Addr { disp, ..Addr::of(Op::I(0)) };
        f.add_block(Vec::new(), vec![Inst::LoadAs { elem: Elem::Pair, dst: p, addr: at(64) }], Term::Jmp(to(1)));
        let insts = vec![
            Inst::Store { wide: true, addr: at(128), val: Op::V(x) },
            Inst::Store { wide: true, addr: at(136), val: Op::V(y) },
            Inst::Wide { op: WideOp::Unary(FUnOp::Neg), dst: other, a: Op::V(p), b: Op::I(0) },
            Inst::StoreAs { elem: Elem::Pair, addr: at(96), val: Op::V(other) },
        ];
        f.add_block(Vec::new(), insts, Term::Br { cond: Cond::cmp(Cc::L, Op::I(0), Op::I(1)), t: to(2), f: to(3) });
        f.add_block(Vec::new(), vec![Inst::Call { func: 0, args: Vec::new(), rets: Vec::new() }], Term::Jmp(to(1)));
        f.add_block(Vec::new(), Vec::new(), Term::Ret(Vec::new()));
        let a = allocate(&f, &Cfg::new(&f), &[0, 1, 2, 3], &[4096, 32768, often, 4096], m, &|_, _| calls);
        let loc = [x, y, p].map(|v| a.loc[v as usize]);
        (a, loc)
    }

    /// A call keeps the lower halves of `v8` to `v15` on ARM64. For a float that is enough, for a pair it is not.
    #[test]
    fn a_pair_is_not_in_a_register_of_which_a_call_keeps_half() {
        const M: &Machine = &a64low::ARM64;
        let kept = |l: Loc| matches!(l, Loc::R(r) if M.halves & 1 << r != 0);
        let all = M.lost | M.halves;
        let (often, [x, y, p]) = a_pair_around_a_call(32768, M, all);
        assert!(kept(x) && kept(y), "{x:?} {y:?}");
        assert!(matches!(p, Loc::S(s) if s == often.pair_slots) && often.saves.is_empty(), "{p:?} {:?}", often.saves);
        // Around a rare call it is stored as a whole, wherever it is.
        let (rare, [x, y, p]) = a_pair_around_a_call(64, M, all);
        assert!(kept(x) && kept(y) && matches!(p, Loc::R(_)), "{x:?} {y:?} {p:?}");
        assert!(
            matches!(rare.saves[..], [Save { kind: Kind::Pair, at: Loc::S(s), reg, .. }] if s == rare.pair_slots && Loc::R(reg) == p),
            "{:?}",
            rare.saves
        );
        // What a function does not touch is as it was, both halves.
        let free = M.floats[M.floats.len() - 1];
        let (known, [.., p]) = a_pair_around_a_call(32768, M, all & !(1 << free));
        assert_eq!(p, Loc::R(free));
        assert!(known.saves.is_empty());
    }

    /// A variable that starts as a constant shares its register, but what it is later is not in the
    /// constants of the program.
    #[test]
    fn a_variable_that_starts_as_a_constant_is_stored() {
        let mut f = Fun::default();
        let [k, p, next] = [0; 3].map(|_| f.fresh_of(Kind::Float));
        let to = |to: B, args: Vec<Op>| Edge { to, args };
        let store = |v: V| Inst::Store { wide: true, addr: Addr::of(Op::I(64)), val: Op::V(v) };
        f.add_block(Vec::new(), vec![Inst::FConst { dst: k, bits: 1.5f64.to_bits() }], Term::Jmp(to(1, vec![Op::V(k)])));
        let loops = Term::Br { cond: Cond::cmp(Cc::L, Op::I(0), Op::I(1)), t: to(2, vec![]), f: to(3, vec![]) };
        f.add_block(vec![p], vec![store(p), store(p)], loops);
        let double = Inst::FBin { op: FBinOp::Add, dst: next, a: Op::V(p), b: Op::V(p) };
        f.add_block(
            Vec::new(),
            vec![Inst::Call { func: 0, args: Vec::new(), rets: Vec::new() }, double],
            Term::Jmp(to(1, vec![Op::V(next)])),
        );
        f.add_block(Vec::new(), Vec::new(), Term::Ret(Vec::new()));
        let a = allocate(&f, &Cfg::new(&f), &[0, 1, 2, 3], &[4096, 32768, 512, 4096], &X86, &|_, _| CALLER_SAVED);
        assert!(matches!(a.loc[p as usize], Loc::R(_)) && a.loc[p as usize] == a.loc[k as usize], "{:?}", a.loc);
        assert!(matches!(a.saves[..], [Save { at: Loc::S(0), .. }]), "{:?}", a.saves);
    }
}
