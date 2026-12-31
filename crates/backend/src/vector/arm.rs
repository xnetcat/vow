//! Vector loops in ARM64 code, with the 16-byte registers that every processor has (NEON).
//!
//! A [`Kernel`] is a routine of its own behind the functions, which equal ones share. Its operands
//! come in `x0`, `x1` and so on, in their order: the number of turns, the pointers (offsets into the
//! memory, to which it adds the memory's address), the values, the reductions. [`DONE`] counts the turns
//! done, which is the first result; the reductions are returned where they came in. The code of a
//! version is
//!
//! ```text
//!      add x14, done, #turns ; cmp x14, count ; b.gt skip
//!      sub count, count, #turns ; setup
//! top: body ; add pointer, pointer, #stride * turns ..
//!      add done, done, #turns ; cmp done, count ; b.le top
//!      flush ; finish ; add count, count, #turns
//! skip:
//! ```
//!
//! Where sums collect in narrow lanes, [`LIMIT`] takes the place of `count` in the loop: it is where `flush` and `clear` have to run,
//! or `count`, if that comes first.
//!
//! # Registers
//!
//! [`assign`] gives each value a register for as long as it is needed, and what lives through the
//! whole loop (constants, values in every lane, counters, reductions) one of its own. Nothing goes to the
//! stack: there are 31 registers, and [`fits`] tells the planner about a loop that needs more, so
//! that it copies the body less often or leaves the loop as it is. A kernel that needs more than the 23
//! that a call may destroy saves the others, `v8`-`v15`, whose lower halves belong to the caller.
//! `v31` is free for steps in between, as are `x14`, `x16` and `x17`.
//!
//! No product and sum of floats are joined to one instruction: that would round once and not twice.
//!
//! `words.rs` has other operations in place of those of NEON, for versions whose registers are two general ones.

use super::{words, Half, Isa, Kernel, Lane, Mem, ReduceOp, Reg, Version, Vi, Vop, NO};
use crate::a64::neon::{self, Bits, Pick, VLong, V2, V3, VF2, VF3};
use crate::a64::{self, Asm, Cc, Else, Label, Logic, Shift, Step, SP, V0, X16, X17};
use crate::a64low::MEMORY;
use crate::mir::{BinOp, FBinOp, Fun, Inst, Map};
use crate::ra::Set;
use std::sync::Arc;

/// The turns done.
const DONE: u8 = 13;
const TEMP: u8 = 14;
/// The turns after which narrow lanes are full. The operations of a body and a flush do not need this register.
const LIMIT: u8 = X17;
/// The vector register between two instructions of one operation.
const VTEMP: u8 = V0 + 31;

/// The registers a vector loop destroys besides those of its operands.
pub(crate) const CLOBBERS: Set = 1 << DONE | 1 << TEMP | 0xFFFF_FFFF << V0;

/// Where the results of a kernel are: the turns done, and each reduction where it came in.
pub(crate) fn results(args: usize, rets: usize) -> impl Iterator<Item = u8> {
    std::iter::once(DONE).chain((args + 1 - rets..args).map(|k| k as u8))
}

// ---------------------------------------------------------------------------------------
// Joined operations

/// Makes lanes wider, and narrower, as a part of the instructions that use them or make them.
pub(super) fn join(v: &mut Version) {
    // Where each value of the loop is read. One that is read elsewhere stays.
    let mut read: Vec<Vec<usize>> = vec![Vec::new(); v.regs as usize];
    let mut made: Vec<Option<usize>> = vec![None; v.regs as usize];
    for (p, i) in v.body.iter().enumerate() {
        operands(i).for_each(|r| read[r as usize].push(p));
        if i.dst != NO {
            made[i.dst as usize] = Some(p);
        }
    }
    v.carried.iter().for_each(|r| made[*r as usize] = None);
    for p in 0..v.body.len() {
        let i = v.body[p];
        match i.op {
            Vop::Extend { from, signed, high } if made[i.dst as usize].is_some() => {
                let half = Half { from, signed, high };
                let new: Option<Vec<Vi>> = read[i.dst as usize].iter().map(|u| wider(&v.body[*u], i.dst, i.a, half)).collect();
                // The instruction itself has no use then.
                for (u, new) in read[i.dst as usize].clone().into_iter().zip(new.into_iter().flatten()) {
                    v.body[u] = new;
                }
            }
            // The product has to be read here only, and its operands have to be then what they are now.
            Vop::Add(l) | Vop::Sub(l) if i.a != i.b => {
                let still = |r: Reg| !v.carried.contains(&r);
                let product = |r: Reg| {
                    let q = made[r as usize].filter(|q| *q < p && read[r as usize].len() == 1)?;
                    let x = v.body[q];
                    let from = match x.op {
                        Vop::MulLong { from, signed, high } if from as u8 + 1 == l as u8 => Some(Half { from, signed, high }),
                        Vop::Mul16 if l == Lane::W2 => None,
                        Vop::Mul32 if l == Lane::W4 => None,
                        _ => return None,
                    };
                    (still(x.a) && still(x.b)).then_some((from, x.a, x.b))
                };
                let sub = i.op == Vop::Sub(l);
                let found = product(i.b).map(|m| (m, i.a)).or_else(|| if sub { None } else { product(i.a).map(|m| (m, i.b)) });
                if let Some(((half, b, c), a)) = found {
                    let op = half.map_or(Vop::MulAddTo { sub, lane: l }, |half| Vop::MulAddLong { sub, half });
                    read[b as usize].push(p);
                    read[c as usize].push(p);
                    v.body[p] = Vi { op, a, b, c, ..i };
                }
            }
            Vop::Even(l) if i.a != i.b => {
                let shift = |r: Reg| {
                    let q = made[r as usize].filter(|_| read[r as usize].len() == 1)?;
                    match v.body[q].op {
                        Vop::ShrU(from, k) | Vop::ShrS(from, k) if from as u8 == l as u8 + 1 && (1..=8 * l.bytes()).contains(&k) => {
                            Some((q, k))
                        }
                        _ => None,
                    }
                };
                if let (Some((q, k)), Some((r, other))) = (shift(i.a), shift(i.b)) {
                    if k == other {
                        // In place of the shift that comes last, so that both sources are there.
                        let (mut low, mut high) = (v.body[q].a, v.body[r].a);
                        let half = v.body[q].dst;
                        // The bits that stay do not depend on a carry out of the wide lanes.
                        let round = match (rounded(v, &made, low, k), rounded(v, &made, high, k)) {
                            (Some(x), Some(y)) => {
                                (low, high) = (x, y);
                                true
                            }
                            _ => false,
                        };
                        let (first, second) = if round {
                            (Vop::RoundNarrow { lane: l, k, high: false }, Vop::RoundNarrow { lane: l, k, high: true })
                        } else {
                            (Vop::ShrNarrow(l, k), Vop::ShrNarrowHigh(l, k))
                        };
                        let nothing = Vi { op: Vop::Copy, dst: v.body[r].dst, a: half, b: NO, c: NO, mem: None };
                        let last = q.max(r);
                        v.body[q.min(r)] = nothing;
                        v.body[last] = Vi { op: first, dst: half, a: low, b: NO, c: NO, mem: None };
                        v.body[p] = Vi { op: second, dst: i.dst, a: half, b: high, c: NO, mem: None };
                    }
                }
            }
            _ => {}
        }
    }
}

/// The other operand if `r` is a sum with half of `1 << k`, and nothing changes that operand.
fn rounded(v: &Version, made: &[Option<usize>], r: Reg, k: u8) -> Option<Reg> {
    let i = &v.body[made[r as usize]?];
    let Vop::Add(l) = i.op else { return None };
    let half = super::lower::repeat(1 << (k - 1), l.bytes());
    let is_half = |r: Reg| {
        let set = v.setup.iter().rfind(|i| i.dst == r && !v.carried.contains(&r));
        set.is_some_and(|i| matches!(i.op, Vop::Const(c) if v.consts[c as usize][..2] == [half; 2]))
    };
    let other = if is_half(i.b) { i.a } else { is_half(i.a).then_some(i.b)? };
    (!v.carried.contains(&other)).then_some(other)
}

/// Gives a sum, or another reduction, that a round of the loop adds to several times a register for each of these additions, if
/// they would take longer one after the other than the rest of the round side by side. `flush` or `finish` puts them together.
pub(super) fn apart(v: &mut Version) {
    // In quarters of a cycle: four operations on vectors, three loads or stores, eight instructions of any kind. A processor
    // that does fewer at once only has more registers than it needs.
    let memory = v.body.iter().filter(|i| i.mem.is_some()).count();
    let round = (v.body.len() - memory).max(memory * 4 / 3).max((v.body.len() + v.carried.len()) / 2);
    let mut new = v.clone();
    for r in v.carried.iter().copied() {
        let Some((join, time)) = v.body.iter().find(|i| i.dst == r).and_then(|i| repeated(i.op)) else { continue };
        let adds: Vec<usize> = (0..v.body.len()).filter(|p| v.body[*p].dst == r).collect();
        let only = adds.iter().all(|p| {
            let i = &v.body[*p];
            i.a == r && i.b != r && i.c != r && repeated(i.op) == Some((join, time))
        });
        let reads = v.body.iter().flat_map(operands).filter(|x| *x == r).count();
        if !only || reads != adds.len() || adds.len() < 2 || adds.len() * time * 4 <= round || !neutral(v, r, join) {
            continue;
        }
        let parts = (1..adds.len()).find(|n| adds.len().div_ceil(*n) * time * 4 <= round).unwrap_or(adds.len());
        let regs: Vec<Reg> = std::iter::once(r).chain((1..parts as Reg).map(|k| new.regs + k - 1)).collect();
        new.regs += parts as Reg - 1;
        for (k, p) in adds.into_iter().enumerate() {
            let to = regs[k % parts];
            (new.body[p].dst, new.body[p].a) = (to, to);
        }
        let near = v.clear.iter().any(|i| i.dst == r);
        for x in regs.into_iter().skip(1) {
            new.carried.push(x);
            for code in [&mut new.setup, &mut new.clear] {
                let same: Vec<Vi> = code.iter().filter(|i| i.dst == r).map(|i| Vi { dst: x, ..*i }).collect();
                code.extend(same);
            }
            let sum = Vi { op: join, dst: r, a: r, b: x, c: NO, mem: None };
            if near { &mut new.flush } else { &mut new.finish }.insert(0, sum);
        }
    }
    if new.regs != v.regs && fits(&new) {
        *v = new;
    }
}

/// For an operation `r = op(r, x)` that may be done in any order: what puts two such `r` together, and the cycles from one to
/// the next.
fn repeated(op: Vop) -> Option<(Vop, usize)> {
    let twice = |l: Lane| Lane::of(2 * l.bytes());
    Some(match op {
        Vop::Add(l) | Vop::Sub(l) => (Vop::Add(l), 2),
        Vop::AddWide { half, .. } => (Vop::Add(twice(half.from)), 2),
        Vop::AddPairs { from, .. } => (Vop::Add(twice(from)), 3),
        Vop::MulAddTo { lane, .. } => (Vop::Add(lane), 3),
        Vop::MulAddLong { half, .. } => (Vop::Add(twice(half.from)), 3),
        Vop::And | Vop::Or | Vop::Xor | Vop::Best { .. } => (op, 2),
        _ => return None,
    })
}

/// Whether `r` starts as something that `join` does not notice, so that it may be there twice.
fn neutral(v: &Version, r: Reg, join: Vop) -> bool {
    if matches!(join, Vop::And | Vop::Or | Vop::Best { .. }) {
        return true;
    }
    let set = |r: Reg| v.setup.iter().rfind(|i| i.dst == r).map(|i| (i.op, i.a));
    let from = match set(r) {
        Some((Vop::Copy, a)) => set(a),
        other => other,
    };
    matches!(from, Some((Vop::Const(k), _)) if v.consts[k as usize] == [0; 4])
}

/// `i`, which reads `wide`, reading `from` in its place, which has the lanes of `half`.
fn wider(i: &Vi, wide: Reg, from: Reg, half: Half) -> Option<Vi> {
    let to = |l: Lane| l as u8 == half.from as u8 + 1;
    let add = |sub: bool| Vop::AddWide { sub, half };
    match i.op {
        _ if i.a == i.b => None,
        Vop::Add(l) if to(l) => Some(Vi { op: add(false), a: if i.a == wide { i.b } else { i.a }, b: from, ..*i }),
        Vop::Sub(l) if to(l) && i.b == wide => Some(Vi { op: add(true), b: from, ..*i }),
        Vop::AddWide { sub, half: other } if other == half && i.a == wide => Some(Vi { op: Vop::AddLong { sub, half }, a: from, ..*i }),
        Vop::Shl(l, k) if to(l) && k < 8 * half.from.bytes() => Some(Vi { op: Vop::ShlLong(half, k), a: from, ..*i }),
        _ => None,
    }
}

// ---------------------------------------------------------------------------------------
// Registers

/// The registers of values, first those a call may destroy.
const REGS: [u8; 31] = {
    let mut all = [0; 31];
    let mut k = 0;
    while k < 31 {
        all[k] = V0
            + if k < 8 {
                k
            } else if k < 23 {
                k + 8
            } else {
                k - 15
            } as u8;
        k += 1;
    }
    all
};
/// How many of them a call may destroy.
const FREE: usize = 23;

/// The registers for `isa`, and how many of them a call may destroy.
fn registers(isa: Isa) -> (&'static [u8], usize) {
    if isa == Isa::Words {
        (&words::REGS, 0)
    } else {
        (&REGS, FREE)
    }
}

/// An instruction with its registers. `before`: what is first moved to `d`, where the
/// instruction finds its first operand.
#[derive(Clone, Copy, Debug)]
pub(super) struct Placed {
    pub(super) op: Vop,
    pub(super) mem: Option<Mem>,
    pub(super) d: u8,
    pub(super) a: u8,
    pub(super) b: u8,
    pub(super) c: u8,
    before: Option<u8>,
}

/// The code of a version with registers.
#[derive(Debug)]
struct Assigned {
    setup: Vec<Placed>,
    body: Vec<Placed>,
    flush: Vec<Placed>,
    clear: Vec<Placed>,
    finish: Vec<Placed>,
    /// The registers in use of those that belong to the caller, as a number of them.
    saved: usize,
}

/// Whether there are instructions for `v`, and registers enough.
pub(super) fn fits(v: &Version) -> bool {
    (v.isa != Isa::Words || words::known(v)) && assign(v).is_some()
}

struct Homes<'a> {
    v: &'a Version,
    /// The registers there are.
    regs: &'static [u8],
    /// The register of each value that lives through the loop.
    home: Vec<Option<u8>>,
    /// Constants that the loop does not read: they are made where the first instruction needs them.
    late: Vec<Option<u16>>,
    free: Vec<u8>,
    most: usize,
}

fn assign(v: &Version) -> Option<Assigned> {
    let (regs, free) = registers(v.isa);
    [free, regs.len()].into_iter().find_map(|all| try_assign(v, &regs[..all], free))
}

pub(super) fn operands(i: &Vi) -> impl Iterator<Item = Reg> {
    [i.a, i.b, i.c].into_iter().filter(|r| *r != NO)
}

fn try_assign(v: &Version, regs: &'static [u8], free: usize) -> Option<Assigned> {
    let n = v.regs as usize;
    let mut read = vec![false; n];
    let mut inside = vec![false; n];
    v.finish.iter().flat_map(operands).for_each(|r| read[r as usize] = true);
    v.body.iter().chain(&v.flush).flat_map(operands).chain(v.carried.iter().copied()).for_each(|r| inside[r as usize] = true);
    let mut h = Homes { v, regs, home: vec![None; n], late: vec![None; n], free: regs.iter().rev().copied().collect(), most: 0 };
    for i in &v.setup {
        let r = i.dst as usize;
        match i.op {
            Vop::Const(k) if !inside[r] => h.late[r] = Some(k),
            _ if (inside[r] || read[r]) && h.home[r].is_none() => h.home[r] = Some(h.take(&[])?),
            _ => {}
        }
    }
    let setup = h.piece(&v.setup)?;
    let body = h.piece(&v.body)?;
    let (flush, clear) = (h.piece(&v.flush)?, h.piece(&v.clear)?);
    let finish = h.piece(&v.finish)?;
    Some(Assigned { setup, body, flush, clear, finish, saved: h.most.saturating_sub(free) })
}

impl Homes<'_> {
    /// A register that holds nothing and is not one of `but`.
    fn take(&mut self, but: &[u8]) -> Option<u8> {
        let at = self.free.iter().rposition(|r| !but.contains(r))?;
        let r = self.free.remove(at);
        let number = self.regs.iter().position(|x| *x == r)?;
        self.most = self.most.max(number + 1);
        Some(r)
    }

    fn give(&mut self, r: u8) {
        self.free.push(r);
        // The first ones are taken first, so that few are in use.
        let regs = self.regs;
        self.free.sort_by_key(|r| std::cmp::Reverse(regs.iter().position(|x| x == r)));
    }

    /// Registers for a piece of code without jumps, whose own values nothing after it reads.
    fn piece(&mut self, code: &[Vi]) -> Option<Vec<Placed>> {
        let mut last = vec![0; self.v.regs as usize];
        for (p, i) in code.iter().enumerate() {
            operands(i).for_each(|r| last[r as usize] = p);
        }
        let mut at: Vec<Option<u8>> = vec![None; self.v.regs as usize];
        let mut out = Vec::with_capacity(code.len());
        for (p, i) in code.iter().enumerate() {
            if let Vop::Const(k) = i.op {
                if self.late[i.dst as usize] == Some(k) {
                    continue;
                }
            }
            let mut regs = [VTEMP; 3];
            for (x, r) in regs.iter_mut().zip([i.a, i.b, i.c]).filter(|(_, r)| *r != NO) {
                let r = r as usize;
                *x = match self.home[r].or(at[r]) {
                    Some(x) => x,
                    None => {
                        // Only a constant has no register before it is read.
                        let k = self.late[r].expect("a value that nothing computes");
                        let x = self.take(&[])?;
                        at[r] = Some(x);
                        out.push(Placed { op: Vop::Const(k), mem: None, d: x, a: VTEMP, b: VTEMP, c: VTEMP, before: None });
                        x
                    }
                };
            }
            for r in operands(i) {
                if last[r as usize] == p {
                    if let Some(x) = at[r as usize].take() {
                        self.give(x);
                    }
                }
            }
            let [a, b, c] = regs;
            let mut now = Placed { op: i.op, mem: i.mem, d: VTEMP, a, b, c, before: None };
            if i.dst != NO {
                // An instruction with this operand in the place of its result.
                let is_free = |r: u8| self.free.contains(&r);
                let tied = match i.op {
                    Vop::LoadLane(..) | Vop::AddPairs { .. } | Vop::ToF32High | Vop::ShrNarrowHigh(..) => Some(a),
                    Vop::RoundNarrow { high: true, .. } => Some(a),
                    Vop::MulAddTo { .. } | Vop::MulAddLong { .. } => Some(a),
                    // Any of the three may be it.
                    Vop::Blend => Some([c, a, b].into_iter().find(|r| is_free(*r)).unwrap_or(c)),
                    _ => None,
                };
                let others: Vec<u8> = match i.op {
                    Vop::Blend => [a, b, c].into_iter().filter(|r| Some(*r) != tied).collect(),
                    Vop::LoadLane(..) => vec![],
                    Vop::MulAddTo { .. } | Vop::MulAddLong { .. } => vec![b, c],
                    _ if tied.is_some() => vec![b],
                    _ => vec![],
                };
                let d = match (self.home[i.dst as usize], tied) {
                    (Some(d), _) => d,
                    (None, Some(t)) if is_free(t) => {
                        self.free.retain(|r| *r != t);
                        t
                    }
                    (None, Some(_)) => self.take(&others)?,
                    (None, None) => self.take(&[])?,
                };
                if self.home[i.dst as usize].is_none() {
                    // What nothing reads was taken out before.
                    at[i.dst as usize] = Some(d);
                }
                now.d = d;
                now.before = tied.filter(|t| *t != d);
                if now.before.is_some() && others.contains(&d) {
                    // The result's home is an operand that the move would destroy.
                    return None;
                }
            }
            out.push(now);
        }
        // Values of `setup` without a home are read there only.
        let left: Vec<u8> = at.into_iter().flatten().collect();
        left.into_iter().for_each(|x| self.give(x));
        Some(out)
    }
}

// ---------------------------------------------------------------------------------------
// Code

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
        self.all.iter().map(|(k, l)| (*l, (0..k.args() as u8).collect(), results(k.args(), k.rets()).collect())).collect()
    }

    /// Appends the routines.
    pub(crate) fn emit(self, asm: &mut Asm) {
        for (k, label) in &self.all {
            asm.align(16);
            asm.bind(*label);
            emit(asm, k);
        }
    }
}

pub(super) struct Gen<'a> {
    pub(super) asm: &'a mut Asm,
    k: &'a Kernel,
    pub(super) v: &'a Version,
    /// Whether turns may have been done before this version starts.
    later: bool,
    /// Whether the narrow lanes may be full before the turns are done.
    fills: bool,
    /// What each pointer has more than the kernel was given.
    bias: &'a [i64],
}

/// The bytes that `op` moves, as a logarithm.
fn moves(op: Vop) -> u8 {
    match op {
        Vop::Load(n) | Vop::Store(n) => n.trailing_zeros() as u8,
        _ => 0,
    }
}

fn emit(asm: &mut Asm, k: &Kernel) {
    let versions: Vec<Assigned> = k.versions.iter().map(|v| assign(v).expect("the planner asked `fits`")).collect();
    let saved = versions.iter().map(|v| v.saved).max().unwrap_or(0);
    // All versions are of one kind.
    let saved: Vec<(u8, u8)> = match k.versions[0].isa {
        Isa::Words => words::PAIRS[..saved].to_vec(),
        _ => (0..saved.div_ceil(2) as u8).map(|p| (V0 + 8 + 2 * p, V0 + 9 + 2 * p)).collect(),
    };
    let size = 16 * saved.len() as i64;
    for (p, (r, s)) in (0..).zip(&saved) {
        let (at, step) = if p == 0 { (-size, Step::Before) } else { (16 * p, Step::None) };
        asm.put(a64::pair(false, *r, *s, SP, at, step));
    }
    // One instruction holds small distances only, so a pointer may start at its lowest access.
    let code = || k.versions.iter().flat_map(|v| &v.body);
    let bias: Vec<i64> = (0..k.ptrs.len() as u32)
        .map(|p| {
            let at = || code().filter_map(|i| i.mem.filter(|m| m.ptr == p).map(|m| (moves(i.op), i64::from(m.disp))));
            let near = |(s, d): (u8, i64)| if k.versions[0].isa == Isa::Words { a64::pair_offset(d) } else { neon::offset(s, d) };
            if at().all(near) {
                0
            } else {
                at().map(|a| a.1).min().unwrap_or(0)
            }
        })
        .collect();
    for (p, b) in bias.iter().enumerate() {
        let r = 1 + p as u8;
        asm.put(a64::add(r, r, MEMORY));
        asm.add_imm(r, r, *b);
    }
    asm.mov_imm(DONE, 0);
    let end = asm.label();
    for (i, (v, code)) in k.versions.iter().zip(&versions).enumerate() {
        let last = i + 1 == k.versions.len();
        let skip = if last { end } else { asm.label() };
        // For the only version, the test in front of the kernel was enough.
        if i > 0 {
            asm.add_imm(TEMP, DONE, v.turns.into());
            asm.put(a64::cmp(TEMP, 0));
            asm.jump_if(Cc::Gt, skip);
        } else if !last {
            asm.put(a64::cmp_imm(0, v.turns.into()));
            asm.jump_if(Cc::Lt, skip);
        }
        // What the version before this one leaves is less than one round of it.
        let fills = v.rounds > 0 && (i == 0 || k.versions[i - 1].turns > v.rounds.saturating_mul(v.turns));
        Gen { asm, k, v, later: i > 0, fills, bias: &bias }.version(code, end, last);
        if !last {
            asm.bind(skip);
        }
    }
    asm.bind(end);
    for (p, (r, s)) in (0..).zip(&saved).collect::<Vec<_>>().into_iter().rev() {
        let (at, step) = if p == 0 { (size, Step::After) } else { (16 * p, Step::None) };
        asm.put(a64::pair(true, *r, *s, SP, at, step));
    }
    asm.put(a64::RET);
}

impl Gen<'_> {
    fn version(&mut self, code: &Assigned, end: Label, last: bool) {
        let turns = i64::from(self.v.turns);
        self.asm.add_imm(0, 0, -turns);
        let (top, bottom, out) = (self.asm.label(), self.asm.label(), self.asm.label());
        code.setup.iter().for_each(|i| self.inst(i, bottom));
        self.limit();
        self.asm.align(16);
        self.asm.bind(top);
        let exact =
            code.body.iter().find_map(|i| if let Vop::Leave { exact: true, lane, before } = i.op { Some((lane, before)) } else { None });
        let to = if exact.is_some() { out } else { bottom };
        self.body(&code.body, to);
        for (p, s) in self.k.ptrs.iter().enumerate() {
            self.asm.add_imm(1 + p as u8, 1 + p as u8, s * turns);
        }
        self.asm.add_imm(DONE, DONE, turns);
        self.asm.put(a64::cmp(DONE, if self.fills { LIMIT } else { 0 }));
        self.asm.jump_if(Cc::Le, top);
        if self.fills {
            self.asm.put(a64::cmp(DONE, 0));
            self.asm.jump_if(Cc::Gt, bottom);
            code.flush.iter().chain(&code.clear).for_each(|i| self.inst(i, bottom));
            self.limit();
            self.asm.jump(top);
        }
        self.asm.bind(bottom);
        code.flush.iter().for_each(|i| self.inst(i, bottom));
        code.finish.iter().for_each(|i| self.inst(i, bottom));
        if !last {
            self.asm.add_imm(0, 0, turns);
        }
        if let Some((lane, before)) = exact {
            // `last`: what follows is the end, but not for the turns of this exit.
            let over = self.asm.label();
            self.asm.jump(over);
            // Four bits of `TEMP` stand for each byte: the lowest that is set, for the turn that leaves.
            self.asm.bind(out);
            self.asm.puts(a64::zeros_below(TEMP, TEMP));
            self.asm.put(a64::addsub(false, false, DONE, DONE, TEMP, Shift::Lsr, 2 + lane as u8));
            self.asm.add_imm(DONE, DONE, before.into());
            if !last {
                self.asm.jump(end);
            }
            self.asm.bind(over);
        }
    }

    /// Sets [`LIMIT`] for as many rounds as the narrow lanes hold: the last of them starts there.
    fn limit(&mut self) {
        if self.fills {
            self.asm.add_imm(LIMIT, DONE, (i64::from(self.v.rounds) - 1) * i64::from(self.v.turns));
            self.asm.put(a64::cmp(LIMIT, 0));
            self.asm.put(a64::select(Else::Same, LIMIT, LIMIT, 0, Cc::Lt));
        }
    }

    /// The loop's body, where two loads or stores next to each other are one instruction.
    fn body(&mut self, code: &[Placed], out: Label) {
        let mut k = 0;
        while let Some(i) = code.get(k) {
            k += 1;
            if self.v.isa == Isa::Neon && code.get(k).is_some_and(|j| self.pair(i, j)) {
                k += 1;
                continue;
            }
            self.inst(i, out);
        }
    }

    fn pair(&mut self, i: &Placed, j: &Placed) -> bool {
        let load = match (i.op, j.op) {
            (Vop::Load(16), Vop::Load(16)) => true,
            (Vop::Store(16), Vop::Store(16)) => false,
            _ => return false,
        };
        let (Some(x), Some(y)) = (i.mem, j.mem) else { return false };
        let (r, s) = if load { (i.d, j.d) } else { (i.a, j.a) };
        let at = i64::from(x.disp.min(y.disp)) - self.bias[x.ptr as usize];
        if x.ptr != y.ptr || (i64::from(x.disp) - i64::from(y.disp)).abs() != 16 || !neon::pair_offset(at) || load && r == s {
            return false;
        }
        let (r, s) = if x.disp < y.disp { (r, s) } else { (s, r) };
        self.asm.put(neon::pair(load, r, s, 1 + x.ptr as u8, at));
        true
    }

    /// The register of value `k` of the kernel, and of reduction `k`.
    fn value(&self, k: u16) -> u8 {
        (1 + self.k.ptrs.len() + k as usize) as u8
    }

    pub(super) fn reduction(&self, k: u16) -> u8 {
        (1 + self.k.ptrs.len() + self.k.values.len() + k as usize) as u8
    }

    /// A register with value `k` where this version starts.
    pub(super) fn grown(&mut self, k: u16) -> u8 {
        let (from, step) = (self.value(k), self.k.values[k as usize]);
        if !self.later || step == 0 {
            return from;
        }
        // What the value is after the turns that are done.
        self.asm.mov_imm(X17, step);
        self.asm.put(a64::madd(false, X17, X17, DONE, from));
        X17
    }

    /// The register and the distance that give the address of `m`.
    pub(super) fn place(&self, m: Mem) -> (u8, i64) {
        (1 + m.ptr as u8, i64::from(m.disp) - self.bias[m.ptr as usize])
    }

    /// A load or store of `1 << s` bytes.
    fn access(&mut self, load: bool, s: u8, t: u8, m: Mem) {
        let (mut p, mut k) = self.place(m);
        if !neon::offset(s, k) {
            self.asm.add_imm(X16, p, k);
            (p, k) = (X16, 0);
        }
        self.asm.put(neon::access(load, s, t, p, k));
    }

    fn constant(&mut self, d: u8, k: u16) {
        let [low, high, ..] = self.v.consts[k as usize];
        if low == high {
            match neon::constant(d, low) {
                Some(word) => self.asm.put(word),
                None => {
                    self.asm.mov_imm(X16, low as i64);
                    self.asm.put(neon::dup(3, d, X16));
                }
            }
        } else {
            for (n, half) in [low, high].into_iter().enumerate() {
                self.asm.mov_imm(X16, half as i64);
                self.asm.put(if n == 0 { a64::from_bits(d, X16) } else { neon::ins(3, d, 1, X16) });
            }
        }
    }

    /// `out`: where a `Leave` goes.
    fn inst(&mut self, i: &Placed, out: Label) {
        if self.v.isa == Isa::Words {
            return self.words(i);
        }
        let Placed { op, d, a, b, c, .. } = *i;
        if let Some(from) = i.before {
            self.asm.put(neon::mov(d, from));
        }
        let of = |l: Lane| l as u8;
        let wide = |l: Lane| l == Lane::W8;
        let word = match op {
            Vop::Copy if d == a => return,
            Vop::Copy => neon::mov(d, a),
            Vop::Const(k) => return self.constant(d, k),
            Vop::Splat(lane, k) => {
                let from = self.grown(k);
                neon::dup(of(lane), d, from)
            }
            Vop::SoFar(l, k) => neon::dup(of(l), d, self.reduction(k)),
            Vop::Previous(l) => neon::ext(d, a, b, 16 - l.bytes()),
            Vop::Load(_) => return self.access(true, moves(op), d, i.mem.expect("a load")),
            Vop::Store(_) => return self.access(false, moves(op), a, i.mem.expect("a store")),
            Vop::LoadLane(lane, n) => {
                let (mut p, k) = self.place(i.mem.expect("a load"));
                if k != 0 {
                    self.asm.add_imm(X16, p, k);
                    p = X16;
                }
                neon::load_lane(of(lane), d, n, p)
            }
            Vop::Add(l) => neon::three(V3::Add, of(l), d, a, b),
            Vop::Sub(l) => neon::three(V3::Sub, of(l), d, a, b),
            Vop::Mul16 => neon::three(V3::Mul, 1, d, a, b),
            Vop::Mul32 => neon::three(V3::Mul, 2, d, a, b),
            Vop::MulHigh16 | Vop::MulHigh32 => {
                let l = if op == Vop::MulHigh16 { 1 } else { 2 };
                self.asm.put(neon::mul_long(false, false, l, VTEMP, a, b));
                self.asm.put(neon::mul_long(false, true, l, d, a, b));
                neon::pick(Pick::Odd, l, d, VTEMP, d)
            }
            Vop::MulLong { from, signed, high } => neon::mul_long(signed, high, of(from), d, a, b),
            Vop::MulAddTo { sub, lane } => neon::three(if sub { V3::MulSub } else { V3::MulAdd }, of(lane), d, b, c),
            Vop::MulAddLong { sub, half } => neon::mul_add_long(sub, half.signed, half.high, of(half.from), d, b, c),
            Vop::NotLess { lane, signed } => neon::three(if signed { V3::NotLess } else { V3::NotLessU }, of(lane), d, a, b),
            Vop::Pairs { from, signed } => neon::two(if signed { V2::PairsS } else { V2::PairsU }, of(from), d, a),
            Vop::AddPairs { from, signed } => neon::two(if signed { V2::AccPairsS } else { V2::AccPairsU }, of(from), d, b),
            Vop::And => neon::bits(Bits::And, d, a, b),
            Vop::Or => neon::bits(Bits::Or, d, a, b),
            Vop::Xor => neon::bits(Bits::Xor, d, a, b),
            Vop::AndNot => neon::bits(Bits::Bic, d, b, a),
            Vop::Shl(l, k) => neon::shl(of(l), d, a, k),
            Vop::ShrU(_, 0) | Vop::ShrS(_, 0) => neon::mov(d, a),
            Vop::ShrU(l, k) => neon::shr(false, of(l), d, a, k),
            Vop::ShrS(l, k) => neon::shr(true, of(l), d, a, k),
            Vop::By(op, l) => neon::three(if op == BinOp::ShrS { V3::ShiftS } else { V3::ShiftU }, of(l), d, a, b),
            Vop::Eq(l) => neon::three(V3::Eq, of(l), d, a, b),
            Vop::Greater(l) => neon::three(V3::Greater, of(l), d, a, b),
            Vop::GreaterU(l) => neon::three(V3::GreaterU, of(l), d, a, b),
            Vop::Best { lane, signed, max } => {
                let op = match (signed, max) {
                    (true, true) => V3::MaxS,
                    (true, false) => V3::MinS,
                    (false, true) => V3::MaxU,
                    (false, false) => V3::MinU,
                };
                neon::three(op, of(lane), d, a, b)
            }
            Vop::Extend { from, signed, high } => neon::extend(signed, high, of(from), d, a, 0),
            Vop::ShlLong(Half { from, signed, high }, k) => neon::extend(signed, high, of(from), d, a, k),
            Vop::AddWide { sub, half } => {
                neon::add_long(if sub { VLong::SubWide } else { VLong::AddWide }, half.signed, half.high, of(half.from), d, a, b)
            }
            Vop::AddLong { sub, half } => {
                neon::add_long(if sub { VLong::Sub } else { VLong::Add }, half.signed, half.high, of(half.from), d, a, b)
            }
            Vop::ShrNarrow(l, k) => neon::shr_narrow(false, false, of(l), d, a, k),
            Vop::ShrNarrowHigh(l, k) => neon::shr_narrow(false, true, of(l), d, b, k),
            Vop::RoundNarrow { lane, k, high } => neon::shr_narrow(true, high, of(lane), d, if high { b } else { a }, k),
            Vop::Even(l) => neon::pick(Pick::Even, of(l), d, a, b),
            Vop::Swap => neon::ext(d, a, a, 8),
            Vop::Reverse(l) => {
                self.asm.put(neon::two(V2::Rev64, of(l), d, a));
                neon::ext(d, d, d, 8)
            }
            // What is not a zero there is in lanes that nobody looks at.
            Vop::ShrBytes(k) => neon::ext(d, a, a, k),
            // `b` where `c` is all ones, else `a`: which of the three is in `d` now?
            Vop::Blend => match i.before.unwrap_or(d) {
                x if x == c => neon::bits(Bits::Bsl, d, b, a),
                x if x == a => neon::bits(Bits::Bit, d, b, c),
                _ => neon::bits(Bits::Bif, d, a, c),
            },
            Vop::FAdd(l) => neon::float3(VF3::Add, wide(l), d, a, b),
            Vop::FSub(l) => neon::float3(VF3::Sub, wide(l), d, a, b),
            Vop::FMul(l) => neon::float3(VF3::Mul, wide(l), d, a, b),
            Vop::FDiv(l) => neon::float3(VF3::Div, wide(l), d, a, b),
            Vop::First(op, l) => {
                let op = match op {
                    FBinOp::Add => VF3::Add,
                    FBinOp::Sub => VF3::Sub,
                    FBinOp::Mul => VF3::Mul,
                    FBinOp::Div => VF3::Div,
                    FBinOp::Min => VF3::Min,
                    FBinOp::Max => VF3::Max,
                };
                neon::float3(op, wide(l), d, a, b)
            }
            Vop::FMin(l) => neon::float3(VF3::Min, wide(l), d, a, b),
            Vop::FMax(l) => neon::float3(VF3::Max, wide(l), d, a, b),
            Vop::FEq(l) => neon::float3(VF3::Eq, wide(l), d, a, b),
            // `a < b` is `b > a`.
            Vop::FLt(l) => neon::float3(VF3::Gt, wide(l), d, b, a),
            Vop::FLe(l) => neon::float3(VF3::Ge, wide(l), d, b, a),
            Vop::FSqrt(l) => neon::float2(VF2::Sqrt, wide(l), d, a),
            Vop::FAbs(l) => neon::float2(VF2::Abs, wide(l), d, a),
            Vop::FNeg(l) => neon::float2(VF2::Neg, wide(l), d, a),
            Vop::Round(l, k) => neon::float2([VF2::Nearest, VF2::Down, VF2::Up, VF2::Zero][k as usize], wide(l), d, a),
            Vop::FromI32(l) => {
                debug_assert_eq!(l, Lane::W4);
                neon::float2(VF2::FromInt, false, d, a)
            }
            Vop::FromI64 => neon::float2(VF2::FromInt, true, d, a),
            Vop::ToI32(l) => {
                debug_assert_eq!(l, Lane::W4);
                neon::float2(VF2::ToInt, false, d, a)
            }
            Vop::ToI64 => neon::float2(VF2::ToInt, true, d, a),
            Vop::LeaveAny => unreachable!("see `Lower::quotient`"),
            Vop::FromF32 => neon::widen_float(false, d, a),
            Vop::FromF32High => neon::widen_float(true, d, a),
            Vop::ToF32 => neon::narrow_float(false, d, a),
            Vop::ToF32High => neon::narrow_float(true, d, b),
            Vop::Leave { .. } => {
                // Each byte of the lanes, all ones or 0, as four bits.
                self.asm.put(neon::shr_narrow(false, false, 0, VTEMP, a, 4));
                self.asm.put(a64::to_bits(TEMP, VTEMP));
                return self.asm.jump_not_zero(TEMP, out);
            }
            Vop::Out(o) => return self.fold(a, self.reduction(o.reduction), o.op, o.lane, o.signed),
            other => unreachable!("{:?} is not of ARM64", other),
        };
        self.asm.put(word);
    }

    /// Puts the lowest lane of `a` together with the integer register `to`.
    fn fold(&mut self, a: u8, to: u8, op: ReduceOp, lane: Lane, signed: bool) {
        if op.float() {
            return self.asm.put(a64::to_bits(to, a));
        }
        self.asm.put(neon::first(signed, lane as u8, X16, a));
        self.combine(to, op);
    }

    /// Puts `x16` together with the integer register `to`.
    pub(super) fn combine(&mut self, to: u8, op: ReduceOp) {
        let logic = |op: Logic| a64::logic(op, false, to, to, X16, Shift::Lsl, 0);
        let word = match op {
            ReduceOp::Add => a64::add(to, to, X16),
            ReduceOp::And => logic(Logic::And),
            ReduceOp::Or => logic(Logic::Orr),
            ReduceOp::Xor => logic(Logic::Eor),
            ReduceOp::Last => a64::mov(to, X16),
            _ => {
                self.asm.put(a64::cmp(X16, to));
                a64::select(Else::Same, to, X16, to, if op == ReduceOp::Min { Cc::Lt } else { Cc::Gt })
            }
        };
        self.asm.put(word);
    }
}
