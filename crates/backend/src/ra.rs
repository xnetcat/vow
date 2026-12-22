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
//!    together; otherwise it is itself spilled.
//! 4. A spilled class lives in a stack slot. Instructions that accept a memory operand use
//!    the slot; for the others the operand gets a register for just that instruction
//!    (`Alloc::brief`), which always succeeds as such ranges outrank all others.
//!    A constant is recomputed instead of being kept in a slot.

use crate::mir::{Cfg, Fun, Inst, Lists, Op, Term, Until, B, NONE, V};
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

/// Where the first argument slots and result slots of a call travel.
pub(crate) const ARG_REGS: [u8; 6] = [RDI, RSI, RCX, R8, R9, R10];
/// All registers but `rsp`, in the order they are tried: a call may destroy the first nine.
const ORDER: [u8; 15] = [RAX, RCX, RDX, RSI, RDI, R8, R9, R10, R11, RBX, RBP, R12, R13, R14, R15];
pub(crate) const CALLEE_SAVED: [u8; 6] = [RBX, RBP, R12, R13, R14, R15];
/// Every register a call may destroy, as a bit set.
pub(crate) const CALLER_SAVED: u16 = 1 << RAX | 1 << RCX | 1 << RDX | 1 << RSI | 1 << RDI | 1 << R8 | 1 << R9 | 1 << R10 | 1 << R11;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Loc {
    /// Never read.
    None,
    R(u8),
    /// A spill slot.
    S(u32),
    /// A constant, recomputed at each use.
    K(i64),
}

/// A spilled operand (or result) in a register for one instruction.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Brief {
    pub(crate) number: u32,
    pub(crate) v: V,
    pub(crate) reg: u8,
    pub(crate) result: bool,
}

pub(crate) struct Alloc {
    pub(crate) loc: Vec<Loc>,
    pub(crate) slots: u32,
    /// Ordered by number.
    pub(crate) brief: Vec<Brief>,
    /// The number each block starts at.
    pub(crate) start: Vec<u32>,
    /// Registers in use, as a bit set (those only destroyed by calls not counted).
    pub(crate) used: u16,
    /// What occupies each register: start to (end, class).
    busy: Vec<BTreeMap<u32, (u32, u32)>>,
    fixed: Fixed,
}

/// The registers instructions destroy: from, to, and which, as a bit set. In order.
struct Fixed(Vec<(u32, u32, u16)>);

impl Fixed {
    /// The registers destroyed at some position in `segs`.
    fn within(&self, segs: &[(u32, u32)]) -> u16 {
        let mut all = 0;
        for &(s, e) in segs {
            let first = self.0.partition_point(|f| f.1 <= s);
            for f in self.0[first..].iter().take_while(|f| f.0 < e) {
                all |= f.2;
                if all & CALLER_SAVED == CALLER_SAVED {
                    return all;
                }
            }
        }
        all
    }
}

impl Alloc {
    /// Registers that hold nothing at `position`, as a bit set.
    pub(crate) fn free_at(&self, position: u32) -> u16 {
        let fixed = self.fixed.within(&[(position, position + 1)]);
        let mut free = 0;
        for r in ORDER {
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
    reg: Option<u8>,
    evicted: u8,
    /// For the operand of one instruction only: which.
    brief: Option<(u32, V, bool)>,
}

#[derive(Clone, Copy)]
enum Hint {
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
    /// The use is a move (a call's argument, a returned value, a jump's argument).
    moved: bool,
}

/// The fixed registers instruction `i` destroys, and until when they stay reserved.
fn clobbers(i: &Inst, calls: &dyn Fn(&Inst) -> u16) -> (u16, Until) {
    match i {
        Inst::Bin { op, b: Op::V(_), .. } if op.is_shift() => (1 << RCX, Until::End),
        Inst::Div { .. } | Inst::MulHi { .. } => (1 << RAX | 1 << RDX, Until::Clobber),
        Inst::Call { .. } | Inst::Rt { .. } => (calls(i), Until::Clobber),
        _ => (0, Until::Start),
    }
}

/// Assigns locations. `order` is the order of the code, `calls` the registers a call
/// instruction destroys, `freq` how often each block runs relative to the entry.
pub(crate) fn allocate(f: &Fun, cfg: &Cfg, order: &[B], freq: &[u64], calls: &dyn Fn(&Inst) -> u16) -> Alloc {
    let nv = f.nv as usize;
    let mut start = vec![NONE; f.blocks.len()];
    let mut next = 0;
    for &b in order {
        start[b as usize] = next;
        next += f.blocks[b as usize].insts.len() as u32 + 2;
    }
    // Definitions, uses and their weights.
    let mut def_pos = vec![NONE; nv];
    let mut def_block = vec![NONE; nv];
    let mut def_moved = vec![false; nv];
    let mut constant: Vec<Option<i64>> = vec![None; nv];
    let mut uses: Vec<(V, (Use, B))> = Vec::with_capacity(2 * nv);
    let mut cost = vec![0u64; nv];
    let mut hints: Vec<(V, (Hint, u64))> = Vec::with_capacity(2 * nv);
    let mut fixed = Fixed(Vec::new());
    for (i, p) in f.params.iter().enumerate() {
        def_pos[*p as usize] = 0;
        def_block[*p as usize] = 0;
        def_moved[*p as usize] = true;
        cost[*p as usize] += 1;
        if let Some(r) = ARG_REGS.get(i) {
            hints.push((*p, (Hint::Reg(*r), 1)));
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
            let moved = matches!(i, Inst::Call { .. } | Inst::Rt { .. });
            i.operands(|o, until, memory| {
                if let Op::V(v) = o {
                    uses.push((v, (Use { number, until, memory, moved }, b)));
                    cost[v as usize] += w;
                }
            });
            i.defs(|v| {
                def_pos[v as usize] = 4 * number + 2;
                def_block[v as usize] = b;
                def_moved[v as usize] = moved;
                cost[v as usize] += w;
            });
            if let Inst::Const { dst, val } = i {
                constant[*dst as usize] = Some(*val);
            }
            let (mask, until) = clobbers(i, calls);
            if mask != 0 {
                fixed.0.push((4 * number + 1, 4 * number + until as u32, mask));
            }
            let mut hint = |o: Op, h: Hint| {
                if let Op::V(v) = o {
                    hints.push((v, (h, w)));
                }
            };
            match i {
                Inst::Bin { op, dst, a, b } => {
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
                Inst::BinMem { dst, a, .. } => {
                    if let Op::V(x) = a {
                        hint(*a, Hint::Same(*dst));
                        hint(Op::V(*dst), Hint::Same(*x));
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
                Inst::MulHi { dst, .. } => hint(Op::V(*dst), Hint::Reg(RDX)),
                Inst::Call { args, rets, .. } => {
                    args.iter().zip(ARG_REGS).for_each(|(a, r)| hint(*a, Hint::Reg(r)));
                    rets.iter().zip(ARG_REGS).for_each(|(v, r)| hint(Op::V(*v), Hint::Reg(r)));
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
                uses.push((v, (Use { number, until: Until::Start, memory, moved }, b)));
                cost[v as usize] += w;
            }
        };
        let moved = matches!(block.term, Term::Ret(_) | Term::Tail { .. } | Term::Exit(_));
        block.term.own_ops(|o, memory| note(o, memory, moved));
        block.term.edges().flat_map(|e| &e.args).for_each(|a| note(*a, true, true));
        if let Term::Ret(vals) | Term::Tail { args: vals, .. } = &block.term {
            for (v, r) in vals.iter().zip(ARG_REGS) {
                if let Op::V(v) = v {
                    hints.push((*v, (Hint::Reg(r), w)));
                }
            }
        }
    }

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
        classes.push(Class {
            first: v as V,
            last: v as V,
            members: 1,
            segs,
            cost: cost[v],
            reg: None,
            evicted: 0,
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
        let (first, last, members, cost) = (old.first, old.last, std::mem::take(&mut old.members), old.cost);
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
        k.segs.extend(segs);
        tidy(&mut k.segs);
        k.cost += cost;
    }

    let mut a = Assigner { classes, class_of, next: next_member, hints, busy: vec![BTreeMap::new(); 16], fixed, queue: BinaryHeap::new(), used: 0 };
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
            let mut list: Vec<Use> = uses[v as usize].iter().map(|u| u.0).collect();
            list.sort_by_key(|u| u.number);
            let mut i = 0;
            while i < list.len() {
                let number = list[i].number;
                let (mut until, mut needed) = (0, false);
                while i < list.len() && list[i].number == number {
                    let u = list[i];
                    if !(u.moved || u.memory && !recompute) {
                        needed = true;
                    }
                    until = until.max(u.until as u32);
                    i += 1;
                }
                if needed {
                    a.brief((4 * number, 4 * number + until), (number, v, false));
                }
            }
            if !def_moved[v as usize] && !recompute {
                let number = def_pos[v as usize] / 4;
                a.brief((4 * number + 2, 4 * number + 4), (number, v, true));
            }
        }
    }

    // Slots, shared by classes that are never live together.
    let mut slots: Vec<Segs> = Vec::new();
    let mut loc = vec![Loc::None; nv];
    let mut brief = Vec::new();
    for c in &a.classes {
        if let (Some((number, v, result)), Some(reg)) = (c.brief, c.reg) {
            brief.push(Brief { number, v, reg, result });
            continue;
        }
        let l = match c.reg {
            Some(r) => Loc::R(r),
            None if c.members == 0 => continue,
            None if c.members == 1 && constant[c.first as usize].is_some() => Loc::K(constant[c.first as usize].unwrap_or(0)),
            None => {
                let s = slots.iter().position(|s| !overlap(s, &c.segs)).unwrap_or_else(|| {
                    slots.push(Vec::new());
                    slots.len() - 1
                });
                slots[s].extend(&c.segs);
                tidy(&mut slots[s]);
                Loc::S(s as u32)
            }
        };
        let mut v = c.first;
        while v != NONE {
            loc[v as usize] = l;
            v = a.next[v as usize];
        }
    }
    brief.sort_by_key(|b| (b.number, b.result, b.v));
    Alloc { loc, slots: slots.len() as u32, brief, start, used: a.used, busy: a.busy, fixed: a.fixed }
}

struct Assigner {
    classes: Vec<Class>,
    class_of: Vec<u32>,
    /// The next vreg of the same class.
    next: Vec<V>,
    hints: Lists<(Hint, u64)>,
    busy: Vec<BTreeMap<u32, (u32, u32)>>,
    fixed: Fixed,
    /// (uses per length, cost, class)
    queue: BinaryHeap<(u64, u64, std::cmp::Reverse<u32>)>,
    used: u16,
}

/// How often a class may lose its register to others.
const MAX_EVICTIONS: u8 = 3;

impl Assigner {
    fn enqueue(&mut self, c: u32) {
        let class = &self.classes[c as usize];
        let length: u64 = class.segs.iter().map(|s| u64::from(s.1 - s.0)).sum();
        let density = class.cost.saturating_mul(1 << 16) / (length + 16);
        self.queue.push((density, class.cost, std::cmp::Reverse(c)));
    }

    /// The classes in register `r` that overlap `segs`.
    fn conflicts(&self, r: u8, segs: &Segs) -> Vec<u32> {
        let busy = &self.busy[r as usize];
        let mut out: Vec<u32> = Vec::new();
        for &(s, e) in segs {
            for (_, &(end, c)) in busy.range(..e).rev() {
                if end <= s {
                    break;
                }
                if !out.contains(&c) {
                    out.push(c);
                }
            }
        }
        out
    }

    fn is_free(&self, r: u8, segs: &Segs) -> bool {
        let busy = &self.busy[r as usize];
        segs.iter().all(|&(s, e)| busy.range(..e).next_back().is_none_or(|(_, &(end, _))| end <= s))
    }

    fn occupy(&mut self, c: u32, r: u8) {
        for &(s, e) in &self.classes[c as usize].segs {
            self.busy[r as usize].insert(s, (e, c));
        }
        self.classes[c as usize].reg = Some(r);
        self.used |= 1 << r;
    }

    fn release(&mut self, c: u32) {
        if let Some(r) = self.classes[c as usize].reg.take() {
            for &(s, _) in &self.classes[c as usize].segs {
                self.busy[r as usize].remove(&s);
            }
        }
    }

    /// Finds a register for class `c`; `false` if it has to be spilled.
    fn assign(&mut self, c: u32) -> bool {
        let class = &self.classes[c as usize];
        let mut score = [0u64; 16];
        let mut v = class.first;
        while v != NONE {
            for &(h, w) in &self.hints[v as usize] {
                let r = match h {
                    Hint::Reg(r) => Some(r),
                    Hint::Same(v) => match self.class_of[v as usize] {
                        NONE => None,
                        d => self.classes[d as usize].reg,
                    },
                };
                if let Some(r) = r {
                    score[r as usize] += w;
                }
            }
            v = self.next[v as usize];
        }
        let mut order = ORDER;
        order.sort_by_key(|r| std::cmp::Reverse(score[*r as usize]));
        let destroyed = self.fixed.within(&class.segs);
        let allowed = |r: &u8| destroyed & (1 << *r) == 0;
        if let Some(r) = order.iter().copied().find(|r| allowed(r) && self.is_free(*r, &class.segs)) {
            self.occupy(c, r);
            return true;
        }
        // Take the register of cheaper classes, if together they are cheaper.
        let (cost, is_brief) = (class.cost, class.brief.is_some());
        let mut best: Option<(u64, u8, Vec<u32>)> = None;
        for r in order.into_iter().filter(allowed) {
            let list = self.conflicts(r, &self.classes[c as usize].segs);
            let fits = |d: &u32| {
                let d = &self.classes[*d as usize];
                d.brief.is_none() && (is_brief || d.evicted < MAX_EVICTIONS)
            };
            if !list.iter().all(fits) {
                continue;
            }
            let sum: u64 = list.iter().map(|d| self.classes[*d as usize].cost).sum();
            if (is_brief || sum < cost) && best.as_ref().is_none_or(|b| sum < b.0) {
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
        self.occupy(c, r);
        true
    }

    /// A register for the operand (or result) `what` during `seg` only.
    fn brief(&mut self, seg: (u32, u32), what: (u32, V, bool)) {
        let c = self.classes.len() as u32;
        self.classes.push(Class {
            first: NONE,
            last: NONE,
            members: 0,
            segs: vec![seg],
            cost: u64::MAX,
            reg: None,
            evicted: 0,
            brief: Some(what),
        });
        let found = self.assign(c);
        debug_assert!(found);
    }
}
