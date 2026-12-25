//! Counting what a module does, so that its host can end it (`Options::stoppable`).
//!
//! A page is drawn on the thread that runs its program, and nothing can stop WebAssembly from
//! outside. So the code counts, and when [`FUEL`] is used up it calls the import `vow.tick`, which ends the
//! program by throwing, or returns. What is counted is chosen so that little runs between two
//! counts, whatever the program does, and so that hot loops pay almost nothing:
//!
//! - A loop has a variable that says when to count: its own counter if it has one, else a new one. It counts
//!   once in [`BLOCK`] turns, or in fewer if a turn may cost more, and pays one test of a few bits in each.
//!   One that is known to end soon pays nothing.
//! - A loop whose turns may be long, as those with a long loop inside, counts each turn.
//! - A function counts each call if it is part of a circle of calls, or if a call may cost more
//!   than [`CALL`] instructions before anything is counted. The second is for the functions of a
//!   program whose calls double at each level, with no loop and no recursion in it.
//!
//! So at most about 2 * [`CALL`] instructions run between two counts. A count takes 1 of the [`FUEL`] or more, according to what a turn or
//! a call costs, and [`BLOCK_FUEL`] where it stands for many turns, so the host is called after some 100,000 to 100 million
//! instructions.
//!
//! This is the last change to the graph of a function: the passes before it would have to know
//! that nothing may move out of a loop with it, and the ways out of loops of `resume.rs` come after.

use super::resume;
use crate::middle::call_sites;
use crate::mir::{BinOp, Cc, Cfg, Cond, Edge, Fun, Inst, Op, RtFn, Term, B, V};
use crate::mopt;
use crate::opt::sccs;

/// What there is to use up between two calls of the host.
pub(crate) const FUEL: i64 = 4096;
/// What a count for many turns uses.
pub(crate) const BLOCK_FUEL: i64 = 16;
/// The most turns of a loop that are counted as one.
const BLOCK: u64 = 1 << 10;
/// A loop that would count once in fewer turns counts each.
const LEAST: u64 = 4;
/// About the most instructions of a loop that may run uncounted. One that takes longer than most counts as several.
const MOST: u64 = 1 << 18;
/// A function whose calls cost more than this counts them.
const CALL: u64 = 1 << 20;
/// For each of this many instructions, a turn or a call that is counted uses 1 of the [`FUEL`].
const UNIT: u64 = 1 << 10;
/// What a loop in vector instructions and a fill of memory cost, which are not counted.
const KERNEL: u64 = 1 << 10;

pub(super) struct Turns {
    /// Functions that may call themselves, directly or through others.
    recursive: Vec<bool>,
    /// About the most instructions that a call of each function runs before it counts, or in all.
    cost: Vec<u64>,
    /// Count with a call, which is two bytes, instead of five instructions.
    small: bool,
}

impl Turns {
    pub(super) fn new(funs: &[Option<Fun>], small: bool) -> Turns {
        let mut succ = vec![Vec::new(); funs.len()];
        for (f, calls) in funs.iter().zip(&mut succ) {
            f.iter().for_each(|f| call_sites(f, |g| calls.push(g)));
        }
        let mut recursive = vec![false; funs.len()];
        for comp in sccs(&succ) {
            let cyclic = comp.len() > 1 || succ[comp[0]].contains(&(comp[0] as u32));
            comp.iter().for_each(|f| recursive[*f] = cyclic);
        }
        Turns { recursive, cost: vec![1; funs.len()], small }
    }

    /// Puts the counting into `f`, which is function `i`. The functions it calls come first.
    pub(super) fn count(&mut self, f: &mut Fun, i: usize) {
        let cfg = Cfg::new(f);
        let own: Vec<u64> = f.blocks.iter().map(|b| b.insts.iter().map(|i| self.of(i)).sum::<u64>() + 1).collect();
        // What a turn of each loop costs, with the loops inside it, as far as it is not counted.
        let mut turn = vec![0u64; cfg.loops.len()];
        let mut rest = 0u64;
        for b in &cfg.rpo {
            let sum = turn.get_mut(cfg.loop_of[*b as usize] as usize).unwrap_or(&mut rest);
            *sum = sum.saturating_add(own[*b as usize]);
        }
        // The headers of loops with no loop and no call inside.
        let calls =
            |b: &B| f.blocks[*b as usize].insts.iter().any(|i| matches!(i, Inst::Call { .. } | Inst::Rt { .. } | Inst::Vector { .. }));
        let holds = |k: usize| cfg.loops.iter().any(|l| l.parent as usize == k);
        let inner = cfg.loops.iter().enumerate().filter(|(k, l)| !holds(*k) && !l.blocks.iter().any(calls));
        let inner: Vec<B> = inner.map(|(_, l)| l.header).collect();
        let sums = resume::sums(f);
        // The header of each loop that counts, and when it does: whenever these bits of a value are 0, or in
        // each turn, which costs so much.
        let mut counts = Vec::new();
        for (k, l) in cfg.loops.iter().enumerate().rev() {
            let h = l.header;
            let counter = resume::counter(f, &cfg, &sums, h);
            let known = counter.as_ref().and_then(|c| c.most).map(|n| n.saturating_mul(turn[k]));
            let turns = 1 << (MOST / turn[k].max(1)).clamp(1, BLOCK).ilog2();
            let all = known.filter(|n| *n <= MOST).unwrap_or(turn[k].saturating_mul(if turns < LEAST { 1 } else { turns }));
            let around = turn.get_mut(l.parent as usize).unwrap_or(&mut rest);
            *around = around.saturating_add(all);
            if known.is_some_and(|n| n <= MOST) {
                continue;
            }
            if turns < LEAST {
                counts.push((h, Err(turn[k])));
                continue;
            }
            match counter {
                Some(c) => counts.push((h, Ok((c.v, (turns as i64 - 1) << c.mask.trailing_zeros())))),
                None => {
                    let (now, next) = (f.fresh(), f.fresh());
                    for b in &cfg.rpo {
                        let arg = if cfg.dominates(h, *b) { Op::V(next) } else { Op::I(1) };
                        f.blocks[*b as usize].term.edges_mut().filter(|e| e.to == h).for_each(|e| e.args.push(arg));
                    }
                    let header = &mut f.blocks[h as usize];
                    header.params.push(now);
                    header.insts.insert(0, Inst::Bin { op: BinOp::Add, dst: next, a: Op::V(now), b: Op::I(1) });
                    counts.push((h, Ok((now, turns as i64 - 1))));
                }
            }
        }
        // `around` finds the edges of the loops in the blocks that are there now, so it comes first.
        counts.sort_by_key(|(h, bits)| bits.is_err() || !inner.contains(h));
        for (h, bits) in counts {
            match bits {
                Ok((v, mask)) if inner.contains(&h) => around(f, &cfg, h, v, mask),
                Ok((v, mask)) => split(f, h, vec![], Cond { test: true, cc: Cc::E, a: Op::V(v), b: Op::I(mask) }),
                Err(cost) => self.each_turn(f, h, cost),
            }
        }
        // Only the edges of jumps may have arguments, and a new counter has given some to branches.
        mopt::split_edges(f);
        if self.recursive[i] || rest > CALL {
            self.each_turn(f, 0, rest);
            // Whoever calls it has that counted.
            self.cost[i] = 1;
        } else {
            self.cost[i] = rest;
        }
    }

    fn of(&self, i: &Inst) -> u64 {
        match i {
            Inst::Call { func, .. } => self.cost[*func as usize].saturating_add(8),
            Inst::Div { .. } => 16,
            Inst::Vector { .. } | Inst::Rt { f: RtFn::Fill, .. } => KERNEL,
            _ => 1,
        }
    }

    /// Counts whenever block `b` runs; from one time to the next about `cost` instructions run.
    fn each_turn(&self, f: &mut Fun, b: B, cost: u64) {
        let units = (cost / UNIT).clamp(1, FUEL as u64) as i64;
        if self.small && units <= BLOCK_FUEL {
            f.blocks[b as usize].insts.insert(0, turn());
            return;
        }
        let left = f.fresh();
        let empty = Cond::cmp(Cc::L, Op::V(left), Op::I(0));
        split(f, b, vec![Inst::Rt { f: RtFn::Fuel, args: vec![Op::I(units)], ret: Some(left) }], empty);
    }
}

fn turn() -> Inst {
    Inst::Rt { f: RtFn::Turn, args: vec![], ret: None }
}

/// Counts when `v & mask` is 0 at the end of a turn of the loop with header `h`, in a loop of its own around it:
/// ```text
/// top:      goto header
/// header:   …                                         (its turns end with `goto latch`)
/// latch:    if v & mask != 0 goto header
///           count; goto top
/// ```
/// Engines unroll loops without calls, and keep more of what those use in registers.
fn around(f: &mut Fun, cfg: &Cfg, h: B, v: V, mask: i64) {
    let params = f.blocks[h as usize].params.clone();
    let at = params.iter().position(|p| *p == v).expect("the counter is a parameter of the header");
    let copies = |f: &mut Fun| params.iter().map(|p| f.fresh_like(*p)).collect::<Vec<V>>();
    let (first, next) = (copies(f), copies(f));
    let go = |to: B, args: &[V]| Term::Jmp(Edge { to, args: args.iter().map(|v| Op::V(*v)).collect() });
    let new = f.blocks.len() as B;
    let (top, latch, again, count) = (new, new + 1, new + 2, new + 3);
    for b in &cfg.rpo {
        let to = if cfg.dominates(h, *b) { latch } else { top };
        f.blocks[*b as usize].term.edges_mut().filter(|e| e.to == h).for_each(|e| e.to = to);
    }
    let none = |to: B| Edge { to, args: vec![] };
    let cond = Cond { test: true, cc: Cc::E, a: Op::V(next[at]), b: Op::I(mask) };
    f.add_block(first.clone(), vec![], go(h, &first));
    f.add_block(next.clone(), vec![], Term::Br { cond, t: none(count), f: none(again) });
    f.add_block(vec![], vec![], go(h, &next));
    f.add_block(vec![], vec![turn()], go(top, &next));
    f.blocks[count as usize].rare = true;
}

/// Makes block `b` begin with `first`, and then count if `cond` holds.
fn split(f: &mut Fun, b: B, first: Vec<Inst>, cond: Cond) {
    let to = |to: B| Edge { to, args: vec![] };
    let insts = std::mem::replace(&mut f.blocks[b as usize].insts, first);
    let (rest, rare) = (f.blocks.len() as B, f.blocks[b as usize].rare);
    let term = std::mem::replace(&mut f.blocks[b as usize].term, Term::Br { cond, t: to(rest + 1), f: to(rest) });
    f.add_block(vec![], insts, term);
    let counts = f.add_block(vec![], vec![turn()], Term::Jmp(to(rest)));
    f.blocks[rest as usize].rare = rare;
    f.blocks[counts as usize].rare = true;
}
