//! Loops whose turns are known when compiling, written out one turn after another.
//!
//! [`run`] walks through a loop as it will run, with the numbers that are known: if it comes to
//! the end before it has met too many instructions, and every branch on the way was decided by
//! constants, then what it has walked through is what the loop does, a single list of
//! instructions. That list takes the place of the loop. A loop around others is tried first, so
//! that a whole nest can go: the turns of the inner loop may depend on the counter of the outer one.
//!
//! What was read again in every turn, because another turn might have written it, is then plain to
//! `mopt::number_values`; stores that a later turn overwrites are removed here
//! ([`overwritten`]); and `slp.rs` finds the turns that do the same next to each other.

use crate::mir::{Addr, BinOp, Block, Cfg, Edge, Elem, Fun, Inst, Map, Op, Term, B, NONE, V};
use crate::mopt::apart;

/// The most instructions that take the place of a loop, not counting what is known.
const MAX_SIZE: usize = 512;
/// The most instructions looked at on the way, and the most loops in one function.
const MAX_STEPS: usize = 2000;
const MAX_LOOPS: usize = 40;

/// Writes out loops of `f`. Returns whether there were any.
pub(crate) fn run(f: &mut Fun) -> bool {
    let cfg = Cfg::new(f);
    let mut done = Done { new: vec![NONE; cfg.loops.len()], now: Map::default() };
    // A loop comes behind those around it, and behind those that are done before it starts.
    for l in 0..cfg.loops.len() as u32 {
        if done.new.iter().filter(|b| **b != NONE).count() == MAX_LOOPS {
            break;
        }
        if done.around(&cfg, cfg.loops[l as usize].header).is_none() {
            if let Some(turns) = walk(f, &cfg, &done, l) {
                turns.apply(f, &cfg, &mut done, l);
            }
        }
    }
    if done.now.is_empty() && done.new.iter().all(|b| *b == NONE) {
        return false;
    }
    // What is outside the loops and uses a value of one comes after the way out.
    for b in (0..).take(cfg.index.len()).filter(|b| cfg.index[*b as usize] != NONE && done.around(&cfg, *b).is_none()) {
        let block = &mut f.blocks[b as usize];
        let outside = |o: &mut Op| *o = get(&done.now, *o);
        block.insts.iter_mut().for_each(|i| i.ops_mut(outside));
        block.term.ops_mut(outside);
    }
    true
}

/// The loops written out so far.
struct Done {
    /// The block that took the place of each loop, if one did.
    new: Vec<B>,
    /// What their values are in the end.
    now: Map<V, Op>,
}

impl Done {
    /// The block that took the place of a loop around block `b`, if one did.
    fn around(&self, cfg: &Cfg, b: B) -> Option<B> {
        let mut l = cfg.loop_of[b as usize];
        while l != NONE {
            if self.new[l as usize] != NONE {
                return Some(self.new[l as usize]);
            }
            l = cfg.loops[l as usize].parent;
        }
        None
    }
}

/// What a loop does.
struct Turns {
    /// The edge into the loop: a block and which of its edges.
    from: (B, usize),
    insts: Vec<Inst>,
    /// The way out.
    to: Edge,
    /// What the values of the loop are in the end.
    now: Map<V, Op>,
    /// New vregs, each like an old one.
    fresh: Vec<V>,
}

fn get(now: &Map<V, Op>, o: Op) -> Op {
    match o {
        Op::V(v) => now.get(&v).copied().unwrap_or(o),
        _ => o,
    }
}

fn walk(f: &Fun, cfg: &Cfg, done: &Done, l: u32) -> Option<Turns> {
    let header = cfg.loops[l as usize].header;
    let mut from = None;
    for &p in cfg.preds[header as usize].iter().filter(|p| !cfg.in_loop(**p, l)) {
        let new = done.around(cfg, p);
        let p = new.unwrap_or(p);
        let Some(k) = f.blocks[p as usize].term.edges().position(|e| e.to == header) else {
            // The loop that was there has another way out.
            debug_assert!(new.is_some(), "an edge from a predecessor");
            continue;
        };
        // Several ways out of a loop that is gone are now one; a branch may have two that come here.
        if from.replace((p, k)).is_some_and(|other| new.is_none() || other != (p, k)) {
            return None;
        }
    }
    let from = from?;
    let mut to = f.blocks[from.0 as usize].term.edges().nth(from.1)?.clone();
    to.args.iter_mut().for_each(|a| *a = get(&done.now, *a));
    let mut t = Turns { from, insts: Vec::new(), to: Edge { to: NONE, args: Vec::new() }, now: Map::default(), fresh: Vec::new() };
    let mut steps = 0;
    while cfg.in_loop(to.to, l) {
        // A loop that never ends may have no instructions at all.
        steps += 1;
        if steps > MAX_STEPS {
            return None;
        }
        let block = &f.blocks[to.to as usize];
        for (p, a) in block.params.iter().zip(&to.args) {
            t.now.insert(*p, *a);
        }
        for i in &block.insts {
            steps += 1;
            if steps > MAX_STEPS || matches!(i, Inst::Call { .. } | Inst::Rt { .. } | Inst::Vector { .. }) {
                return None;
            }
            let mut i = i.clone();
            i.ops_mut(|o| *o = get(&done.now, get(&t.now, *o)));
            if let (Some(d), Some(k)) = (i.dst(), known(&i)) {
                t.now.insert(d, k);
                continue;
            }
            i.defs_mut(|d| {
                let new = f.nv + t.fresh.len() as V;
                t.fresh.push(*d);
                t.now.insert(*d, Op::V(new));
                *d = new;
            });
            t.insts.push(i);
            if t.insts.len() > MAX_SIZE {
                return None;
            }
        }
        let mut term = block.term.clone();
        term.ops_mut(|o| *o = get(&done.now, get(&t.now, *o)));
        to = match term {
            Term::Jmp(e) => e,
            Term::Br { cond, t, f } => {
                if cond.known()? {
                    t
                } else {
                    f
                }
            }
            Term::Switch { v: Op::I(k), mut edges, .. } => {
                let last = edges.len() - 1;
                edges.swap_remove((k as u64).min(last as u64) as usize)
            }
            _ => return None,
        };
    }
    t.to = to;
    Some(t)
}

/// The result of an instruction on integers whose operands are constants.
fn known(i: &Inst) -> Option<Op> {
    Some(match *i {
        Inst::Copy { src, .. } => src,
        Inst::Const { val, .. } => Op::I(val),
        Inst::Bin { op, a: Op::I(x), b: Op::I(y), .. } => Op::I(op.eval(x, y)),
        Inst::Bin { op: BinOp::Add | BinOp::Sub, a, b: Op::I(0), .. } => a,
        Inst::Lea { addr: Addr { base: Op::I(x), index: Op::I(0), disp, .. }, .. } => Op::I(x.wrapping_add(disp)),
        Inst::Set { cond, .. } => Op::I(cond.known()?.into()),
        Inst::Select { cond, t, f, .. } => {
            if cond.known()? {
                t
            } else {
                f
            }
        }
        _ => return None,
    })
}

impl Turns {
    fn apply(self, f: &mut Fun, cfg: &Cfg, done: &mut Done, l: u32) {
        for v in self.fresh {
            f.fresh_like(v);
        }
        let header = cfg.loops[l as usize].header;
        let rare = f.blocks[header as usize].rare;
        let new = f.add_block(Vec::new(), self.insts, Term::Jmp(self.to));
        f.blocks[new as usize].rare = rare;
        let edge = f.blocks[self.from.0 as usize].term.edges_mut().nth(self.from.1).expect("the edge into the loop");
        *edge = Edge { to: new, args: Vec::new() };
        done.new[l as usize] = new;
        done.now.extend(self.now);
    }
}

/// The most stores remembered on the way.
const MAX_LATER: usize = 64;

/// Removes stores to places that are written again in the same block before anything may read them.
pub(crate) fn overwritten(f: &mut Fun) {
    f.blocks.iter_mut().for_each(in_block);
}

fn in_block(block: &mut Block) {
    // Stores behind the place looked at, with no read between that may see what was there before.
    let mut later: Vec<(Addr, Elem)> = Vec::new();
    let mut dead = vec![false; block.insts.len()];
    for (i, dead) in block.insts.iter().zip(&mut dead).rev() {
        match i.access() {
            Some((_, Elem::Shared)) => later.clear(),
            Some((a, e)) if i.effect() => {
                let covers = |(b, g): &(Addr, Elem)| {
                    let from = a.disp.checked_sub(b.disp);
                    Addr { disp: a.disp, ..*b } == *a && from.is_some_and(|d| d >= 0 && d + e.bytes() <= g.bytes())
                };
                if later.iter().any(covers) {
                    *dead = true;
                } else if later.len() < MAX_LATER {
                    later.push((*a, e));
                }
            }
            Some((a, e)) => later.retain(|(b, g)| apart(a, e, b, *g)),
            None if i.pure() => {}
            None => later.clear(),
        }
    }
    let mut dead = dead.into_iter();
    block.insts.retain(|_| dead.next() != Some(true));
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{verify, Cc, Cond};

    fn to(to: B, args: &[Op]) -> Edge {
        Edge { to, args: args.to_vec() }
    }

    /// Goes to `t` if `v` is less than `than`, else to `f`.
    fn less(v: V, than: i64, t: Edge, f: Edge) -> Term {
        Term::Br { cond: Cond::cmp(Cc::L, Op::V(v), Op::I(than)), t, f }
    }

    fn next(dst: V, v: V) -> Vec<Inst> {
        vec![Inst::Bin { op: BinOp::Add, dst, a: Op::V(v), b: Op::I(1) }]
    }

    /// A function with one parameter, `v0`, which nobody knows, and these blocks.
    fn of(nv: V, blocks: Vec<(Vec<V>, Vec<Inst>, Term)>) -> Fun {
        let mut f = Fun::default();
        (f.nv, f.params) = (nv, vec![0]);
        for (params, insts, term) in blocks {
            f.add_block(params, insts, term);
        }
        verify(&f, "the test");
        f
    }

    /// What `f` returns, if no branch is left on the way.
    fn returned(f: &Fun) -> Vec<Op> {
        let mut b = 0;
        loop {
            match &f.blocks[b as usize].term {
                Term::Jmp(e) if e.args.is_empty() => b = e.to,
                Term::Ret(ops) => return ops.clone(),
                other => panic!("{other:?}"),
            }
        }
    }

    /// The second loop starts where the first one ends, which has two ways out, to there or to a
    /// block before it. It uses a value of the first one, and what comes behind both uses both.
    #[test]
    fn a_loop_behind_a_loop_that_is_gone() {
        let sum = |dst, a, b| Inst::Bin { op: BinOp::Add, dst, a, b };
        let loops = |start: Op, limit: i64, between: bool, end: i64| {
            let on = |x: Op| if between { to(6, &[]) } else { to(3, &[x]) };
            of(
                6,
                vec![
                    (vec![], vec![], Term::Jmp(to(1, &[start]))),
                    (vec![1], vec![], less(1, 3, to(2, &[]), on(Op::V(1)))),
                    (vec![], next(2, 1), less(2, limit, to(1, &[Op::V(2)]), on(Op::I(100)))),
                    (vec![3], vec![], less(3, end, to(4, &[]), to(5, &[]))),
                    (vec![], vec![sum(4, Op::V(3), Op::V(1))], Term::Jmp(to(3, &[Op::V(4)]))),
                    (vec![], vec![sum(5, Op::V(3), Op::V(1))], Term::Ret(vec![Op::V(3)])),
                    (vec![], vec![], Term::Jmp(to(3, &[Op::V(1)]))),
                ],
            )
        };
        // The numbers that the loops end with. The second one may have no turn at all.
        let cases = [(9, false, 5, 3, 6), (2, false, 5, 1, 100), (9, true, 5, 3, 6), (2, true, 5, 1, 5), (9, true, 3, 3, 3)];
        for (limit, between, end, first, second) in cases {
            let mut f = loops(Op::I(0), limit, between, end);
            assert!(run(&mut f));
            verify(&f, "two loops");
            assert_eq!(returned(&f), [Op::I(second)]);
            assert_eq!(f.blocks[5].insts, [sum(5, Op::I(second), Op::I(first))]);
        }
        // Nobody knows where the first one starts, and so neither where the second one does.
        assert!(!run(&mut loops(Op::V(0), 9, false, 5)));
    }

    /// One branch enters the loop in two ways, with another number each. Neither is what it does.
    #[test]
    fn a_branch_that_enters_a_loop_twice() {
        let blocks = |other: B| {
            vec![
                (vec![], vec![], less(0, 7, to(1, &[Op::I(0)]), if other == 1 { to(1, &[Op::I(3)]) } else { to(3, &[]) })),
                (vec![1], vec![], less(1, 5, to(2, &[]), to(3, &[]))),
                (vec![], next(2, 1), Term::Jmp(to(1, &[Op::V(2)]))),
                (vec![], vec![], Term::Ret(vec![Op::V(0)])),
            ]
        };
        assert!(run(&mut of(3, blocks(3))));
        assert!(!run(&mut of(3, blocks(1))));
    }

    /// Nothing reads the first store here, so it goes, but not if another thread may look in between.
    #[test]
    fn a_store_that_another_thread_may_see() {
        let store = |wide, disp, k| Inst::Store { wide, addr: Addr { disp, ..Addr::of(Op::V(0)) }, val: Op::I(k) };
        let left = |between: Inst| {
            let insts = vec![store(true, 0, 1), between, store(true, 0, 2)];
            let mut f = of(2, vec![(vec![], insts, Term::Ret(vec![]))]);
            overwritten(&mut f);
            f.blocks[0].insts.len()
        };
        let addr = Addr { disp: 8, ..Addr::of(Op::V(0)) };
        assert_eq!(left(store(true, 8, 3)), 2);
        assert_eq!(left(Inst::LoadAs { elem: Elem::Word, dst: 1, addr }), 2);
        assert_eq!(left(Inst::LoadAs { elem: Elem::Shared, dst: 1, addr }), 3);
        assert_eq!(left(Inst::StoreAs { elem: Elem::Shared, addr, val: Op::I(3) }), 3);
    }
}
