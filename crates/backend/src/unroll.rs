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
    let mut changed = false;
    // The headers of the loops that stay.
    let mut stay: Vec<B> = Vec::new();
    for _ in 0..MAX_LOOPS {
        let cfg = Cfg::new(f);
        let turns = (0..).zip(&cfg.loops).filter(|(_, l)| !stay.contains(&l.header)).find_map(|(l, _)| Some((l, walk(f, &cfg, l)?)));
        let last = turns.as_ref().map_or(cfg.loops.len(), |t| t.0 as usize);
        stay.extend(cfg.loops[..last].iter().map(|l| l.header));
        let Some((l, turns)) = turns else { break };
        turns.apply(f, &cfg, l);
        changed = true;
    }
    changed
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

fn walk(f: &Fun, cfg: &Cfg, l: u32) -> Option<Turns> {
    let header = cfg.loops[l as usize].header;
    let mut from = None;
    for &p in cfg.preds[header as usize].iter().filter(|p| !cfg.in_loop(**p, l)) {
        let k = f.blocks[p as usize].term.edges().position(|e| e.to == header)?;
        if from.replace((p, k)).is_some() {
            return None;
        }
    }
    let from = from?;
    let mut to = f.blocks[from.0 as usize].term.edges().nth(from.1)?.clone();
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
            i.ops_mut(|o| *o = get(&t.now, *o));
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
        term.ops_mut(|o| *o = get(&t.now, *o));
        to = match term {
            Term::Jmp(e) => e,
            Term::Br { cond, t, f } => {
                if cond.known()? { t } else { f }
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
        Inst::Select { cond, t, f, .. } => if cond.known()? { t } else { f },
        _ => return None,
    })
}

impl Turns {
    fn apply(self, f: &mut Fun, cfg: &Cfg, l: u32) {
        for v in self.fresh {
            f.fresh_like(v);
        }
        // What is outside the loop and uses a value of it comes after the way out.
        for (b, block) in f.blocks.iter_mut().enumerate().filter(|(b, _)| !cfg.in_loop(*b as B, l)) {
            let all = cfg.index[b] != NONE;
            let outside = |o: &mut Op| *o = get(&self.now, *o);
            if all {
                block.insts.iter_mut().for_each(|i| i.ops_mut(outside));
                block.term.ops_mut(outside);
            }
        }
        let header = cfg.loops[l as usize].header;
        let rare = f.blocks[header as usize].rare;
        let new = f.add_block(Vec::new(), self.insts, Term::Jmp(self.to));
        f.blocks[new as usize].rare = rare;
        let edge = f.blocks[self.from.0 as usize].term.edges_mut().nth(self.from.1).expect("the edge into the loop");
        *edge = Edge { to: new, args: Vec::new() };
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
