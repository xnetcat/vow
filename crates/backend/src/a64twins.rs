//! Branches between two sides that do the same with different values (`docs/internals/arm64.md`).
//!
//! `if a < b { x[i] = a; go on with l } else { x[i] = b; go on with r }` needs no branch: one
//! side is enough when conditional moves tell it the values. Nothing runs that would not have
//! run before: of the two sides one always did, and it is the one that is left, with the values
//! of the side that the condition chooses.

use crate::layout::Class;
use crate::mir::{Block, Cfg, Edge, Fun, Inst, Op, Term, B, V};

/// The most values that one condition may choose, each with a conditional move.
const MOST_VALUES: usize = 4;
/// The most blocks of a side.
const MOST_BLOCKS: usize = 8;

/// Joins such sides; returns whether there were any. The blocks that are left over have no
/// way to them.
pub(crate) fn run(f: &mut Fun) -> bool {
    let cfg = Cfg::new(f);
    let mut changed = false;
    // Inner branches first: what they leave may be alike where they were not.
    for &b in cfg.rpo.iter().rev() {
        while let Term::Br { cond, t, f: e } = &f.blocks[b as usize].term {
            let cond = *cond;
            if t.to == e.to {
                break;
            }
            let mut twins = Twins { f, cfg: &cfg, same: Vec::new(), values: Vec::new(), blocks: Vec::new() };
            if !twins.edge(&mut t.clone(), e) {
                break;
            }
            let (values, mut blocks) = (twins.values, twins.blocks);
            for (first, second) in values {
                let dst = f.fresh();
                f.blocks[b as usize].insts.push(Inst::Select { dst, cond, t: Op::V(first), f: Op::V(second) });
            }
            for (_, second, _) in &blocks {
                clear(f, *second);
            }
            let (first, _, root) = blocks.swap_remove(0);
            clear(f, first);
            for (first, _, block) in blocks {
                f.blocks[first as usize] = block;
            }
            let block = &mut f.blocks[b as usize];
            block.insts.extend(root.insts);
            block.term = root.term;
            changed = true;
        }
    }
    changed
}

fn clear(f: &mut Fun, b: B) {
    let block = &mut f.blocks[b as usize];
    block.insts.clear();
    block.term = Term::Exit(Op::I(0));
}

struct Twins<'a> {
    f: &'a Fun,
    /// From before the first change: a block may have fewer ways to it by now, never more.
    cfg: &'a Cfg,
    /// What the second side computes, and what the first does in its place.
    same: Vec<(V, V)>,
    /// The values that differ, from outside the sides. Number `i` becomes the vreg `f.nv + i`.
    values: Vec<(V, V)>,
    /// Pairs of blocks, with what the first of them becomes. The sides begin with pair 0.
    blocks: Vec<(B, B, Block)>,
}

impl Twins<'_> {
    /// Whether the two edges do the same. `a` becomes the edge that takes the place of both.
    fn edge(&mut self, a: &mut Edge, b: &Edge) -> bool {
        if a.to == b.to {
            return a.args.len() == b.args.len() && a.args.iter_mut().zip(&b.args).all(|(a, b)| self.op(a, *b));
        }
        let alone = |e: &Edge| e.args.is_empty() && self.cfg.preds[e.to as usize].len() == 1;
        alone(a) && alone(b) && self.block(a.to, b.to)
    }

    fn block(&mut self, a: B, b: B) -> bool {
        let (mut x, y) = (self.f.blocks[a as usize].clone(), &self.f.blocks[b as usize]);
        if self.blocks.len() == MOST_BLOCKS || x.insts.len() != y.insts.len() || x.rare != y.rare {
            return false;
        }
        let at = self.blocks.len();
        self.blocks.push((a, b, x.clone()));
        if !x.insts.iter_mut().zip(&y.insts).all(|(x, y)| self.inst(x, y)) {
            return false;
        }
        let same = match (&mut x.term, &y.term) {
            (Term::Jmp(x), Term::Jmp(y)) => self.edge(x, y),
            (Term::Br { cond: c, t, f }, Term::Br { cond: d, t: u, f: g }) => {
                let same = (c.test, c.cc) == (d.test, d.cc) && self.op(&mut c.a, d.a) && self.op(&mut c.b, d.b);
                same && self.edge(t, u) && self.edge(f, g)
            }
            (Term::Ret(x), Term::Ret(y)) => x.len() == y.len() && x.iter_mut().zip(y).all(|(x, y)| self.op(x, *y)),
            _ => false,
        };
        self.blocks[at].2 = x;
        same
    }

    fn inst(&mut self, a: &mut Inst, b: &Inst) -> bool {
        // Without the names of values, and with them in the order of `ops_mut`.
        let split = |i: &Inst| {
            let (mut shape, mut ops, mut defs) = (i.clone(), Vec::new(), Vec::new());
            shape.ops_mut(|o| {
                ops.push(*o);
                if let Op::V(v) = o {
                    *v = 0;
                }
            });
            shape.defs_mut(|v| defs.push(std::mem::take(v)));
            (shape, ops, defs)
        };
        let ((x, _, made), (y, ops, others)) = (split(a), split(b));
        if x != y || made.iter().zip(&others).any(|(x, y)| self.f.class(*x) != self.f.class(*y)) {
            return false;
        }
        let (mut same, mut ops) = (true, ops.into_iter());
        a.ops_mut(|o| same &= ops.next().is_some_and(|other| self.op(o, other)));
        self.same.extend(others.into_iter().zip(made));
        same
    }

    fn op(&mut self, a: &mut Op, b: Op) -> bool {
        if let Some((_, first)) = self.same.iter().find(|(second, _)| b == Op::V(*second)) {
            return *a == Op::V(*first);
        }
        if *a == b {
            return true;
        }
        let (Op::V(x), Op::V(y)) = (*a, b) else { return false };
        // `csel` chooses between two integers, and there is nothing like it for a vector.
        let integers = self.f.class(x) == Class::Int && self.f.class(y) == Class::Int;
        if !integers || self.same.iter().any(|(_, first)| *first == x) {
            return false;
        }
        let i = self.values.iter().position(|v| *v == (x, y)).unwrap_or(self.values.len());
        if i == MOST_VALUES {
            return false;
        }
        if i == self.values.len() {
            self.values.push((x, y));
        }
        *a = Op::V(self.f.nv + i as V);
        true
    }
}

#[cfg(test)]
#[path = "a64twins/tests.rs"]
mod tests;
