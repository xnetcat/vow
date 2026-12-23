//! The first turns of a loop with a second exit.
//!
//! The limit of a search says little about how many turns there will be: what it looks for is
//! often close, as the next space of a text is, and the vector loop with all that comes in
//! front of it is slower than a few turns. So the first turns are done by copies of the scalar
//! loop, and only a search that is still going on then becomes one of vectors:
//!
//! ```text
//! two turns --either exit--> as before
//!   |
//! limit - counter >= (TURNS + least) * step ? --no--+
//!   |                                               |
//! TURNS turns --second exit--> as before            |
//!   |                                               |
//! arrays apart, .. the vector loop                  |
//!   |                                               |
//! the scalar loop <---------------------------------+
//! ```
//!
//! A search that ends in one of its first two turns, as most do that skip what is seldom there,
//! costs what it did before, and one whose limit is near costs one test more. (With one turn in
//! front of the test a JSON parser, which skips a space at most places, took 4% more
//! instructions than without vectors; with two it takes 1% less.)

use super::graph::{Count, Linear, Sym};
use super::Front;
use crate::mir::{BinOp, Cc, Cfg, Cond, Edge, Fun, Inst, Map, Op, Term, B, V};
use crate::mopt::{repair, Redefined};

/// How many turns come before the test of what is left.
const AHEAD: usize = 2;

/// How many turns are done behind them before a search may become one of vectors.
pub(super) const TURNS: i64 = 16;

/// How to know that there are many turns left.
pub(super) struct First {
    pub(super) count: Count,
    /// The turns that the vector loop needs.
    pub(super) least: i64,
    /// The instructions of the loop that make the limit and the first value of the counter from
    /// what is there before the loop.
    pub(super) insts: Vec<Inst>,
    /// Whether the limit may be another one in the next turn, because the loop writes.
    pub(super) moving: bool,
}

impl First {
    /// Puts the copies of loop `l` in front of block `next`, which has the parameters of the
    /// loop's header. Once all entries into the loop lead to the new block, [`Copies::finish`]
    /// makes the values right that are used behind the loop.
    pub(super) fn apply(self, f: &mut Fun, cfg: &Cfg, l: u32, next: B) -> Copies {
        let lp = &cfg.loops[l as usize];
        let h = lp.header;
        let ahead: Vec<Copy> = (0..AHEAD).map(|_| Copy::new(f, &lp.blocks)).collect();
        let some = Copy::new(f, &lp.blocks);

        // The test. A turn was done in front of it, so that the counter is behind the limit by
        // less than a step: the difference is only wrong if it is 2^63 or more, and negative then.
        let fresh_params = |f: &mut Fun| -> Vec<V> {
            f.blocks[h as usize].params.clone().into_iter().map(|p| f.fresh_like(p)).collect()
        };
        let params = fresh_params(f);
        let ops = |params: &[V]| -> Vec<Op> { params.iter().map(|p| Op::V(*p)).collect() };
        let Count { cc, start, step, limit, swapped } = self.count;
        let mut fresh: Map<V, V> = Map::default();
        let mut insts = self.insts;
        for i in &mut insts {
            i.ops_mut(|o| rename(o, &fresh));
            i.defs_mut(|v| *v = *fresh.entry(*v).or_insert_with(|| f.fresh_like(*v)));
        }
        let mut limit = limit;
        rename(&mut limit, &fresh);
        let mut front = Front { blocks: Vec::new(), insts, nv: f.nv, floats: Vec::new() };
        // The counter, given the parameters, and so much more.
        let counter = |front: &mut Front, params: &[V], more: i64| {
            let mut sum = Linear { terms: Vec::new(), c: start.c.wrapping_add(more) };
            for (s, k) in &start.terms {
                let v = match s {
                    Sym::Inv(v) => fresh.get(v).copied().unwrap_or(*v),
                    Sym::Param(p) => params[*p as usize],
                };
                sum.add(Sym::Inv(v), *k);
            }
            front.sum(&sum.terms, sum.c)
        };
        let x = counter(&mut front, &params, 0);
        let left = if step > 0 { front.bin(BinOp::Sub, limit, x) } else { front.bin(BinOp::Sub, x, limit) };
        let many = Cond::cmp(Cc::Ge, left, Op::I((TURNS + self.least).saturating_mul(step.abs())));
        let test = std::mem::take(&mut front.insts);
        let closed = matches!(cc, Cc::Le | Cc::Ge) && !self.moving;
        let bound = counter(&mut front, &params, step.wrapping_mul(TURNS - i64::from(closed)));
        let header = some.block(h).expect("the header is in its loop");
        f.nv = front.nv;
        let go = f.add_block(vec![], front.insts, Term::Jmp(Edge { to: header, args: ops(&params) }));
        let none = Edge { to: h, args: ops(&params) };
        let ask = f.add_block(params, test, Term::Br { cond: many, t: Edge { to: go, args: vec![] }, f: none });

        f.blocks[go as usize].rare = true;
        some.blocks().for_each(|b| f.blocks[b as usize].rare = true);

        // One turn after another, and then the test.
        let headers: Vec<B> = ahead.iter().map(|c| c.block(h).expect("the header is in its loop")).collect();
        for (k, copy) in ahead.iter().enumerate() {
            copy.lead(f, headers[k], headers.get(k + 1).copied().unwrap_or(ask));
        }

        // The last copy ends at the bound, and then the vector loop has its turn.
        if self.moving {
            let params = fresh_params(f);
            let mut front = Front { blocks: Vec::new(), insts: Vec::new(), nv: f.nv, floats: Vec::new() };
            // Only the counter's parameters change; what else it is made of is as it was.
            let x = counter(&mut front, &params, 0);
            f.nv = front.nv;
            let (on, out) = (Edge { to: header, args: ops(&params) }, Edge { to: next, args: ops(&params) });
            let latch = f.add_block(params, front.insts, Term::Br { cond: Cond::cmp(Cc::Ne, x, bound), t: on, f: out });
            f.blocks[latch as usize].rare = true;
            some.lead(f, header, latch);
        } else {
            let own = ops(&f.blocks[header as usize].params);
            let Term::Br { cond, t, f: e } = &mut f.blocks[header as usize].term else { unreachable!("the header tests the counter") };
            *(if swapped { &mut cond.a } else { &mut cond.b }) = bound;
            let out = if some.blocks().contains(&t.to) { e } else { t };
            *out = Edge { to: next, args: own };
        }

        // What is used behind the loop comes from one of the three.
        let mut used: Map<V, ()> = Map::default();
        for (b, block) in f.blocks.iter().enumerate() {
            let b = b as B;
            if !lp.blocks.contains(&b) && !ahead.iter().chain([&some]).any(|c| c.blocks().contains(&b)) {
                let mut note = |v: V| {
                    used.insert(v, ());
                };
                block.insts.iter().for_each(|i| i.uses(&mut note));
                block.term.uses(&mut note);
            }
        }
        let mut values: Vec<Redefined> = Vec::new();
        for b in &lp.blocks {
            defined(f, *b, |v| {
                if used.contains_key(&v) {
                    let other = |c: &Copy| (c.block(*b).expect("in the loop"), Op::V(c.names[&v]));
                    values.push((v, *b, ahead.iter().chain([&some]).map(other).collect()));
                }
            });
        }
        let enter = headers[0];
        Copies { enter, headers: headers.into_iter().chain([header]).collect(), values }
    }
}

/// The copies of a loop.
pub(super) struct Copies {
    /// The block to enter, with the parameters of the loop's header.
    pub(super) enter: B,
    headers: Vec<B>,
    values: Vec<Redefined>,
}

impl Copies {
    /// Returns the headers of the copies.
    pub(super) fn finish(self, f: &mut Fun) -> Vec<B> {
        repair(f, self.values);
        self.headers
    }
}

/// Calls `g` with the values that block `b` defines.
fn defined(f: &Fun, b: B, mut g: impl FnMut(V)) {
    let block = &f.blocks[b as usize];
    block.params.iter().for_each(|p| g(*p));
    block.insts.iter().for_each(|i| i.defs(&mut g));
}

/// A copy of some blocks, in which all that they define has another name.
struct Copy<'a> {
    of: &'a [B],
    first: B,
    names: Map<V, V>,
}

impl<'a> Copy<'a> {
    fn new(f: &mut Fun, of: &'a [B]) -> Copy<'a> {
        let mut all = Vec::new();
        of.iter().for_each(|b| defined(f, *b, |v| all.push(v)));
        let copy = Copy { of, first: f.blocks.len() as B, names: all.into_iter().map(|v| (v, f.fresh_like(v))).collect() };
        for b in of {
            let mut block = f.blocks[*b as usize].clone();
            block.params.iter_mut().for_each(|p| *p = copy.names[p]);
            block.insts.iter_mut().for_each(|i| {
                i.defs_mut(|v| *v = copy.names[v]);
                i.ops_mut(|o| rename(o, &copy.names));
            });
            block.term.ops_mut(|o| rename(o, &copy.names));
            block.term.edges_mut().for_each(|e| e.to = copy.block(e.to).unwrap_or(e.to));
            f.blocks.push(block);
        }
        copy
    }

    /// The copy of `b`, if there is one.
    fn block(&self, b: B) -> Option<B> {
        self.of.iter().position(|x| *x == b).map(|k| self.first + k as B)
    }

    fn blocks(&self) -> std::ops::Range<B> {
        self.first..self.first + self.of.len() as B
    }

    /// Lets the edges of the copy that lead to `from` lead to `to`.
    fn lead(&self, f: &mut Fun, from: B, to: B) {
        for b in self.blocks() {
            f.blocks[b as usize].term.edges_mut().filter(|e| e.to == from).for_each(|e| e.to = to);
        }
    }
}

fn rename(o: &mut Op, names: &Map<V, V>) {
    if let Op::V(v) = o {
        *v = names.get(v).copied().unwrap_or(*v);
    }
}
