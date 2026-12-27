//! How often a loop has run so far, and what that says about the values it carries around.
//!
//! In `loop (i = 0, sum = 0) { if i < n { continue(i + 1, sum + a[i]) } .. }` the loop went round at
//! most `i` times, since `i` was 0 and grows by 1. With `a[i]` between 0 and 255 the sum is between 0
//! and `255 * i`, wherever the interval of `i` is known: a [`Link`] from the counter to the sum.
//! Without a counter nothing says that a sum that grows does not grow past the end of `i64`.
//!
//! What is added on the way round is computed without wrapping, in `i128`. The sum in the program
//! wraps, so it is only equal to the exact one modulo 2^64; but where the exact one lies in `i64`
//! they are the same, and only then the link says anything.

use super::{Range, Walk};
use crate::mir::{BinOp, Block, Edge, Fun, Inst, Map, Op, Term, B, V};

/// What the number of times a loop went round says about another value it carries.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Link {
    /// A parameter of the header that changes by at least `step` each time, upwards or downwards.
    counter: V,
    up: bool,
    step: i128,
    /// Its lowest value on the way in, or its highest if it goes down.
    start: i128,
    /// Another parameter of the same header, its interval on the way in, and that of what is added
    /// to it each time.
    pub(super) of: V,
    first: Range,
    added: (i128, i128),
}

impl Link {
    /// The interval of the parameter where that of the counter is `r`.
    pub(super) fn apply(&self, r: Range) -> Option<Range> {
        let far = if self.up { i128::from(r.hi) - self.start } else { self.start - i128::from(r.lo) };
        let (lo, hi) = plus(wide(self.first), times(self.added, far.max(0) / self.step)?)?;
        Some(Range { lo: lo.try_into().ok()?, hi: hi.try_into().ok()? })
    }
}

fn wide(r: Range) -> (i128, i128) {
    (r.lo.into(), r.hi.into())
}

/// What is added in at most `n` rounds.
fn times(added: (i128, i128), n: i128) -> Option<(i128, i128)> {
    Some((added.0.min(0).checked_mul(n)?, added.1.max(0).checked_mul(n)?))
}

fn plus(a: (i128, i128), b: (i128, i128)) -> Option<(i128, i128)> {
    Some((a.0.checked_add(b.0)?, a.1.checked_add(b.1)?))
}

/// What a walk with the final intervals finds.
#[derive(Default)]
pub(super) struct Seen {
    /// The operands of the sums and differences.
    operands: Map<V, (Range, Range)>,
    /// For the parameters of the headers: what comes in from outside, and their interval at the end
    /// of the blocks that lead back.
    pub(super) first: Map<V, Range>,
    last: Map<V, Range>,
    /// The operands of the tests that sums fit, by their place.
    pub(super) tests: Map<(B, u32), (Range, Range)>,
}

pub(super) struct Finder<'a> {
    f: &'a Fun,
    pub(super) seen: Seen,
    /// The block of each value, and its place there: the instruction, or [`PARAM`] and the number of
    /// the parameter.
    def: Vec<(B, u32)>,
    /// For the parameters of loops that are done: what the whole loop adds at most.
    whole: Map<V, Option<(i128, i128)>>,
}

const PARAM: u32 = 1 << 31;
const NONE: B = B::MAX;

/// What [`Finder::added`] starts with.
fn from(p: V) -> Map<V, Option<(i128, i128)>> {
    let mut known = Map::default();
    known.insert(p, Some((0, 0)));
    known
}

/// The links of all loops of the function of `w`, which has walked over it.
pub(super) fn find(w: &mut Walk) -> Vec<Link> {
    let cfg = w.cfg;
    if cfg.loops.is_empty() {
        return Vec::new();
    }
    let mut finder = Finder::new(w);
    let mut links = Vec::new();
    // The loops inside first.
    for (l, header) in cfg.loops.iter().enumerate().rev().map(|(l, x)| (l as u32, x.header)) {
        finder.carried(w, l, header, &mut links);
    }
    links
}

/// Goes over the function once more, with the intervals of the parameters that were found.
fn look(w: &mut Walk) -> Seen {
    let (f, cfg) = (w.f, w.cfg);
    let mut seen = Seen::default();
    let children = cfg.children(f.blocks.len());
    let mut stack: Vec<(B, Option<usize>)> = vec![(0, None)];
    while let Some((b, left)) = stack.pop() {
        if let Some(mark) = left {
            w.close(mark);
            continue;
        }
        if !w.reached[b as usize] {
            continue;
        }
        let mark = w.open(b);
        stack.push((b, Some(mark)));
        for (k, i) in (0..).zip(&f.blocks[b as usize].insts) {
            if let Inst::Fits { a, b: c, .. } = i {
                seen.tests.insert((b, k), (w.at(*a), w.at(*c)));
            }
            if let Inst::Bin { op: BinOp::Add | BinOp::Sub, dst, a, b } = i {
                seen.operands.insert(*dst, (w.at(*a), w.at(*b)));
            }
            w.step(i);
        }
        let mut edge = |w: &Walk, e: &Edge| {
            if !cfg.loops.iter().any(|l| l.header == e.to) {
                return;
            }
            // An edge from a block that the header dominates leads back.
            let back = cfg.dominates(e.to, b);
            for (p, a) in f.blocks[e.to as usize].params.iter().zip(&e.args) {
                let (to, r) = if back { (&mut seen.last, w.at(Op::V(*p))) } else { (&mut seen.first, w.at(*a)) };
                to.entry(*p).and_modify(|x| *x = x.join(r)).or_insert(r);
            }
        };
        match &f.blocks[b as usize].term {
            Term::Br { cond, t, f } => {
                for (e, holds) in [(t, true), (f, false)] {
                    let mark = w.undo.len();
                    w.branched(b, *cond, holds);
                    edge(w, e);
                    w.restore(mark);
                }
            }
            t => t.edges().for_each(|e| edge(w, e)),
        }
        stack.extend(children[b as usize].iter().map(|c| (*c, None)));
    }
    seen
}

impl<'a> Finder<'a> {
    pub(super) fn new(w: &mut Walk<'a>) -> Finder<'a> {
        let (f, seen) = (w.f, look(w));
        let mut def = vec![(NONE, 0); f.nv as usize];
        for (b, block) in (0..).zip(&f.blocks) {
            (0..).zip(&block.params).for_each(|(k, p)| def[*p as usize] = (b, PARAM + k));
            (0..).zip(&block.insts).for_each(|(k, i)| i.defs(|v| def[v as usize] = (b, k)));
        }
        Finder { f, seen, def, whole: Map::default() }
    }

    /// The least and the most that each parameter of the header changes by in a round of loop `l`, `None` if the next value is not
    /// computed from the one before.
    pub(super) fn changes(&self, w: &Walk, l: u32, header: B) -> Vec<Option<(i128, i128)>> {
        let (f, params) = (self.f, &self.f.blocks[header as usize].params);
        let backs: Vec<B> =
            w.cfg.preds[header as usize].iter().copied().filter(|p| w.cfg.dominates(header, *p) && w.reached[*p as usize]).collect();
        let change = |k: usize| {
            let ways = backs.iter().flat_map(|b| f.blocks[*b as usize].term.edges()).filter(|e| e.to == header);
            self.join(w, (l, header), ways.map(|e| e.args[k]), &mut from(params[k]))
        };
        (0..params.len()).map(change).collect()
    }

    /// The least and the most that `o` is above the parameter `p` of the header in the same round.
    pub(super) fn above(&self, w: &Walk, at: (u32, B), o: Op, p: V) -> Option<(i128, i128)> {
        self.added(w, at, o, &mut from(p))
    }

    /// Whether `v` is defined in front of loop `l`.
    pub(super) fn outside(&self, w: &Walk, l: u32, v: V) -> bool {
        let b = self.def[v as usize].0;
        b == NONE || !w.cfg.in_loop(b, l)
    }

    /// Finds the counters of loop `l`, and what they say about its other parameters.
    fn carried(&mut self, w: &Walk, l: u32, header: B, links: &mut Vec<Link>) {
        let f = self.f;
        let params = &f.blocks[header as usize].params;
        let added = self.changes(w, l, header);
        let mut rounds: Option<i128> = None;
        for (k, d) in added.iter().enumerate() {
            let (Some((lo, hi)), i) = (*d, params[k]) else { continue };
            let (Some(first), Some(last)) = (self.seen.first.get(&i).copied(), self.seen.last.get(&i).copied()) else { continue };
            // It must not wrap round on the way. What loops inside add can be near the ends of `i128`.
            let Some((least, most)) = plus(wide(last), (lo, hi)) else { continue };
            let (up, step, start, far) = if lo > 0 && most <= i64::MAX.into() {
                (true, lo, i128::from(first.lo), i128::from(last.hi) - i128::from(first.lo))
            } else if hi < 0 && least >= i64::MIN.into() {
                (false, -hi, i128::from(first.hi), i128::from(first.hi) - i128::from(last.lo))
            } else {
                continue;
            };
            let n = far.max(0) / step + 1;
            rounds = Some(rounds.map_or(n, |r| r.min(n)));
            for (of, added) in params.iter().zip(&added).filter(|(p, _)| **p != i) {
                if let (Some(added), Some(first)) = (*added, self.seen.first.get(of).copied()) {
                    links.push(Link { counter: i, up, step, start, of: *of, first, added });
                }
            }
        }
        for (p, d) in params.iter().zip(added) {
            let whole = d.and_then(|d| if d == (0, 0) { Some(d) } else { times(d, rounds?) });
            self.whole.insert(*p, whole);
        }
    }

    fn join(
        &self,
        w: &Walk,
        at: (u32, B),
        ways: impl Iterator<Item = Op>,
        known: &mut Map<V, Option<(i128, i128)>>,
    ) -> Option<(i128, i128)> {
        let mut all: Option<(i128, i128)> = None;
        for o in ways {
            let d = self.added(w, at, o, known)?;
            all = Some(all.map_or(d, |a| (a.0.min(d.0), a.1.max(d.1))));
        }
        all
    }

    /// The least and the most that `o` is above the parameter that `known` starts with, in the same
    /// round of loop `l`; `None` if it is not computed from it.
    fn added(&self, w: &Walk, (l, header): (u32, B), o: Op, known: &mut Map<V, Option<(i128, i128)>>) -> Option<(i128, i128)> {
        let Op::V(v) = o else { return None };
        if let Some(d) = known.get(&v) {
            return *d;
        }
        let (b, at) = self.def[v as usize];
        if b == NONE || !w.cfg.in_loop(b, l) || known.len() >= 1000 {
            return None;
        }
        // For a value that leads to itself.
        known.insert(v, None);
        let block: &Block = &self.f.blocks[b as usize];
        let d = if at >= PARAM {
            let k = (at - PARAM) as usize;
            // Another parameter of this header is something else.
            if b == header {
                return None;
            }
            let inner = w.cfg.loops.iter().any(|x| x.header == b);
            let preds = w.cfg.preds[b as usize].iter().filter(|p| w.reached[**p as usize] && !(inner && w.cfg.dominates(b, **p)));
            let ways = preds.flat_map(|p| self.f.blocks[*p as usize].term.edges()).filter(|e| e.to == b);
            let d = self.join(w, (l, header), ways.map(|e| e.args[k]), known)?;
            if inner {
                plus(d, (*self.whole.get(&v)?)?)?
            } else {
                d
            }
        } else {
            match &block.insts[at as usize] {
                Inst::Copy { src, .. } => self.added(w, (l, header), *src, known)?,
                Inst::Select { t, f, .. } => self.join(w, (l, header), [*t, *f].into_iter(), known)?,
                Inst::Bin { op: op @ (BinOp::Add | BinOp::Sub), a, b, .. } => {
                    let (x, y) = *self.seen.operands.get(&v)?;
                    let sub = *op == BinOp::Sub;
                    if let Some(d) = self.added(w, (l, header), *a, known) {
                        let (lo, hi) = wide(y);
                        plus(d, if sub { (-hi, -lo) } else { (lo, hi) })?
                    } else if sub {
                        return None;
                    } else {
                        plus(self.added(w, (l, header), *b, known)?, wide(x))?
                    }
                }
                _ => return None,
            }
        };
        known.insert(v, Some(d));
        Some(d)
    }
}

impl Walk<'_> {
    /// Takes in what the interval of `v` says about the other parameters of its loop.
    pub(super) fn linked(&mut self, v: V) {
        let Some((from, to)) = self.counters.get(&v).copied() else { return };
        for l in from..to {
            let link = self.links[l];
            if let Some(r) = link.apply(self.now[v as usize]) {
                self.undo.push((link.of, self.now[link.of as usize]));
                self.now[link.of as usize] = self.now[link.of as usize].within(r.lo, r.hi);
            }
        }
    }

    /// Walks again with `links`.
    pub(super) fn with_links(self, mut links: Vec<Link>) -> Option<Self> {
        links.sort_by_key(|l| l.counter);
        let (f, cfg, memory, results) = (self.f, self.cfg, self.memory, self.results);
        Walk::linking(f, cfg, memory, &f.given.params, (results, false), links)
    }
}

/// Which of the sorted `links` start at each counter.
pub(super) fn counters(links: &[Link]) -> Map<V, (usize, usize)> {
    let mut at: Map<V, (usize, usize)> = Map::default();
    for (k, l) in links.iter().enumerate() {
        at.entry(l.counter).or_insert((k, k)).1 = k + 1;
    }
    at
}

#[cfg(test)]
mod tests {
    use super::*;

    /// 2^64 rounds that each add any `i64` add up to the ends of `i128`, and the value on the way in comes on top.
    #[test]
    fn what_is_added_can_reach_the_ends_of_i128() {
        const LOW: i128 = i64::MIN as i128;
        const HIGH: i128 = i64::MAX as i128;
        let all = Range { lo: i64::MIN, hi: i64::MAX };
        for added in [(LOW, 0), (0, HIGH + 1), (LOW, HIGH), (i128::MIN, 0), (0, i128::MAX), (i128::MIN, i128::MAX)] {
            for up in [true, false] {
                for x in [i64::MIN, -1, 0, i64::MAX] {
                    let start = if up { LOW } else { HIGH };
                    let link = Link { counter: 0, up, step: 1, start, of: 1, first: Range { lo: x, hi: x }, added };
                    assert!(link.apply(all).is_none(), "{added:?} {up} {x}");
                }
            }
        }
        for a in [i128::MIN, -1, 0, 1, i128::MAX] {
            let sum = plus(wide(all), (a, a));
            assert_eq!(sum.is_none(), a == i128::MIN || a == i128::MAX, "{a}");
        }
    }
}
