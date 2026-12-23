//! How often the blocks of a function run, estimated from its shape: what the register
//! allocator weighs its decisions with. A wrong estimate costs time, never correctness.

use crate::mir::{Block, Cfg, Fun, Inst, RtFn, Term, B, NONE};
use crate::x86opt::unlikely;

/// How often the entry runs. Large, so that blocks behind several rare branches can be told
/// apart.
const ENTRY: f64 = 4096.0;
/// How often a loop runs for each time it is entered.
const TURNS: f64 = 8.0;
/// Loops nested deeper than this count as if they ran once.
const MAX_DEPTH: u32 = 7;
/// How often a branch goes a rare way for each time it goes another one.
const RARE: f64 = 1.0 / 8.0;
/// The same for making room in a container: the loops there run many times.
const ROOM: f64 = 1.0 / 64.0;

/// Whether `b` may ask the system for memory. `asks` says it for the functions that come
/// before this one, which are those it calls, but for some that call each other.
pub(crate) fn asks(b: &Block, asks: &[bool]) -> bool {
    let calls = |i: &Inst| match i {
        Inst::Call { func, .. } => asks[*func as usize],
        i => matches!(i, Inst::Rt { f: RtFn::Grow, .. }),
    };
    b.insts.iter().any(calls) || matches!(b.term, Term::Tail { func, .. } if asks[func as usize])
}

/// How often each block runs for `ENTRY` runs of the function, 1 at least: what flows into a
/// block is divided among the ways out of it, and what flows into a loop leaves it.
pub(crate) fn frequencies(f: &Fun, cfg: &Cfg, asks: &[bool]) -> Vec<u64> {
    let mut flow = Flow { f, cfg, below: below(f, cfg, asks), freq: vec![0.0; f.blocks.len()], leave: vec![1.0; cfg.loops.len()] };
    // Inner loops first: what they pass on counts for the loops around them.
    for l in (0..cfg.loops.len()).rev() {
        let left = flow.pass(&cfg.loops[l].blocks, l as u32);
        flow.leave[l] = if left > 0.0 { 1.0 / left } else { 1.0 };
    }
    flow.pass(&cfg.rpo, NONE);
    // Blocks that end the program run at most once.
    flow.freq.iter().zip(&f.blocks).map(|(w, b)| if ends(&b.term) { 1 } else { ((w * ENTRY) as u64).max(1) }).collect()
}

fn ends(t: &Term) -> bool {
    matches!(t, Term::Exit(_))
}

struct Flow<'a> {
    f: &'a Fun,
    cfg: &'a Cfg,
    /// See [`below`].
    below: Vec<(u32, u32)>,
    freq: Vec<f64>,
    /// For each loop, what has to be multiplied to the flow over the edges that leave it, so
    /// that it leaves as often as it is entered.
    leave: Vec<f64>,
}

impl Flow<'_> {
    /// Computes how often `blocks`, those of loop `l` or all, run for each time the first one
    /// is entered. Returns how often the loop is left by that, before correction.
    fn pass(&mut self, blocks: &[B], l: u32) -> f64 {
        blocks.iter().for_each(|b| self.freq[*b as usize] = 0.0);
        self.freq[blocks[0] as usize] = 1.0;
        let mut left = 0.0;
        for &b in blocks {
            let inner = self.cfg.loop_of[b as usize];
            if inner != NONE && self.cfg.loops[inner as usize].header == b && self.cfg.depth[b as usize] <= MAX_DEPTH {
                self.freq[b as usize] *= TURNS;
            }
            let weights = self.weights(b);
            let sum: f64 = weights.iter().map(|w| w.1).sum();
            for (to, w) in weights {
                let mut flow = if sum > 0.0 { self.freq[b as usize] * w / sum } else { 0.0 };
                let mut m = inner;
                while m != l && !self.cfg.in_loop(to, m) {
                    flow *= self.leave[m as usize];
                    m = self.cfg.loops[m as usize].parent;
                }
                if l != NONE && !self.cfg.in_loop(to, l) {
                    left += flow;
                } else if self.cfg.index[to as usize] > self.cfg.index[b as usize] {
                    // The edges back to a header are what `TURNS` stands for.
                    self.freq[to as usize] += flow;
                }
            }
        }
        left
    }

    /// The blocks after `b` and how likely each is, relative to the others.
    fn weights(&self, b: B) -> Vec<(B, f64)> {
        let term = &self.f.blocks[b as usize].term;
        let l = self.cfg.loop_of[b as usize];
        let depth = self.cfg.depth[b as usize];
        let rare = unlikely(term);
        let next: Vec<B> = term.edges().map(|e| e.to).collect();
        let leaves = |to: B| l != NONE && !self.cfg.in_loop(to, l);
        // Memory and then a loop: this is what making room looks like, in a container that is
        // full, and it happens less often than the container is used. Not what comes after
        // both ways.
        let copies = |to: B| {
            let (loops, grows) = self.below[to as usize];
            let after = |p: B| self.cfg.dominates(to, p) || next.iter().any(|n| *n != to && self.cfg.dominates(*n, p));
            loops > depth && grows <= depth && !self.cfg.preds[to as usize].iter().any(|p| *p != b && after(*p))
        };
        let (stay, plain) = (next.iter().any(|t| !leaves(*t)), next.iter().any(|t| !copies(*t)));
        // A test in front of a loop asks whether there is anything to do.
        let header = |b: B| self.cfg.loop_of[b as usize] != NONE && self.cfg.loops[self.cfg.loop_of[b as usize] as usize].header == b;
        let enters = |to: B| {
            let first = match &self.f.blocks[to as usize].term {
                Term::Jmp(e) if !header(to) => e.to,
                _ => to,
            };
            self.cfg.depth[first as usize] > depth && header(first)
        };
        let work = next.iter().any(|t| enters(*t) && !(plain && copies(*t)));
        let weight = |(i, &to): (usize, &B)| {
            let ends = if ends(&self.f.blocks[to as usize].term) { 0.0 } else { 1.0 };
            let leaves = if stay && leaves(to) { 1.0 / TURNS } else { 1.0 };
            let rare = if rare == Some(i) { RARE } else { 1.0 };
            let room = if plain && copies(to) { ROOM } else { 1.0 };
            let skips = if work && !enters(to) { 1.0 / TURNS } else { 1.0 };
            (to, ends * leaves * rare * room * skips)
        };
        next.iter().enumerate().map(weight).collect()
    }
}

/// For each block, how deep the loops are that run only after it, and how deep in loops
/// memory is asked for there, `NONE` if nowhere.
fn below(f: &Fun, cfg: &Cfg, asks: &[bool]) -> Vec<(u32, u32)> {
    let grows = |b: usize| self::asks(&f.blocks[b], asks);
    let mut below: Vec<(u32, u32)> = cfg.depth.iter().enumerate().map(|(b, d)| (*d, if grows(b) { *d } else { NONE })).collect();
    for &b in cfg.rpo[1..].iter().rev() {
        let (loops, grows) = below[b as usize];
        let d = &mut below[cfg.idom[b as usize] as usize];
        *d = (d.0.max(loops), d.1.min(grows));
    }
    below
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{Cc, Cond, Edge, Op};

    fn to(b: B) -> Edge {
        Edge { to: b, args: Vec::new() }
    }

    fn jump(b: B) -> Term {
        Term::Jmp(to(b))
    }

    /// Branches on `a cc b`, both numbers known to nobody.
    fn branch(cc: Cc, b: i64, t: B, f: B) -> Term {
        Term::Br { cond: Cond::cmp(cc, Op::V(0), Op::I(b)), t: to(t), f: to(f) }
    }

    fn ret() -> Term {
        Term::Ret(Vec::new())
    }

    /// The frequencies of a function with one parameter and blocks that end like this.
    /// `call`: the block that calls function 0, which asks for memory.
    fn of(terms: Vec<Term>, call: Option<usize>) -> Vec<u64> {
        let mut f = Fun::default();
        f.nv = 1;
        f.params = vec![0];
        for (b, term) in terms.into_iter().enumerate() {
            let calls = if call == Some(b) { vec![Inst::Call { func: 0, args: Vec::new(), rets: Vec::new() }] } else { Vec::new() };
            f.add_block(Vec::new(), calls, term);
        }
        let freq = frequencies(&f, &Cfg::new(&f), &[true]);
        assert_eq!(freq[0], ENTRY as u64);
        assert!(freq.iter().all(|w| *w > 0));
        freq
    }

    #[test]
    fn what_flows_in_flows_out() {
        // Two ways that meet again, as often as they parted.
        assert_eq!(of(vec![branch(Cc::L, 7, 1, 2), jump(3), jump(3), ret()], None), [4096, 2048, 2048, 4096]);
        // A character is another one most of the time.
        let freq = of(vec![branch(Cc::E, 65, 1, 2), jump(3), jump(3), ret()], None);
        assert!(freq[1] * 7 < freq[2] && freq[3].abs_diff(4096) <= 1, "{freq:?}");
        // The end of the program takes nothing away from the other way.
        assert_eq!(of(vec![branch(Cc::L, 7, 1, 2), Term::Exit(Op::I(1)), ret()], None), [4096, 1, 4096]);
    }

    #[test]
    fn loops_are_left_as_often_as_they_are_entered() {
        // One loop in another, each with its test at the top.
        let nest = vec![jump(1), branch(Cc::L, 7, 2, 5), jump(3), branch(Cc::L, 7, 4, 1), jump(3), ret()];
        let freq = of(nest, None);
        assert!(freq[1] == 8 * 4096 && freq[5].abs_diff(4096) <= 1, "{freq:?}");
        assert!(freq[3] > 7 * freq[2] && freq[3] < 9 * freq[2], "{freq:?}");
        // Very deep nests do not overflow, and stay above what is around them.
        let deep = 40;
        let mut terms = vec![jump(1)];
        terms.extend((1..=deep).map(|b| branch(Cc::L, 7, b + 1, if b == 1 { 2 * deep + 1 } else { 2 * deep + 2 - b })));
        terms.extend((1..=deep).map(|b| jump(deep + 1 - b)));
        terms.push(ret());
        let freq = of(terms, None);
        assert!(freq[deep as usize] >= 1 << 20, "{freq:?}");
    }

    #[test]
    fn making_room_is_rare() {
        // As in `push`: `if len < cap { .. } else { grow; copy in a loop }`, then the rest.
        let push = || vec![branch(Cc::L, 7, 4, 1), jump(2), branch(Cc::L, 7, 3, 4), jump(2), ret()];
        let freq = of(push(), Some(1));
        assert!(freq[1] * 32 < freq[0] && freq[4].abs_diff(4096) <= 1, "{freq:?}");
        // The same without asking for memory is any loop behind a test.
        let freq = of(push(), None);
        assert!(freq[1] * 4 > freq[0], "{freq:?}");
    }
}
