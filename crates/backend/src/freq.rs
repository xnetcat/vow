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
/// The most blocks that make room. Behind a branch with more of them is what a program does, and somewhere in it memory and
/// a loop: in `regex` that was the body of the loop around everything.
const MAX_ROOM: u32 = 128;
/// How often the turns of a loop, or some of them, are not for its kernel (`vector.rs`).
const REST: f64 = 1.0 / 32.0;
/// How often a branch goes to a block marked `rare` (`vector.rs`) from one that is not.
const SELDOM: f64 = 1.0 / 64.0;

/// What a function does about memory.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Asks {
    #[default]
    Never,
    /// It may ask the system for some.
    Maybe,
    /// It makes room, most of the times that it is called: it asks for memory, or may do so,
    /// and then there is a loop.
    Room,
}

/// What `b` does about memory. `asks` says it for the functions that come before this one,
/// which are those it calls, but for some that call each other.
fn asks(b: &Block, asks: &[Asks]) -> Asks {
    let calls = |i: &Inst| match i {
        Inst::Call { func, .. } => asks[*func as usize],
        Inst::Rt { f: RtFn::Grow, .. } => Asks::Maybe,
        _ => Asks::Never,
    };
    let last = if let Term::Tail { func, .. } = b.term { asks[func as usize] } else { Asks::Never };
    b.insts.iter().map(calls).fold(last, Asks::max)
}

/// What `f`, whose blocks run as often as `freq` says, does about memory.
pub(crate) fn of_function(f: &Fun, cfg: &Cfg, freq: &[u64], asks: &[Asks]) -> Asks {
    let all = &below(f, cfg, asks)[0];
    if all.first < all.last && freq[cfg.rpo[all.first as usize] as usize] >= ENTRY as u64 / 4 {
        return Asks::Room;
    }
    if cfg.rpo.iter().any(|b| self::asks(&f.blocks[*b as usize], asks) != Asks::Never) {
        Asks::Maybe
    } else {
        Asks::Never
    }
}

/// How often each block runs for `ENTRY` runs of the function, 1 at least: what flows into a
/// block is divided among the ways out of it, and what flows into a loop leaves it.
pub(crate) fn frequencies(f: &Fun, cfg: &Cfg, asks: &[Asks]) -> Vec<u64> {
    with_rooms(f, cfg, asks).0
}

/// The same, and which blocks only run to make room in a container. There are none in most functions, and then the list is empty.
pub(crate) fn with_rooms(f: &Fun, cfg: &Cfg, asks: &[Asks]) -> (Vec<u64>, Vec<bool>) {
    let kernel = |b: &Block| b.insts.iter().any(|i| matches!(i, Inst::Vector { .. }));
    let kernels = f.blocks.iter().map(kernel).collect();
    let mut flow = Flow {
        f,
        cfg,
        below: below(f, cfg, asks),
        kernels,
        freq: vec![0.0; f.blocks.len()],
        leave: vec![1.0; cfg.loops.len()],
        rooms: vec![false; f.blocks.len()],
    };
    // Inner loops first: what they pass on counts for the loops around them.
    for l in (0..cfg.loops.len()).rev() {
        let left = flow.pass(&cfg.loops[l].blocks, l as u32);
        flow.leave[l] = if left > 0.0 { 1.0 / left } else { 1.0 };
    }
    flow.pass(&cfg.rpo, NONE);
    let mut rooms = Vec::new();
    if flow.rooms.contains(&true) {
        rooms = std::mem::take(&mut flow.rooms);
        // And what only comes behind them.
        for b in &cfg.rpo[1..] {
            rooms[*b as usize] |= rooms[cfg.idom[*b as usize] as usize];
        }
    }
    // Blocks that end the program run at most once.
    let freq = flow.freq.iter().zip(&f.blocks).map(|(w, b)| if ends(&b.term) { 1 } else { ((w * ENTRY) as u64).max(1) });
    (freq.collect(), rooms)
}

fn ends(t: &Term) -> bool {
    matches!(t, Term::Exit(_))
}

/// Whether a loop starts at `b`.
fn is_header(cfg: &Cfg, b: B) -> bool {
    let l = cfg.loop_of[b as usize];
    l != NONE && cfg.loops[l as usize].header == b
}

struct Flow<'a> {
    f: &'a Fun,
    cfg: &'a Cfg,
    /// What comes after each block.
    below: Vec<Below>,
    /// Which blocks run the kernel of a loop.
    kernels: Vec<bool>,
    freq: Vec<f64>,
    /// For each loop, what has to be multiplied to the flow over the edges that leave it, so
    /// that it leaves as often as it is entered.
    leave: Vec<f64>,
    /// The blocks that begin to make room in a container.
    rooms: Vec<bool>,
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
            if is_header(self.cfg, b) && self.cfg.depth[b as usize] <= MAX_DEPTH {
                self.freq[b as usize] *= TURNS;
            }
            let (weights, room) = self.weights(b);
            if let Some(to) = room {
                self.rooms[to as usize] = true;
            }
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

    /// The blocks after `b` and how likely each is, relative to the others, and the one of them that makes room.
    fn weights(&self, b: B) -> (Vec<(B, f64)>, Option<B>) {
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
            let d = self.below[to as usize];
            let after = |p: B| self.cfg.dominates(to, p) || next.iter().any(|n| *n != to && self.cfg.dominates(*n, p));
            d.size <= MAX_ROOM
                && d.loops > depth
                && d.grows <= depth
                && d.first < d.last
                && !self.cfg.preds[to as usize].iter().any(|p| *p != b && after(*p))
        };
        let (stay, plain) = (next.iter().any(|t| !leaves(*t)), next.iter().any(|t| !copies(*t)));
        // A test in front of a loop asks whether there is anything to do.
        let enters = |to: B| {
            let first = match &self.f.blocks[to as usize].term {
                Term::Jmp(e) if !is_header(self.cfg, to) => e.to,
                _ => to,
            };
            self.cfg.depth[first as usize] > depth && is_header(self.cfg, first)
        };
        // A test in front of a kernel mostly finds that it can be used, and behind it the loop is what is
        // left of the turns: a few, or none.
        let kernel = |b: B| self.kernels[b as usize];
        let (rest, vectors) = (kernel(b), next.iter().any(|t| kernel(*t)));
        let work = !rest && !vectors && next.iter().any(|t| enters(*t) && !(plain && copies(*t)));
        let weight = |(i, &to): (usize, &B)| {
            let ends = if ends(&self.f.blocks[to as usize].term) { 0.0 } else { 1.0 };
            let leaves = if stay && leaves(to) { 1.0 / TURNS } else { 1.0 };
            let rare = if rare == Some(i) && !vectors { RARE } else { 1.0 };
            let room = if plain && copies(to) { ROOM } else { 1.0 };
            let skips = if work && !enters(to) { 1.0 / TURNS } else { 1.0 };
            let single = if vectors && !kernel(to) || rest && enters(to) { REST } else { 1.0 };
            let marked = |b: B| self.f.blocks[b as usize].rare;
            let seldom = if marked(to) && !marked(b) { SELDOM } else { 1.0 };
            (to, ends * leaves * rare * room * skips * seldom * single)
        };
        let room = next.iter().copied().find(|t| plain && copies(*t));
        (next.iter().enumerate().map(weight).collect(), room)
    }
}

/// What runs only after a block, as far as [`Flow::weights`] asks. Depths are those of loops,
/// places those in reverse postorder.
#[derive(Clone, Copy)]
struct Below {
    /// The depth of the deepest block.
    loops: u32,
    /// The place of the last block that starts a loop, 0 if there is none.
    last: u32,
    /// The least depth of a block that asks for memory, and the place of the first such
    /// block; `NONE` if there is none. Those that a loop comes before in any case do not
    /// count, as where the result of a search is copied.
    grows: u32,
    first: u32,
    /// How many blocks there are.
    size: u32,
}

/// [`Below`] for each block.
fn below(f: &Fun, cfg: &Cfg, asks: &[Asks]) -> Vec<Below> {
    let mut below: Vec<Below> = cfg.depth.iter().map(|d| Below { loops: *d, last: 0, grows: NONE, first: NONE, size: 1 }).collect();
    // Each block comes after those that it dominates.
    for (at, &b) in cfg.rpo.iter().enumerate().rev() {
        let d = &mut below[b as usize];
        let (depth, asks) = (cfg.depth[b as usize], self::asks(&f.blocks[b as usize], asks));
        if asks != Asks::Never {
            *d = Below { grows: d.grows.min(depth), first: at as u32, ..*d };
        }
        if asks == Asks::Room {
            // The loop is in the function that is called.
            *d = Below { loops: d.loops.max(depth + 1), last: d.last.max(at as u32 + 1), ..*d };
        }
        if is_header(cfg, b) {
            *d = Below { last: d.last.max(at as u32), grows: NONE, first: NONE, ..*d };
        }
        let d = *d;
        if at == 0 {
            break;
        }
        let up = &mut below[cfg.idom[b as usize] as usize];
        *up = Below {
            loops: up.loops.max(d.loops),
            last: up.last.max(d.last),
            grows: up.grows.min(d.grows),
            first: up.first.min(d.first),
            size: up.size + d.size,
        };
    }
    below
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{Cc, Cond, Edge, Op};
    use crate::vector::Kernel;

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

    /// The frequencies of a function with one parameter and blocks that end like this, and what it
    /// does about memory. `call`: the block that calls function 0, which does that.
    fn with(terms: Vec<Term>, call: Option<usize>, what: Asks) -> (Vec<u64>, Asks) {
        let mut f = Fun::default();
        f.nv = 1;
        f.params = vec![0];
        for (b, term) in terms.into_iter().enumerate() {
            let calls = if call == Some(b) { vec![Inst::Call { func: 0, args: Vec::new(), rets: Vec::new() }] } else { Vec::new() };
            f.add_block(Vec::new(), calls, term);
        }
        let cfg = Cfg::new(&f);
        let freq = frequencies(&f, &cfg, &[what]);
        assert_eq!(freq[0], ENTRY as u64);
        assert!(freq.iter().all(|w| *w > 0));
        let asks = of_function(&f, &cfg, &freq, &[what]);
        (freq, asks)
    }

    fn of(terms: Vec<Term>, call: Option<usize>) -> Vec<u64> {
        with(terms, call, Asks::Maybe).0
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
    fn a_loop_with_a_kernel_is_done_by_it() {
        // The test for the kernel, the kernel, the loop for the rest and for when it cannot be used, and
        // what comes after. The test is whether a number is negative, which is rare elsewhere.
        let terms = [branch(Cc::L, 0, 1, 2), branch(Cc::Ge, 16, 3, 2), branch(Cc::L, 16, 2, 3), ret()];
        let mut f = Fun::default();
        f.nv = 1;
        f.params = vec![0];
        for (b, term) in terms.into_iter().enumerate() {
            let kernel = Inst::Vector { kernel: Kernel::nothing().into(), args: Vec::new(), rets: Vec::new() };
            f.add_block(Vec::new(), if b == 1 { vec![kernel] } else { Vec::new() }, term);
        }
        let freq = frequencies(&f, &Cfg::new(&f), &[]);
        assert!(freq[1] * 32 > freq[0] * 30 && freq[2] < freq[1] && freq[3].abs_diff(freq[0]) <= 1, "{freq:?}");
        // Without one it is a loop as any other.
        f.blocks[1].insts.clear();
        let freq = frequencies(&f, &Cfg::new(&f), &[]);
        assert!(freq[2] > 4 * freq[0], "{freq:?}");
    }

    #[test]
    fn making_room_is_rare() {
        // As in `push`: `if len < cap { .. } else { grow; copy in a loop }`, then the rest.
        let push = || vec![branch(Cc::L, 7, 4, 1), jump(2), branch(Cc::L, 7, 3, 4), jump(2), ret()];
        let freq = of(push(), Some(1));
        assert!(freq[1] * 32 < freq[0] && freq[4].abs_diff(4096) <= 1, "{freq:?}");
        // So it is when a loop looks for memory first, on one of two ways to get it.
        let two_ways = vec![
            branch(Cc::L, 7, 7, 1),
            branch(Cc::L, 7, 2, 4),
            branch(Cc::L, 7, 3, 7),
            jump(2),
            jump(5),
            branch(Cc::L, 7, 6, 7),
            jump(5),
            ret(),
        ];
        let freq = of(two_ways, Some(4));
        assert!(freq[1] * 32 < freq[0], "{freq:?}");
        // Or when only one of two ways to get it asks the system.
        let asks_once = vec![branch(Cc::L, 7, 6, 1), branch(Cc::L, 7, 2, 3), jump(4), jump(4), branch(Cc::L, 7, 5, 6), jump(4), ret()];
        let freq = of(asks_once, Some(2));
        assert!(freq[1] * 32 < freq[0], "{freq:?}");
        // It is not when the loop comes first, as in a search whose result is copied.
        let freq = of(vec![branch(Cc::L, 7, 5, 1), jump(2), branch(Cc::L, 7, 3, 4), jump(2), jump(5), ret()], Some(4));
        assert!(freq[1] * 4 > freq[0], "{freq:?}");
        // Nor where there is much more to do than that.
        let much = |n: B| {
            let mut all = push();
            all[1] = jump(5);
            all.extend((0..n).map(|k| jump(if k + 1 == n { 2 } else { 6 + k })));
            of(all, Some(1))
        };
        assert!(much(10)[1] * 32 < 4096 && much(MAX_ROOM)[1] * 4 > 4096);
        // The same without asking for memory is any loop behind a test.
        let freq = of(push(), None);
        assert!(freq[1] * 4 > freq[0], "{freq:?}");
    }

    #[test]
    fn so_is_calling_what_makes_room() {
        // `grow; copy in a loop`, on its own or if there is anything to do.
        let grow = || vec![jump(1), branch(Cc::L, 7, 2, 3), jump(1), ret()];
        assert_eq!(with(grow(), Some(0), Asks::Maybe).1, Asks::Room);
        let whole = vec![branch(Cc::L, 7, 4, 1), jump(2), branch(Cc::L, 7, 3, 4), jump(2), ret()];
        assert_eq!(with(grow(), None, Asks::Maybe).1, Asks::Never);
        // `push` only does so when there is no room: it may, but calling it is not rare.
        assert_eq!(with(whole, Some(1), Asks::Maybe).1, Asks::Maybe);
        // Nor is it room that a function makes after a loop.
        assert_eq!(with(grow(), Some(3), Asks::Maybe).1, Asks::Maybe);
        // `if len < cap { .. } else { call }`, then the rest.
        let push = || vec![branch(Cc::L, 7, 2, 1), jump(3), jump(3), ret()];
        let (freq, what) = with(push(), Some(1), Asks::Room);
        assert!(freq[1] * 32 < freq[0] && freq[3].abs_diff(4096) <= 1 && what == Asks::Maybe, "{freq:?} {what:?}");
        let (freq, _) = with(push(), Some(1), Asks::Maybe);
        assert_eq!(freq[1] * 2, freq[0]);
        // Whoever always calls it makes room, too.
        assert_eq!(with(vec![jump(1), ret()], Some(1), Asks::Room).1, Asks::Room);
        assert_eq!(with(vec![jump(1), ret()], Some(1), Asks::Maybe).1, Asks::Maybe);
    }
}
