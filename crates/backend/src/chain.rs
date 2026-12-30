//! The smallest or largest of several numbers in a loop where one of them is the result of the turn before, as in the table of an edit
//! distance: `new = min(a, min(b, old) + 1)`.
//!
//! Each step of `old` to `new` is one that the next turn waits for. `old` comes last here: `new = min(min(a, b + 1), old + 1)`, where only a sum
//! and one choice are left of a sum and two. Without a sum it is `min(min(a, b), old)`.
//!
//! **Both are the same unless a sum does not fit.** `min(b, old) + k` is `min(b + k, old + k)` if neither of these wraps around. Whether one does is
//! tested, and a block that is seldom run ([`Block::rare`](crate::mir::Block)) computes it as it was written, with its test for a sum that ends the
//! program. The tests cost two instructions that the processor guesses right, and nobody waits for them.

use crate::mir::{BinOp, Cc, Cfg, Cond, Edge, Fun, Inst, Op, Term, B, NONE, V};

/// How many choices of a function are looked at.
const MOST: usize = 64;
/// A constant that fits into an instruction, with room.
const FAR: u64 = 1 << 30;

/// `(more, a, b)`: `i` gives the smaller one of `a` and `b`, or the larger one if `more`.
fn extreme(i: &Inst) -> Option<(bool, Op, Op)> {
    let Inst::Select { cond: Cond { cc, a, b, test: false }, t, f, .. } = i else { return None };
    let less = match cc {
        Cc::L | Cc::Le => true,
        Cc::G | Cc::Ge => false,
        _ => return None,
    };
    if (a, b) == (t, f) {
        Some((!less, *a, *b))
    } else if (a, b) == (f, t) {
        Some((less, *a, *b))
    } else {
        None
    }
}

fn choose(more: bool, dst: V, a: Op, b: Op) -> Inst {
    Inst::Select { dst, cond: Cond::cmp(if more { Cc::G } else { Cc::L }, a, b), t: a, f: b }
}

/// One `new`, in the block and at the place where its operands meet.
struct Found {
    block: B,
    more: bool,
    /// The places of the inner choice, of the sum with its constant and of its test, and of the outer choice.
    inner: usize,
    sum: Option<(usize, i64)>,
    test: Option<usize>,
    outer: usize,
    a: Op,
    b: Op,
    old: Op,
}

pub(crate) fn run(f: &mut Fun) -> bool {
    let candidates = |f: &Fun| f.blocks.iter().flat_map(|b| &b.insts).filter(|i| extreme(i).is_some()).take(2).count() == 2;
    let mut changed = false;
    for _ in 0..MOST {
        if !candidates(f) {
            break;
        }
        let cfg = Cfg::new(f);
        if cfg.loops.is_empty() {
            break;
        }
        let Some(found) = find(f, &cfg) else { break };
        rewrite(f, &found);
        changed = true;
    }
    changed
}

fn find(f: &Fun, cfg: &Cfg) -> Option<Found> {
    let n = f.nv as usize;
    let mut uses = vec![0u32; n];
    let mut count = |v: V| uses[v as usize] += 1;
    for b in &f.blocks {
        b.insts.iter().for_each(|i| i.uses(&mut count));
        b.term.uses(&mut count);
    }
    let mut left = MOST;
    for (b, block) in f.blocks.iter().enumerate() {
        if block.rare || !cfg.reachable(b as B) || cfg.loop_of[b] == NONE {
            continue;
        }
        // Where a value of this block is computed.
        let at = |o: Op, below: usize| match o {
            Op::V(v) => block.insts[..below].iter().rposition(|i| i.dst() == Some(v)),
            _ => None,
        };
        for (outer, i) in block.insts.iter().enumerate() {
            let Some((more, p, q)) = extreme(i) else { continue };
            left = left.checked_sub(1)?;
            for (a, x) in [(p, q), (q, p)] {
                // A choice names each of its operands twice.
                let alone = |o: Op, times: u32| matches!(o, Op::V(v) if uses[v as usize] == times);
                let Some(mut inner) = at(x, outer) else { continue };
                let (mut sum, mut test) = (None, None);
                if let Inst::Bin { op: BinOp::Add, a: s, b: Op::I(k), .. } = &block.insts[inner] {
                    let known = |i: &Inst| matches!(i, Inst::Fits { op: BinOp::Add, a: c, b: Op::I(l), .. } if (c, l) == (s, k));
                    test = block.insts[..outer].iter().position(known);
                    if *k == 0 || k.unsigned_abs() > FAR || !alone(x, 2) || !alone(*s, 1 + u32::from(test.is_some())) {
                        continue;
                    }
                    sum = Some((inner, *k));
                    let Some(s) = at(*s, inner) else { continue };
                    inner = s;
                } else if !alone(x, 2) {
                    continue;
                }
                let Some((_, c, d)) = extreme(&block.insts[inner]).filter(|e| e.0 == more) else { continue };
                // Everything is there where the first of these steps is.
                let first = test.into_iter().chain(sum.map(|s| s.0)).min().unwrap_or(outer);
                if first <= inner || at(a, outer).is_some_and(|k| k >= first) {
                    continue;
                }
                let Op::V(new) = i.dst().map(Op::V)? else { continue };
                let on = Chain::of(f, cfg, cfg.loop_of[b], new);
                let (b_, old) = match (on.has(c), on.has(d)) {
                    (false, true) => (c, d),
                    (true, false) => (d, c),
                    _ => continue,
                };
                if on.has(a) {
                    continue;
                }
                return Some(Found { block: b as B, more, inner, sum, test, outer, a, b: b_, old });
            }
        }
    }
    None
}

/// The values of a loop through which its result `new` comes back to itself in the next turn.
struct Chain(Vec<V>);

impl Chain {
    fn of(f: &Fun, cfg: &Cfg, l: u32, new: V) -> Chain {
        let lp = &cfg.loops[l as usize];
        let header = &f.blocks[lp.header as usize];
        // The parameters that are `new` in the next turn, as such or through other blocks.
        let mut on: Vec<V> = vec![new];
        let mut k = 0;
        while let Some(v) = on.get(k).copied() {
            k += 1;
            if on.len() > MOST {
                break;
            }
            for b in &lp.blocks {
                for e in f.blocks[*b as usize].term.edges().filter(|e| cfg.in_loop(e.to, l)) {
                    for (p, a) in f.blocks[e.to as usize].params.iter().zip(&e.args) {
                        if *a == Op::V(v) && !on.contains(p) {
                            on.push(*p);
                        }
                    }
                }
            }
        }
        // It has to come around.
        if !header.params.iter().any(|p| on.contains(p)) {
            on.clear();
        }
        on.retain(|v| *v != new);
        Chain(on)
    }

    fn has(&self, o: Op) -> bool {
        matches!(o, Op::V(v) if self.0.contains(&v))
    }
}

fn rewrite(f: &mut Fun, g: &Found) {
    let Found { block, more, a, b, old, .. } = *g;
    let mut insts = std::mem::take(&mut f.blocks[block as usize].insts);
    let new = insts[g.outer].dst().expect("a choice has a result");
    let Some((sum, k)) = g.sum else {
        let near = f.fresh();
        insts[g.outer] = choose(more, new, Op::V(near), old);
        insts[g.inner] = choose(more, near, a, b);
        // `a` may come between the two.
        let near = insts.remove(g.inner);
        insts.insert(g.outer - 1, near);
        f.blocks[block as usize].insts = insts;
        return;
    };
    let first = g.test.map_or(sum, |t| t.min(sum));
    // As it was, for sums that do not fit.
    let mut slow: Vec<Inst> = Vec::new();
    let mut places = vec![g.inner, sum, g.outer];
    places.extend(g.test);
    places.sort_unstable();
    for at in places.iter().rev() {
        slow.insert(0, insts.remove(*at));
    }
    let as_written = f.fresh();
    let Some(Inst::Select { dst, .. }) = slow.last_mut() else { unreachable!("the outer choice is the last one") };
    *dst = as_written;
    // The inner choice stood in front of `first`.
    let tail = insts.split_off(first - 1);
    let [b1, old1, near, quick] = [0; 4].map(|_| f.fresh());
    let plus = |dst: V, a: Op| Inst::Bin { op: BinOp::Add, dst, a, b: Op::I(k) };
    insts.extend([plus(b1, b), plus(old1, old)]);
    let fast = vec![choose(more, near, a, Op::V(b1)), choose(more, quick, Op::V(near), Op::V(old1))];
    let term = std::mem::replace(&mut f.blocks[block as usize].term, Term::Exit(Op::I(0)));
    let after = f.add_block(vec![new], tail, term);
    let to = |to: B| Edge { to, args: vec![] };
    let on = |v: V| Term::Jmp(Edge { to: after, args: vec![Op::V(v)] });
    let rare = f.add_block(vec![], slow, on(as_written));
    f.blocks[rare as usize].rare = true;
    let fast = f.add_block(vec![], fast, on(quick));
    // A sum that wraps around goes the other way.
    let wraps = |sum: V, from: Op| Cond::cmp(if k > 0 { Cc::L } else { Cc::G }, Op::V(sum), from);
    let second = f.add_block(vec![], vec![], Term::Br { cond: wraps(old1, old), t: to(rare), f: to(fast) });
    f.blocks[block as usize].insts = insts;
    f.blocks[block as usize].term = Term::Br { cond: wraps(b1, b), t: to(rare), f: to(second) };
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::Addr;

    /// `do { a = [i]; b = [i + 8]; inner = min(b, old); sum = inner + 1; new = outer(a, sum); WHAT; old = new; i = i - 1 } while (0 < i)`
    fn table(stops: bool, more: bool, what: impl Fn(V, V) -> Vec<Inst>) -> (Fun, bool) {
        let mut f = Fun::default();
        let [times, i, old, a, b, inner, sum, new, less] = [(); 9].map(|()| f.fresh());
        f.params = vec![times];
        let v = Op::V;
        let turn = |i, old| Edge { to: 1, args: vec![i, old] };
        let load = |dst: V, disp: i64| Inst::Load { wide: true, dst, addr: Addr { disp, ..Addr::of(v(i)) } };
        f.add_block(vec![], vec![], Term::Jmp(turn(v(times), Op::I(5))));
        let mut insts = vec![load(a, 0), load(b, 8), choose(false, inner, v(b), v(old))];
        if stops {
            insts.push(Inst::Fits { op: BinOp::Add, a: v(inner), b: Op::I(1), text: 64 });
        }
        insts.push(Inst::Bin { op: BinOp::Add, dst: sum, a: v(inner), b: Op::I(1) });
        insts.push(choose(more, new, v(a), v(sum)));
        insts.extend(what(sum, new));
        insts.push(Inst::Bin { op: BinOp::Sub, dst: less, a: v(i), b: Op::I(1) });
        let goes_on = Cond::cmp(Cc::G, v(less), Op::I(0));
        f.add_block(vec![i, old], insts, Term::Br { cond: goes_on, t: turn(v(less), v(new)), f: Edge { to: 2, args: vec![] } });
        f.add_block(vec![], vec![], Term::Ret(vec![]));
        let changed = run(&mut f);
        crate::mopt::check(&f, "chain");
        (f, changed)
    }

    #[test]
    fn the_last_result_comes_last() {
        for stops in [false, true] {
            let (f, changed) = table(stops, false, |_, _| vec![]);
            assert!(changed, "{f:?}");
            let rare: Vec<bool> = f.blocks.iter().map(|b| b.rare).collect();
            assert_eq!(rare, [false, false, false, false, true, false, false], "{f:?}");
            // Of `old` one sum is made, and of that the new one with one choice.
            let old = f.blocks[1].params[1];
            let sum = f.blocks[1].insts.iter().find_map(|i| match i {
                Inst::Bin { op: BinOp::Add, dst, a, b: Op::I(1) } if *a == Op::V(old) => Some(*dst),
                _ => None,
            });
            let last = f.blocks[5].insts.last().and_then(extreme).expect("a choice");
            assert_eq!((last.0, last.2), (false, Op::V(sum.expect("a sum"))), "{f:?}");
            // The test for a sum that ends the program is where the sums do not fit.
            let tests = |b: usize| f.blocks[b].insts.iter().filter(|i| matches!(i, Inst::Fits { .. })).count();
            assert_eq!((tests(4), tests(1) + tests(5)), (usize::from(stops), 0), "{f:?}");
        }
    }

    #[test]
    fn what_is_needed_as_it_is_stays() {
        let store = |val: V| Inst::Store { wide: true, addr: Addr::of(Op::I(4096)), val: Op::V(val) };
        assert!(table(true, false, |_, new| vec![store(new)]).1);
        assert!(!table(true, false, |sum, _| vec![store(sum)]).1);
        // The larger one of the smaller ones.
        assert!(!table(true, true, |_, _| vec![]).1);
    }
}
