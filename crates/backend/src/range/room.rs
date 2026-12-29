//! Loops whose sums cannot fail when they start with room enough.
//!
//! In `loop (i = 0, words = words) { if i < n { continue(i + 1, words + starts(i)) } .. }` nothing says that `words + 1` fits: it
//! may start next to the end of `i64`. But it grows by at most 1 in a round, and there are at most `n` rounds. So if `words` and
//! `n` both lie below 2^61 when the loop starts, none of its sums can fail. That is one test in front of the loop:
//!
//! ```text
//! (words | n) >> 61 == 0 ? --no--> the loop as it is, with its tests
//!   yes
//!    |
//! the loop without them
//! ```
//!
//! Both do the same: the second only runs where each test of the first would hold. It may then become a loop of vectors, or use
//! shorter instructions.
//!
//! **Why no test can fail.** Take a loop in which each round changes the parameter `p` by a number from `lo` to `hi`
//! ([`Finder::changes`]) and that makes at most `R` rounds. Without wrapping, `p` lies between `p0 + R * min(lo, 0)` and
//! `p0 + R * max(hi, 0)`, and a sum made from it is that much and what is added on the way in the round. Where all of this lies in `i64` for
//! every `p0` that the test in front lets through, nothing wraps, and the exact sum is the one of the program. The limit on `R` comes
//! from a test of a counter that each round passes: it goes up by at least `step`, and stays below `limit`.

use super::copies::{redefined, Copy};
use super::loops::Finder;
use super::{Range, Walk};
use crate::mir::{BinOp, Cc, Cfg, Cond, Edge, Fun, Inst, Op, Term, B, V};
use crate::mopt::repair;

/// The largest loop that gets a second version, in instructions, and the most of them in a function.
const MAX_SIZE: usize = 80;
const MAX_LOOPS: usize = 16;
/// The most numbers that are tested in front.
const MAX_STARTS: usize = 5;
/// Loops that are known to end after fewer rounds stay as they are.
const FEW: i128 = 8;
/// The numbers in front have to lie below 2^k. The largest `k` that will do is taken: what a program counts is small, but
/// a sum of products may not be.
const BITS: std::ops::RangeInclusive<u32> = 32..=61;

/// How to tell that a loop has room.
struct Room {
    l: u32,
    /// Which parameters of the header are tested, and whether they may be negative.
    starts: Vec<(usize, bool)>,
    /// The operand that limits the counter, if it is tested: the block that ends with the comparison, and whether it is the second
    /// one there.
    limit: Option<(B, bool)>,
    bits: u32,
}

/// A sum with a test: a parameter of the header, and how much more than it the sum and its first part are, from a round on
/// that starts with the parameter.
struct Sum {
    of: usize,
    more: (i128, i128),
}

/// How often a loop goes round.
enum Rounds {
    /// At most so often.
    Known(i128),
    /// The parameter `counter` moves by at least `step` in each round, upwards or downwards, and the test at the end of block `at`,
    /// where it is up to `more` further, holds in each.
    Limited { counter: usize, up: bool, step: i128, more: i128, at: B, second: bool, limit: Range },
}

/// Gives the innermost loops of `f` with such tests a version without them. Returns whether there were any.
pub(crate) fn run(f: &mut Fun) -> bool {
    let cfg = Cfg::new(f);
    let tests = |b: &B| f.blocks[*b as usize].insts.iter().any(|i| matches!(i, Inst::Fits { .. }));
    let mut loops: Vec<u32> = Vec::new();
    for (l, lp) in (0..).zip(&cfg.loops) {
        let size = lp.blocks.iter().map(|b| f.blocks[*b as usize].insts.len() + 1).sum::<usize>();
        let innermost = !cfg.loops.iter().any(|x| x.parent == l);
        if innermost && size <= MAX_SIZE && !f.blocks[lp.header as usize].rare && lp.blocks.iter().any(tests) {
            loops.push(l);
        }
    }
    if loops.is_empty() {
        return false;
    }
    let found: Vec<Room> = {
        let Some(mut w) = Walk::new(f, &cfg, 0) else { return false };
        let finder = Finder::new(&mut w);
        loops.into_iter().filter_map(|l| room(&w, &finder, l)).take(MAX_LOOPS).collect()
    };
    for r in &found {
        r.apply(f, &cfg);
    }
    !found.is_empty()
}

/// `None` if some test of the loop may fail however small the numbers in front are.
fn room(w: &Walk, finder: &Finder, l: u32) -> Option<Room> {
    let (f, header) = (w.f, w.cfg.loops[l as usize].header);
    let params = &f.blocks[header as usize].params;
    if w.cfg.loops[l as usize].blocks.iter().flat_map(|b| &f.blocks[*b as usize].insts).any(|i| matches!(i, Inst::Call { .. })) {
        return None;
    }
    let changes = finder.changes(w, l, header);
    let mut sums = Vec::new();
    for &b in &w.cfg.loops[l as usize].blocks {
        for (k, i) in (0..).zip(&f.blocks[b as usize].insts) {
            let Inst::Fits { op, a, b: c, .. } = i else { continue };
            // The block is never reached.
            let Some((x, y)) = finder.seen.tests.get(&(b, k)) else { continue };
            sums.push(sum(w, finder, (l, header), &changes, (*op, (*a, *x), (*c, *y)))?);
        }
    }
    let first = |k: usize| finder.seen.first.get(&params[k]).copied();
    let rounds = rounds(w, finder, (l, header), &changes)?;
    if matches!(rounds, Rounds::Known(n) if n < FEW) {
        return None;
    }
    BITS.rev().find_map(|bits| fitting(l, bits, &rounds, &sums, &changes, &first))
}

/// What is known of `r` once it lies below 2^`bits`, or if it may be negative, between `-2^(bits - 1)` and that; and whether that has to
/// be tested.
fn tested(r: Range, bits: u32) -> (Range, Option<bool>) {
    let most = (1i64 << bits) - 1;
    let half = 1i64 << (bits - 1);
    if r.lo >= 0 {
        (Range { lo: r.lo, hi: r.hi.min(most) }, (r.hi > most).then_some(false))
    } else {
        let there = Range { lo: r.lo.max(-half), hi: r.hi.min(half - 1) };
        (there, (there != r).then_some(true))
    }
}

fn inside(x: i128) -> bool {
    i64::try_from(x).is_ok()
}

/// How often a test `x <= limit` holds in rounds that each make `x` larger by `step` or more, where a counter begins `far` below the limit and
/// `x` is up to `more` away from it.
fn most_rounds(far: i128, more: i128, step: i128) -> i128 {
    (far.max(0) + more) / step + 1
}

fn fitting(
    l: u32,
    bits: u32,
    rounds: &Rounds,
    sums: &[Sum],
    changes: &[Option<(i128, i128)>],
    first: &dyn Fn(usize) -> Option<Range>,
) -> Option<Room> {
    let wide = |r: Range| (i128::from(r.lo), i128::from(r.hi));
    let mut starts: Vec<(usize, bool)> = Vec::new();
    let mut start = |k: usize| -> Option<(i128, i128)> {
        let r = first(k)?;
        let (there, test) = tested(r, bits);
        // Nothing small ever comes in.
        if there.lo > there.hi {
            return None;
        }
        if let Some(signed) = test.filter(|_| !starts.iter().any(|s| s.0 == k)) {
            starts.push((k, signed));
        }
        Some(wide(there))
    };
    let (most, limit) = match *rounds {
        Rounds::Known(n) => (n, None),
        Rounds::Limited { counter, up, step, more, at, second, limit } => {
            let (from, to) = start(counter)?;
            // On the way up only how large it is matters, and on the way down how small. If that has to be tested, it lies between 0
            // and 2^bits behind the test.
            let most = (1i128 << bits) - 1;
            let (far, test) = if up {
                let last = i128::from(limit.hi);
                (last.min(most) - from, last > most)
            } else {
                let least = i128::from(limit.lo);
                let test = least < -(most / 2);
                (to - if test { 0 } else { least }, test)
            };
            let n = most_rounds(far, more, step);
            // The counter and what is compared must not wrap on the way.
            let (lo, hi) = changes[counter]?;
            let least = lo.min(0).checked_mul(n)?.checked_add(from)?.checked_sub(more)?;
            let largest = hi.max(0).checked_mul(n)?.checked_add(to)?.checked_add(more)?;
            if !(inside(least) && inside(largest)) {
                return None;
            }
            (n, test.then_some((at, second)))
        }
    };
    for s in sums {
        let ((lo, hi), (from, to)) = (changes[s.of]?, start(s.of)?);
        let least = lo.min(0).checked_mul(most)?.checked_add(from)?.checked_add(s.more.0.min(0))?;
        let largest = hi.max(0).checked_mul(most)?.checked_add(to)?.checked_add(s.more.1.max(0))?;
        if !(inside(least) && inside(largest)) {
            return None;
        }
    }
    (starts.len() < MAX_STARTS).then_some(Room { l, starts, limit, bits })
}

/// The parameter that the first or the second operand of a test is made from.
fn sum(
    w: &Walk,
    finder: &Finder,
    at: (u32, B),
    changes: &[Option<(i128, i128)>],
    (op, a, b): (BinOp, (Op, Range), (Op, Range)),
) -> Option<Sum> {
    let params = &w.f.blocks[at.1 as usize].params;
    let from = |(x, _): (Op, Range), (_, y): (Op, Range)| {
        (0..params.len()).filter(|k| changes[*k].is_some()).find_map(|k| {
            let (lo, hi) = finder.above(w, at, x, params[k])?;
            let (yl, yh) = (i128::from(y.lo), i128::from(y.hi));
            let (yl, yh) = if op == BinOp::Sub { (-yh, -yl) } else { (yl, yh) };
            // The operand itself must not have wrapped, either.
            Some(Sum { of: k, more: (lo.checked_add(yl.min(0))?, hi.checked_add(yh.max(0))?) })
        })
    };
    match op {
        BinOp::Add => from(a, b).or_else(|| from(b, a)),
        BinOp::Sub => from(a, b),
        _ => None,
    }
}

/// How often loop `l` goes round, by a test that every round passes.
fn rounds(w: &Walk, finder: &Finder, (l, header): (u32, B), changes: &[Option<(i128, i128)>]) -> Option<Rounds> {
    let (f, cfg) = (w.f, w.cfg);
    let params = &f.blocks[header as usize].params;
    let backs: Vec<B> = cfg.preds[header as usize].iter().copied().filter(|p| cfg.dominates(header, *p)).collect();
    let mut best: Option<Rounds> = None;
    for &b in &cfg.loops[l as usize].blocks {
        let Term::Br { cond, t, f: e } = &f.blocks[b as usize].term else { continue };
        let (stays, leaves) = (cfg.in_loop(t.to, l), cfg.in_loop(e.to, l));
        if stays == leaves || !backs.iter().all(|p| cfg.dominates(b, *p)) || cond.test || cond.cc.float() {
            continue;
        }
        let cond = if stays { *cond } else { cond.negate() };
        for second in [true, false] {
            // `x cc limit`
            let (x, limit, cc) = if second { (cond.a, cond.b, cond.cc) } else { (cond.b, cond.a, cond.cc.swap()) };
            let up = match cc {
                Cc::L | Cc::Le => true,
                Cc::G | Cc::Ge => false,
                _ => continue,
            };
            let outside = match limit {
                Op::I(_) => true,
                Op::V(v) => finder.outside(w, l, v),
                Op::F(_) => false,
            };
            if !outside {
                continue;
            }
            for (k, change) in changes.iter().enumerate() {
                let Some((lo, hi)) = *change else { continue };
                let step = if up { lo } else { -hi };
                if step <= 0 {
                    continue;
                }
                let Some((below, above)) = finder.above(w, (l, header), x, params[k]) else { continue };
                let more = below.abs().max(above.abs());
                // What is known of it where it is defined, which is in front of the loop.
                let limit = w.at(limit);
                let Some(first) = finder.seen.first.get(&params[k]) else { continue };
                let found = Rounds::Limited { counter: k, up, step, more, at: b, second, limit };
                // Whatever the counter and its limit are, they are near each other.
                let near = |r: Range| r.lo >= -(1 << 62) && r.hi <= 1 << 62;
                if near(limit) && near(*first) && more < 1 << 32 && hi.abs().max(lo.abs()) < 1 << 32 {
                    let far = if up { i128::from(limit.hi) - i128::from(first.lo) } else { i128::from(first.hi) - i128::from(limit.lo) };
                    let n = most_rounds(far, more, step);
                    if n < 1 << 32 && !matches!(best, Some(Rounds::Known(m)) if m <= n) {
                        best = Some(Rounds::Known(n));
                    }
                }
                best.get_or_insert(found);
            }
        }
    }
    best
}

impl Room {
    /// Puts the test in front of the loop, and behind it the loop with its tests.
    fn apply(&self, f: &mut Fun, cfg: &Cfg) {
        let lp = &cfg.loops[self.l as usize];
        let h = lp.header;
        // Another loop may have changed the names of what comes from it.
        let limit = self.limit.map(|(b, second)| {
            let Term::Br { cond, .. } = &f.blocks[b as usize].term else { unreachable!("a comparison was found here") };
            if second {
                cond.b
            } else {
                cond.a
            }
        });
        let slow = Copy::new(f, &lp.blocks);
        slow.blocks().for_each(|b| f.blocks[b as usize].rare = true);
        for b in &lp.blocks {
            f.blocks[*b as usize].insts.retain(|i| !matches!(i, Inst::Fits { .. }));
        }

        let params: Vec<V> = f.blocks[h as usize].params.clone().into_iter().map(|p| f.fresh_like(p)).collect();
        let args: Vec<Op> = params.iter().map(|p| Op::V(*p)).collect();
        let mut insts = Vec::new();
        let mut bin = |f: &mut Fun, op: BinOp, a: Op, b: Op| {
            let dst = f.fresh();
            insts.push(Inst::Bin { op, dst, a, b });
            Op::V(dst)
        };
        let mut all = limit;
        for (k, signed) in &self.starts {
            let mut x = Op::V(params[*k]);
            if *signed {
                x = bin(f, BinOp::Add, x, Op::I(1 << (self.bits - 1)));
            }
            all = Some(all.map_or(x, |a| bin(f, BinOp::Or, a, x)));
        }
        let fast = Edge { to: h, args: args.clone() };
        let term = match all {
            Some(x) => {
                let high = bin(f, BinOp::ShrU, x, Op::I(self.bits.into()));
                let other = Edge { to: slow.block(h).expect("the header is in its loop"), args };
                Term::Br { cond: Cond::cmp(Cc::E, high, Op::I(0)), t: fast, f: other }
            }
            None => Term::Jmp(fast),
        };
        let inside = |b: B| (b as usize) < cfg.loop_of.len() && cfg.in_loop(b, self.l);
        let ask = f.blocks.len() as B;
        let of_slow = slow.blocks();
        for (b, block) in f.blocks.iter_mut().enumerate() {
            if !inside(b as B) && !of_slow.contains(&(b as B)) {
                block.term.edges_mut().filter(|e| e.to == h).for_each(|e| e.to = ask);
            }
        }
        f.add_block(params, insts, term);
        let values = redefined(f, &lp.blocks, &[&slow]);
        repair(f, values);
    }
}

#[cfg(test)]
mod tests {
    use crate::middle::middle;
    use crate::mir::{Fun, Inst, Term};
    use crate::mopt::Traits;
    use crate::x86par::Records;
    use vow_ir::{Expr, Func, FuncId, LocalId, PrimOp, Program, Ty};
    use PrimOp::*;

    fn local(n: u32) -> Expr {
        Expr::Local(LocalId(n))
    }

    fn prim(op: PrimOp, args: Vec<Expr>) -> Expr {
        Expr::Prim { op, args }
    }

    fn stop(op: PrimOp, a: Expr, b: Expr) -> Expr {
        prim(op, vec![a, b, Expr::Int(4096)])
    }

    /// A number that nobody knows.
    fn any(at: i64) -> Expr {
        prim(Load64, vec![Expr::Int(at)])
    }

    fn byte(at: Expr) -> Expr {
        prim(Load8, vec![prim(And, vec![at, Expr::Int(255)])])
    }

    /// `main` after the optimiser, where `f(i, n, x) = if cond { f(next) } else { x }` was a call in it.
    fn after(cond: Expr, next: [Expr; 3], start: [Expr; 3]) -> Fun {
        let again = Expr::Call { func: FuncId(0), args: next.into() };
        let body = Expr::If { cond: Box::new(cond), then: Box::new(again), els: Box::new(local(2)), result: Ty::I64 };
        let f = Func { name: "f".into(), params: 3, locals: vec![Ty::I64; 3], ret: Ty::I64, body };
        optimised(vec![f], Expr::Call { func: FuncId(0), args: start.into() })
    }

    fn optimised(mut funcs: Vec<Func>, main: Expr) -> Fun {
        let id = funcs.len() as u32;
        funcs.push(Func { name: "main".into(), params: 0, locals: vec![], ret: Ty::I64, body: main });
        // Its length, 8 bytes, and the text.
        let text = [&[3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][..], b"no\n"].concat();
        let data = vec![(4096, text)];
        let program = Program { types: vec![], funcs, main: FuncId(id), imports: vec![], exports: vec![], data };
        let validated = crate::check::validate(&program).unwrap();
        let records = Records::new(&program, &validated.layout);
        let module = middle(&program, &validated, &records, &Traits::x86(false, 6), &[id], Default::default()).unwrap();
        let mut left = module.funs.into_iter().flatten();
        let main = left.next_back().unwrap();
        assert!(left.next().is_none(), "the loop is not in `main`");
        main
    }

    /// The tests of sums in blocks that run often, and in those that do not.
    fn tests(f: &Fun) -> [usize; 2] {
        [false, true].map(|rare| {
            let blocks = f.blocks.iter().filter(|b| b.rare == rare);
            blocks.flat_map(|b| &b.insts).filter(|i| matches!(i, Inst::Fits { .. } | Inst::Exact { .. })).count()
        })
    }

    fn below() -> Expr {
        prim(Lt, vec![local(0), local(1)])
    }

    fn up() -> Expr {
        stop(AddOrStop, local(0), Expr::Int(1))
    }

    /// `x` starts anywhere and gets a byte in each round.
    #[test]
    fn a_loop_with_room_goes_without_tests() {
        let next = [up(), local(1), stop(AddOrStop, local(2), byte(local(0)))];
        let f = after(below(), next.clone(), [Expr::Int(0), any(8), any(16)]);
        assert_eq!(tests(&f), [0, 1]);
        // Going down, and with what is taken away.
        let down = [stop(SubOrStop, local(0), Expr::Int(3)), local(1), stop(SubOrStop, local(2), byte(local(0)))];
        let f = after(prim(Lt, vec![local(1), local(0)]), down, [any(8), any(24), any(16)]);
        assert_eq!(tests(&f)[0], 0);
        assert!(tests(&f)[1] > 0);
        // Few rounds are not worth it.
        assert_eq!(tests(&after(below(), next, [Expr::Int(0), Expr::Int(5), any(16)])), [1, 0]);
    }

    #[test]
    fn a_loop_without_room_keeps_its_tests() {
        // What is added may be anything.
        let free = [up(), local(1), stop(AddOrStop, local(2), prim(Load64, vec![prim(And, vec![local(0), Expr::Int(248)])]))];
        assert_eq!(tests(&after(below(), free, [Expr::Int(0), any(8), any(16)])), [1, 0]);
        // It doubles.
        let twice = [up(), local(1), stop(AddOrStop, local(2), local(2))];
        assert_eq!(tests(&after(below(), twice, [Expr::Int(0), any(8), any(16)])), [1, 0]);
        // Nothing says how often it goes round.
        let byte = stop(AddOrStop, local(2), byte(local(2)));
        let other = prim(Eq, vec![prim(Load8, vec![prim(And, vec![local(2), Expr::Int(255)])]), Expr::Int(7)]);
        assert_eq!(tests(&after(other, [local(0), local(1), byte], [Expr::Int(0), any(8), any(16)])), [1, 0]);
    }

    #[test]
    fn rounds_are_only_counted_by_a_test_that_counts_them() {
        const HUGE: i64 = 1 << 58;
        let huge = || stop(AddOrStop, local(2), Expr::Int(HUGE));
        let again = |i: Expr, x: Expr| Expr::Call { func: FuncId(0), args: vec![i, local(1), x] };
        let choice = |cond: Expr, then: Expr, els: Expr| Expr::If {
            cond: Box::new(cond),
            then: Box::new(then),
            els: Box::new(els),
            result: Ty::I64,
        };
        let of = |body: Expr, start: [Expr; 3]| {
            let f = Func { name: "f".into(), params: 3, locals: vec![Ty::I64; 3], ret: Ty::I64, body };
            tests(&optimised(vec![f], Expr::Call { func: FuncId(0), args: start.into() }))
        };
        let next = || prim(Add, vec![local(0), Expr::Int(1)]);
        let start = |i: i64, n: i64| [Expr::Int(i), Expr::Int(n), any(16)];
        // Nine rounds, whichever way the test is written.
        assert_eq!(of(choice(below(), again(next(), huge()), local(2)), start(0, 9)), [0, 1]);
        assert_eq!(of(choice(prim(Le, vec![local(1), local(0)]), local(2), again(next(), huge())), start(0, 9)), [0, 1]);
        // The limit is not known, and is looked at in front of the loop.
        let few = stop(AddOrStop, local(2), byte(local(0)));
        let from = [Expr::Int(0), any(8), Expr::Int(5)];
        assert_eq!(of(choice(below(), again(next(), few), local(2)), from), [0, 1]);
        // Only some rounds look at the counter.
        let looks = prim(Eq, vec![byte(local(0)), Expr::Int(7)]);
        let some = choice(looks, choice(below(), again(next(), huge()), local(2)), again(next(), huge()));
        assert!(of(some, start(0, 9))[0] > 0);
        // `i <= n` always holds: the counter wraps round.
        let always = choice(prim(Le, vec![local(0), local(1)]), again(next(), huge()), local(2));
        assert!(of(always, start(i64::MAX - 9, i64::MAX))[0] > 0);
        // So it may after one round also where it starts below 2^31, the least that is asked for, and then there is another one.
        let far = prim(Add, vec![local(0), Expr::Int(i64::MAX - (1 << 30))]);
        let few = stop(AddOrStop, local(2), byte(local(0)));
        assert!(of(choice(below(), again(far, few), local(2)), [any(24), any(8), any(16)])[0] > 0);
        // The counter runs away from its limit.
        let away = || start(5, 3);
        assert!(of(choice(prim(Lt, vec![local(1), local(0)]), again(next(), huge()), local(2)), away())[0] > 0);
        assert!(of(choice(prim(Le, vec![local(0), local(1)]), local(2), again(next(), huge())), away())[0] > 0);
        // What is added in a round, and more than that on the way.
        let much = |c: i64| stop(SubOrStop, stop(AddOrStop, local(2), Expr::Int(c)), Expr::Int(c));
        let step = |c: i64| again(next(), stop(AddOrStop, much(c), byte(local(0))));
        assert_eq!(of(choice(below(), step(1 << 40), local(2)), start(0, 9))[0], 0);
        assert!(of(choice(below(), step(i64::MAX - 5), local(2)), start(0, 9))[0] > 0);
    }

    /// `x` was widened to any number, but `& 65535` keeps it small.
    #[test]
    fn a_state_that_is_masked_stays_small() {
        let next = prim(And, vec![stop(AddOrStop, stop(MulOrStop, local(2), Expr::Int(25173)), Expr::Int(13849)), Expr::Int(65535)]);
        let f = after(below(), [up(), local(1), next], [Expr::Int(0), any(8), Expr::Int(1)]);
        assert_eq!(tests(&f), [0, 0]);
        let next = prim(Rem, vec![stop(AddOrStop, stop(MulOrStop, local(2), Expr::Int(31)), byte(local(0))), Expr::Int(1_000_003)]);
        let f = after(below(), [up(), local(1), next], [Expr::Int(0), any(8), Expr::Int(7)]);
        assert_eq!(tests(&f), [0, 0]);
    }

    #[test]
    fn sums_of_lengths_fit() {
        let sum = |a: PrimOp, b: PrimOp| {
            let args = [(a, 8), (b, 16)].map(|(op, at)| prim(op, vec![Expr::Int(at)]));
            let [x, y] = args;
            let f = optimised(vec![], stop(AddOrStop, x, y));
            let loads = f.blocks.iter().flat_map(|b| &b.insts).filter(|i| matches!(i, Inst::Load { wide: true, .. })).count();
            assert_eq!(loads, 2, "loads of lengths become ordinary ones");
            tests(&f)
        };
        assert_eq!(sum(LoadLen, LoadLen), [0, 0]);
        assert_eq!(sum(LoadLen, Load64), [1, 0]);
    }

    /// A length that was just written, or read as an ordinary word, is not read again, and the other way round.
    #[test]
    fn what_is_known_of_a_word_is_known_of_a_length() {
        let left = |first: Expr, ty: Ty, then: Expr| {
            let body = Expr::Let { local: LocalId(0), val: Box::new(first), body: Box::new(then) };
            let f = Func { name: "f".into(), params: 0, locals: vec![ty], ret: Ty::I64, body };
            let f = optimised(vec![f], Expr::Call { func: FuncId(0), args: vec![] });
            f.blocks.iter().flat_map(|b| &b.insts).filter(|i| matches!(i, Inst::Load { wide: true, .. } | Inst::LoadAs { .. })).count()
        };
        let read = |op: PrimOp| prim(op, vec![Expr::Int(8)]);
        assert_eq!(left(prim(Store64, vec![Expr::Int(8), byte(any(16))]), Ty::Unit, read(LoadLen)), 1, "only the byte's word");
        for (a, b) in [(Load64, LoadLen), (LoadLen, Load64), (LoadLen, LoadLen)] {
            assert_eq!(left(read(a), Ty::I64, prim(Xor, vec![local(0), prim(Mul, vec![read(b), Expr::Int(3)])])), 1, "{a:?}, {b:?}");
        }
    }

    #[test]
    fn branches_that_are_decided_go() {
        let ways = |limit: i64| {
            let cond = Box::new(prim(Lt, vec![byte(any(8)), Expr::Int(limit)]));
            let say = |n: i64| Box::new(prim(PrintI64, vec![Expr::Int(n)]));
            let first = Expr::If { cond, then: say(1), els: say(2), result: Ty::Unit };
            let shown = Func {
                name: "f".into(),
                params: 0,
                locals: vec![Ty::Unit],
                ret: Ty::I64,
                body: Expr::Let { local: LocalId(0), val: Box::new(first), body: Box::new(Expr::Int(0)) },
            };
            let f = optimised(vec![shown], Expr::Call { func: FuncId(0), args: vec![] });
            f.blocks.iter().filter(|b| matches!(b.term, Term::Br { .. })).count()
        };
        assert_eq!([ways(0), ways(255), ways(256)], [0, 1, 0]);
        // `0 <= x && x < 1000` is one comparison without sign, and `x` may be negative.
        let x = || prim(Sub, vec![byte(any(8)), Expr::Int(5)]);
        let small = Box::new(prim(Lt, vec![x(), Expr::Int(1000)]));
        let from = Box::new(prim(Le, vec![Expr::Int(0), x()]));
        let inside = Expr::If { cond: from, then: small, els: Box::new(Expr::Bool(false)), result: Ty::Bool };
        let one = |n: i64| Box::new(prim(Load64, vec![Expr::Int(n)]));
        let f = optimised(vec![], Expr::If { cond: Box::new(inside), then: one(32), els: one(40), result: Ty::I64 });
        let asks = |b: &crate::mir::Block| {
            matches!(b.term, Term::Br { .. }) || b.insts.iter().any(|i| matches!(i, Inst::Select { .. } | Inst::Set { .. }))
        };
        assert!(f.blocks.iter().any(asks), "{:?}", f.blocks);
    }
}
