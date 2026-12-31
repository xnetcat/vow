//! What is said about goals that are not proved: the values really falsify them, and the
//! missing facts really prove them.

mod common;
use common::*;
use vow_arith::{explain, prove, Unknown};

/// The values found, by atom, and the missing facts.
fn of(hyps: &[Fact], goal: &Fact) -> (Vec<i64>, Vec<Fact>) {
    assert!(!prove(hyps, goal), "{goal:?} is proved");
    let e = explain(hyps, goal);
    let values = e.counterexample.unwrap_or_default();
    if !e.missing.is_empty() {
        assert!(prove(&[hyps, &e.missing].concat(), goal), "{:?} do not help {goal:?}", e.missing);
        assert!(!prove(&[hyps, &e.missing].concat(), &lt(c(0), c(0))), "{:?} are absurd", e.missing);
        assert!(e.missing.iter().all(|f| !prove(hyps, f)), "one of {:?} is known", e.missing);
    }
    (values.into_iter().filter(|(u, _)| matches!(u, Unknown::Atom(_))).map(|(_, x)| x).collect(), e.missing)
}

#[test]
fn the_missing_side_of_a_range() {
    let (i, n) = (a(0), a(1));
    let (values, missing) = of(&[lt(i.clone(), n.clone())], &le(c(0), i.clone()));
    assert_eq!(values.len(), 2);
    assert!(values[0] < 0 && values[0] < values[1]);
    // Nothing simpler than the goal itself would prove it.
    assert_eq!(missing, []);
    // `i + 1 <= n` follows from `i < n`.
    let goal = le(add(i.clone(), c(1)), n.clone());
    assert_eq!(of(&[le(c(0), i.clone())], &goal).1, [lt(i, n)]);
}

#[test]
fn a_sum_that_may_wrap() {
    let i = a(0);
    let goal = lt(i.clone(), add(i.clone(), c(1)));
    let (values, missing) = of(&[le(c(0), i.clone())], &goal);
    assert_eq!(values, [i64::MAX]);
    assert_eq!(missing, [le(i.clone(), c(1_000_000_000))]);
    let sum = |x: &Expr, y: &Expr| add(x.clone(), y.clone());
    let wraps = |hyps: &[Fact], goal: &Fact| explain(hyps, goal).wraps;
    assert_eq!(wraps(&[le(c(0), i.clone())], &goal), Some((sum(&i, &c(1)), i64::MIN)));
    // Tests of a sum say less than they seem to: the values are at the edge, and the test of
    // a difference is what helps.
    let (k, n) = (a(1), a(2));
    let hyps = [le(c(0), i.clone()), lt(i.clone(), n.clone()), lt(c(0), k.clone()), lt(k.clone(), c(9)), lt(sum(&i, &k), n.clone())];
    let goal = le(c(0), sum(&i, &k));
    let (values, missing) = of(&hyps, &goal);
    assert!(values[0].checked_add(values[1]).is_none(), "{values:?}");
    assert_eq!(missing, [lt(i.clone(), sub(n.clone(), k.clone()))]);
    let hyps = [le(c(0), i.clone()), le(c(0), n.clone()), lt(sum(&i, &c(1)), n.clone())];
    let (values, missing) = of(&hyps, &lt(i.clone(), n.clone()));
    assert_eq!((values, missing), (vec![i64::MAX, 0], vec![lt(i.clone(), sub(n.clone(), c(1)))]));
    assert_eq!(wraps(&hyps, &lt(i.clone(), n)), Some((sum(&i, &c(1)), i64::MIN)));
}

/// An index that moves on by a number of which nothing is known: both of its bounds at once, and only the one that is missing when the other is known.
#[test]
fn an_index_that_moves_on() {
    let (i, k, n) = (a(0), a(1), a(2));
    let room = le(k.clone(), sub(n.clone(), i.clone()));
    for less in [lt(i.clone(), n.clone()), le(i.clone(), n.clone())] {
        let hyps = [le(c(0), i.clone()), less];
        for sum in [add(i.clone(), k.clone()), add(k.clone(), i.clone())] {
            for (goal, both) in [(le(c(0), sum.clone()), true), (le(sum, n.clone()), false)] {
                let missing = if both { vec![le(c(0), k.clone()), room.clone()] } else { vec![room.clone()] };
                assert_eq!(of(&hyps, &goal).1, missing, "{goal:?}");
                let known = [&hyps[..], &[le(c(1), k.clone())]].concat();
                assert_eq!(of(&known, &goal).1, std::slice::from_ref(&room), "{goal:?}");
            }
        }
    }
}

/// What is said to be missing is no way to say that two values are equal, and no literal
/// that is only a factor.
#[test]
fn what_is_missing_is_likely() {
    let (balance, amount, i, n) = (a(0), a(1), a(0), a(1));
    let hyps = [lt(c(0), amount.clone()), le(amount.clone(), balance.clone())];
    let goal = le(sub(balance.clone(), amount), c(1000));
    assert_eq!(of(&hyps, &goal).1, [le(balance, c(1000))]);
    let right = add(mul(c(2), i.clone()), c(1));
    let hyps = [le(c(0), i.clone()), lt(i.clone(), n.clone()), lt(right.clone(), n)];
    assert_eq!(of(&hyps, &le(c(0), right)).1, [le(i, c(1_000_000_000))]);
}

/// The part of a text up to `j`: what is asked for is not what is known, and no more than is needed. Of a goal that is proved nothing is missing.
#[test]
fn what_is_known_is_not_missing() {
    let (i, j, n) = (a(0), a(1), a(2));
    let known = [le(c(0), i.clone()), lt(i.clone(), j.clone()), le(c(0), n.clone())];
    assert_eq!(of(&known, &le(c(0), sub(n.clone(), j.clone()))).1, [le(j.clone(), n.clone())]);
    assert_eq!(of(&known, &le(c(0), sub(n.clone(), add(i.clone(), c(1))))).1, [le(j.clone(), n.clone())]);
    let next = lt(sub(n.clone(), add(i.clone(), c(1))), sub(n.clone(), i.clone()));
    assert!(prove(&known, &next) && explain(&known, &next).missing.is_empty());
    assert_eq!(of(&known[..2], &next).1, [le(c(0), n)]);
}

/// The place of a cell of a table: the product may wrap, and is small when both sizes are.
#[test]
fn a_product_that_may_wrap() {
    let (r, col, h, w) = (a(0), a(1), a(2), a(3));
    let hyps = [le(c(0), r.clone()), lt(r.clone(), h.clone()), le(c(0), col.clone()), lt(col.clone(), w.clone())];
    for goal in
        [le(c(0), add(mul(r.clone(), w.clone()), col.clone())), lt(add(mul(r.clone(), w.clone()), col.clone()), mul(h.clone(), w.clone()))]
    {
        let (values, missing) = of(&hyps, &goal);
        assert!(
            values.len() == 4
                && values[0]
                    .checked_mul(values[3])
                    .and_then(|p| p.checked_add(values[1]))
                    .is_none_or(|_| values[2].checked_mul(values[3]).is_none()),
            "{values:?}"
        );
        assert_eq!(missing.len(), 2, "{missing:?}");
    }
}

#[test]
fn simple_values_are_preferred() {
    let (x, y) = (a(0), a(1));
    assert_eq!(of(&[], &lt(x.clone(), y.clone())).0, [0, 0]);
    assert_eq!(of(&[lt(c(10), x.clone())], &lt(x.clone(), c(20))).0, [20]);
    let (values, _) = of(&[eq(mul(x.clone(), y.clone()), c(42)), lt(c(1), x.clone())], &lt(y.clone(), c(0)));
    assert!(values[0] * values[1] == 42 && values[0] > 1, "{values:?}");
}

/// A goal that is true but beyond the solver has no counterexample.
#[test]
fn no_values_for_a_true_goal() {
    let (x, y, z) = (a(0), a(1), a(2));
    let cube = |v: &Expr| mul(v.clone(), mul(v.clone(), v.clone()));
    let small = |v: &Expr| [lt(c(0), v.clone()), lt(v.clone(), c(1000))];
    let hyps = [small(&x), small(&y), small(&z)].concat();
    let goal = not(eq(add(cube(&x), cube(&y)), cube(&z)));
    assert!(!prove(&hyps, &goal));
    assert_eq!(explain(&hyps, &goal).counterexample, None);
}

/// The slots of `common::eval`: the atoms, then the flags.
fn slots(values: &[(Unknown, i64)]) -> Vec<i64> {
    let mut env = vec![0; 10];
    for (u, x) in values {
        match u {
            Unknown::Atom(a) => env[*a as usize] = *x,
            Unknown::Flag(a) => env[FLAGS + *a as usize] = *x,
        }
    }
    env
}

/// Random problems on 64 bits: what the solver proves has no counterexample that the search
/// or evaluation at random and extreme values finds, and for what it does not prove the
/// search mostly finds one. `VOW_ARITH_WIDE` is the number of problems.
#[test]
fn random_problems_on_64_bits() {
    let count: u64 = std::env::var("VOW_ARITH_WIDE").ok().and_then(|n| n.parse().ok()).unwrap_or(4000);
    let threads = 4;
    let parts: Vec<(u64, u64, u64)> = std::thread::scope(|s| {
        let work: Vec<_> =
            (0..threads).map(|t| s.spawn(move || (t..count).step_by(threads as usize).map(one_problem).collect::<Vec<_>>())).collect();
        work.into_iter().flat_map(|w| w.join().expect("no panic")).collect()
    });
    let sum = |f: fn(&(u64, u64, u64)) -> u64| parts.iter().map(f).sum::<u64>();
    let (proved, refuted, open) = (sum(|p| p.0), sum(|p| p.1), sum(|p| p.2));
    println!("{proved} proved, {refuted} with a counterexample, {open} open");
    assert!(proved * 5 > count && refuted > open * 4, "{proved} {refuted} {open}");
}

fn one_problem(i: u64) -> (u64, u64, u64) {
    let (hyps, goal) = Gen::new(64, i.wrapping_mul(0x2545_F491_4F6C_DD1D) ^ 0x51).problem();
    let proved = prove(&hyps, &goal);
    let falsifies = |env: &[i64]| hyps.iter().all(|h| holds(h, 64, env)) && !holds(&goal, 64, env);
    let e = explain(&hyps, &goal);
    if let Some(values) = &e.counterexample {
        let env = slots(values);
        assert!(falsifies(&env), "not a counterexample: {hyps:?} |- {goal:?} at {env:?}");
        assert!(!proved, "proved although false: {hyps:?} |- {goal:?} at {env:?}");
        return (0, 1, 0);
    }
    assert!(e.missing.iter().all(|f| !proved && !prove(&hyps, f)), "one of {:?} is known: {hyps:?} |- {goal:?}", e.missing);
    if !proved && !e.missing.is_empty() {
        assert!(prove(&[&hyps[..], &e.missing].concat(), &goal), "{:?} do not help", e.missing);
    }
    let mut rng = Rng::new(i);
    let near = [0, 1, -1, 2, 7, 63, 64, i64::MAX, i64::MIN, 1 << 32, 0xffff_ffff];
    for _ in 0..200 {
        let env: Vec<i64> = (0..10)
            .map(|k| match rng.below(3) {
                _ if k >= FLAGS => rng.below(2) as i64,
                0 => rng.next() as i64,
                1 => (rng.next() as i64) >> rng.below(64),
                _ => near[rng.below(near.len() as u64) as usize].wrapping_add(rng.below(3) as i64 - 1),
            })
            .collect();
        assert!(!proved || !falsifies(&env), "proved although false: {hyps:?} |- {goal:?} at {env:?}");
    }
    (u64::from(proved), 0, u64::from(!proved))
}
