//! Deep, huge and extreme problems never panic and always answer within a bounded amount
//! of work. The bound that matters is deterministic: the solver counts its steps and gives
//! up at `MAX_STEPS`, and these tests check that count. Wall-clock time is only a very
//! generous sanity limit, so that a loaded machine cannot make them fail.

mod common;

use common::*;
use std::time::{Duration, Instant};
use vow_arith::{prove, prove_width_counted, Expr, Fact, Rel, MAX_STEPS};

/// A sanity limit only (debug build, loaded machine); see the module documentation.
const LIMIT: Duration = Duration::from_secs(60);

/// The answer, the time taken, and the steps of work taken, which are checked against
/// the solver's bound.
fn timed(w: u32, hyps: &[Fact], goal: &Fact) -> (bool, Duration) {
    let start = Instant::now();
    let (r, steps) = prove_width_counted(w, hyps, goal);
    assert!(steps <= MAX_STEPS, "{steps} steps exceed the bound {MAX_STEPS}");
    STEPS.with(|s| s.set(s.get().max(steps)));
    (r, start.elapsed())
}

thread_local! {
    /// The most steps one problem took on this thread.
    static STEPS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

fn most_steps() -> u64 {
    STEPS.with(|s| s.get())
}

/// Runs `f` on a thread with a large stack, since building and dropping deep `Expr`
/// trees recurses in the test itself (the solver does not).
fn big_stack(f: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(f)
        .expect("spawn")
        .join()
        .expect("test thread panicked");
}

#[test]
fn deep_terms_give_up_without_overflowing_the_stack() {
    big_stack(|| {
        for depth in [200, 5_000, 200_000] {
            let mut left = a(0);
            let mut right = a(0);
            for k in 0..depth {
                left = add(left, c(1));
                right = Expr::Sub(Box::new(c(k)), Box::new(right));
            }
            let goal = le(left, right);
            let (r, t) = timed(64, &[], &goal);
            assert!(!r && t < LIMIT, "depth {depth}: {r} in {t:?}");
        }
    });
}

#[test]
fn moderately_deep_terms_are_still_handled() {
    // a + 1 + 1 + ... (60 times) <= a + 60, given a <= 0.
    let mut e = a(0);
    for _ in 0..60 {
        e = add(e, c(1));
    }
    assert!(prove(&[le(a(0), c(0))], &lt(e.clone(), add(a(0), c(61)))));
    // Both sides wrap to the same value, so this holds even without the hypothesis...
    assert!(prove(&[], &eq(e.clone(), add(a(0), c(60)))));
    // ...but this does not: it fails when a + 60 is the maximum.
    assert!(!prove(&[], &lt(e, add(a(0), c(61)))));
    // The same shapes, checked by brute force at width 5 (a chain of 9).
    let mut e5 = a(0);
    for _ in 0..9 {
        e5 = add(e5, c(1));
    }
    assert!(valid(5, &[], &eq(e5.clone(), add(a(0), c(9)))));
    assert!(!valid(5, &[], &lt(e5, add(a(0), c(10)))));
}

#[test]
fn huge_problems_answer_within_the_step_bound() {
    let mut worst = Duration::ZERO;
    let mut rng = Rng::new(7);
    for round in 0..40u64 {
        let w = if round % 2 == 0 {
            64
        } else {
            2 + (round % 63) as u32
        };
        let atoms = 1 + rng.below(60) as u32;
        let nhyps = rng.below(400) as usize;
        let mut g = Gen::new(w, round);
        g.atoms = (0..atoms).collect();
        let mut hyp = |rng: &mut Rng| {
            let x = a(rng.below(u64::from(atoms)) as u32);
            let y = a(rng.below(u64::from(atoms)) as u32);
            let rel = rng.pick(&[Rel::Eq, Rel::Lt, Rel::Le]);
            let lhs = match rng.below(4) {
                0 => add(x, mul(c(rng.below(1000) as i64 - 500), y.clone())),
                1 => sub(x, g.expr(3)),
                2 => mul(x, y.clone()),
                _ => x,
            };
            Fact {
                rel,
                lhs,
                rhs: add(y, c(rng.below(5) as i64)),
                holds: rng.chance(80),
            }
        };
        let hyps: Vec<Fact> = (0..nhyps).map(|_| hyp(&mut rng)).collect();
        let goal = hyp(&mut rng);
        let (_, t) = timed(w, &hyps, &goal);
        worst = worst.max(t);
        assert!(
            t < LIMIT,
            "round {round}: {nhyps} hyps over {atoms} atoms took {t:?}"
        );
    }
    println!("worst time on huge problems: {worst:?}, most steps {}", most_steps());
}

#[test]
fn chains_and_dense_systems_answer_within_the_step_bound() {
    // x0 < x1 < ... < x99 and the goal x0 < x99: long chains.
    let chain: Vec<Fact> = (0..100).map(|k| lt(a(k), a(k + 1))).collect();
    let (_, t) = timed(64, &chain, &lt(a(0), a(100)));
    assert!(t < LIMIT, "chain took {t:?}");
    let (r, _) = timed(64, &chain[..20], &lt(a(0), a(20)));
    assert!(r, "a 20-step chain should be proved");
    // Every pair of 12 atoms related, with disequalities to split.
    let mut dense = Vec::new();
    for x in 0..12 {
        for y in 0..12 {
            if x != y {
                dense.push(le(
                    add(a(x), c(i64::from(x))),
                    add(a(y), c(i64::from(y) * 3)),
                ));
                dense.push(not(eq(a(x), a(y))));
            }
        }
    }
    let (_, t) = timed(64, &dense, &lt(a(0), a(11)));
    assert!(t < LIMIT, "dense took {t:?}");
}

#[test]
fn extreme_constants_do_not_overflow_the_solver() {
    let ext = [i64::MIN, i64::MIN + 1, -1, 0, 1, i64::MAX - 1, i64::MAX];
    let mut rng = Rng::new(3);
    for _ in 0..20_000 {
        let mut e = || {
            let mut t = if rng.chance(50) {
                a(rng.below(3) as u32)
            } else {
                c(rng.pick(&ext))
            };
            for _ in 0..rng.below(6) {
                let k = c(rng.pick(&ext));
                t = match rng.below(3) {
                    0 => add(t, k),
                    1 => sub(k, t),
                    _ => mul(t, k),
                };
            }
            t
        };
        let hyps = vec![le(e(), e()), lt(e(), e()), not(eq(e(), e()))];
        let goal = fact(Rel::Le, e(), e());
        let (_, t) = timed(64, &hyps, &goal);
        assert!(t < LIMIT);
    }
}

#[test]
fn dense_exact_systems_answer_within_the_step_bound() {
    // Bounded atoms keep every sum exact, so elimination runs on large dense systems.
    let mut worst = Duration::ZERO;
    let mut rng = Rng::new(11);
    for round in 0..60 {
        let atoms = 4 + rng.below(14) as u32;
        let mut hyps: Vec<Fact> = (0..atoms)
            .flat_map(|k| [le(c(-1000), a(k)), le(a(k), c(1000))])
            .collect();
        for _ in 0..(10 + rng.below(50)) {
            let mut lhs = c(rng.below(20) as i64 - 10);
            for _ in 0..3 {
                let term = mul(
                    c(rng.below(11) as i64 - 5),
                    a(rng.below(u64::from(atoms)) as u32),
                );
                lhs = add(lhs, term);
            }
            let rel = rng.pick(&[Rel::Le, Rel::Lt, Rel::Eq]);
            let f = fact(rel, lhs, a(rng.below(u64::from(atoms)) as u32));
            hyps.push(if rng.chance(15) { not(f) } else { f });
        }
        let goal = lt(a(0), add(a(1), c(rng.below(5) as i64)));
        let (_, t) = timed(64, &hyps, &goal);
        worst = worst.max(t);
        assert!(
            t < LIMIT,
            "round {round}: {} hyps over {atoms} atoms took {t:?}",
            hyps.len()
        );
    }
    println!("worst time on dense exact systems: {worst:?}, most steps {}", most_steps());
}

#[test]
fn wide_constraints_answer_within_the_step_bound() {
    // Long sums over many bounded atoms: every combination is expensive.
    let mut worst = Duration::ZERO;
    let mut rng = Rng::new(5);
    for round in 0..20 {
        let atoms = 40 + rng.below(60) as u32;
        let mut hyps: Vec<Fact> = (0..atoms)
            .flat_map(|k| [le(c(-100), a(k)), le(a(k), c(100))])
            .collect();
        for _ in 0..(20 + rng.below(40)) {
            let mut lhs = a(rng.below(u64::from(atoms)) as u32);
            for _ in 0..(5 + rng.below(25)) {
                let term = mul(
                    c(rng.below(7) as i64 - 3),
                    a(rng.below(u64::from(atoms)) as u32),
                );
                lhs = add(lhs, term);
            }
            hyps.push(fact(
                rng.pick(&[Rel::Le, Rel::Eq]),
                lhs,
                c(rng.below(9) as i64 - 4),
            ));
        }
        for k in 0..4 {
            hyps.push(not(eq(a(k), a(k + 1))));
        }
        let goal = eq(a(0), a(1));
        let (_, t) = timed(64, &hyps, &goal);
        worst = worst.max(t);
        assert!(
            t < LIMIT,
            "round {round}: {} hyps over {atoms} atoms took {t:?}",
            hyps.len()
        );
    }
    println!("worst time on wide constraints: {worst:?}, most steps {}", most_steps());
}

/// The step count is deterministic: the same problem takes the same steps every time, and
/// a problem far beyond the budget stops at exactly the budget, giving up.
#[test]
fn the_step_count_is_deterministic_and_bounded() {
    let mut rng = Rng::new(17);
    let atoms = 16;
    let mut hyps: Vec<Fact> = (0..atoms).flat_map(|k| [le(c(-1000), a(k)), le(a(k), c(1000))]).collect();
    for _ in 0..60 {
        let mut lhs = c(rng.below(20) as i64 - 10);
        for _ in 0..3 {
            lhs = add(lhs, mul(c(rng.below(11) as i64 - 5), a(rng.below(u64::from(atoms)) as u32)));
        }
        let f = fact(rng.pick(&[Rel::Le, Rel::Lt, Rel::Eq]), lhs, a(rng.below(u64::from(atoms)) as u32));
        hyps.push(if rng.chance(15) { not(f) } else { f });
    }
    let goal = lt(a(0), add(a(1), c(2)));
    let first = prove_width_counted(64, &hyps, &goal);
    for _ in 0..3 {
        assert_eq!(prove_width_counted(64, &hyps, &goal), first);
    }
    assert!(first.1 <= MAX_STEPS);
    // Midpoints with division: proved, and well within the budget.
    let (lo, hi) = (a(0), a(1));
    let mid = add(lo.clone(), div(sub(hi.clone(), lo.clone()), c(2)));
    let (r, steps) = prove_width_counted(64, &[le(c(0), lo.clone()), lt(lo.clone(), hi.clone())], &lt(mid, hi));
    assert!(r, "midpoint below hi");
    assert!(steps < MAX_STEPS / 100, "{steps} steps for a midpoint");
}
