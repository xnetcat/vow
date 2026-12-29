//! Goals with products that follow from the equations among the hypotheses (`src/ring.rs`): each answer is checked by trying every
//! assignment at narrow widths, and a goal that is a sum of multiples of the hypotheses must be proved.

mod common;

use common::*;
use vow_arith::{prove, prove_width};

fn sum(xs: Vec<Expr>) -> Expr {
    xs.into_iter().reduce(add).unwrap_or(c(0))
}

/// What the proof by induction of `2 * (0 + 1 + .. + n) == n * (n + 1)` needs, and other closed forms of sums.
#[test]
fn closed_forms_of_sums() {
    let (s, n) = (|| a(0), || a(1));
    let before = || sub(n(), c(1));
    let gauss = [eq(mul(c(2), s()), mul(before(), add(before(), c(1))))];
    let odd = [eq(s(), mul(before(), before()))];
    let squares = [eq(mul(c(6), s()), mul(mul(before(), n()), add(mul(c(2), before()), c(1))))];
    let goals = [
        (&gauss, eq(mul(c(2), add(s(), n())), mul(n(), add(n(), c(1))))),
        (&odd, eq(add(s(), sub(mul(c(2), n()), c(1))), mul(n(), n()))),
        (&squares, eq(mul(c(6), add(s(), mul(n(), n()))), mul(mul(n(), add(n(), c(1))), add(mul(c(2), n()), c(1))))),
    ];
    for (hyps, goal) in &goals {
        assert!(prove(*hyps, goal), "{}", show(goal));
        for w in 2..=5 {
            assert!(prove_width(w, *hyps, goal) && valid(w, *hyps, goal), "width {w}: {}", show(goal));
        }
    }
    // Without the factor nothing says what the sum is: half of `2 * s` is `s` only as long as nothing wraps.
    let half = eq(s(), div(mul(before(), n()), c(2)));
    assert!(!valid(4, &gauss, &half) && !prove_width(4, &gauss, &half) && !prove(&gauss, &half));
}

/// An even number has no inverse: `2 * x == 2 * y` does not say `x == y`, and neither does a multiple of it.
#[test]
fn nothing_is_divided_by_an_even_number() {
    let (x, y, z) = (|| a(0), || a(1), || a(2));
    let hyps = [eq(mul(c(2), mul(x(), z())), mul(c(2), mul(y(), z())))];
    for goal in [eq(mul(x(), z()), mul(y(), z())), eq(mul(c(3), mul(x(), z())), mul(c(3), mul(y(), z())))] {
        assert!(!prove(&hyps, &goal));
        (2..=4).for_each(|w| assert!(!prove_width(w, &hyps, &goal)));
    }
    // An odd one has: `3 * p == 3 * q` says `p == q`.
    let hyps = [eq(mul(c(3), mul(x(), z())), mul(c(3), mul(y(), z())))];
    assert!(prove(&hyps, &eq(mul(x(), z()), mul(y(), z()))));
}

#[test]
fn random_equations_against_brute_force() {
    let (mut proved, mut refused, mut made) = (0, 0, 0);
    for seed in 0..6_000u64 {
        let w = 2 + (seed % 3) as u32;
        let mut g = Gen::new(w, 0xE9_0000 + seed);
        g.atoms = vec![0, 1, 2];
        let term = |g: &mut Gen| {
            let n = 1 + g.rng.below(2);
            let factors: Vec<Expr> = (0..n).map(|_| a(g.rng.pick(&[0, 1, 2]))).collect();
            let k = g.constant();
            mul(c(wrap(k, w)), factors.into_iter().reduce(mul).unwrap_or(c(1)))
        };
        let side = |g: &mut Gen| sum((0..1 + g.rng.below(2)).map(|_| term(g)).collect());
        let hyps: Vec<Fact> = (0..1 + g.rng.below(3)).map(|_| eq(side(&mut g), side(&mut g))).collect();
        // A sum of multiples of the hypotheses and `x * y`, which is on both sides, so that there is a product.
        let ks: Vec<i64> = hyps.iter().map(|_| wrap(g.constant(), w)).collect();
        let whole = |left: bool| {
            let of = |(h, k): (&Fact, &i64)| mul(c(*k), if left { h.lhs.clone() } else { h.rhs.clone() });
            sum(hyps.iter().zip(&ks).map(of).chain([mul(a(0), a(1))]).collect())
        };
        let mut goal = eq(whole(true), whole(false));
        let follows = g.rng.chance(40);
        if !follows {
            goal = if g.rng.chance(50) { eq(add(goal.lhs, term(&mut g)), goal.rhs) } else { eq(side(&mut g), side(&mut g)) };
        }
        let answer = prove_width(w, &hyps, &goal);
        assert!(
            !answer || valid(w, &hyps, &goal),
            "width {w}: {:?} do not give {}",
            hyps.iter().map(show).collect::<Vec<_>>(),
            show(&goal)
        );
        // Every hypothesis that has an odd coefficient is used up in the order they come in; with one even one the rest may not do.
        if follows && ks.iter().all(|k| *k != 0) && hyps.len() == 1 && has_odd(&hyps[0], w) {
            assert!(answer, "width {w}: {} must give {}", show(&hyps[0]), show(&goal));
            made += 1;
        }
        proved += usize::from(answer);
        refused += usize::from(!answer);
    }
    assert!(proved > 1_000 && refused > 1_000 && made > 300, "{proved} proved, {refused} refused, {made} had to be proved");
}

/// Whether the difference of the sides has an odd coefficient at a product of variables: some assignment makes it odd when 0 does not.
fn has_odd(h: &Fact, w: u32) -> bool {
    let at = |env: [i64; 3]| (eval(&h.lhs, w, &env) - eval(&h.rhs, w, &env)) & 1;
    (0..8).any(|k| at([k & 1, k >> 1 & 1, k >> 2]) != at([0; 3]))
}

/// Two masks one behind the other are one, however many runs of ones they have. At a width of 8 every value is tried.
#[test]
fn a_mask_of_a_mask() {
    let x = || a(0);
    let (outer, inner) = ([15, 255, 0x5555, -256], [1085102592571150095, 0x5555_5555, 0x0101_0101_0101_0101]);
    for (k, m) in inner.iter().flat_map(|k| outer.iter().map(move |m| (*k, *m))) {
        let goal = |rest: i64| eq(and(c(m), and(x(), c(k))), and(x(), c(rest)));
        assert!(prove(&[], &goal(m & k)), "{}", show(&goal(m & k)));
        assert!(!prove(&[], &goal((m & k) ^ 1)), "{}", show(&goal((m & k) ^ 1)));
    }
    for k in [0x55, 0x5B, 0x6D, 0x2A] {
        for m in (-128..128).step_by(5) {
            for rest in [m & k, m & k ^ 4, m, k] {
                let goal = eq(and(and(x(), c(k)), c(m)), and(c(rest), x()));
                let is = valid(8, &[], &goal);
                assert!(is || !prove_width(8, &[], &goal), "{}", show(&goal));
                assert!(rest != m & k || prove_width(8, &[], &goal), "{}", show(&goal));
            }
        }
        // What was known about the value between them still is.
        let less = le(and(and(x(), c(k)), c(15)), and(x(), c(k)));
        assert!(valid(8, &[], &less) && prove_width(8, &[], &less), "{}", show(&less));
    }
}
