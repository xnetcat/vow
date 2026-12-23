//! Values of many cases: `if i < 1 { .. } else { if i < 2 { .. } .. }` inside arithmetic, as
//! the value of a function looks once it is computed. What a proof needs of them is decided
//! case by case, but only where it matters.

mod common;

use common::*;
use vow_arith::{prove, prove_width_counted, Expr, Fact};

const I: u32 = 0;
const N: u32 = 1;
const J: u32 = 2;

/// `values[k]` for `k <= i < k + 1`, the first also below and the last also above.
fn table(i: &Expr, values: &[i64]) -> Expr {
    let Some((last, rest)) = values.split_last() else { return c(0) };
    let mut out = c(*last);
    for (k, v) in rest.iter().enumerate().rev() {
        out = ite(lt(i.clone(), c(k as i64 + 1)), c(*v), out);
    }
    out
}

const STEPS: [i64; 6] = [-1, 1, 2, 3, 4, -2];

/// The measure of a loop that goes on by a computed step.
fn walk(cases: usize) -> Vec<(Vec<Fact>, Fact)> {
    let values: Vec<i64> = STEPS.iter().copied().cycle().take(cases).collect();
    let step = table(&a(I), &values);
    let hyps = vec![
        lt(a(I), a(N)),
        le(c(0), a(I)),
        lt(c(0), step.clone()),
        le(step.clone(), sub(a(N), a(I))),
    ];
    let next = add(a(I), step.clone());
    vec![
        (hyps.clone(), lt(sub(a(N), next.clone()), sub(a(N), a(I)))),
        (hyps.clone(), le(c(0), sub(a(N), next.clone()))),
        (hyps.clone(), lt(a(I), next.clone())),
        // What only the cases show.
        (hyps.clone(), le(step.clone(), c(4))),
        (vec![], le(c(-2), step.clone())),
        (vec![eq(a(I), c(3))], eq(step, c(3))),
    ]
}

#[test]
fn a_step_of_many_cases() {
    for cases in [6, 12, 24] {
        for (hyps, goal) in walk(cases) {
            let (proved, steps) = prove_width_counted(64, &hyps, &goal);
            assert!(proved, "{cases} cases: {} |- {}", hyps.iter().map(show).collect::<Vec<_>>().join(", "), show(&goal));
            assert!(steps < 100_000, "{cases} cases: {} took {steps}", show(&goal));
        }
    }
}

#[test]
fn two_values_of_many_cases() {
    let (f, g) = (table(&a(I), &[3, 1, 4, 1, 5, 9, 2, 6]), table(&a(J), &[2, 7, 1, 8, 2, 8]));
    let sum = add(f.clone(), g.clone());
    assert!(prove(&[], &le(sum.clone(), c(17))));
    assert!(!prove(&[], &le(sum.clone(), c(16))));
    assert!(prove(&[], &le(c(2), sum.clone())));
    assert!(!prove(&[], &le(c(3), sum.clone())));
    // 9 is at 5 and nowhere else.
    assert!(prove(&[le(c(9), f.clone())], &eq(a(I), c(5))));
    // The same value on both sides, and one with other facts between.
    let hyps = [lt(a(N), f.clone()), le(f.clone(), add(g.clone(), c(1))), le(c(0), a(N))];
    assert!(prove(&hyps, &lt(a(N), c(9))));
    assert!(prove(&hyps, &le(sub(f, g), c(1))));
}

/// Facts about unrelated values of many cases do not matter.
#[test]
fn irrelevant_cases_are_not_split() {
    for (hyps, goal) in walk(6) {
        let mut all = hyps.clone();
        for k in 10..20 {
            let other = table(&a(k), &[5, 3, 8, 1, 7, 2]);
            all.push(lt(a(k + 10), other.clone()));
            all.push(lt(c(1), add(other, a(k + 10))));
        }
        let (alone, with) = (prove_width_counted(64, &hyps, &goal), prove_width_counted(64, &all, &goal));
        assert!(alone.0 && with.0, "{}: {} steps alone, {} with others", show(&goal), alone.1, with.1);
        assert!(with.1 < 200_000, "{}: {} steps alone, {} with others", show(&goal), alone.1, with.1);
    }
}

#[test]
fn the_same_by_brute_force() {
    let mut proved = 0;
    for w in [3, 4, 5] {
        for cases in [3, 6, 8] {
            for (hyps, goal) in walk(cases) {
                let valid = valid(w, &hyps, &goal);
                let found = prove_width_counted(w, &hyps, &goal).0;
                assert!(valid || !found, "width {w}: {}", show(&goal));
                proved += u32::from(found);
            }
        }
    }
    assert!(proved > 30, "{proved}");
}
