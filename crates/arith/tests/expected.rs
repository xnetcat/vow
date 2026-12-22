//! The facts programs need (must be proved at width 64) and false facts (must not be).
//! Each shape is also checked by brute force at small widths, so the expectation itself
//! is tested: everything expected to be proved is valid there, everything expected to be
//! refused is invalid there.

mod common;

use common::*;
use vow_arith::{prove, prove_width, Expr, Fact};

const I: u32 = 0;
const N: u32 = 1;
const J: u32 = 2;
const X: u32 = 3;

type Case = (&'static str, Vec<Fact>, Fact);

/// `big` stands for a constant such as 1000 that must be scaled down at small widths.
fn must_prove(big: i64) -> Vec<Case> {
    let (i, n, j) = (|| a(I), || a(N), || a(J));
    let (lo, hi) = (|| a(I), || a(N));
    let (x, y, z) = (|| a(I), || a(N), || a(J));
    vec![
        (
            "i < n => i + 1 <= n",
            vec![lt(i(), n())],
            le(add(i(), c(1)), n()),
        ),
        ("i < n => i <= n", vec![lt(i(), n())], le(i(), n())),
        (
            "0 <= i, i < n => 0 <= i + 1",
            vec![le(c(0), i()), lt(i(), n())],
            le(c(0), add(i(), c(1))),
        ),
        (
            "a <= b, b <= c => a <= c",
            vec![le(x(), y()), le(y(), z())],
            le(x(), z()),
        ),
        (
            "a < b, b <= c => a < c",
            vec![lt(x(), y()), le(y(), z())],
            lt(x(), z()),
        ),
        (
            "a <= b, b < c => a < c",
            vec![le(x(), y()), lt(y(), z())],
            lt(x(), z()),
        ),
        (
            "a < b, b < c => a < c",
            vec![lt(x(), y()), lt(y(), z())],
            lt(x(), z()),
        ),
        (
            "a < b, b < c => a + 1 < c",
            vec![lt(x(), y()), lt(y(), z())],
            lt(add(x(), c(1)), z()),
        ),
        (
            "0 < n => n - 1 < n",
            vec![lt(c(0), n())],
            lt(sub(n(), c(1)), n()),
        ),
        (
            "0 < n => 0 <= n - 1",
            vec![lt(c(0), n())],
            le(c(0), sub(n(), c(1))),
        ),
        (
            "not (i < n), i <= n => i == n",
            vec![not(lt(i(), n())), le(i(), n())],
            eq(i(), n()),
        ),
        (
            "not (a < b) => b <= a",
            vec![not(lt(x(), y()))],
            le(y(), x()),
        ),
        (
            "not (a <= b) => b < a",
            vec![not(le(x(), y()))],
            lt(y(), x()),
        ),
        ("=> a <= a", vec![], le(x(), x())),
        (
            "lo <= hi, not (lo == hi) => lo < hi",
            vec![le(lo(), hi()), not(eq(lo(), hi()))],
            lt(lo(), hi()),
        ),
        (
            "0 <= i, i < n, 0 <= j, j < i => j < n",
            vec![le(c(0), i()), lt(i(), n()), le(c(0), j()), lt(j(), i())],
            lt(j(), n()),
        ),
        (
            "0 <= lo, lo < hi => 0 <= hi - lo",
            vec![le(c(0), lo()), lt(lo(), hi())],
            le(c(0), sub(hi(), lo())),
        ),
        (
            "0 <= lo, lo < hi => hi - (lo + 1) < hi - lo",
            vec![le(c(0), lo()), lt(lo(), hi())],
            lt(sub(hi(), add(lo(), c(1))), sub(hi(), lo())),
        ),
        (
            "0 <= lo, lo < hi => 0 <= hi - (lo + 1)",
            vec![le(c(0), lo()), lt(lo(), hi())],
            le(c(0), sub(hi(), add(lo(), c(1)))),
        ),
        (
            "0 <= i, i < n, n <= big => 2 * i < 2 * big",
            vec![le(c(0), i()), lt(i(), n()), le(n(), c(big))],
            lt(mul(c(2), i()), c(2 * big)),
        ),
        (
            "0 <= i, i < n, n <= big => i * 2 + 1 < 2 * n + 1",
            vec![le(c(0), i()), lt(i(), n()), le(n(), c(big))],
            lt(add(mul(i(), c(2)), c(1)), add(mul(c(2), n()), c(1))),
        ),
        (
            "x == y, y < z => x < z",
            vec![eq(x(), y()), lt(y(), z())],
            lt(x(), z()),
        ),
        (
            "a < b, b < a => a == b + 7",
            vec![lt(x(), y()), lt(y(), x())],
            eq(x(), add(y(), c(7))),
        ),
        (
            "a < b, b < a => 0 <= x * x",
            vec![lt(x(), y()), lt(y(), x())],
            le(c(0), mul(a(X), a(X))),
        ),
        (
            "0 <= i, i < len => i < len",
            vec![le(c(0), i()), lt(i(), n())],
            lt(i(), n()),
        ),
        (
            "=> i + 1 == 1 + i",
            vec![],
            eq(add(i(), c(1)), add(c(1), i())),
        ),
        // Division by a literal (binary search's midpoint, LANGUAGE.md 9.9).
        (
            "0 <= lo, lo < hi => lo <= lo + (hi - lo) / 2",
            vec![le(c(0), lo()), lt(lo(), hi())],
            le(lo(), add(lo(), div(sub(hi(), lo()), c(2)))),
        ),
        (
            "0 <= lo, lo < hi => lo + (hi - lo) / 2 < hi",
            vec![le(c(0), lo()), lt(lo(), hi())],
            lt(add(lo(), div(sub(hi(), lo()), c(2))), hi()),
        ),
        (
            "0 <= lo, lo <= hi => lo + (hi - lo) / 2 <= hi",
            vec![le(c(0), lo()), le(lo(), hi())],
            le(add(lo(), div(sub(hi(), lo()), c(2))), hi()),
        ),
        (
            "0 <= x => 0 <= x % 7 and x % 7 < 7",
            vec![le(c(0), x())],
            lt(rem(x(), c(7)), c(7)),
        ),
        ("=> -7 < x % 7", vec![], lt(c(-7), rem(x(), c(7)))),
        ("=> x % -7 < 7", vec![], lt(rem(x(), c(-7)), c(7))),
        (
            "x < 0 => x % 3 <= 0",
            vec![lt(x(), c(0))],
            le(rem(x(), c(3)), c(0)),
        ),
        (
            "=> x == 3 * (x / 3) + x % 3",
            vec![],
            eq(x(), add(mul(c(3), div(x(), c(3))), rem(x(), c(3)))),
        ),
        (
            "0 <= x => x / 2 <= x",
            vec![le(c(0), x())],
            le(div(x(), c(2)), x()),
        ),
        (
            "0 <= x => 0 <= x / 4",
            vec![le(c(0), x())],
            le(c(0), div(x(), c(4))),
        ),
        ("=> x / 1 == x", vec![], eq(div(x(), c(1)), x())),
        ("=> x % -1 == 0", vec![], eq(rem(x(), c(-1)), c(0))),
        ("=> x / -1 == 0 - x", vec![], eq(div(x(), c(-1)), sub(c(0), x()))),
        (
            "x / y == x / y (same divisor, not a literal)",
            vec![],
            eq(div(x(), y()), div(x(), y())),
        ),
        ("=> 7 / -2 == -3", vec![], eq(div(c(7), c(-2)), c(-3))),
        ("=> -7 % 2 == -1", vec![], eq(rem(c(-7), c(2)), c(-1))),
        // Bit operations: masks (of any value, also negative), shifts, and how they relate.
        ("=> 0 <= x & 7", vec![], le(c(0), and(x(), c(7)))),
        ("=> 7 & x <= 7", vec![], le(and(c(7), x()), c(7))),
        ("=> 0 <= x & 5 <= 5 (not a power of two less one)", vec![], le(and(x(), c(5)), c(5))),
        ("0 <= x => x & 5 <= x", vec![le(c(0), x())], le(and(x(), c(5)), x())),
        ("=> x & 7 == 7 & x", vec![], eq(and(x(), c(7)), and(c(7), x()))),
        ("0 < cap => h & (cap - 1) < cap", vec![lt(c(0), y())], lt(and(x(), sub(y(), c(1))), y())),
        ("0 < cap => 0 <= h & (cap - 1)", vec![lt(c(0), y())], le(c(0), and(x(), sub(y(), c(1))))),
        (
            "0 <= lo, lo < hi => x & (hi - lo) <= hi (nonnegative by elimination)",
            vec![le(c(0), y()), lt(y(), z())],
            le(and(x(), sub(z(), y())), z()),
        ),
        ("=> x & -4 <= x", vec![], le(and(x(), c(-4)), x())),
        ("=> x - 3 <= x & -4 (x - 3 in range)", vec![le(c(0), x())], le(sub(x(), c(3)), and(x(), c(-4)))),
        ("x == y => x & z == y & z", vec![eq(x(), y())], le(and(x(), c(3)), and(y(), c(3)))),
        ("0 <= x => x & 3 == x % 4", vec![le(c(0), x())], eq(and(x(), c(3)), rem(x(), c(4)))),
        ("0 <= x < 4 => x & 3 == x", vec![le(c(0), x()), lt(x(), c(4))], eq(and(x(), c(3)), x())),
        ("=> 0 <= x >>> 1", vec![], le(c(0), shr_u(x(), c(1)))),
        ("0 <= x => x >>> 2 <= x", vec![le(c(0), x())], le(shr_u(x(), c(2)), x())),
        ("0 <= x => x >>> 2 == x / 4", vec![le(c(0), x())], eq(shr_u(x(), c(2)), div(x(), c(4)))),
        ("0 <= x => 4 * (x >>> 2) <= x", vec![le(c(0), x())], le(mul(c(4), shr_u(x(), c(2))), x())),
        ("0 <= x => x < 4 * (x >>> 2) + 4", vec![le(c(0), x())], lt(sub(x(), c(4)), mul(c(4), shr_u(x(), c(2))))),
        ("=> 4 * (x >> 2) + (x & 3) == x", vec![], eq(add(mul(c(4), shr_s(x(), c(2))), and(x(), c(3))), x())),
        ("x < 0 => x >> 1 < 0", vec![lt(x(), c(0))], lt(shr_s(x(), c(1)), c(0))),
        ("0 <= x => 0 <= x >> y <= x", vec![le(c(0), x())], le(shr_s(x(), y()), x())),
        ("0 <= x => 0 <= x >>> y", vec![le(c(0), x())], le(c(0), shr_u(x(), y()))),
        ("=> x << 2 == 4 * x", vec![], eq(shl(x(), c(2)), mul(c(4), x()))),
        ("=> x << 0 == x", vec![], eq(shl(x(), c(0)), x())),
        (
            "0 <= lo < hi => lo + ((hi - lo) >>> 1) < hi",
            vec![le(c(0), x()), lt(x(), y())],
            lt(add(x(), shr_u(sub(y(), x()), c(1))), y()),
        ),
        (
            "0 <= x, y < 4 => x ^ y < 4",
            vec![le(c(0), x()), lt(x(), c(4)), le(c(0), y()), lt(y(), c(4))],
            lt(xor(x(), y()), c(4)),
        ),
        (
            "0 <= x, y < 3 => (x | y) & 3 is in 0..4",
            vec![le(c(0), x()), lt(x(), c(3)), le(c(0), y()), lt(y(), c(3))],
            le(or(x(), y()), c(3)),
        ),
        ("=> x ^ y == y ^ x", vec![], eq(xor(x(), y()), xor(y(), x()))),
        ("=> x | y == y | x", vec![], eq(or(x(), y()), or(y(), x()))),
        ("=> x ^ x == 0", vec![], eq(xor(x(), x()), c(0))),
        ("=> x & x == x", vec![], eq(and(x(), x()), x())),
        ("=> x & -1 == x", vec![], eq(and(x(), c(-1)), x())),
        ("=> x | 0 == x", vec![], eq(or(c(0), x()), x())),
    ]
}

fn must_refuse() -> Vec<Case> {
    let (i, n, j) = (|| a(I), || a(N), || a(J));
    vec![
        ("=> i < i + 1", vec![], lt(i(), add(i(), c(1)))),
        (
            "0 <= b => a <= a + b",
            vec![le(c(0), n())],
            le(i(), add(i(), n())),
        ),
        (
            "0 <= n => 0 <= n + 1",
            vec![le(c(0), n())],
            le(c(0), add(n(), c(1))),
        ),
        (
            "a < b => a - b < 0",
            vec![lt(i(), n())],
            lt(sub(i(), n()), c(0)),
        ),
        ("=> 0 <= x * x", vec![], le(c(0), mul(a(X), a(X)))),
        (
            "0 <= i, i < len => j < len (no leak)",
            vec![le(c(0), i()), lt(i(), n())],
            lt(j(), n()),
        ),
        (
            "0 <= i, i < len => 0 <= j (no leak)",
            vec![le(c(0), i()), lt(i(), n())],
            le(c(0), j()),
        ),
        (
            "i < n => i + 2 <= n",
            vec![lt(i(), n())],
            le(add(i(), c(2)), n()),
        ),
        (
            "lo <= hi => 0 <= hi - lo",
            vec![le(i(), n())],
            le(c(0), sub(n(), i())),
        ),
        ("=> n - 1 < n", vec![], lt(sub(n(), c(1)), n())),
        (
            "=> i * 2 == i + i is valid; => i * 2 < i + i is not",
            vec![],
            lt(mul(i(), c(2)), add(i(), i())),
        ),
        (
            "=> 2 * i != 1 is valid; => 2 * i != 2 is not",
            vec![],
            not(eq(mul(c(2), i()), c(2))),
        ),
        (
            "a <= b => a <= b - 1",
            vec![le(i(), n())],
            le(i(), sub(n(), c(1))),
        ),
        // Division: truncation toward zero, the sign of the remainder, `MIN / -1`, and no
        // knowledge about a divisor that is not a literal (or is 0).
        ("=> 0 <= x % 2 (x may be negative)", vec![], le(c(0), rem(i(), c(2)))),
        (
            "x < 0 => x / 2 * 2 <= x (that is floor, not truncation)",
            vec![lt(i(), c(0))],
            le(mul(div(i(), c(2)), c(2)), i()),
        ),
        ("x < 0 => 0 < x / -1 (false only at MIN: MIN / -1 = MIN)", vec![lt(i(), c(0))], lt(c(0), div(i(), c(-1)))),
        ("x < 0 => x % -1 < 0", vec![lt(i(), c(0))], lt(rem(i(), c(-1)), c(0))),
        ("=> x % 2 < 1", vec![le(c(0), i())], lt(rem(i(), c(2)), c(1))),
        (
            "0 <= x, 0 < y => x / y <= x / 2 (y unknown)",
            vec![le(c(0), i()), lt(c(0), n())],
            le(div(i(), n()), div(i(), c(2))),
        ),
        ("=> x / 0 == 0 (division by zero is unknown)", vec![], eq(div(i(), c(0)), c(0))),
        ("=> x % 0 == x", vec![], eq(rem(i(), c(0)), i())),
        (
            "0 <= lo, lo <= hi => lo + (hi - lo) / 2 < hi (hi may be lo)",
            vec![le(c(0), i()), le(i(), n())],
            lt(add(i(), div(sub(n(), i()), c(2))), n()),
        ),
        (
            "lo < hi => lo <= lo + (hi - lo) / 2 (hi - lo may wrap)",
            vec![lt(i(), n())],
            le(i(), add(i(), div(sub(n(), i()), c(2)))),
        ),
        // Bit operations.
        ("=> x & 3 < 3", vec![], lt(and(i(), c(3)), c(3))),
        ("=> x & 3 <= x (x may be negative)", vec![], le(and(i(), c(3)), i())),
        ("=> x & 5 <= 3 (5 is not a power of two less one)", vec![], le(and(i(), c(5)), c(3))),
        (
            "0 <= x < 4, 0 <= y < 2 => x | y < 2",
            vec![le(c(0), i()), lt(i(), c(4)), le(c(0), n()), lt(n(), c(2))],
            lt(or(i(), n()), c(2)),
        ),
        ("0 <= x < 4 => 0 <= x ^ y (y may be negative)", vec![le(c(0), i()), lt(i(), c(4))], le(c(0), xor(i(), n()))),
        ("=> 0 <= x & y", vec![], le(c(0), and(i(), n()))),
        ("=> x & (cap - 1) < cap (cap may be 0)", vec![le(c(0), n())], lt(and(i(), sub(n(), c(1))), n())),
        ("=> 0 <= x & -4", vec![], le(c(0), and(i(), c(-4)))),
        ("=> x & 3 == x % 4 (x may be negative)", vec![], eq(and(i(), c(3)), rem(i(), c(4)))),
        ("=> 0 <= x >>> 0", vec![], le(c(0), shr_u(i(), c(0)))),
        ("=> 0 <= x >> 1", vec![], le(c(0), shr_s(i(), c(1)))),
        ("=> x >>> 1 <= x", vec![], le(shr_u(i(), c(1)), i())),
        ("=> x >> 1 <= x (x may be -1 or less)", vec![], le(shr_s(i(), c(1)), i())),
        ("=> x >>> 1 == x >> 1", vec![], eq(shr_u(i(), c(1)), shr_s(i(), c(1)))),
        ("=> x >> 1 == x / 2 (floor, not truncation)", vec![], eq(shr_s(i(), c(1)), div(i(), c(2)))),
        ("=> 0 <= x >>> y (y may be 0)", vec![], le(c(0), shr_u(i(), n()))),
        ("0 <= x => 0 <= x << 1 (it may wrap)", vec![le(c(0), i())], le(c(0), shl(i(), c(1)))),
        ("0 <= x => 0 <= x << y", vec![le(c(0), i())], le(c(0), shl(i(), n()))),
        ("=> x >>> y == y >>> x", vec![], eq(shr_u(i(), n()), shr_u(n(), i()))),
        (
            "0 <= x, y < 3 => x | y < 3",
            vec![le(c(0), i()), lt(i(), c(3)), le(c(0), n()), lt(n(), c(3))],
            lt(or(i(), n()), c(3)),
        ),
        ("x < 4, y < 4 => x ^ y < 4 (they may be negative)", vec![lt(i(), c(4)), lt(n(), c(4))], lt(xor(i(), n()), c(4))),
    ]
}

/// Identities that hold for wrapping arithmetic; the solver need not prove them, but any
/// proof must agree with brute force.
fn wrapping_identities() -> Vec<Case> {
    let (i, n) = (|| a(I), || a(N));
    vec![
        (
            "=> a + b - b == a",
            vec![],
            eq(sub(add(i(), n()), n()), i()),
        ),
        (
            "=> i * 2 == i + i",
            vec![],
            eq(mul(i(), c(2)), add(i(), i())),
        ),
        ("=> not (2 * i == 1)", vec![], not(eq(mul(c(2), i()), c(1)))),
    ]
}

/// Atom numbers are below 8 for the brute force.
fn small(e: &Expr) -> bool {
    !mentions(e, &|x| matches!(x, Expr::Atom(k) if *k >= 8))
}

#[test]
fn expected_proofs_at_width_64() {
    let mut missing = Vec::new();
    for (name, hyps, goal) in must_prove(1000) {
        if !prove(&hyps, &goal) {
            missing.push(name);
        }
    }
    assert!(missing.is_empty(), "not proved: {missing:#?}");
}

#[test]
fn expected_refusals_at_width_64() {
    let wrong: Vec<_> = must_refuse()
        .into_iter()
        .filter(|(_, h, g)| prove(h, g))
        .map(|c| c.0)
        .collect();
    assert!(wrong.is_empty(), "proved although false: {wrong:#?}");
}

#[test]
fn expectations_hold_by_brute_force() {
    for w in [4, 5, 6] {
        for (name, hyps, goal) in must_prove(3) {
            assert!(hyps
                .iter()
                .chain([&goal])
                .all(|f| small(&f.lhs) && small(&f.rhs)));
            assert!(
                valid(w, &hyps, &goal),
                "width {w}: expected proof is invalid: {name}"
            );
            // Not required, but the same shape should go through at small widths too.
            assert!(
                prove_width(w, &hyps, &goal),
                "width {w}: not proved: {name}"
            );
        }
        for (name, hyps, goal) in must_refuse() {
            assert!(
                !valid(w, &hyps, &goal),
                "width {w}: expected refusal is valid: {name}"
            );
            assert!(
                !prove_width(w, &hyps, &goal),
                "width {w}: proved although false: {name}"
            );
        }
        for (name, hyps, goal) in wrapping_identities() {
            assert!(
                valid(w, &hyps, &goal),
                "width {w}: identity is invalid: {name}"
            );
            // Sound either way; record what the solver does.
            println!(
                "width {w}: {name}: proved = {}",
                prove_width(w, &hyps, &goal)
            );
        }
    }
    for (name, hyps, goal) in wrapping_identities() {
        println!("width 64: {name}: proved = {}", prove(&hyps, &goal));
    }
}

#[test]
fn widths_outside_the_range_prove_nothing() {
    let goal = le(a(0), a(0));
    for w in [0, 1, 65, 128, u32::MAX] {
        assert!(!prove_width(w, &[], &goal));
    }
    assert!(prove_width(2, &[], &goal));
}

#[test]
fn constants_wrap_at_the_width() {
    // At width 4, 9 denotes -7 and 16 denotes 0.
    assert!(prove_width(4, &[], &eq(c(9), c(-7))));
    assert!(prove_width(4, &[], &eq(c(16), c(0))));
    assert!(!prove_width(4, &[], &eq(c(9), c(9 - 15))));
    assert!(prove(&[], &eq(c(i64::MAX), sub(c(i64::MIN), c(1)))));
    assert!(prove(&[], &lt(c(i64::MIN), c(i64::MAX))));
    // An atom is never above the maximum, nor below the minimum.
    assert!(prove(&[], &le(a(0), c(i64::MAX))));
    assert!(prove(&[], &le(c(i64::MIN), a(0))));
    assert!(!prove(&[], &lt(a(0), c(i64::MAX))));
}

/// The rules of LANGUAGE.md 5.3 for 64 bits, on literals and at the edges.
#[test]
fn bit_operations_at_width_64() {
    let x = || a(X);
    let is = |e: Expr, v: i64| assert!(prove(&[], &eq(e.clone(), c(v))) && !prove(&[], &eq(e.clone(), c(v ^ 1))), "{}", show_expr(&e));
    // Counts are taken modulo 64: their low six bits.
    is(shl(c(1), c(63)), i64::MIN);
    is(shl(c(1), c(64)), 1);
    is(shl(c(5), c(-1)), i64::MIN);
    is(shl(c(3), c(65)), 6);
    is(shr_u(c(-1), c(63)), 1);
    is(shr_u(c(-1), c(60)), 15);
    is(shr_u(c(-1), c(64)), -1);
    is(shr_u(c(i64::MIN), c(127)), 1);
    is(shr_s(c(i64::MIN), c(63)), -1);
    is(shr_s(c(-5), c(1)), -3);
    is(shr_s(c(-5), c(i64::MIN)), -5);
    is(and(c(-1), c(i64::MAX)), i64::MAX);
    is(and(c(i64::MIN), c(-1)), i64::MIN);
    is(or(c(i64::MIN), c(1)), i64::MIN + 1);
    is(xor(c(-1), c(i64::MIN)), i64::MAX);
    // The bounds of a shift by each count, exactly.
    for k in 1..64i64 {
        let top = ((1u64 << (64 - k)) - 1) as i64;
        for k in [k, k + 64, k - 64] {
            assert!(prove(&[], &le(c(0), shr_u(x(), c(k)))) && prove(&[], &le(shr_u(x(), c(k)), c(top))));
            assert!(!prove(&[], &lt(shr_u(x(), c(k)), c(top))));
            assert!(prove(&[le(c(0), x())], &le(shr_u(x(), c(k)), x())));
            assert!(prove(&[], &eq(shl(x(), c(k)), mul(x(), c(1i64 << (k & 63))))));
            // Without and with the low bits: exact also for the least value.
            let back = add(shl(shr_s(x(), c(k)), c(k)), and(x(), c(((1u64 << (k & 63)) - 1) as i64)));
            assert!(prove(&[], &eq(back, x())), "count {k}");
        }
    }
    for k in [0, 64, -64, i64::MIN] {
        assert!(prove(&[], &eq(shr_u(x(), c(k)), x())) && !prove(&[], &le(c(0), shr_u(x(), c(k)))));
    }
    for m in [0, 1, 6, 255, 1 << 40, i64::MAX] {
        assert!(prove(&[], &le(c(0), and(x(), c(m)))) && prove(&[], &le(and(c(m), x()), c(m))));
    }
    // A byte indexes a table of 256 entries; so does the top byte of a hash.
    assert!(prove(&[], &lt(shr_u(mul(x(), c(-7046029254386353131)), c(56)), c(256))));
}

/// Words mixed as hash functions do, in the hypotheses, do not get in the way of a goal.
#[test]
fn mixing_in_the_hypotheses_leaves_index_goals_provable() {
    let rotr = |x: Expr, k: i64| or(shr_u(x.clone(), c(k)), and(shl(x, c(32 - k)), c(0xffff_ffff)));
    let mut w = a(4);
    let mut hyps = vec![le(c(0), a(I)), lt(a(I), c(48))];
    for k in 0..6 {
        w = and(add(xor(rotr(w.clone(), 7), rotr(w.clone(), 18)), a(5)), c(0xffff_ffff));
        hyps.push(eq(a(J + k % 2), add(w.clone(), a(I))));
        if k < 2 {
            assert!(prove(&hyps, &lt(add(a(I), c(16)), c(64))), "{k}");
            assert!(prove(&hyps, &lt(w.clone(), c(1 << 32))) && !prove(&hyps, &lt(w.clone(), c(1 << 31))), "{k}");
        }
    }
}
