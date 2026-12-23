//! What the solver has to prove about products, conditions and bits: the facts that matrix,
//! image, hashing and encoding programs need, and false ones next to them. Each is checked
//! by brute force at narrow widths, where it must be proved too (or refused).

mod common;

use common::*;
use vow_arith::{prove, prove_width};

type Case = (&'static str, Vec<Fact>, Fact);

const R: u32 = 0;
const H: u32 = 1;
const C: u32 = 5;
const W: u32 = 2;

/// `0 <= r < h`, `0 <= c < w`.
fn cell() -> Vec<Fact> {
    vec![le(c(0), a(R)), lt(a(R), a(H)), le(c(0), a(C)), lt(a(C), a(W))]
}

fn with(mut hyps: Vec<Fact>, more: Vec<Fact>) -> Vec<Fact> {
    hyps.extend(more);
    hyps
}

/// The bounds that keep `h * w` in range when `max` is the largest number: by two literals.
fn literal_bounds(max: i64) -> Vec<Fact> {
    let side = (max as f64).sqrt() as i64;
    vec![le(a(H), c(side)), le(a(W), c(side))]
}

fn both(x: Fact, y: Fact) -> Expr {
    ite(x, truth(y), c(0))
}
fn either(x: Fact, y: Fact) -> Expr {
    ite(x, c(1), truth(y))
}
fn is(e: Expr) -> Fact {
    eq(e, c(1))
}
fn is_not(e: Expr) -> Fact {
    eq(e, c(0))
}

fn must_prove(w: u32) -> Vec<Case> {
    let max = max_of(w);
    let (r, h, k, wd) = (|| a(R), || a(H), || a(C), || a(W));
    let at = || add(mul(r(), wd()), k());
    let area = || mul(h(), wd());
    let by_division = || vec![le(h(), div(c(max), wd()))];
    let checked = || vec![eq(div(area(), wd()), h())];
    vec![
        // Polynomials modulo 2^bits.
        ("g * (a + b) == g * a + g * b", vec![], eq(mul(r(), add(h(), k())), add(mul(r(), h()), mul(r(), k())))),
        ("x * y == y * x", vec![], eq(mul(r(), h()), mul(h(), r()))),
        ("(x * y) * z == x * (z * y)", vec![], eq(mul(mul(r(), h()), k()), mul(r(), mul(k(), h())))),
        (
            "(x + y) * (x - y) == x * x - y * y",
            vec![],
            eq(mul(add(r(), h()), sub(r(), h())), sub(mul(r(), r()), mul(h(), h()))),
        ),
        ("(x + 1) * (x + 1) == x * x + 2 * x + 1", vec![], {
            let y = || add(r(), c(1));
            eq(mul(y(), y()), add(add(mul(r(), r()), mul(c(2), r())), c(1)))
        }),
        ("0 - (x - y) == y - x", vec![], eq(sub(c(0), sub(r(), h())), sub(h(), r()))),
        ("n == x * y => n * z == x * (y * z)", vec![eq(wd(), mul(r(), h()))], eq(mul(wd(), k()), mul(r(), mul(h(), k())))),
        ("x == y => x * z == y * z", vec![eq(r(), h())], eq(mul(r(), k()), mul(h(), k()))),
        ("x == 3 * y + 1 => x * z == 3 * (y * z) + z", vec![eq(r(), add(mul(c(3), h()), c(1)))], {
            eq(mul(r(), k()), add(mul(c(3), mul(h(), k())), k()))
        }),
        ("not (2 * x == 2 * y + 1)", vec![], not(eq(mul(c(2), r()), add(mul(c(2), h()), c(1))))),
        ("x << 2 == x * 4", vec![], eq(shl(r(), c(2)), mul(r(), c(4)))),
        // The index of a cell.
        ("cell, bounded sides => r * w + c < h * w", with(cell(), literal_bounds(max)), lt(at(), area())),
        ("cell, bounded sides => 0 <= r * w + c", with(cell(), literal_bounds(max)), le(c(0), at())),
        ("cell, h <= max / w => r * w + c < h * w", with(cell(), by_division()), lt(at(), area())),
        ("cell, h <= max / w => 0 <= r * w + c", with(cell(), by_division()), le(c(0), at())),
        ("cell, (h * w) / w == h => r * w + c < h * w", with(cell(), checked()), lt(at(), area())),
        ("cell, (h * w) / w == h => 0 <= r * w + c", with(cell(), checked()), le(c(0), at())),
        ("cell, n == h * w, bounded sides => r * w + c < n", {
            with(with(cell(), literal_bounds(max)), vec![eq(a(3), area())])
        }, lt(at(), a(3))),
        ("cell, bounded sides => r * w <= (h - 1) * w", with(cell(), literal_bounds(max)), le(mul(r(), wd()), mul(sub(h(), c(1)), wd()))),
        ("cell => c + w * r is the same index", cell(), eq(add(k(), mul(wd(), r())), at())),
        ("cell, bounded sides => (r * w + c) / w == r", with(cell(), literal_bounds(max)), eq(div(at(), wd()), r())),
        ("cell, bounded sides => (r * w + c) % w == c", with(cell(), literal_bounds(max)), eq(rem(at(), wd()), k())),
        // Monotonicity.
        (
            "0 <= x <= y, 0 <= z, y * z in range => x * z <= y * z",
            vec![le(c(0), r()), le(r(), h()), le(c(0), wd()), le(h(), c(3)), le(wd(), c(max / 3))],
            le(mul(r(), wd()), mul(h(), wd())),
        ),
        (
            "0 <= x, 0 <= y, bounded => 0 <= x * y",
            with(vec![le(c(0), h()), le(c(0), wd())], literal_bounds(max)),
            le(c(0), area()),
        ),
        // Division by an unknown.
        ("0 < y => x % y < y", vec![lt(c(0), h())], lt(rem(r(), h()), h())),
        ("0 <= x, 0 < y => 0 <= x % y", vec![le(c(0), r()), lt(c(0), h())], le(c(0), rem(r(), h()))),
        ("0 <= x, 0 < y => x % y <= x", vec![le(c(0), r()), lt(c(0), h())], le(rem(r(), h()), r())),
        ("0 <= x, 0 < y => x / y <= x", vec![le(c(0), r()), lt(c(0), h())], le(div(r(), h()), r())),
        ("0 <= x, 0 < y => (x / y) * y <= x", vec![le(c(0), r()), lt(c(0), h())], le(mul(div(r(), h()), h()), r())),
        ("0 < y => x == (x / y) * y + x % y", vec![lt(c(0), h())], eq(r(), add(mul(div(r(), h()), h()), rem(r(), h())))),
        ("0 < y => -y < x % y", vec![lt(c(0), h())], lt(sub(c(0), h()), rem(r(), h()))),
        ("0 <= x < y => x % y == x", vec![le(c(0), r()), lt(r(), h())], eq(rem(r(), h()), r())),
        (
            "0 <= x <= z, 0 < y => x / y <= z / y",
            vec![le(c(0), r()), le(r(), k()), lt(c(0), h())],
            le(div(r(), h()), div(k(), h())),
        ),
        ("0 < x => x / 2 < x", vec![lt(c(0), r())], lt(div(r(), c(2)), r())),
        // `if` inside arithmetic: minimum, maximum, absolute value.
        ("min(x, y) <= x", vec![], le(ite(lt(r(), h()), r(), h()), r())),
        ("min(x, y) <= y", vec![], le(ite(lt(r(), h()), r(), h()), h())),
        ("y <= max(x, y)", vec![], le(h(), ite(lt(r(), h()), h(), r()))),
        ("0 <= x, 0 <= y => 0 <= min(x, y)", vec![le(c(0), r()), le(c(0), h())], le(c(0), ite(lt(r(), h()), r(), h()))),
        (
            "0 <= i, 0 < n => n - 1 - min(i, n - 1) is an index",
            vec![le(c(0), r()), lt(c(0), h())],
            le(c(0), sub(sub(h(), c(1)), ite(lt(r(), sub(h(), c(1))), r(), sub(h(), c(1))))),
        ),
        ("-max <= x => 0 <= |x|", vec![le(c(-max), r())], le(c(0), ite(lt(r(), c(0)), sub(c(0), r()), r()))),
        (
            "x < min(y, z) => x < y",
            vec![lt(r(), ite(lt(h(), k()), h(), k()))],
            lt(r(), h()),
        ),
        // Conditions joined by "and", "or" and "not".
        ("a && b => a", vec![is(both(lt(r(), h()), lt(h(), k())))], lt(r(), h())),
        ("a && b => b", vec![is(both(lt(r(), h()), lt(h(), k())))], lt(h(), k())),
        ("not (a || b) => not b", vec![is_not(either(lt(r(), h()), lt(h(), k())))], le(k(), h())),
        (
            "not (x < 0 || 9 < x) => x is a digit",
            vec![is_not(either(lt(r(), c(0)), lt(c(6), r())))],
            is(both(le(c(0), r()), lt(r(), c(7)))),
        ),
        (
            "x == 1 || x == 3 => 0 < x",
            vec![is(either(eq(r(), c(1)), eq(r(), c(3))))],
            lt(c(0), r()),
        ),
        ("not (a && b), a => not b", vec![is_not(both(lt(r(), h()), lt(h(), k()))), lt(r(), h())], le(k(), h())),
        ("!!a => a", vec![is(ite(is(ite(lt(r(), h()), c(0), c(1))), c(0), c(1)))], lt(r(), h())),
        ("flag && x < y => flag", vec![is(ite(is(flag(0)), truth(lt(r(), h())), c(0)))], is(flag(0))),
        ("=> flag <= 1", vec![], le(flag(0), c(1))),
        ("flag == other flag, other => flag", vec![eq(flag(0), flag(1)), is(flag(1))], is(flag(0))),
        // Bits: fields that do not overlap, masks and rotations.
        (
            "0 <= b < 4 => (x << 2 | b) & 3 == b",
            vec![le(c(0), h()), lt(h(), c(4))],
            eq(and(or(shl(r(), c(2)), h()), c(3)), h()),
        ),
        (
            "0 <= b < 4 => (x << 2 | b) == 4 * x + b",
            vec![le(c(0), h()), lt(h(), c(4))],
            eq(or(shl(r(), c(2)), h()), add(mul(c(4), r()), h())),
        ),
        (
            "0 <= x < 4, 0 <= b < 2 => (x << 1 | b) >> 1 == x",
            vec![le(c(0), r()), lt(r(), c(4)), le(c(0), h()), lt(h(), c(2))],
            eq(shr_u(or(shl(r(), c(1)), h()), c(1)), r()),
        ),
        (
            "0 <= x < 3, 0 <= b < 2 => x << 1 | b < 6",
            vec![le(c(0), r()), lt(r(), c(3)), le(c(0), h()), lt(h(), c(2))],
            lt(or(shl(r(), c(1)), h()), c(6)),
        ),
        ("(x >> 1) & 3 == x >> 1 for 0 <= x < 8", vec![le(c(0), r()), lt(r(), c(8))], eq(and(shr_u(r(), c(1)), c(3)), shr_u(r(), c(1)))),
        ("(x & 6) == 2 * ((x >> 1) & 3)", vec![], eq(and(r(), c(6)), mul(c(2), and(shr_s(r(), c(1)), c(3))))),
        ("(x >> 1) >> 1 == x >> 2", vec![], eq(shr_s(shr_s(r(), c(1)), c(1)), shr_s(r(), c(2)))),
        ("(x & 3) & 1 == x & 1", vec![], eq(and(and(r(), c(3)), c(1)), and(r(), c(1)))),
        ("(x + 4 * y) & 3 == x & 3", vec![], eq(and(add(r(), mul(c(4), h())), c(3)), and(r(), c(3)))),
        ("x ^ y ^ y == x", vec![], eq(xor(xor(r(), h()), h()), r())),
        ("(x ^ y) ^ z == x ^ (z ^ y)", vec![], eq(xor(xor(r(), h()), k()), xor(r(), xor(k(), h())))),
        ("(x & y) + (x | y) == x + y", vec![], eq(add(and(r(), h()), or(r(), h())), add(r(), h()))),
        ("0 <= x, 0 <= y => x <= x | y", vec![le(c(0), r()), le(c(0), h())], le(r(), or(r(), h()))),
        ("0 <= x, 0 <= y, x + y in range => x | y <= x + y", {
            vec![le(c(0), r()), le(r(), c(3)), le(c(0), h()), le(h(), c(3))]
        }, le(or(r(), h()), add(r(), h()))),
        ("x <= -1 => x >>> 1 is 2^(bits-1) more than x >> 1", vec![le(r(), c(-1))], {
            eq(shr_u(r(), c(1)), add(shr_s(r(), c(1)), c(min_of(w))))
        }),
        ("-1 - x == x ^ -1", vec![], eq(sub(c(-1), r()), xor(r(), c(-1)))),
    ]
}

fn must_refuse(w: u32) -> Vec<Case> {
    let max = max_of(w);
    let (r, h, k, wd) = (|| a(R), || a(H), || a(C), || a(W));
    let at = || add(mul(r(), wd()), k());
    let area = || mul(h(), wd());
    vec![
        ("cell => r * w + c < h * w (h * w may wrap)", cell(), lt(at(), area())),
        ("cell => 0 <= r * w + c (it may wrap)", cell(), le(c(0), at())),
        ("cell, 0 <= h * w => r * w + c < h * w (a wrapped product may be positive)", with(cell(), vec![le(c(0), area())]), lt(at(), area())),
        ("bounded sides, c <= w => r * w + c < h * w", {
            with(vec![le(c(0), r()), lt(r(), h()), le(c(0), k()), le(k(), wd())], literal_bounds(max))
        }, lt(at(), area())),
        ("x * y == x + y", vec![], eq(mul(r(), h()), add(r(), h()))),
        ("x * y == x * z => y == z (x may be 0, or even)", vec![eq(mul(r(), h()), mul(r(), k()))], eq(h(), k())),
        ("2 * x == 2 * y => x == y (they may differ in the top bit)", vec![eq(mul(c(2), r()), mul(c(2), h()))], eq(r(), h())),
        ("x % y < y (y may be negative)", vec![], lt(rem(r(), h()), h())),
        ("0 <= y => x % y < y (y may be 0)", vec![le(c(0), h())], lt(rem(r(), h()), h())),
        ("0 < y => 0 <= x % y (x may be negative)", vec![lt(c(0), h())], le(c(0), rem(r(), h()))),
        ("0 <= |x| (not at the least number)", vec![], le(c(0), ite(lt(r(), c(0)), sub(c(0), r()), r()))),
        ("a || b => a", vec![is(either(lt(r(), h()), lt(h(), k())))], lt(r(), h())),
        ("not (a && b) => not a", vec![is_not(both(lt(r(), h()), lt(h(), k())))], le(h(), r())),
        ("flag => other flag", vec![is(flag(0))], is(flag(1))),
        ("(x << 1 | b) >>> 1 == x (the top bit of x is lost)", vec![le(c(0), h()), lt(h(), c(2))], eq(shr_u(or(shl(r(), c(1)), h()), c(1)), r())),
        ("(x << 2 | b) & 3 == b (b may be large)", vec![], eq(and(or(shl(r(), c(2)), h()), c(3)), h())),
        ("(x | y) == x + y", vec![le(c(0), r()), le(c(0), h())], eq(or(r(), h()), add(r(), h()))),
        ("x ^ y ^ x == x", vec![], eq(xor(xor(r(), h()), r()), r())),
        ("max(x, y) <= x", vec![], le(ite(lt(r(), h()), h(), r()), r())),
    ]
}

/// Whether brute force can tell in reasonable time: at most this many atoms.
fn atoms(case: &Case) -> usize {
    let mut found = std::collections::BTreeSet::new();
    fn walk(e: &Expr, found: &mut std::collections::BTreeSet<u32>) {
        if let Expr::Atom(k) = e {
            found.insert(*k);
        }
        operands(e).into_iter().for_each(|x| walk(x, found));
    }
    for f in case.1.iter().chain([&case.2]) {
        walk(&f.lhs, &mut found);
        walk(&f.rhs, &mut found);
    }
    found.len()
}

#[test]
fn proved_and_refused_at_width_64() {
    let missing: Vec<_> = must_prove(64).into_iter().filter(|(_, h, g)| !prove(h, g)).map(|c| c.0).collect();
    let wrong: Vec<_> = must_refuse(64).into_iter().filter(|(_, h, g)| prove(h, g)).map(|c| c.0).collect();
    assert!(missing.is_empty() && wrong.is_empty(), "not proved: {missing:#?}\nproved although false: {wrong:#?}");
}

#[test]
fn the_same_at_narrow_widths_by_brute_force() {
    let (mut missing, mut wrong) = (Vec::new(), Vec::new());
    for w in [4, 5] {
        for case in must_prove(w) {
            let (name, h, g) = &case;
            if atoms(&case) + (w as usize) < 9 {
                assert!(valid(w, h, g), "width {w}: expected proof is invalid: {name}");
            }
            if !prove_width(w, h, g) {
                missing.push((w, *name));
            }
        }
        for (name, h, g) in must_refuse(w) {
            assert!(!valid(w, &h, &g), "width {w}: expected refusal is valid: {name}");
            if prove_width(w, &h, &g) {
                wrong.push((w, name));
            }
        }
    }
    assert!(missing.is_empty() && wrong.is_empty(), "not proved: {missing:#?}\nproved although false: {wrong:#?}");
}
