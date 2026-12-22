//! Tests whose outcome depends on the real behaviour of the arithmetic solver
//! (`vow-arith`) and of the ownership checker (`vow-linear`). They are written for the
//! finished crates: while either is still a stub, the positive tests that need a proof and
//! the ownership rejections fail.

mod common;

use common::*;
use vow_core::{Decl, Diag};

fn unit() -> N {
    x("Unit.unit")
}
fn add_(a: N, b: N) -> N {
    bin("i64.add", a, b)
}
fn sub_(a: N, b: N) -> N {
    bin("i64.sub", a, b)
}
/// `match c with h { true => t, false => e }`.
fn if_with(c: N, t: N, e: N) -> N {
    mat(c, vec![arm("true", &[], t), arm("false", &[], e)]).with("h")
}
fn arr(n: N) -> N {
    ap(x("Array"), vec![x("i64"), n])
}

/// Rejected by the ownership checker (an `E25xx` diagnostic).
fn rejects_ownership(env: &mut vow_kernel::Env, d: Decl) -> Vec<Diag> {
    let name = d.name().clone();
    let ds = errs(env, d);
    assert!(ds.iter().any(|d| d.code.starts_with("E25")), "`{name}` should fail ownership checking, got {ds:#?}");
    ds
}

// ---------------------------------------------------------------------------------------
// `auto`

#[test]
fn auto_proves_successor_bound() {
    let mut env = linear_prelude();
    let d = func(
        "succ_le",
        vec![p("i", x("i64")), p("n", x("i64")), gp("h", lt_t(x("i"), x("n")))],
        le_t(add_(x("i"), int(1)), x("n")),
        auto(),
    );
    ok(&mut env, d);
}

#[test]
fn auto_proves_linear_identities() {
    let mut env = linear_prelude();
    ok(&mut env, func("e1", vec![p("a", x("i64"))], eq(x("i64"), add_(x("a"), int(0)), x("a")), auto()));
    ok(&mut env, func("e2", vec![p("a", x("i64"))], eq(x("i64"), sub_(add_(x("a"), int(1)), int(1)), x("a")), auto()));
    // A hypothesis that is a negated comparison.
    let d = func(
        "e3",
        vec![p("a", x("i64")), p("b", x("i64")), gp("h", eq(x("Bool"), bin("i64.lt", x("a"), x("b")), x("Bool.false")))],
        le_t(x("b"), x("a")),
        auto(),
    );
    ok(&mut env, d);
}

/// The equation of `match .. with h` is a hypothesis.
#[test]
fn auto_uses_branch_conditions() {
    let mut env = linear_prelude();
    ok(&mut env, func("need", vec![p("i", x("i64")), p("n", x("i64")), gp("h", le_t(add_(x("i"), int(1)), x("n")))], x("i64"), x("i")));
    let body = if_with(bin("i64.lt", x("i"), x("n")), ap(x("need"), vec![x("i"), x("n"), auto()]), int(0));
    ok(&mut env, func("use", vec![p("i", x("i64")), p("n", x("i64"))], x("i64"), body));
}

#[test]
fn auto_discharges_array_bounds() {
    let mut env = linear_prelude();
    let d = func(
        "get",
        vec![
            gp("n", x("i64")),
            rp("a", arr(x("n"))),
            p("i", x("i64")),
            gp("lo", le_t(int(0), x("i"))),
            gp("hi", lt_t(x("i"), x("n"))),
        ],
        x("i64"),
        ap(x("Array.get"), vec![x("i64"), x("n"), x("a"), x("i"), auto(), auto()]),
    );
    ok(&mut env, d);
}

/// Wrapping arithmetic: `x < x + 1` is false for the largest `x`.
#[test]
fn attack_auto_wraparound() {
    let mut env = linear_prelude();
    rejects(&mut env, func("w", vec![p("a", x("i64"))], lt_t(x("a"), add_(x("a"), int(1))), auto()), "E2035");
    rejects(&mut env, func("z", vec![], eq(x("i64"), int(0), int(1)), auto()), "E2035");
    let d = func("m", vec![p("a", x("i64"))], le_t(int(0), bin("i64.mul", x("a"), x("a"))), auto());
    rejects(&mut env, d, "E2035");
}

/// `i64.div(a, d, nz)` with its proof of `d != 0`; for a literal `d` the proof is `refl`.
fn div_(a: N, d: N) -> N {
    ap(x("i64.div"), vec![a, d, refl(x("Bool"), x("Bool.false"))])
}

fn rem_(a: N, d: N) -> N {
    ap(x("i64.rem"), vec![a, d, refl(x("Bool"), x("Bool.false"))])
}

/// Binary search's midpoint: from `0 <= lo` and `lo < hi`, `lo <= mid < hi` and the
/// successor of the midpoint does not pass `hi`.
#[test]
fn auto_proves_the_midpoint_in_range() {
    let mut env = linear_prelude();
    let ps = || vec![p("lo", x("i64")), p("hi", x("i64")), gp("h0", le_t(int(0), x("lo"))), gp("h1", lt_t(x("lo"), x("hi")))];
    let mid = || add_(x("lo"), div_(sub_(x("hi"), x("lo")), int(2)));
    ok(&mut env, func("mid_lo", ps(), le_t(x("lo"), mid()), auto()));
    ok(&mut env, func("mid_hi", ps(), lt_t(mid(), x("hi")), auto()));
    ok(&mut env, func("mid_succ", ps(), le_t(add_(mid(), int(1)), x("hi")), auto()));
    // The remainder's sign and bound, and the division equation.
    let nonneg = || vec![p("a", x("i64")), gp("h", le_t(int(0), x("a")))];
    ok(&mut env, func("rem_lt", nonneg(), lt_t(rem_(x("a"), int(7)), int(7)), auto()));
    ok(&mut env, func("rem_ge", nonneg(), le_t(int(0), rem_(x("a"), int(7))), auto()));
    let eqn = eq(x("i64"), x("a"), add_(bin("i64.mul", int(3), div_(x("a"), int(3))), rem_(x("a"), int(3))));
    ok(&mut env, func("div_eq", vec![p("a", x("i64"))], eqn, auto()));
}

/// Masks and shifts by literals: each operation of the kernel reaches its own form in the
/// solver, with its operands in order.
#[test]
fn auto_knows_masks_and_shifts() {
    let mut env = linear_prelude();
    let any = || vec![p("a", x("i64")), p("b", x("i64"))];
    let nonneg = || vec![p("a", x("i64")), p("b", x("i64")), gp("h", le_t(int(0), x("a")))];
    let op = |f: &str, a: N, b: N| bin(&format!("i64.{f}"), a, b);
    let eq_ = |a: N, b: N| eq(x("i64"), a, b);
    let good = [
        ("mask_lo", any(), le_t(int(0), op("and", x("a"), int(255)))),
        ("mask_hi", any(), lt_t(op("and", int(255), x("a")), int(256))),
        ("shr_lo", any(), le_t(int(0), op("shr_u", x("a"), int(56)))),
        ("shr_hi", any(), lt_t(op("shr_u", x("a"), int(56)), int(256))),
        ("shr_le", nonneg(), le_t(op("shr_u", x("a"), int(3)), x("a"))),
        ("shr_div", nonneg(), eq_(op("shr_u", x("a"), int(3)), div_(x("a"), int(8)))),
        ("shr_s_le", nonneg(), le_t(op("shr_s", x("a"), x("b")), x("a"))),
        ("shl_mul", any(), eq_(op("shl", x("a"), int(3)), bin("i64.mul", int(8), x("a")))),
        ("split", any(), eq_(add_(op("shl", op("shr_s", x("a"), int(4)), int(4)), op("and", x("a"), int(15))), x("a"))),
        ("xor_comm", any(), eq_(op("xor", x("a"), x("b")), op("xor", x("b"), x("a")))),
        ("or_comm", any(), eq_(op("or", x("a"), x("b")), op("or", x("b"), x("a")))),
        ("xor_self", any(), eq_(op("xor", x("a"), x("a")), int(0))),
        ("or_self", any(), eq_(op("or", x("a"), x("a")), x("a"))),
    ];
    for (name, ps, g) in good {
        ok(&mut env, func(name, ps, g, auto()));
    }
    let bad = [
        ("tight", any(), lt_t(op("and", x("a"), int(255)), int(255))),
        ("and_sign", any(), le_t(op("and", x("a"), int(255)), x("a"))),
        ("or_low", any(), le_t(int(0), op("or", x("a"), int(255)))),
        ("shr_s_sign", any(), le_t(int(0), op("shr_s", x("a"), int(56)))),
        ("shr_u_0", any(), le_t(int(0), op("shr_u", x("a"), int(64)))),
        ("shr_any", any(), le_t(int(0), op("shr_u", x("a"), x("b")))),
        ("shl_wraps", nonneg(), le_t(int(0), op("shl", x("a"), int(1)))),
        ("shift_order", any(), eq_(op("shr_u", x("a"), x("b")), op("shr_u", x("b"), x("a")))),
        ("signs", any(), eq_(op("shr_u", x("a"), int(1)), op("shr_s", x("a"), int(1)))),
        ("floor", any(), eq_(op("shr_s", x("a"), int(1)), div_(x("a"), int(2)))),
        ("or_xor", any(), eq_(op("or", x("a"), x("b")), op("xor", x("a"), x("b")))),
    ];
    for (name, ps, g) in bad {
        rejects(&mut env, func(name, ps, g, auto()), "E2035");
    }
}

/// The proof argument of `i64.div` is not part of the solver's term: two divisions that
/// differ only in it are one.
#[test]
fn auto_ignores_the_divisor_proof() {
    let mut env = linear_prelude();
    let nz = |b: N| eq(x("Bool"), bin("i64.eq", b, int(0)), x("Bool.false"));
    let d = func(
        "same",
        vec![p("a", x("i64")), p("b", x("i64")), gp("p", nz(x("b"))), gp("q", nz(x("b")))],
        eq(x("i64"), ap(x("i64.div"), vec![x("a"), x("b"), x("p")]), ap(x("i64.div"), vec![x("a"), x("b"), x("q")])),
        auto(),
    );
    ok(&mut env, d);
}

/// Truncation toward zero, not floor; `MIN / -1` is `MIN`; and nothing about a divisor
/// that is not a literal.
#[test]
fn attack_auto_division() {
    let mut env = linear_prelude();
    let neg = || vec![p("a", x("i64")), gp("h", lt_t(x("a"), int(0)))];
    let floor = le_t(bin("i64.mul", div_(x("a"), int(2)), int(2)), x("a"));
    rejects(&mut env, func("floor", neg(), floor, auto()), "E2035");
    rejects(&mut env, func("rem_sign", neg(), le_t(int(0), rem_(x("a"), int(2))), auto()), "E2035");
    rejects(&mut env, func("min", neg(), lt_t(int(0), div_(x("a"), int(-1))), auto()), "E2035");
    let ps = vec![p("a", x("i64")), p("b", x("i64")), gp("p", eq(x("Bool"), bin("i64.eq", x("b"), int(0)), x("Bool.false")))];
    let g = le_t(ap(x("i64.div"), vec![x("a"), x("b"), x("p")]), x("a"));
    rejects(&mut env, func("opaque", ps, g, auto()), "E2035");
    // Without `0 <= lo`, `hi - lo` may wrap: lo = MIN + 1, hi = MAX gives mid = MIN.
    let ps = vec![p("lo", x("i64")), p("hi", x("i64")), gp("h1", lt_t(x("lo"), x("hi")))];
    let mid = add_(x("lo"), div_(sub_(x("hi"), x("lo")), int(2)));
    rejects(&mut env, func("wraps", ps, le_t(x("lo"), mid), auto()), "E2035");
}

/// `auto` never computes: `Eq.elim` on an `auto` proof stays stuck.
#[test]
fn auto_is_opaque() {
    let mut env = linear_prelude();
    let motive = lam("z", x("i64"), lam("e", eq(x("i64"), x("a"), x("z")), x("i64")));
    let stuck = elim(x("i64"), x("a"), add_(x("a"), int(0)), motive, auto(), int(5));
    let d = func("o", vec![p("a", x("i64"))], eq(x("i64"), stuck, int(5)), refl(x("i64"), int(5)));
    rejects(&mut env, d, "E2002");
}

/// Two `auto` proofs of the same fact are convertible.
#[test]
fn auto_proofs_are_irrelevant() {
    let mut env = linear_prelude();
    let fact = lt_t(x("a"), int(5));
    let d = func(
        "irr",
        vec![p("a", x("i64")), gp("h", lt_t(x("a"), int(3)))],
        eq(fact.clone(), auto(), auto()),
        refl(fact, auto()),
    );
    ok(&mut env, d);
}

// ---------------------------------------------------------------------------------------
// `decreases`

/// `fn sum(n) decreases n { if 0 < n with h { n + sum(n - 1) } else { 0 } }`.
fn sum() -> Decl {
    let body = if_with(bin("i64.lt", int(0), x("n")), add_(x("n"), ap(x("sum"), vec![sub_(x("n"), int(1))])), int(0));
    func_dec("sum", vec![p("n", x("i64"))], x("i64"), x("n"), body)
}

#[test]
fn decreases_accepted() {
    let mut env = linear_prelude();
    ok(&mut env, sum());
    assert!(env.is_derived("sum.unfold") && env.axioms().is_empty());
    // The lemma unfolds one step: `sum(0) = 0` (the body computes on the literal).
    ok(&mut env, func("s0", vec![], eq(x("i64"), ap(x("sum"), vec![int(0)]), int(0)), ap(x("sum.unfold"), vec![int(0)])));
    // A call under a lambda, with the fact in scope.
    let body = if_with(
        bin("i64.lt", int(0), x("n")),
        ap(lam("u", x("Unit"), ap(x("f"), vec![sub_(x("n"), int(1))])), vec![unit()]),
        int(0),
    );
    ok(&mut env, func_dec("f", vec![p("n", x("i64"))], x("i64"), x("n"), body));
    // A measure over several parameters. It needs `0 <= i`: for `i = -1` and the largest
    // `n`, `n - i` wraps around and the measure does not decrease.
    let call = ap(x("up"), vec![add_(x("i"), int(1)), x("n"), auto()]);
    let body = if_with(bin("i64.lt", x("i"), x("n")), call, x("i"));
    let params = || vec![p("i", x("i64")), p("n", x("i64")), gp("lo", le_t(int(0), x("i")))];
    ok(&mut env, func_dec("up", params(), x("i64"), sub_(x("n"), x("i")), body.clone()));
    let unguarded = if_with(bin("i64.lt", x("i"), x("n")), ap(x("up2"), vec![add_(x("i"), int(1)), x("n")]), x("i"));
    let d = func_dec("up2", vec![p("i", x("i64")), p("n", x("i64"))], x("i64"), sub_(x("n"), x("i")), unguarded);
    rejects(&mut env, d, "E2037");
}

/// `fn bad(n) decreases n { bad(n) + 1 }` would give `bad(n) = bad(n) + 1`, so `0 = 1`.
#[test]
fn attack_decreases_false_equation() {
    let mut env = linear_prelude();
    let d = func_dec("bad", vec![p("n", x("i64"))], x("i64"), x("n"), add_(ap(x("bad"), vec![x("n")]), int(1)));
    rejects(&mut env, d, "E2037");
    // Without a lower bound the measure may run below zero forever.
    let d = func_dec("down", vec![p("n", x("i64"))], x("i64"), x("n"), ap(x("down"), vec![sub_(x("n"), int(1))]));
    rejects(&mut env, d, "E2037");
    // `n + 1` wraps but never decreases from the solver's point of view.
    let body = if_with(bin("i64.le", int(0), x("n")), ap(x("upw"), vec![add_(x("n"), int(1))]), int(0));
    rejects(&mut env, func_dec("upw", vec![p("n", x("i64"))], x("i64"), x("n"), body), "E2037");
    // A recursive call in ghost code still needs a decreasing measure.
    let ghost = glet_t(
        "e",
        eq(x("i64"), ap(x("gh"), vec![x("n")]), ap(x("gh"), vec![x("n")])),
        refl(x("i64"), ap(x("gh"), vec![x("n")])),
        int(0),
    );
    rejects(&mut env, func_dec("gh", vec![p("n", x("i64"))], x("i64"), x("n"), ghost), "E2037");
    // A fact about the wrong variable does not help.
    let body = if_with(bin("i64.lt", int(0), x("m")), ap(x("wv"), vec![sub_(x("n"), int(1)), x("m")]), int(0));
    rejects(&mut env, func_dec("wv", vec![p("n", x("i64")), p("m", x("i64"))], x("i64"), x("n"), body), "E2037");
}

// ---------------------------------------------------------------------------------------
// Ownership

#[test]
fn ownership_accepts_correct_use() {
    let mut env = linear_prelude();
    ok(&mut env, func("id", vec![p("s", x("Str"))], x("Str"), x("s")));
    let body = let_("n", ap(x("Str.len"), vec![x("s")]), let_("u", ap(x("Str.drop"), vec![x("s")]), x("n")));
    ok(&mut env, func("len_drop", vec![p("s", x("Str"))], x("i64"), body));
    ok(&mut env, proc_("show", vec![rp("s", x("Str"))], x("Unit"), ap(x("io.print_str"), vec![x("s")])));
    let body = let_("t", ap(x("Str.concat"), vec![x("a"), x("b")]), let_("u", ap(x("Str.drop"), vec![x("b")]), x("t")));
    ok(&mut env, func("cat", vec![p("a", x("Str")), p("b", x("Str"))], x("Str"), body));
    let lp = loop_(vec![lv("t", x("Str"), x("s"))], x("Str"), brk(x("t")));
    ok(&mut env, proc_("lp", vec![p("s", x("Str"))], x("Str"), lp));
}

#[test]
fn attack_array_used_twice() {
    let mut env = linear_prelude();
    let three = || int(3);
    let body = let_(
        "u",
        ap(x("Array.drop"), vec![x("i64"), three(), x("a")]),
        ap(x("Array.drop"), vec![x("i64"), three(), x("a")]),
    );
    rejects_ownership(&mut env, func("twice", vec![p("a", arr(int(3)))], x("Unit"), body));
}

/// A function whose body fails keeps its `ref` parameters for its callers: a caller that
/// borrows through it and then frees the string is correct and must not be reported
/// (it was, as E2502, because the failed function's type erases `ref`).
#[test]
fn a_failed_function_still_borrows_its_ref_parameters() {
    let mut env = linear_prelude();
    // `show(ref s: Str) -> Unit` leaks a clone: an ownership error in `show` itself.
    let body = let_("d", ap(x("Str.clone"), vec![x("s")]), unit());
    rejects_ownership(&mut env, proc_("show", vec![rp("s", x("Str"))], x("Unit"), body));
    assert!(!env.is_checked("show"));
    assert!(env.decl("show").is_none(), "an unchecked declaration is not returned");
    // `user(s: Str) -> Unit { let u = show(s); Str.drop(s) }` is correct.
    let body = let_("u", ap(x("show"), vec![x("s")]), ap(x("Str.drop"), vec![x("s")]));
    ok(&mut env, proc_("user", vec![p("s", x("Str"))], x("Unit"), body));
}

#[test]
fn attack_linear_value_unused_or_duplicated() {
    let mut env = linear_prelude();
    rejects_ownership(&mut env, func("leak", vec![p("s", x("Str"))], x("i64"), int(0)));
    // Two copies through a let.
    let body = let_("t", x("s"), let_("u", ap(x("Str.drop"), vec![x("s")]), x("t")));
    rejects_ownership(&mut env, func("alias", vec![p("s", x("Str"))], x("Str"), body));
    // Borrowed and consumed in the same call.
    rejects_ownership(&mut env, func("self_cat", vec![p("s", x("Str"))], x("Str"), ap(x("Str.concat"), vec![x("s"), x("s")])));
    // A borrowed parameter cannot be returned.
    rejects_ownership(&mut env, func("ret_ref", vec![rp("s", x("Str"))], x("Str"), x("s")));
    // A lambda capturing a linear value would duplicate it.
    let body = let_(
        "g",
        lam("u", x("Unit"), ap(x("Str.drop"), vec![x("s")])),
        let_("a", ap(x("g"), vec![unit()]), ap(x("g"), vec![unit()])),
    );
    rejects_ownership(&mut env, func("cap", vec![p("s", x("Str"))], x("Unit"), body));
    // A match whose arms consume different variables.
    let body = mat(
        x("c"),
        vec![arm("true", &[], ap(x("Str.drop"), vec![x("s")])), arm("false", &[], unit())],
    );
    rejects_ownership(&mut env, func("arms", vec![p("c", x("Bool")), p("s", x("Str"))], x("Unit"), body));
}

/// A loop body may not consume a linear variable declared outside the loop.
#[test]
fn attack_loop_consumes_outer() {
    let mut env = linear_prelude();
    let body = let_("u", ap(x("Str.drop"), vec![x("s")]), cont(vec![]));
    rejects_ownership(&mut env, proc_("lo", vec![p("s", x("Str"))], x("Unit"), loop_(vec![], x("Unit"), body)));
}

/// The ownership checker sees the declaration being checked: a recursive call with a
/// `ref` argument borrows.
#[test]
fn ownership_knows_recursive_signatures() {
    let mut env = linear_prelude();
    let body = if_with(
        bin("i64.lt", int(0), x("n")),
        ap(x("walk"), vec![x("s"), sub_(x("n"), int(1))]),
        ap(x("Str.len"), vec![x("s")]),
    );
    ok(&mut env, func_dec("walk", vec![rp("s", x("Str")), p("n", x("i64"))], x("i64"), x("n"), body));
}

/// A linear value can be transported along an equation; the base of `Eq.elim` is consumed.
#[test]
fn transport_linear_value() {
    let mut env = linear_prelude();
    let motive = lam("y", x("i64"), lam("e", eq(x("i64"), x("n"), x("y")), arr(x("y"))));
    let d = func(
        "cast",
        vec![gp("n", x("i64")), gp("m", x("i64")), gp("h", eq(x("i64"), x("n"), x("m"))), p("a", arr(x("n")))],
        arr(x("m")),
        elim(x("i64"), x("n"), x("m"), motive.clone(), x("h"), x("a")),
    );
    ok(&mut env, d);
    // Transporting does not copy: the base is consumed.
    let body = let_(
        "b",
        elim(x("i64"), x("n"), x("m"), motive, x("h"), x("a")),
        let_("u", ap(x("Array.drop"), vec![x("i64"), x("n"), x("a")]), x("b")),
    );
    let d = func(
        "cast2",
        vec![gp("n", x("i64")), gp("m", x("i64")), gp("h", eq(x("i64"), x("n"), x("m"))), p("a", arr(x("n")))],
        arr(x("m")),
        body,
    );
    rejects_ownership(&mut env, d);
}
