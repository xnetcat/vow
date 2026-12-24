//! Attempts to break the kernel: build a closed term of an empty type without axioms,
//! make normalisation loop, or break the runtime contract of ghost and proc code. Every
//! attempt must be rejected (or, where noted, accepted because it is harmless).

mod common;

use std::rc::Rc;

use common::*;
use vow_core::{Decl, Term};
use vow_kernel::{pretty, Env};

/// The goal of every attack: `fn boom() -> Empty`.
fn boom(body: N) -> Decl {
    func("boom", vec![], x("Empty"), body)
}

// ---- Universes -------------------------------------------------------------------

#[test]
fn universe_tricks() {
    let mut env = prelude();
    // Large data in a small universe (Girard's paradox needs this).
    rejects(&mut env, data("U", vec![], 0, vec![("mk", vec![p("A", typ()), p("f", arr(x("A"), x("U")))])]), "E2008");
    rejects(&mut env, data("Wrap", vec![p("A", ty(1))], 0, vec![("mk", vec![p("a", x("A"))])]), "E2008");
    rejects(&mut env, data("Sig", vec![p("A", typ())], 0, vec![("mk", vec![p("B", arr(x("A"), typ()))])]), "E2008");
    rejects(&mut env, data("EqT", vec![], 0, vec![("mk", vec![p("e", eq(typ(), x("i64"), x("i64")))])]), "E2008");
    // No cumulativity in either direction.
    rejects(&mut env, func("up", vec![p("A", typ())], ty(1), x("A")), "E2002");
    rejects(&mut env, func("down", vec![p("A", ty(1))], typ(), x("A")), "E2002");
    // Impredicative function types are not small.
    rejects(&mut env, func("imp", vec![], ty(1), pi("A", ty(1), x("A"))), "E2002");
    // A type-valued function cannot return a universe it lives in.
    rejects(
        &mut env,
        func("tt", vec![p("b", x("Bool"))], typ(), mat(x("b"), vec![arm("true", &[], typ()), arm("false", &[], typ())])),
        "E2002",
    );
}

// ---- Recursion -------------------------------------------------------------------

#[test]
fn recursion_tricks() {
    let mut env = prelude();
    // A field of a match on a non-variable: `f(n) = match succ(n) { succ(k) => f(k) }`
    // would loop on `f(zero)`.
    rejects(
        &mut env,
        func(
            "f1",
            vec![p("n", x("Nat"))],
            x("Empty"),
            mat(succ(x("n")), vec![arm("zero", &[], ap(x("f1"), vec![x("n")])), arm("succ", &["k"], ap(x("f1"), vec![x("k")]))]),
        ),
        "E2011",
    );
    // Shadowing the parameter with a let and matching on that.
    rejects(
        &mut env,
        func(
            "f2",
            vec![p("n", x("Nat"))],
            x("Empty"),
            let_(
                "n",
                succ(x("n")),
                mat(x("n"), vec![arm("zero", &[], ap(x("f2"), vec![x("n")])), arm("succ", &["k"], ap(x("f2"), vec![x("k")]))]),
            ),
        ),
        "E2011",
    );
    // Shadowing the parameter with a lambda binder.
    rejects(
        &mut env,
        func(
            "f3",
            vec![p("n", x("Nat"))],
            x("Nat"),
            ap(
                lam(
                    "n",
                    x("Nat"),
                    mat(x("n"), vec![arm("zero", &[], zero()), arm("succ", &["k"], ap(x("f3"), vec![x("k")]))]).ret("_", x("Nat")),
                ),
                vec![succ(x("n"))],
            ),
        ),
        "E2011",
    );
    // Passing a smaller variable through a let alias (rejected conservatively).
    rejects(
        &mut env,
        func(
            "f4",
            vec![p("n", x("Nat"))],
            x("Nat"),
            mat(x("n"), vec![arm("zero", &[], zero()), arm("succ", &["k"], let_("j", succ(x("k")), ap(x("f4"), vec![x("j")])))]),
        ),
        "E2011",
    );
    // Transporting the argument with Eq.elim.
    rejects(
        &mut env,
        func(
            "f5",
            vec![p("n", x("Nat"))],
            x("Nat"),
            mat(
                x("n"),
                vec![
                    arm("zero", &[], zero()),
                    arm(
                        "succ",
                        &["k"],
                        ap(
                            x("f5"),
                            vec![elim(
                                x("Nat"),
                                x("n"),
                                x("n"),
                                lam("y", x("Nat"), lam("_", eq(x("Nat"), x("n"), x("y")), x("Nat"))),
                                refl(x("Nat"), x("n")),
                                x("n"),
                            )],
                        ),
                    ),
                ],
            ),
        ),
        "E2011",
    );
    // A recursive call on the parameter inside a type annotation.
    rejects(
        &mut env,
        func("f6", vec![p("n", x("Nat"))], x("Nat"), let_t("e", eq(x("Nat"), ap(x("f6"), vec![x("n")]), zero()), hole(), zero())),
        "E2001",
    );
    rejects(
        &mut env,
        func(
            "f6b",
            vec![p("n", x("Nat"))],
            x("Nat"),
            glet_t(
                "e",
                arr(eq(x("Nat"), ap(x("f6b"), vec![x("n")]), zero()), x("Nat")),
                lam("q", eq(x("Nat"), ap(x("f6b"), vec![x("n")]), zero()), zero()),
                zero(),
            ),
        ),
        "E2011",
    );
    // A smaller variable captured by a lambda that recurses on its own argument.
    rejects(
        &mut env,
        func(
            "f7",
            vec![p("n", x("Nat"))],
            x("Nat"),
            mat(
                x("n"),
                vec![
                    arm("zero", &[], zero()),
                    arm(
                        "succ",
                        &["k"],
                        ap(
                            lam("g", arr(x("Nat"), x("Nat")), ap(x("g"), vec![x("k")])),
                            vec![lam("j", x("Nat"), ap(x("f7"), vec![x("j")]))],
                        ),
                    ),
                ],
            ),
        ),
        "E2011",
    );
    // The equation binder of `with` is not smaller.
    rejects(
        &mut env,
        func(
            "f8",
            vec![p("n", x("Nat"))],
            x("Nat"),
            mat(x("n"), vec![arm("zero", &[], zero()), arm("succ", &["k"], ap(x("f8"), vec![x("n")]))]).with("h"),
        ),
        "E2011",
    );
    assert!(env.has_errors());
}

#[test]
fn an_infinite_type_stays_empty() {
    let mut env = prelude();
    // `Inf` is positive but has no finite values.
    ok(&mut env, data("Inf", vec![], 0, vec![("mk", vec![p("i", x("Inf"))])]));
    // Structural recursion on it is fine: there is nothing to apply it to.
    ok(&mut env, func("out", vec![p("v", x("Inf"))], x("Empty"), mat(x("v"), vec![arm("mk", &["i"], ap(x("out"), vec![x("i")]))])));
    // Building a value needs non-structural recursion.
    rejects(&mut env, func("inf", vec![], x("Inf"), ap(x("Inf.mk"), vec![x("inf")])), "E2011");
    rejects(&mut env, func("inf2", vec![p("n", x("Nat"))], x("Inf"), ap(x("Inf.mk"), vec![ap(x("inf2"), vec![x("n")])])), "E2011");
    // On a neutral the function is stuck, so normalisation terminates.
    ok(&mut env, axiom("v", x("Inf")));
    assert_eq!(pretty(&env.normalize(&ap(x("out"), vec![x("v")]).closed()), &[]), "out(v)");
    assert_eq!(pretty(&env.normalize(&ap(x("out"), vec![ap(x("Inf.mk"), vec![x("v")])]).closed()), &[]), "out(v)");
}

// ---- Positivity ------------------------------------------------------------------

#[test]
fn positivity_tricks() {
    let mut env = prelude();
    // Hidden behind a type-level function.
    ok(&mut env, func("NotT", vec![p("X", typ())], typ(), arr(x("X"), x("Empty"))));
    rejects(&mut env, data("Bad1", vec![], 0, vec![("mk", vec![p("f", ap(x("NotT"), vec![x("Bad1")]))])]), "E2010");
    // Hidden behind a parameter of another data type.
    ok(&mut env, data("Neg", vec![p("A", typ())], 0, vec![("mk", vec![p("f", arr(x("A"), x("Empty")))])]));
    rejects(&mut env, data("Bad2", vec![], 0, vec![("mk", vec![p("n", ap(x("Neg"), vec![x("Bad2")]))])]), "E2010");
    // Hidden behind a higher-order parameter.
    rejects(
        &mut env,
        data("Bad3", vec![p("F", arr(typ(), typ()))], 0, vec![("mk", vec![p("x", ap(x("F"), vec![ap(x("Bad3"), vec![x("F")])]))])]),
        "E2010",
    );
    // In a ghost field.
    rejects(&mut env, data("Bad4", vec![], 0, vec![("mk", vec![gp("f", arr(x("Bad4"), x("Empty")))])]), "E2010");
    // In a let in the field type.
    rejects(&mut env, data("Bad5", vec![], 0, vec![("mk", vec![p("f", let_("T", x("Bad5"), arr(x("T"), x("Empty"))))])]), "E2010");
}

// ---- Match motives ---------------------------------------------------------------

#[test]
fn motive_tricks() {
    let mut env = prelude();
    // Generalising must not apply to a let-bound scrutinee: `c := b`, the goal mentions
    // `b`, and each arm must still prove `Eq(Bool, b, true)`.
    rejects(
        &mut env,
        func(
            "m1",
            vec![p("b", x("Bool"))],
            eq(x("Bool"), x("b"), x("Bool.true")),
            let_(
                "c",
                x("b"),
                mat(x("c"), vec![arm("true", &[], refl(x("Bool"), x("Bool.true"))), arm("false", &[], refl(x("Bool"), x("Bool.true")))]),
            ),
        ),
        "E2002",
    );
    // A generalised goal really is instantiated per arm.
    rejects(
        &mut env,
        func(
            "m2",
            vec![p("b", x("Bool"))],
            eq(x("Bool"), x("b"), x("Bool.true")),
            mat(x("b"), vec![arm("true", &[], refl(x("Bool"), x("Bool.true"))), arm("false", &[], refl(x("Bool"), x("Bool.true")))]),
        ),
        "E2002",
    );
    // An explicit motive must agree with the goal.
    rejects(
        &mut env,
        func(
            "m3",
            vec![p("b", x("Bool"))],
            eq(x("Bool"), x("b"), x("Bool.true")),
            mat(x("b"), vec![arm("true", &[], refl(x("Bool"), x("Bool.true"))), arm("false", &[], refl(x("Bool"), x("Bool.true")))])
                .ret("z", eq(x("Bool"), x("Bool.true"), x("Bool.true"))),
        ),
        "E2002",
    );
    // A motive that is not a type.
    rejects(
        &mut env,
        func(
            "m4",
            vec![p("b", x("Bool"))],
            x("Bool"),
            mat(x("b"), vec![arm("true", &[], x("b")), arm("false", &[], x("b"))]).ret("z", x("z")),
        ),
        "E2006",
    );
    // No matching on equality proofs (no axiom K, no UIP).
    rejects(
        &mut env,
        func(
            "m5",
            vec![p("A", typ()), p("a", x("A")), p("h", eq(x("A"), x("a"), x("a")))],
            eq(eq(x("A"), x("a"), x("a")), x("h"), refl(x("A"), x("a"))),
            mat(x("h"), vec![]),
        ),
        "E2016",
    );
    // Supplying a bogus `scrut_ty` changes nothing: it is recomputed.
    let mut m = func("m6", vec![p("b", x("Bool"))], x("Empty"), mat(x("b"), vec![]));
    if let Decl::Fn(f) = &mut m {
        if let Term::Match { scrut, eq_name, motive, arms, borrow, span, .. } = &*f.body {
            f.body = Rc::new(Term::Match {
                scrut: scrut.clone(),
                scrut_ty: Some(x("Empty").closed()),
                eq_name: eq_name.clone(),
                motive: motive.clone(),
                arms: arms.clone(),
                borrow: *borrow,
                span: *span,
            });
        }
    }
    rejects(&mut env, m, "E2017");
    // The empty match needs an empty type.
    rejects(&mut env, boom(mat(x("Unit.unit"), vec![])), "E2017");
}

// ---- Equality --------------------------------------------------------------------

#[test]
fn equality_tricks() {
    let mut env = prelude();
    // refl does not prove distinct constructors equal.
    rejects(&mut env, func("e1", vec![], eq(x("Bool"), x("Bool.true"), x("Bool.false")), refl(x("Bool"), x("Bool.true"))), "E2002");
    // Eq.elim with the wrong base.
    rejects(
        &mut env,
        func(
            "e2",
            vec![p("h", eq(x("Bool"), x("Bool.true"), x("Bool.true")))],
            x("Empty"),
            elim(
                x("Bool"),
                x("Bool.true"),
                x("Bool.true"),
                lam(
                    "y",
                    x("Bool"),
                    lam(
                        "_",
                        eq(x("Bool"), x("Bool.true"), x("y")),
                        mat(x("y"), vec![arm("true", &[], x("Empty")), arm("false", &[], x("Unit"))]).ret("z", typ()),
                    ),
                ),
                x("h"),
                x("Unit.unit"),
            ),
        ),
        "E2002",
    );
    // A motive over the wrong left-hand side.
    rejects(
        &mut env,
        func(
            "e3",
            vec![p("h", eq(x("Bool"), x("Bool.true"), x("Bool.false")))],
            x("Empty"),
            elim(
                x("Bool"),
                x("Bool.true"),
                x("Bool.false"),
                lam("y", x("Bool"), lam("_", eq(x("Bool"), x("Bool.false"), x("y")), x("Empty"))),
                x("h"),
                x("Unit.unit"),
            ),
        ),
        "E2024",
    );
    // Erasure safety: a ghost-parameter function is not a runtime-parameter one.
    rejects(&mut env, func("e4", vec![p("g", gpi("a", x("Nat"), x("Nat")))], arr(x("Nat"), x("Nat")), x("g")), "E2002");
}

// ---- Ghost and proc --------------------------------------------------------------

#[test]
fn proc_tricks() {
    let mut env = prelude();
    ok(&mut env, proc_("flip", vec![], x("Bool"), x("Bool.true")));
    ok(&mut env, proc_("hang", vec![], x("Empty"), x("hang")));
    // A diverging proc "proves" Empty, but only at run time.
    rejects(&mut env, boom(x("hang")), "E2014");
    rejects(&mut env, func("b2", vec![], eq(x("Empty"), x("hang"), x("hang")), hole()), "E2013");
    // Two calls are not definitionally equal: each let is opaque.
    rejects(
        &mut env,
        proc_(
            "two",
            vec![],
            x("i64"),
            let_("a", x("flip"), let_("b", x("flip"), let_t("e", eq(x("Bool"), x("a"), x("b")), refl(x("Bool"), x("a")), int(0)))),
        ),
        "E2002",
    );
    // Not even through a let chain in a let value.
    rejects(
        &mut env,
        proc_(
            "two2",
            vec![],
            x("i64"),
            let_(
                "a",
                let_("t", x("flip"), x("t")),
                let_("b", let_("t", x("flip"), x("t")), let_t("e", eq(x("Bool"), x("a"), x("b")), refl(x("Bool"), x("a")), int(0))),
            ),
        ),
        "E2002",
    );
    // Calls whose values would be compared through `with` equations must be let-bound.
    let inner = mat(let_("b", x("flip"), x("b")), vec![arm("true", &[], int(0)), arm("false", &[], int(1))]).with("h2");
    rejects(
        &mut env,
        proc_(
            "two3",
            vec![],
            x("i64"),
            mat(let_("a", x("flip"), x("a")), vec![arm("true", &[], inner.clone()), arm("false", &[], int(2))]).with("h1"),
        ),
        "E2015",
    );
    // A proc returning a type gives an opaque type.
    ok(&mut env, proc_("T", vec![], typ(), x("i64")));
    rejects(&mut env, proc_("useT", vec![], x("i64"), let_("A", x("T"), let_t("v", x("A"), int(5), int(0)))), "E2002");
    // An opaque let cannot escape through an inferred type.
    ok(&mut env, data("Box", vec![p("b", x("Bool"))], 0, vec![("mk", vec![])]));
    ok(&mut env, proc_("mkbox", vec![], x("Unit"), x("Unit.unit")));
    rejects(
        &mut env,
        proc_("esc", vec![], x("Unit"), let_("u", let_("a", x("flip"), ap(x("Box.mk"), vec![x("a")])), x("Unit.unit"))),
        "E2021",
    );
}

#[test]
fn ghost_tricks() {
    let mut env = prelude();
    // A ghost let is still ghost.
    rejects(&mut env, func("g1", vec![], x("i64"), glet("v", int(5), x("v"))), "E2012");
    // A ghost argument cannot flow back to run time through a lambda.
    rejects(&mut env, func("g2", vec![gp("n", x("i64"))], x("i64"), ap(lam("m", x("i64"), x("m")), vec![x("n")])), "E2012");
    // Through Eq.elim's base, which is in the current mode.
    rejects(
        &mut env,
        func(
            "g3",
            vec![gp("n", x("i64"))],
            x("i64"),
            elim(
                x("i64"),
                int(0),
                int(0),
                lam("y", x("i64"), lam("_", eq(x("i64"), int(0), x("y")), x("i64"))),
                refl(x("i64"), int(0)),
                x("n"),
            ),
        ),
        "E2012",
    );
}

#[test]
fn holes_never_check() {
    let mut env = prelude();
    rejects(&mut env, boom(hole()), "E2001");
    // A hole is convertible with anything to avoid cascades, but its declaration fails.
    // The failed `boom` is registered (error recovery), so this one is a redeclaration.
    rejects(&mut env, boom(x("Unit.unit")), "E2005");
    let ds = rejects(&mut env, func("boom1", vec![], x("Empty"), ap(x("i64.add"), vec![hole(), int(1)])), "E2001");
    assert_eq!(codes(&ds), vec!["E2001", "E2002"]);
    rejects(&mut env, func("boom2", vec![], x("Empty"), let_t("e", x("Empty"), hole(), x("e"))), "E2001");
    assert!(env.has_errors());
    assert!(env.axioms().is_empty());
}

#[test]
fn division_by_zero_does_not_compute() {
    let mut env = prelude();
    ok(&mut env, axiom("liar", eq(x("Bool"), bin("i64.eq", int(0), int(0)), x("Bool.false"))));
    let t = ap(x("i64.div"), vec![int(1), int(0), x("liar")]);
    assert_eq!(pretty(&env.normalize(&t.closed()), &[]), "i64.div(1, 0, liar)");
    let t = ap(x("i64.rem"), vec![int(i64::MIN), int(0), x("liar")]);
    assert_eq!(pretty(&env.normalize(&t.closed()), &[]), "i64.rem(-9223372036854775808, 0, liar)");
    // And without an axiom the proof cannot be given.
    rejects(&mut env, func("d", vec![], x("i64"), ap(x("i64.div"), vec![int(1), int(0), refl(x("Bool"), x("Bool.false"))])), "E2002");
}

#[test]
fn closed_empty_is_unreachable_by_simple_means() {
    let mut env = prelude();
    let attempts: Vec<(N, &str)> = vec![
        (x("Empty"), "E2002"),
        (mat(x("Bool.true"), vec![arm("true", &[], hole()), arm("false", &[], hole())]), "E2001"),
        (ap(lam("e", x("Empty"), x("e")), vec![hole()]), "E2001"),
        (x("boom"), "E2011"),
    ];
    for (body, code) in attempts {
        let mut e2 = Env::new();
        ok(&mut e2, empty());
        rejects(&mut e2, boom(body.clone()), code);
        let _ = &mut env;
    }
}

// ---- Found by the adversarial verifier ------------------------------------------

/// `d0(x) = add(x, x)` and `d_i(x) = d_{i-1}(d_{i-1}(x))`: `d_k(y)` is a value with 2^k
/// shared nodes whose normal form has 2^(2^k) nodes.
fn doubling_env(k: usize) -> Env {
    let mut env = prelude();
    ok(&mut env, func("d0", vec![p("x", x("Nat"))], x("Nat"), ap(x("add"), vec![x("x"), x("x")])));
    for i in 1..=k {
        let prev = format!("d{}", i - 1);
        let body = ap(x(&prev), vec![ap(x(&prev), vec![x("x")])]);
        ok(&mut env, func(&format!("d{i}"), vec![p("x", x("Nat"))], x("Nat"), body));
    }
    env
}

#[test]
fn shared_values_convert_without_blowup() {
    watchdog(60, || {
        let mut env = doubling_env(6);
        let dy = || ap(x("d6"), vec![x("y")]);
        let y = || vec![p("y", x("Nat"))];
        // Conversion follows sharing (it used to walk 2^64 nodes here).
        ok(&mut env, func("t", y(), eq(x("Nat"), dy(), dy()), refl(x("Nat"), dy())));
        // A mismatch prints a capped normal form.
        let ds = rejects(&mut env, func("t2", y(), eq(x("Nat"), dy(), x("y")), refl(x("Nat"), dy())), "E2002");
        assert!(ds[0].notes.iter().any(|n| n.contains("too large to print")), "{ds:?}");
        // Elaborating an inferred let type writes out the normal form: refused, not hung.
        rejects(&mut env, func("t3", y(), x("Nat"), let_("e", refl(x("Nat"), dy()), x("y"))), "E2025");
        // With an annotation it is fine.
        ok(&mut env, func("t4", y(), x("Nat"), let_t("e", eq(x("Nat"), dy(), dy()), refl(x("Nat"), dy()), x("y"))));
    });
}

#[test]
fn verifier_soundness_attempts() {
    let mut env = prelude();
    // Arguments from a match on the other parameter, or swapped.
    rejects(
        &mut env,
        func(
            "r1",
            vec![p("n", x("Nat")), p("m", x("Nat"))],
            x("Empty"),
            mat(x("m"), vec![arm("zero", &[], ap(x("r1"), vec![x("n"), x("m")])), arm("succ", &["k"], ap(x("r1"), vec![x("k"), x("k")]))]),
        ),
        "E2011",
    );
    rejects(
        &mut env,
        func(
            "r2",
            vec![p("n", x("Nat")), p("m", x("Nat"))],
            x("Empty"),
            mat(x("n"), vec![arm("zero", &[], ap(x("r2"), vec![x("m"), x("m")])), arm("succ", &["k"], ap(x("r2"), vec![x("k"), x("m")]))]),
        ),
        "E2011",
    );
    rejects(
        &mut env,
        func(
            "r3",
            vec![p("n", x("Nat"))],
            x("Empty"),
            ap(lam("g", arr(x("Nat"), x("Empty")), ap(x("g"), vec![x("n")])), vec![lam("j", x("Nat"), ap(x("r3"), vec![x("j")]))]),
        ),
        "E2011",
    );
    // Eq.elim cannot turn refl(true) into a proof of true = false.
    rejects(
        &mut env,
        func(
            "e1",
            vec![],
            eq(x("Bool"), x("Bool.true"), x("Bool.false")),
            elim(
                x("Bool"),
                x("Bool.true"),
                x("Bool.false"),
                lam("y", x("Bool"), lam("_", eq(x("Bool"), x("Bool.true"), x("y")), eq(x("Bool"), x("Bool.true"), x("y")))),
                refl(x("Bool"), x("Bool.true")),
                refl(x("Bool"), x("Bool.true")),
            ),
        ),
        "E2002",
    );
    // The `with` equation points from the scrutinee to the constructor, not to `true`.
    rejects(
        &mut env,
        func(
            "w1",
            vec![p("b", x("Bool"))],
            eq(x("Bool"), x("b"), x("Bool.true")),
            mat(x("b"), vec![arm("true", &[], x("h")), arm("false", &[], x("h"))]).with("h"),
        ),
        "E2012",
    );
    rejects(
        &mut env,
        func(
            "w2",
            vec![p("b", x("Bool"))],
            x("Unit"),
            glet_t(
                "e",
                eq(x("Bool"), x("b"), x("Bool.true")),
                mat(x("b"), vec![arm("true", &[], x("h")), arm("false", &[], x("h"))]).with("h"),
                x("Unit.unit"),
            ),
        ),
        "E2002",
    );
    // Large field types hidden behind a fn or a let.
    ok(&mut env, func("Ty0", vec![], ty(1), typ()));
    rejects(&mut env, data("Big", vec![], 0, vec![("mk", vec![p("t", x("Ty0"))])]), "E2008");
    rejects(&mut env, data("Big2", vec![], 0, vec![("mk", vec![p("t", let_("T", typ(), arr(x("T"), x("T"))))])]), "E2008");
}

#[test]
fn proc_calls_in_let_value_blocks() {
    // The parser hoists a whole block, match or `if` containing proc calls into a let, so
    // a proc call may be the tail of a block or arm that is a non-ghost let value.
    let mut env = prelude();
    ok(&mut env, proc_("pid", vec![p("n", x("i64"))], x("i64"), x("n")));
    let pick = || mat(x("c"), vec![arm("true", &[], ap(x("pid"), vec![int(1)])), arm("false", &[], int(2))]).ret("_", x("i64"));
    let c = || vec![p("c", x("Bool"))];
    ok(&mut env, proc_("q1", c(), x("i64"), let_("r", pick(), x("r"))));
    ok(&mut env, proc_("q2", vec![], x("i64"), let_("a", let_("b", int(1), ap(x("pid"), vec![x("b")])), x("a"))));
    // Such a let is opaque: two identical blocks are not definitionally equal.
    rejects(
        &mut env,
        proc_(
            "q3",
            c(),
            x("i64"),
            let_("a", pick(), let_("b", pick(), let_t("e", eq(x("i64"), x("a"), x("b")), refl(x("i64"), x("a")), int(0)))),
        ),
        "E2002",
    );
    // Still rejected in a ghost let and in a fn.
    rejects(&mut env, proc_("q4", c(), x("i64"), glet("r", pick(), int(0))), "E2013");
    rejects(&mut env, func("f1", c(), x("i64"), let_("r", pick(), x("r"))), "E2014");
    rejects(&mut env, func("f2", vec![], x("i64"), let_("a", let_("b", int(1), ap(x("pid"), vec![x("b")])), x("a"))), "E2014");
    // And the let value of a let that is not itself in statement position.
    rejects(&mut env, proc_("q5", c(), x("i64"), ap(x("i64.add"), vec![let_("r", pick(), x("r")), int(1)])), "E2015");
}
