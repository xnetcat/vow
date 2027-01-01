//! Programs the kernel must reject, each with its specific error code.

mod common;

use std::rc::Rc;

use common::*;
use vow_core::{Decl, FnDecl, FnKind, Span, Term};
use vow_kernel::{codes, Env};

#[test]
fn type_is_not_in_type() {
    let mut env = Env::new();
    let ds = rejects(&mut env, func("bad", vec![], typ(), typ()), "E2002");
    assert_eq!(ds[0].notes, vec!["expected: Type".to_string(), "actual: Type(1)".to_string()]);
    // A function type over `Type` is in `Type(1)`.
    rejects(&mut env, func("bad2", vec![], typ(), pi("A", typ(), x("A"))), "E2002");
    ok(&mut env, func("good", vec![], ty(1), pi("A", typ(), x("A"))));
    // `Eq` over `Type` is in `Type(1)`.
    rejects(&mut env, func("bad3", vec![], typ(), eq(typ(), x("i64"), x("i64"))), "E2002");
}

#[test]
fn field_in_too_high_a_universe() {
    let mut env = Env::new();
    rejects(&mut env, data("Box", vec![], 0, vec![("mk", vec![p("A", typ())])]), "E2008");
    rejects(&mut env, data("Box2", vec![], 0, vec![("mk", vec![p("f", arr(typ(), x("i64")))])]), "E2008");
    ok(&mut env, data("Box3", vec![], 1, vec![("mk", vec![p("A", typ())])]));
    // A parameter may live anywhere.
    ok(
        &mut env,
        data("List", vec![p("A", typ())], 0, vec![("nil", vec![]), ("cons", vec![p("h", x("A")), p("t", ap(x("List"), vec![x("A")]))])]),
    );
}

#[test]
fn non_positive_data_types() {
    let mut env = prelude();
    let shapes: Vec<(&str, Vec<P>, Vec<P>)> = vec![
        ("Neg", vec![], vec![p("f", arr(x("Neg"), x("Empty")))]),
        ("Fun", vec![], vec![p("f", arr(x("Nat"), x("Fun")))]),
        ("Wrong", vec![p("A", typ())], vec![p("t", ap(x("Wrong"), vec![x("Nat")]))]),
        ("Swap", vec![p("A", typ()), p("B", typ())], vec![p("t", ap(x("Swap"), vec![x("B"), x("A")]))]),
        ("InEq", vec![], vec![p("e0", x("InEq")), p("e", eq(x("InEq"), x("e0"), x("e0")))]),
        ("Nested", vec![], vec![p("l", ap(x("Keyed"), vec![x("Nested")]))]),
        ("Let", vec![], vec![p("l", let_t("T", typ(), x("Let"), x("T")))]),
    ];
    // A type with a fact about a value of its parameter; `nested.rs` has the types that may be used so.
    ok(&mut env, data("Keyed", vec![p("A", typ())], 0, vec![("mk", vec![p("a", x("A")), gp("e", eq(x("A"), x("a"), x("a")))])]));
    for (name, params, fields) in shapes {
        rejects(&mut env, data(name, params, 0, vec![("mk", fields)]), "E2010");
    }
    // Without its parameter it is not a type at all.
    rejects(&mut env, data("Under", vec![p("A", typ())], 0, vec![("mk", vec![p("t", x("Under"))])]), "E2006");
    // Parameters may be used after earlier fields: the indices shift.
    ok(
        &mut env,
        data(
            "Tree",
            vec![p("A", typ())],
            0,
            vec![
                ("leaf", vec![]),
                ("node", vec![p("l", ap(x("Tree"), vec![x("A")])), p("v", x("A")), p("r", ap(x("Tree"), vec![x("A")]))]),
            ],
        ),
    );
}

#[test]
fn non_terminating_fns() {
    let mut env = prelude();
    // Direct loop with no parameters.
    rejects(&mut env, func("loop0", vec![], x("Nat"), x("loop0")), "E2011");
    // A call on the same variable.
    rejects(&mut env, func("loop1", vec![p("n", x("Nat"))], x("Nat"), ap(x("loop1"), vec![x("n")])), "E2011");
    // A call hidden behind a partial application.
    ok(&mut env, func("apply", vec![p("f", arr(x("Nat"), x("Nat"))), p("n", x("Nat"))], x("Nat"), ap(x("f"), vec![x("n")])));
    rejects(
        &mut env,
        func(
            "loop2",
            vec![p("n", x("Nat")), p("m", x("Nat"))],
            x("Nat"),
            mat(x("n"), vec![arm("zero", &[], zero()), arm("succ", &["k"], ap(x("apply"), vec![ap(x("loop2"), vec![x("k")]), x("m")]))]),
        ),
        "E2011",
    );
    rejects(
        &mut env,
        func(
            "loop3",
            vec![p("n", x("Nat"))],
            x("Nat"),
            mat(x("n"), vec![arm("zero", &[], zero()), arm("succ", &["k"], ap(x("apply"), vec![x("loop3"), x("k")]))]),
        ),
        "E2011",
    );
    // A call on a non-decreasing argument.
    rejects(
        &mut env,
        func(
            "loop4",
            vec![p("n", x("Nat"))],
            x("Nat"),
            mat(x("n"), vec![arm("zero", &[], zero()), arm("succ", &["k"], ap(x("loop4"), vec![succ(x("k"))]))]),
        ),
        "E2011",
    );
    // Arguments swapped between two parameters.
    rejects(
        &mut env,
        func(
            "loop5",
            vec![p("n", x("Nat")), p("m", x("Nat"))],
            x("Nat"),
            mat(x("n"), vec![arm("zero", &[], zero()), arm("succ", &["k"], ap(x("loop5"), vec![x("m"), x("k")]))]),
        ),
        "E2011",
    );
    // Recursion through a lambda wrapper.
    rejects(
        &mut env,
        func("loop6", vec![p("n", x("Nat"))], x("Nat"), ap(lam("m", x("Nat"), ap(x("loop6"), vec![x("m")])), vec![x("n")])),
        "E2011",
    );
    // The name is still registered (opaque) for error recovery, but its rejected body
    // is not exposed.
    assert!(env.global_type("loop1").is_some());
    assert!(env.decl("loop1").is_none());
    assert!(!env.is_checked("loop1"));
    assert_eq!(env.rec_arg("loop1"), None);
}

#[test]
fn ghost_variable_at_run_time() {
    let mut env = prelude();
    rejects(&mut env, func("f", vec![gp("n", x("Nat"))], x("Nat"), x("n")), "E2012");
    // Through a runtime let.
    rejects(&mut env, func("g", vec![gp("n", x("Nat"))], x("Nat"), let_("m", x("n"), x("m"))), "E2012");
    // As a runtime scrutinee.
    rejects(
        &mut env,
        func(
            "h",
            vec![gp("b", x("Bool"))],
            x("Bool"),
            mat(x("b"), vec![arm("true", &[], x("Bool.true")), arm("false", &[], x("Bool.false"))]),
        ),
        "E2012",
    );
    // A ghost field read at run time.
    ok(&mut env, data("G", vec![], 0, vec![("mk", vec![gp("v", x("Nat"))])]));
    rejects(&mut env, func("k", vec![p("g", x("G"))], x("Nat"), mat(x("g"), vec![arm("mk", &["v"], x("v"))])), "E2012");
    // A ghost lambda binder used in its runtime body.
    rejects(&mut env, func("l", vec![], gpi("a", x("Nat"), x("Nat")), glam("a", x("Nat"), x("a"))), "E2012");
    // But ghost variables are fine in ghost positions.
    ok(&mut env, func("ok1", vec![gp("n", x("Nat"))], eq(x("Nat"), x("n"), x("n")), refl(x("Nat"), x("n"))));
    ok(&mut env, func("ok2", vec![gp("n", x("Nat"))], x("Nat"), glet("m", x("n"), zero())));
}

fn with_proc() -> Env {
    let mut env = prelude();
    ok(&mut env, proc_("p", vec![p("x", x("i64"))], x("i64"), x("x")));
    env
}

#[test]
fn proc_in_type() {
    let mut env = with_proc();
    rejects(&mut env, func("f", vec![p("x", x("i64"))], eq(x("i64"), ap(x("p"), vec![x("x")]), x("x")), hole()), "E2013");
    rejects(&mut env, axiom("ax", eq(x("i64"), ap(x("p"), vec![int(1)]), int(1))), "E2013");
    rejects(&mut env, proc_("q", vec![p("x", eq(x("i64"), ap(x("p"), vec![int(1)]), int(1)))], x("i64"), int(0)), "E2013");
}

#[test]
fn proc_in_fn_body() {
    let mut env = with_proc();
    rejects(&mut env, func("f", vec![p("x", x("i64"))], x("i64"), ap(x("p"), vec![x("x")])), "E2014");
    rejects(&mut env, func("g", vec![p("x", x("i64"))], x("i64"), let_("y", ap(x("p"), vec![x("x")]), x("y"))), "E2014");
    rejects(&mut env, func("h", vec![], arr(x("i64"), x("i64")), x("p")), "E2014");
    rejects(&mut env, func("pr", vec![p("x", x("i64"))], x("Unit"), ap(x("io.print_i64"), vec![x("x")])), "E2014");
}

#[test]
fn proc_in_ghost_let() {
    let mut env = with_proc();
    rejects(&mut env, proc_("q", vec![], x("i64"), glet("y", ap(x("p"), vec![int(1)]), int(0))), "E2013");
    // In a refl, a motive or a ghost argument.
    rejects(&mut env, proc_("q2", vec![], x("i64"), let_("e", refl(x("i64"), ap(x("p"), vec![int(1)])), int(0))), "E2013");
}

#[test]
fn proc_nested_as_argument() {
    let mut env = with_proc();
    rejects(&mut env, proc_("q", vec![], x("i64"), bin("i64.add", ap(x("p"), vec![int(1)]), int(2))), "E2015");
    rejects(&mut env, proc_("q2", vec![], x("i64"), ap(x("p"), vec![ap(x("p"), vec![int(1)])])), "E2015");
    // As a scrutinee, even through a let.
    rejects(
        &mut env,
        proc_(
            "q3",
            vec![],
            x("i64"),
            mat(bin("i64.eq", ap(x("p"), vec![int(1)]), int(0)), vec![arm("true", &[], int(0)), arm("false", &[], int(1))]),
        ),
        "E2015",
    );
    rejects(
        &mut env,
        proc_("q4", vec![], x("i64"), ap(lam("v", x("i64"), x("v")), vec![let_("t", ap(x("p"), vec![int(1)]), x("t"))])),
        "E2015",
    );
    // Inside a lambda.
    rejects(
        &mut env,
        proc_("q5", vec![], x("i64"), ap(lam("v", x("i64"), let_("t", ap(x("p"), vec![x("v")]), x("t"))), vec![int(1)])),
        "E2015",
    );
    // Unsaturated.
    rejects(&mut env, proc_("q6", vec![], arr(x("i64"), x("i64")), x("p")), "E2015");
}

#[test]
fn bad_arms() {
    let mut env = prelude();
    let f = |name: &str, arms| func(name, vec![p("n", x("Nat"))], x("Nat"), mat(x("n"), arms));
    rejects(&mut env, f("missing", vec![arm("zero", &[], zero())]), "E2017");
    rejects(&mut env, f("dup", vec![arm("zero", &[], zero()), arm("zero", &[], zero()), arm("succ", &["k"], x("k"))]), "E2018");
    rejects(&mut env, f("arity", vec![arm("zero", &[], zero()), arm("succ", &[], zero())]), "E2019");
    rejects(&mut env, f("arity2", vec![arm("zero", &["a"], zero()), arm("succ", &["k"], x("k"))]), "E2019");
    rejects(&mut env, f("unknown", vec![arm("zero", &[], zero()), arm("succ", &["k"], x("k")), arm("true", &[], zero())]), "E2020");
    // A match on something that is not data.
    rejects(&mut env, func("nd", vec![p("n", x("i64"))], x("i64"), mat(x("n"), vec![])), "E2016");
    rejects(
        &mut env,
        func("nd2", vec![p("h", eq(x("Nat"), zero(), zero()))], x("Nat"), mat(x("h"), vec![arm("refl", &[], zero())])),
        "E2016",
    );
}

#[test]
fn match_with_no_inferable_type() {
    let mut env = prelude();
    // Arms whose type depends on their own binders.
    rejects(
        &mut env,
        func(
            "f",
            vec![p("n", x("Nat"))],
            x("Nat"),
            let_("v", mat(x("n"), vec![arm("zero", &[], zero()), arm("succ", &["k"], refl(x("Nat"), x("k")))]).ret("_", x("Nat")), zero()),
        ),
        "E2002",
    );
    ok(&mut env, data("Box", vec![], 0, vec![("mk", vec![p("v", x("Nat"))])]));
    rejects(
        &mut env,
        func("g", vec![p("b", x("Box"))], x("Nat"), let_("e", mat(x("b"), vec![arm("mk", &["v"], refl(x("Nat"), x("v")))]), zero())),
        "E2021",
    );
    // A match with no arms needs `returns` or an expected type.
    rejects(&mut env, func("h", vec![p("e", x("Empty"))], x("Nat"), let_("v", mat(x("e"), vec![]), x("v"))), "E2021");
    // An inferred match type is a constant motive; a scrutinee of type i64 is not data.
    let m = mat(x("b"), vec![arm("true", &[], int(1)), arm("false", &[], int(2))]);
    rejects(&mut env, func("i", vec![p("b", x("Bool"))], x("i64"), mat(m.clone(), vec![])), "E2016");
    // An argument is checked against the parameter type.
    ok(&mut env, func("j", vec![p("b", x("Bool"))], x("i64"), ap(x("i64.add"), vec![m, int(1)])));
}

#[test]
fn goal_that_cannot_be_generalised() {
    let mut env = prelude();
    let ty_h = || eq(x("Nat"), x("n"), x("n"));
    let d = func(
        "g",
        vec![p("n", x("Nat")), p("h", ty_h())],
        eq(ty_h(), x("h"), x("h")),
        mat(x("n"), vec![arm("zero", &[], hole()), arm("succ", &["k"], hole())]),
    );
    let ds = rejects(&mut env, d, "E2022");
    assert_eq!(codes(&ds), vec!["E2022"]);
    // With `returns` it is fine.
    let d = func(
        "g2",
        vec![p("n", x("Nat")), p("h", ty_h())],
        eq(ty_h(), x("h"), x("h")),
        mat(x("n"), vec![arm("zero", &[], refl(ty_h(), x("h"))), arm("succ", &["k"], refl(ty_h(), x("h")))])
            .ret("_", eq(ty_h(), x("h"), x("h"))),
    );
    ok(&mut env, d);
}

#[test]
fn ill_scoped_variables() {
    let mut env = prelude();
    rejects(&mut env, func("f", vec![p("n", x("Nat"))], x("Nat"), idx(1)), "E2003");
    rejects(&mut env, func("g", vec![p("n", x("Nat"))], idx(7), zero()), "E2003");
    rejects(&mut env, axiom("a", idx(0)), "E2003");
    rejects(&mut env, data("D", vec![p("A", idx(0))], 0, vec![]), "E2003");
    rejects(&mut env, data("D2", vec![], 0, vec![("mk", vec![p("a", idx(3))])]), "E2003");
    rejects(&mut env, func("h", vec![], x("Nat"), idx(u32::MAX)), "E2003");
}

#[test]
fn unknown_globals() {
    let mut env = prelude();
    rejects(&mut env, func("f", vec![], x("Nat"), x("nope")), "E2004");
    rejects(&mut env, axiom("selfref", x("selfref")), "E2004");
    rejects(&mut env, data("D", vec![p("x", x("D"))], 0, vec![]), "E2004");
    // Arms use bare names, so a qualified arm name is unknown.
    rejects(
        &mut env,
        func("g", vec![p("n", x("Nat"))], x("Nat"), mat(x("n"), vec![arm("Nat.zero", &[], zero()), arm("succ", &["k"], x("k"))])),
        "E2020",
    );
}

#[test]
fn redeclared_names() {
    let mut env = prelude();
    rejects(&mut env, nat(), "E2005");
    rejects(&mut env, func("add", vec![], x("Nat"), zero()), "E2005");
    rejects(&mut env, func("Nat.succ", vec![], x("Nat"), zero()), "E2005");
    rejects(&mut env, axiom("Bool", typ()), "E2005");
    rejects(&mut env, data("Two", vec![], 0, vec![("a", vec![]), ("a", vec![])]), "E2005");
    ok(&mut env, func("Three.c", vec![], x("Nat"), zero()));
    rejects(&mut env, data("Three", vec![], 0, vec![("c", vec![])]), "E2005");
}

#[test]
fn other_errors() {
    let mut env = prelude();
    // Not a type.
    rejects(&mut env, axiom("a", zero()), "E2006");
    // Not a function.
    rejects(&mut env, func("f", vec![], x("Nat"), ap(zero(), vec![zero()])), "E2007");
    // Universe overflow, without panicking.
    rejects(&mut env, func("u", vec![], ty(u32::MAX), hole()), "E2009");
    rejects(&mut env, data("U", vec![], u32::MAX, vec![]), "E2009");
    // LANGUAGE.md 3.7: levels are at most `u32::MAX - 1`, so `Type(u32::MAX - 1)` has no
    // type: neither a term nor a data type may be in it.
    rejects(&mut env, axiom("top", ty(u32::MAX - 1)), "E2009");
    rejects(&mut env, func("u2", vec![], ty(u32::MAX - 1), hole()), "E2009");
    rejects(&mut env, data("U2", vec![], u32::MAX - 1, vec![]), "E2009");
    rejects(&mut env, axiom("top_pi", arr(ty(u32::MAX - 1), x("Nat"))), "E2009");
    // Multiplicity mismatch.
    rejects(&mut env, func("m", vec![], arr(x("Nat"), x("Nat")), glam("a", x("Nat"), x("a"))), "E2023");
    // Bad Eq.elim motive.
    rejects(
        &mut env,
        func(
            "e",
            vec![p("h", eq(x("Nat"), zero(), zero()))],
            x("Nat"),
            elim(x("Nat"), zero(), zero(), lam("y", x("Nat"), x("Nat")), x("h"), zero()),
        ),
        "E2024",
    );
}

#[test]
fn every_code_is_documented_once() {
    let mut seen = std::collections::HashSet::new();
    for (code, desc) in codes::ALL {
        // Codes of 1100 and more are of forms that the parser hands on to the kernel.
        assert!((code.starts_with("E2") || code.starts_with("E11")) && code.len() == 5, "{code}");
        assert!(!desc.is_empty());
        assert!(seen.insert(*code), "duplicate {code}");
    }
}

#[test]
fn never_panics_on_garbage() {
    let mut env = prelude();
    let sp = Span::NONE;
    let garbage: Vec<Term> = vec![
        Term::Var { idx: u32::MAX, span: sp },
        Term::Global { name: "".into(), span: sp },
        Term::Match {
            scrut: Rc::new(Term::Var { idx: 9, span: sp }),
            scrut_ty: Some(Rc::new(Term::Var { idx: 9, span: sp })),
            eq_name: Some("h".into()),
            motive: None,
            arms: vec![],
            borrow: false,
            span: sp,
        },
    ];
    for (i, g) in garbage.into_iter().enumerate() {
        let g = Rc::new(g);
        let d = Decl::Fn(FnDecl {
            assumes: Vec::new(),
            limits: Vec::new(),
            kind: FnKind::Total,
            name: format!("g{i}").into(),
            params: vec![],
            ret: g.clone(),
            body: g.clone(),
            export: false,
            compile: false,
            constant: false,
            member: None,
            decreases: None,
            ends: vow_core::Ends::Unsaid,
            span: sp,
            lends: None,
        });
        assert!(env.check_decl(&d).is_err());
        let _ = env.normalize(&g);
    }
    // Garbage in a well-typed position: a match with arms of the wrong arity, normalised.
    let t = mat(zero(), vec![arm("zero", &["a", "b"], idx(5)), arm("succ", &[], idx(9))]).ret("_", x("Nat"));
    let _ = env.normalize(&t.closed());
}

/// The largest level still accepted: `Type(u32::MAX - 2) : Type(u32::MAX - 1)`, and a
/// function type over it stays at that level (a maximum never exceeds its operands).
#[test]
fn universe_at_the_largest_level_with_a_type() {
    let mut env = prelude();
    env.check_decl(&axiom("big", ty(u32::MAX - 2))).expect("Type(u32::MAX - 2) has a type");
    env.check_decl(&axiom("big_pi", arr(x("big"), ty(u32::MAX - 2)))).expect("a Pi over it");
    env.check_decl(&data("Top", vec![], u32::MAX - 2, vec![])).expect("a data type in it");
    // A cached declaration is held to the same limit.
    let mut fresh = prelude();
    assert_eq!(fresh.assume_decl(&data("U3", vec![], u32::MAX - 1, vec![])).unwrap_err().code, "E2009");
}
