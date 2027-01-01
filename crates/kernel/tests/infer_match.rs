//! A match with neither `returns` nor an expected type takes the type of its first arm
//! (in constructor order) as a constant motive, when that type does not mention the
//! arm's own binders. This is the rule `returns T` with the `T` the source could have
//! written, so every other rule (modes, proc placement, let opacity) applies unchanged.

mod common;
use common::*;

use std::rc::Rc;

use vow_core::{Arm, Decl, Span, Term};
use vow_kernel::{decl_hash, pretty, Env};

fn bool_param() -> Vec<P> {
    vec![p("c", x("Bool"))]
}

fn if_c(a: N, b: N) -> N {
    mat(x("c"), vec![arm("true", &[], a), arm("false", &[], b)])
}

#[test]
fn let_of_an_if_is_inferred_and_elaborated() {
    let mut env = prelude();
    // `let x = if c { 1 } else { 2 }; x`
    let d = func("f", bool_param(), x("i64"), let_("x", if_c(int(1), int(2)), x("x")));
    let Decl::Fn(f) = ok(&mut env, d) else { panic!() };
    let Term::Let { ty: Some(ty), val, .. } = &*f.body else { panic!("{:?}", f.body) };
    assert_eq!(pretty(ty, &[]), "i64");
    let Term::Match { motive: Some(m), scrut_ty: Some(st), .. } = &**val else { panic!() };
    assert_eq!(pretty(&m.body, &["c".into(), "_".into()]), "i64");
    assert_eq!(pretty(st, &["c".into()]), "Bool");
    // The elaborated declaration rechecks to the same hash.
    let mut env2 = prelude();
    let again = ok(&mut env2, Decl::Fn(f.clone()));
    assert_eq!(decl_hash(&Decl::Fn(f), &|_| None), decl_hash(&again, &|_| None));
    assert_eq!(pretty(&env.normalize(&ap(x("f"), vec![x("Bool.false")]).closed()), &[]), "2");
}

#[test]
fn hoisted_if_with_proc_calls() {
    // `k(if c { p(1) } else { p(2) }, 3)` is hoisted to
    // `let t = if c { p(1) } else { p(2) }; k(t, 3)`.
    let mut env = prelude();
    ok(&mut env, proc_("p", vec![p("n", x("i64"))], x("i64"), x("n")));
    ok(&mut env, func("k", vec![p("a", x("i64")), p("b", x("i64"))], x("i64"), bin("i64.add", x("a"), x("b"))));
    let call = |n| ap(x("p"), vec![int(n)]);
    ok(&mut env, proc_("q", bool_param(), x("i64"), let_("t", if_c(call(1), call(2)), ap(x("k"), vec![x("t"), int(3)]))));
    // The let is opaque, as a checked one would be.
    rejects(
        &mut env,
        proc_(
            "q2",
            bool_param(),
            x("i64"),
            let_(
                "t",
                if_c(call(1), call(1)),
                let_t("e", eq(x("i64"), x("t"), ap(x("k"), vec![int(1), int(0)])), refl(x("i64"), int(1)), int(0)),
            ),
        ),
        "E2002",
    );
    // Placement and modes as for a checked match.
    rejects(&mut env, proc_("q3", bool_param(), x("i64"), glet("t", if_c(call(1), call(2)), int(0))), "E2013");
    rejects(&mut env, func("q4", bool_param(), x("i64"), let_("t", if_c(call(1), call(2)), x("t"))), "E2014");
    rejects(&mut env, proc_("q5", bool_param(), x("i64"), ap(x("k"), vec![if_c(call(1), call(2)), int(3)])), "E2015");
    rejects(&mut env, func("q6", vec![p("c", x("Bool")), gp("g", x("i64"))], x("i64"), let_("t", if_c(x("g"), int(2)), x("t"))), "E2012");
    ok(&mut env, func("q7", vec![p("c", x("Bool")), gp("g", x("i64"))], x("i64"), glet("t", if_c(x("g"), int(2)), int(0))));
}

#[test]
fn arms_of_different_types_point_at_the_second_arm() {
    let mut env = prelude();
    let sp = |n: u32| Span::new(0, n, n + 1);
    let m = Term::Match {
        scrut: Rc::new(Term::Var { idx: 0, span: sp(1) }),
        scrut_ty: None,
        eq_name: None,
        motive: None,
        // Written `false` first: constructor order makes `true` the first arm.
        arms: vec![
            Arm {
                ctor: "false".into(),
                binders: vec![],
                mults: vec![],
                body: Rc::new(Term::Global { name: "Bool.true".into(), span: sp(20) }),
                span: sp(2),
            },
            Arm { ctor: "true".into(), binders: vec![], mults: vec![], body: Rc::new(Term::Int { value: 1, span: sp(10) }), span: sp(3) },
        ],
        borrow: false,
        span: sp(0),
    };
    let body = Rc::new(Term::Let {
        mult: vow_core::Mult::Many,
        name: "x".into(),
        ty: None,
        val: Rc::new(m),
        body: Rc::new(Term::Var { idx: 0, span: sp(30) }),
        span: sp(31),
        run: Default::default(),
    });
    let d = Decl::Fn(vow_core::FnDecl {
        assumes: Vec::new(),
        limits: Vec::new(),
        kind: vow_core::FnKind::Total,
        name: "f".into(),
        params: vec![vow_core::Param { mult: vow_core::Mult::Many, name: "c".into(), ty: x("Bool").closed(), span: sp(40) }],
        ret: x("i64").closed(),
        body,
        export: false,
        compile: false,
        constant: false,
        member: None,
        decreases: None,
        ends: vow_core::Ends::Unsaid,
        span: sp(50),
        lends: None,
    });
    let ds = errs(&mut env, d);
    assert_eq!(codes(&ds), vec!["E2002"]);
    assert_eq!(ds[0].span, sp(20));
    assert_eq!(ds[0].notes, vec!["expected: i64".to_string(), "actual: Bool".to_string()]);
}

#[test]
fn nested_inferred_matches() {
    let mut env = prelude();
    let inner = mat(x("d"), vec![arm("true", &[], int(1)), arm("false", &[], int(2))]);
    let outer = mat(x("c"), vec![arm("true", &[], inner), arm("false", &[], int(3))]);
    ok(&mut env, func("f", vec![p("c", x("Bool")), p("d", x("Bool"))], x("i64"), let_("v", outer, x("v"))));
    assert_eq!(pretty(&env.normalize(&ap(x("f"), vec![x("Bool.true"), x("Bool.false")]).closed()), &[]), "2");
    // A Nat match whose first constructor has no fields and whose later arm uses its field.
    ok(
        &mut env,
        func(
            "pred",
            vec![p("n", x("Nat"))],
            x("Nat"),
            let_("v", mat(x("n"), vec![arm("succ", &["k"], x("k")), arm("zero", &[], zero())]), x("v")),
        ),
    );
    // An inferred match in a type position.
    ok(&mut env, func("T", bool_param(), ty(1), let_("A", if_c(x("Nat"), x("Bool")), typ())));
}

#[test]
fn inferred_motive_cannot_smuggle_arm_scoped_types() {
    let mut env = prelude();
    ok(&mut env, proc_("flip", vec![], x("Bool"), x("Bool.true")));
    // Through the `with` equation.
    rejects(
        &mut env,
        func(
            "s1",
            bool_param(),
            x("Nat"),
            let_(
                "e",
                if_c(refl(eq(x("Bool"), x("c"), x("Bool.true")), x("h")), refl(eq(x("Bool"), x("c"), x("Bool.false")), x("h"))).with("h"),
                zero(),
            ),
        ),
        "E2021",
    );
    // Through a field whose type is another field.
    ok(&mut env, data("Dyn", vec![], 1, vec![("mk", vec![p("A", typ()), p("a", x("A"))])]));
    rejects(
        &mut env,
        func("s2", vec![p("d", x("Dyn"))], x("Nat"), let_("v", mat(x("d"), vec![arm("mk", &["A", "a"], x("a"))]), zero())),
        "E2021",
    );
    // Through an opaque let inside the arm.
    rejects(
        &mut env,
        proc_(
            "s3",
            bool_param(),
            x("Nat"),
            let_("r", if_c(let_("a", x("flip"), refl(x("Bool"), x("a"))), refl(x("Bool"), x("Bool.true"))), zero()),
        ),
        "E2021",
    );
    // Through the first arm's binder when the second arm would fit: still refused.
    rejects(
        &mut env,
        func(
            "s4",
            vec![p("n", x("Nat"))],
            x("Nat"),
            let_("v", mat(x("n"), vec![arm("zero", &[], refl(x("Nat"), zero())), arm("succ", &["k"], refl(x("Nat"), x("k")))]), zero()),
        ),
        "E2002",
    );
    // A type that mentions a binder only before normalisation is independent of it.
    ok(
        &mut env,
        func(
            "s5",
            vec![p("n", x("Nat"))],
            x("Nat"),
            let_(
                "v",
                mat(x("n"), vec![arm("zero", &[], zero()), arm("succ", &["k"], ap(lam("y", x("Nat"), x("y")), vec![x("k")]))]),
                x("v"),
            ),
        ),
    );
    // The inferred type of a match cannot be used to prove false.
    rejects(&mut env, func("boom", bool_param(), x("Empty"), let_("v", if_c(x("Unit.unit"), x("Unit.unit")), x("v"))), "E2002");
    let _ = Env::new();
}
