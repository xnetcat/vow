//! Version 1 of the kernel (LANGUAGE.md 6.1 to 8.1) where the outcome does not depend on
//! the arithmetic solver or the ownership checker: sorts and linear types, multiplicity
//! elaboration, builtin and extern declarations, strings, loops, the translation of facts
//! for `auto`, and the rejections of `auto` and `decreases` that hold whatever the solver
//! answers. Every positive test is also correct under the ownership rules.

mod common;

use std::rc::Rc;

use common::*;
use vow_arith::{Expr, Fact, Rel};
use vow_core::{Decl, FnKind, Link, Mult, Sort, Span, Term, TermRef};
use vow_kernel::{arith_facts, decl_hash, deps, pretty, Env};

fn fn_of(d: Decl) -> vow_core::FnDecl {
    match d {
        Decl::Fn(f) => f,
        _ => panic!("not a fn"),
    }
}

fn unit() -> N {
    x("Unit.unit")
}

fn if_(c: N, t: N, e: N) -> N {
    mat(c, vec![arm("true", &[], t), arm("false", &[], e)])
}

fn add_(a: N, b: N) -> N {
    bin("i64.add", a, b)
}

/// `type Box : Own { mk(s: Str, n: i64, ghost g: Str) }`.
fn boxd() -> Decl {
    data_own("Box", vec![], vec![("mk", vec![p("s", x("Str")), p("n", x("i64")), gp("g", x("Str"))])])
}

/// `type Pair(A: Type, B: Type) : Type { mk(a: A, b: B) }`.
fn pair() -> Decl {
    data("Pair", vec![p("A", typ()), p("B", typ())], 0, vec![("mk", vec![p("a", x("A")), p("b", x("B"))])])
}

// ---------------------------------------------------------------------------------------
// Sorts and linear types (7.1)

#[test]
fn own_lives_in_type1_only() {
    let mut env = linear_prelude();
    ok(&mut env, func("o1", vec![], ty(1), own()));
    rejects(&mut env, func("o0", vec![], typ(), own()), "E2002");
    assert_eq!(pretty(&env.global_type("Str").unwrap(), &[]), "Own");
}

#[test]
fn linear_data_types() {
    let mut env = linear_prelude();
    let Decl::Data(d) = ok(&mut env, boxd()) else { panic!() };
    let mults: Vec<Mult> = d.ctors[0].fields.iter().map(|f| f.mult).collect();
    assert_eq!(mults, vec![Mult::Linear, Mult::Many, Mult::Ghost]);
    assert_eq!(pretty(&env.global_type("Box").unwrap(), &[]), "Own");
    // The constructor's type has a linear binder for the linear field.
    assert_eq!(pretty(&env.global_type("Box.mk").unwrap(), &[]), "Str -> i64 -> (ghost g: Str) -> Box");
    // A recursive linear type: the field of its own type is linear.
    let list = data_own("SList", vec![], vec![("nil", vec![]), ("cons", vec![p("h", x("Str")), p("t", x("SList"))])]);
    let Decl::Data(l) = ok(&mut env, list) else { panic!() };
    assert_eq!(l.ctors[1].fields[1].mult, Mult::Linear);
}

#[test]
fn type_data_rejects_non_ghost_linear_fields() {
    let mut env = linear_prelude();
    rejects(&mut env, data("Bad", vec![], 0, vec![("mk", vec![p("s", x("Str"))])]), "E2028");
    rejects(&mut env, data("Bad1", vec![], 1, vec![("mk", vec![p("s", x("Str"))])]), "E2028");
    // A ghost field may mention a linear value.
    ok(&mut env, data("Fine", vec![], 0, vec![("mk", vec![gp("s", x("Str")), p("n", x("i64"))])]));
    // An Own data type counts as level 0.
    rejects(&mut env, data_own("Big", vec![], vec![("mk", vec![p("t", typ())])]), "E2008");
}

#[test]
fn equations_and_functions_over_linear_types() {
    let mut env = linear_prelude();
    // `Eq(A, a, b)` with `A : Own` is in Type(0); so is a function type with a linear domain.
    ok(&mut env, func("e", vec![], typ(), eq(x("Str"), str_("a"), str_("a"))));
    ok(&mut env, func("fty", vec![], typ(), pi("s", x("Str"), x("i64"))));
    ok(&mut env, func("r", vec![gp("s", x("Str"))], eq(x("Str"), x("s"), x("s")), refl(x("Str"), x("s"))));
    let f = fn_of(ok(&mut env, func("fty2", vec![], typ(), pi("s", x("Str"), x("Str")))));
    let Term::Pi { mult, .. } = &*f.body else { panic!() };
    assert_eq!(*mult, Mult::Linear);
}

/// A type parameter ranges over `Type(n)`, so a linear type is never a type argument:
/// directly, through a type-level function, a stuck application or a match.
#[test]
fn attack_linear_type_as_type_argument() {
    let mut env = linear_prelude();
    ok(&mut env, pair());
    rejects(&mut env, func("a1", vec![gp("q", ap(x("Pair"), vec![x("Str"), x("i64")]))], x("Unit"), unit()), "E2002");
    ok(&mut env, func("L", vec![p("u", x("Unit"))], own(), x("Str")));
    rejects(&mut env, func("a2", vec![gp("q", ap(x("Pair"), vec![ap(x("L"), vec![unit()]), x("i64")]))], x("Unit"), unit()), "E2002");
    rejects(
        &mut env,
        func(
            "a3",
            vec![gp("F", arr(x("Unit"), own())), gp("q", ap(x("Pair"), vec![ap(x("F"), vec![unit()]), x("i64")]))],
            x("Unit"),
            unit(),
        ),
        "E2002",
    );
    let m = mat(x("b"), vec![arm("true", &[], x("Str")), arm("false", &[], x("Str"))]).ret("z", own());
    rejects(&mut env, func("a4", vec![gp("b", x("Bool")), gp("q", ap(x("Pair"), vec![m, x("i64")]))], x("Unit"), unit()), "E2002");
    // A type-level function over `Type` cannot be applied to a linear type either.
    rejects(&mut env, func("a5", vec![gp("F", arr(typ(), typ())), gp("q", ap(x("F"), vec![x("Str")]))], x("Unit"), unit()), "E2002");
    // A polymorphic function cannot be instantiated at a linear type to copy a value.
    ok(&mut env, func("id", vec![gp("T", typ()), p("v", x("T"))], x("T"), x("v")));
    rejects(&mut env, func("dup", vec![p("s", x("Str"))], x("Str"), ap(x("id"), vec![x("Str"), x("s")])), "E2002");
    // Nor can a non-linear data type be made to hold a linear value through a parameter.
    let cell = data("Cell", vec![p("A", typ())], 0, vec![("mk", vec![p("v", x("A"))])]);
    ok(&mut env, cell);
    rejects(
        &mut env,
        func("smuggle", vec![p("s", x("Str"))], ap(x("Cell"), vec![x("Str")]), ap(x("Cell.mk"), vec![x("Str"), x("s")])),
        "E2002",
    );
}

// ---------------------------------------------------------------------------------------
// Multiplicity elaboration (6.1, 7.1)

#[test]
fn binders_of_linear_type_become_linear() {
    let mut env = linear_prelude();
    let f = fn_of(ok(&mut env, func("ids", vec![p("s", x("Str"))], x("Str"), x("s"))));
    assert_eq!(f.params[0].mult, Mult::Linear);
    // A `let` without a type, a `let` with one, a lambda and a function type.
    let f = fn_of(ok(&mut env, func("lt", vec![p("s", x("Str"))], x("Str"), let_("t", x("s"), x("t")))));
    assert!(matches!(&*f.body, Term::Let { mult: Mult::Linear, .. }));
    let f = fn_of(ok(&mut env, func("lt2", vec![p("s", x("Str"))], x("Str"), let_t("t", x("Str"), x("s"), x("t")))));
    assert!(matches!(&*f.body, Term::Let { mult: Mult::Linear, .. }));
    let f = fn_of(ok(&mut env, func("lam", vec![], pi("s", x("Str"), x("Str")), lam("s", x("Str"), x("s")))));
    assert!(matches!(&*f.body, Term::Lam { mult: Mult::Linear, .. }));
    assert!(matches!(&*f.ret, Term::Pi { mult: Mult::Linear, .. }));
    // A non-linear binder stays `Many` even when the input says `Linear`.
    let d = func("nl", vec![(Mult::Linear, "n", x("i64"))], x("i64"), x("n"));
    assert_eq!(fn_of(ok(&mut env, d)).params[0].mult, Mult::Many);
    // Elaboration is idempotent: checking the output again gives the same declaration.
    let e1 = ok(&mut env, func("lt3", vec![p("s", x("Str"))], x("Str"), let_("t", x("s"), x("t"))));
    let mut env2 = linear_prelude();
    let e2 = ok(&mut env2, e1.clone());
    assert_eq!(decl_hash(&e1, &|_| None), decl_hash(&e2, &|_| None));
}

#[test]
fn ref_only_on_linear_parameters() {
    let mut env = linear_prelude();
    let f = fn_of(ok(&mut env, func("len", vec![rp("s", x("Str"))], x("i64"), ap(x("Str.len"), vec![x("s")]))));
    assert_eq!(f.params[0].mult, Mult::Ref);
    // The function's type says so too.
    assert!(matches!(&*env.global_type("len").unwrap(), Term::Pi { mult: Mult::Ref, .. }));
    assert_eq!(pretty(&env.global_type("len").unwrap(), &[]), "(ref s: Str) -> i64");
    ok(&mut env, proc_("pr", vec![rp("s", x("Str"))], x("Unit"), ap(x("io.print_str"), vec![x("s")])));
    rejects(&mut env, func("r1", vec![rp("n", x("i64"))], x("i64"), x("n")), "E2029");
    rejects(&mut env, func("r2", vec![], x("Unit"), let_("g", lam_m(Mult::Ref, "s", ty(0), unit()), unit())), "E2029");
    // On a `let` the mark follows from the value: here the owned `s` moves to `t`.
    let f = fn_of(ok(&mut env, func("r3", vec![p("s", x("Str"))], x("Str"), let_m(Mult::Ref, "t", x("s"), x("t")))));
    assert!(matches!(&*f.body, Term::Let { mult: Mult::Linear, .. }));
    rejects(&mut env, func("r4", vec![gp("g", pi_m(Mult::Ref, "s", ty(0), x("i64")))], x("Unit"), unit()), "E2029");
    // A function type and a lambda may have a `ref` parameter of linear type.
    ok(&mut env, func("r2l", vec![], x("Unit"), glet("g", lam_m(Mult::Ref, "s", x("Str"), unit()), unit())));
    ok(&mut env, func("r4l", vec![gp("g", pi_m(Mult::Ref, "s", x("Str"), x("i64")))], x("Unit"), unit()));
    // On a type whose values may be copied it says nothing there.
    ok(&mut env, func("r2c", vec![], x("Unit"), let_("g", lam_m(Mult::Ref, "s", x("i64"), unit()), unit())));
    let f = fn_of(ok(&mut env, func("r4c", vec![p("g", pi_m(Mult::Ref, "s", x("i64"), x("i64")))], x("Unit"), unit())));
    assert_eq!(pretty(&f.params[0].ty, &[]), "i64 -> i64");
    rejects(&mut env, data_own("R5", vec![], vec![("mk", vec![rp("s", x("Str"))])]), "E2029");
    rejects(&mut env, data("R6", vec![rp("s", x("Str"))], 0, vec![]), "E2029");
    rejects(&mut env, type_const("R7", vec![rp("s", x("Str"))], Sort::Own), "E2029");
    rejects(&mut env, builtin_fn("R8", vec![rp("n", x("i64"))], x("i64")), "E2029");
    // A variable of a loop may be a view, which the loop then does not own.
    let lp = loop_(vec![(Mult::Ref, "t".into(), x("Str"), x("s"))], x("Str"), brk(x("t")));
    rejects(&mut env, proc_("R9", vec![p("s", x("Str"))], x("Str"), lp), "E2505");
}

#[test]
fn arm_multiplicities() {
    let mut env = linear_prelude();
    ok(&mut env, boxd());
    let mults_of = |d: Decl| {
        let f = fn_of(d);
        let Term::Match { arms, .. } = &*f.body else { panic!() };
        arms[0].mults.clone()
    };
    let owned = func("un", vec![p("b", x("Box"))], x("Str"), mat(x("b"), vec![arm("mk", &["s", "n", "g"], x("s"))]));
    assert_eq!(mults_of(ok(&mut env, owned)), vec![Mult::Linear, Mult::Many, Mult::Ghost]);
    let borrowed = func("bl", vec![rp("b", x("Box"))], x("i64"), mat(x("b"), vec![arm("mk", &["s", "n", "g"], x("n"))]));
    assert_eq!(mults_of(ok(&mut env, borrowed)), vec![Mult::Ref, Mult::Many, Mult::Ghost]);
    // Matching a borrowed field again borrows its fields.
    ok(&mut env, data_own("Two", vec![], vec![("mk", vec![p("b", x("Box"))])]));
    let nested = func(
        "nb",
        vec![rp("t", x("Two"))],
        x("i64"),
        mat(x("t"), vec![arm("mk", &["b"], mat(x("b"), vec![arm("mk", &["s", "n", "g"], x("n"))]))]),
    );
    let f = fn_of(ok(&mut env, nested));
    let Term::Match { arms, .. } = &*f.body else { panic!() };
    assert_eq!(arms[0].mults, vec![Mult::Ref]);
    let Term::Match { arms, .. } = &*arms[0].body else { panic!() };
    assert_eq!(arms[0].mults, vec![Mult::Ref, Mult::Many, Mult::Ghost]);
    // A non-linear data type has no linear binders.
    let f = fn_of(ok(
        &mut env,
        func("nn", vec![p("n", x("Nat"))], x("Nat"), mat(x("n"), vec![arm("zero", &[], zero()), arm("succ", &["k"], x("k"))])),
    ));
    let Term::Match { arms, .. } = &*f.body else { panic!() };
    assert_eq!(arms[1].mults, vec![Mult::Many]);
}

/// In ghost code a function with a `ref` parameter fits a function type with a linear one:
/// ownership means nothing there. Ghost-ness always has to agree.
#[test]
fn function_types_agree_on_linear_binders() {
    let mut env = linear_prelude();
    ok(&mut env, func("h", vec![gp("f", pi("s", x("Str"), x("i64")))], x("Unit"), unit()));
    ok(&mut env, func("u", vec![], x("Unit"), ap(x("h"), vec![x("Str.len")])));
    ok(&mut env, func("h2", vec![gp("f", gpi("s", x("Str"), x("i64")))], x("Unit"), unit()));
    rejects(&mut env, func("u2", vec![], x("Unit"), ap(x("h2"), vec![x("Str.len")])), "E2002");
    // A lambda checked against a function type whose binder is linear.
    ok(&mut env, func("u3", vec![], x("Unit"), ap(x("h"), vec![lam("s", x("Str"), ap(x("Str.len"), vec![x("s")]))])));
    rejects(&mut env, func("u4", vec![], x("Unit"), ap(x("h"), vec![glam("s", x("Str"), int(0))])), "E2023");
    // An inferred let type keeps the borrowed binder and re-checks.
    let f = fn_of(ok(&mut env, func("u5", vec![], x("Unit"), glet("g", x("Str.len"), unit()))));
    let Term::Let { ty: Some(t), .. } = &*f.body else { panic!() };
    assert!(matches!(&**t, Term::Pi { mult: Mult::Ref, .. }));
    let mut env2 = linear_prelude();
    ok(&mut env2, Decl::Fn(f));
}

// ---------------------------------------------------------------------------------------
// Builtin and extern declarations (5.6)

#[test]
fn builtins_are_opaque_checked_and_not_axioms() {
    let mut env = linear_prelude();
    assert!(env.axioms().is_empty());
    assert!(matches!(env.decl("Str"), Some(Decl::TypeConst(c)) if c.sort == Sort::Own));
    assert!(matches!(env.decl("Str.len"), Some(Decl::Extern(e)) if e.kind == FnKind::Total && e.params[0].mult == Mult::Ref));
    assert!(matches!(env.decl("io.print_str"), Some(Decl::Extern(e)) if e.kind == FnKind::Proc));
    assert!(env.is_checked("Array.get") && !env.is_derived("Array.get"));
    // A builtin fn never reduces, also on literals, but for the length of one.
    let d = func("t", vec![], eq(x("Str"), ap(x("Str.clone"), vec![str_("ab")]), str_("ab")), refl(x("Str"), str_("ab")));
    rejects(&mut env, d, "E2002");
    let len = |n: i64| func("l", vec![], eq(x("i64"), ap(x("Str.len"), vec![str_("ab")]), int(n)), refl(x("i64"), int(n)));
    ok(&mut env, len(2));
    let mut env = linear_prelude();
    rejects(&mut env, len(3), "E2002");
    // It is usable in ghost code and in a fn body.
    ok(&mut env, func("g", vec![gp("s", x("Str"))], typ(), eq(x("i64"), ap(x("Str.len"), vec![x("s")]), int(0))));
    // A builtin proc follows every proc rule.
    rejects(&mut env, func("pf", vec![rp("s", x("Str"))], x("Unit"), ap(x("io.print_str"), vec![x("s")])), "E2014");
}

#[test]
fn extern_procs() {
    let mut env = linear_prelude();
    ok(&mut env, extern_proc("host.read", vec![], x("i64")));
    ok(&mut env, extern_proc("host.log", vec![rp("s", x("Str"))], x("Unit")));
    assert!(env.axioms().is_empty());
    ok(&mut env, proc_("p", vec![], x("i64"), ap(x("host.read"), vec![])));
    rejects(&mut env, func("f", vec![], x("i64"), ap(x("host.read"), vec![])), "E2014");
    rejects(&mut env, proc_("p2", vec![], x("i64"), add_(ap(x("host.read"), vec![]), int(1))), "E2015");
    rejects(&mut env, proc_("p3", vec![], x("Unit"), glet("g", ap(x("host.read"), vec![]), unit())), "E2013");
    // Only a proc may be imported from the host.
    let bad = ext(FnKind::Total, "host.f", vec![p("n", x("i64"))], x("i64"), Link::Import { module: "m".into(), name: "f".into() });
    rejects(&mut env, bad, "E2030");
    // The link is part of the hash.
    let a = extern_proc("q", vec![], x("i64"));
    let b = ext(FnKind::Proc, "q", vec![], x("i64"), Link::Import { module: "other".into(), name: "q".into() });
    assert_ne!(decl_hash(&a, &|_| None), decl_hash(&b, &|_| None));
    assert_eq!(deps(&extern_proc("q", vec![rp("s", x("Str"))], x("Unit"))), vec!["Str".into(), "Unit".into()] as Vec<vow_core::Name>);
}

#[test]
fn assume_builtins_and_externs() {
    let mut env = linear_prelude();
    ok(&mut env, extern_proc("host.read", vec![], x("i64")));
    let mut env2 = prelude();
    for d in std_builtins() {
        let e = env.decl(d.name()).unwrap().clone();
        env2.assume_decl(&e).unwrap();
    }
    env2.assume_decl(env.decl("host.read").unwrap()).unwrap();
    assert!(env2.axioms().is_empty());
    ok(&mut env2, func("s", vec![], x("Str"), str_("x")));
    rejects(&mut env2, func("f", vec![], x("i64"), ap(x("host.read"), vec![])), "E2014");
    // An imported total function is refused by `assume_decl` too.
    let bad = ext(FnKind::Total, "host.f", vec![], x("i64"), Link::Import { module: "m".into(), name: "f".into() });
    assert_eq!(env2.assume_decl(&bad).unwrap_err().code, "E2030");
}

// ---------------------------------------------------------------------------------------
// Strings (5.6)

#[test]
fn string_literals() {
    let mut env = linear_prelude();
    ok(&mut env, func("s", vec![], x("Str"), str_("hi")));
    ok(&mut env, func("e", vec![], eq(x("Str"), str_("ab"), str_("ab")), refl(x("Str"), str_("ab"))));
    rejects(&mut env, func("e2", vec![], eq(x("Str"), str_("ab"), str_("ac")), refl(x("Str"), str_("ab"))), "E2002");
    rejects(&mut env, func("e3", vec![], eq(x("Str"), str_("ab"), str_("ab\0")), refl(x("Str"), str_("ab"))), "E2002");
    rejects(&mut env, func("n", vec![], x("i64"), str_("hi")), "E2002");
}

#[test]
fn string_literals_need_the_builtin_type() {
    let mut env = prelude();
    let lit = |n: &str| func(n, vec![gp("u", eq(x("i64"), int(0), int(0)))], x("Unit"), glet("v", str_("x"), unit()));
    rejects(&mut env, lit("a"), "E2027");
    let mut env = prelude();
    ok(&mut env, type_const("Str", vec![p("n", x("i64"))], Sort::Own));
    rejects(&mut env, lit("b"), "E2027");
    let mut env = prelude();
    ok(&mut env, type_const("Str", vec![], Sort::Type(0)));
    rejects(&mut env, lit("c"), "E2027");
    let mut env = prelude();
    ok(&mut env, data_own("Str", vec![], vec![]));
    rejects(&mut env, lit("d"), "E2027");
}

#[test]
fn printing_new_terms() {
    let bytes: &[u8] = b"a\n\t\r\0\\\"\x7f\xff~ ";
    let t: TermRef = Rc::new(Term::Str { bytes: bytes.into(), span: Span::NONE });
    assert_eq!(pretty(&t, &[]), r#""a\n\t\r\0\\\"\x7f\xff~ ""#);
    let lp = loop_(
        vec![lv("i", x("i64"), int(0)), glv("h", eq(x("i64"), x("i"), x("i")), refl(x("i64"), int(0)))],
        x("i64"),
        if_(bin("i64.lt", x("i"), int(3)), cont(vec![add_(x("i"), int(1)), refl(x("i64"), add_(x("i"), int(1)))]), brk(x("i"))),
    );
    assert_eq!(
        pretty(&lp.closed(), &[]),
        "loop (i: i64 = 0, ghost h: Eq(i64, i, i) = refl(i64, 0)) -> i64 { if i < 3 { continue(i + 1, refl(i64, i + 1)) } else { break(i) } }"
    );
    assert_eq!(pretty(&ap(x("f"), vec![own(), auto()]).closed(), &[]), "f(Own, auto)");
}

// ---------------------------------------------------------------------------------------
// Loops (6.6)

/// `loop (i: i64 = 0, acc: i64 = 0) -> i64 { if i < n { continue(i + 1, acc + i) } else { break(acc) } }`.
fn sum_loop() -> N {
    loop_(
        vec![lv("i", x("i64"), int(0)), lv("acc", x("i64"), int(0))],
        x("i64"),
        if_(bin("i64.lt", x("i"), x("n")), cont(vec![add_(x("i"), int(1)), add_(x("acc"), x("i"))]), brk(x("acc"))),
    )
}

#[test]
fn loops_in_procs() {
    let mut env = linear_prelude();
    let f = fn_of(ok(&mut env, proc_("sum", vec![p("n", x("i64"))], x("i64"), sum_loop())));
    assert!(matches!(&*f.body, Term::Loop { vars, .. } if vars.iter().all(|v| v.mult == Mult::Many)));
    // As the value of a let, in a match arm, and nested.
    ok(&mut env, proc_("sum2", vec![p("n", x("i64"))], x("i64"), let_("r", sum_loop(), add_(x("r"), int(1)))));
    ok(&mut env, proc_("sum3", vec![p("n", x("i64")), p("b", x("Bool"))], x("i64"), if_(x("b"), sum_loop(), int(0))));
    let inner =
        loop_(vec![lv("j", x("i64"), int(0))], x("i64"), if_(bin("i64.lt", x("j"), int(3)), cont(vec![add_(x("j"), int(1))]), brk(x("j"))));
    let outer = loop_(
        vec![lv("i", x("i64"), int(0)), lv("s", x("i64"), int(0))],
        x("i64"),
        let_("t", inner, if_(bin("i64.lt", x("i"), int(2)), cont(vec![add_(x("i"), int(1)), add_(x("s"), x("t"))]), brk(x("s")))),
    );
    ok(&mut env, proc_("nest", vec![], x("i64"), outer));
    // Proc calls inside a loop body follow the usual placement rule.
    let body = let_("u", ap(x("io.print_i64"), vec![x("i")]), cont(vec![add_(x("i"), int(1))]));
    ok(&mut env, proc_("forever", vec![], x("i64"), loop_(vec![lv("i", x("i64"), int(0))], x("i64"), body)));
    // A linear loop variable.
    let f =
        fn_of(ok(&mut env, proc_("ls", vec![p("s", x("Str"))], x("Str"), loop_(vec![lv("t", x("Str"), x("s"))], x("Str"), brk(x("t"))))));
    assert!(matches!(&*f.body, Term::Loop { vars, .. } if vars[0].mult == Mult::Linear));
}

#[test]
fn loop_placement() {
    let mut env = linear_prelude();
    let one = || loop_(vec![], x("i64"), brk(int(1)));
    rejects(&mut env, func("f", vec![], x("i64"), one()), "E2031");
    rejects(&mut env, proc_("arg", vec![], x("i64"), add_(one(), int(1))), "E2031");
    rejects(&mut env, proc_("gh", vec![], x("i64"), glet("g", one(), int(0))), "E2031");
    rejects(&mut env, proc_("lm", vec![], x("i64"), let_("g", lam("u", x("Unit"), one()), int(0))), "E2031");
    rejects(&mut env, proc_("scr", vec![], x("i64"), mat(one(), vec![])), "E2031");
    // Not as the tail of a loop body either: a tail must be continue or break.
    rejects(&mut env, proc_("tl", vec![], x("i64"), loop_(vec![], x("i64"), one())), "E2032");
}

#[test]
fn loop_tails() {
    let mut env = linear_prelude();
    ok(&mut env, proc_("rd", vec![], x("i64"), int(0)));
    let l0 = |body: N| loop_(vec![lv("i", x("i64"), int(0))], x("i64"), body);
    rejects(&mut env, proc_("a", vec![], x("i64"), l0(int(1))), "E2032");
    rejects(&mut env, proc_("b", vec![], x("i64"), cont(vec![])), "E2032");
    rejects(&mut env, proc_("c", vec![], x("i64"), l0(let_("a", cont(vec![int(1)]), brk(int(1))))), "E2032");
    rejects(&mut env, proc_("d", vec![], x("i64"), l0(brk(add_(int(1), brk(int(1)))))), "E2032");
    rejects(&mut env, proc_("e", vec![], x("Unit"), loop_(vec![], x("Unit"), ap(x("io.print_i64"), vec![int(1)]))), "E2032");
    rejects(&mut env, proc_("f", vec![], x("i64"), l0(cont(vec![ap(x("rd"), vec![])]))), "E2015");
    rejects(&mut env, proc_("g", vec![], x("i64"), l0(cont(vec![]))), "E2033");
    rejects(&mut env, proc_("h", vec![], x("i64"), l0(brk(x("Bool.true")))), "E2002");
    // A jump inside a lambda in a loop body is not in tail position.
    rejects(&mut env, proc_("i", vec![], x("i64"), l0(let_("k", lam("u", x("Unit"), brk(int(1))), brk(int(0))))), "E2032");
    // Jumps refer to the innermost loop: two arguments to a one-variable inner loop.
    let inner = l0(cont(vec![int(1), int(2)]));
    let outer = loop_(vec![lv("a", x("i64"), int(0)), lv("b", x("i64"), int(0))], x("i64"), let_("t", inner, brk(x("t"))));
    rejects(&mut env, proc_("j", vec![], x("i64"), outer), "E2033");
    // A jump in a function body (no loop) is rejected too.
    rejects(&mut env, func("k", vec![], x("i64"), brk(int(1))), "E2032");
}

#[test]
fn loop_variable_scoping_and_types() {
    let mut env = linear_prelude();
    // Dependent variable types: `h : Eq(i64, k, 3)` checked with `k := 3`, and with
    // `k := ` the continue argument.
    let dep = |k_next: N| {
        loop_(
            vec![lv("k", x("i64"), int(3)), glv("h", eq(x("i64"), x("k"), int(3)), refl(x("i64"), int(3)))],
            x("i64"),
            if_(bin("i64.lt", x("k"), int(0)), cont(vec![k_next, x("h")]), brk(x("k"))),
        )
    };
    ok(&mut env, proc_("d1", vec![], x("i64"), dep(x("k"))));
    rejects(&mut env, proc_("d2", vec![], x("i64"), dep(int(4))), "E2002");
    let bad_init =
        loop_(vec![lv("k", x("i64"), int(4)), glv("h", eq(x("i64"), x("k"), int(3)), refl(x("i64"), int(3)))], x("i64"), brk(x("k")));
    rejects(&mut env, proc_("d3", vec![], x("i64"), bad_init), "E2002");
    // Ghost variables are checked in ghost mode, runtime ones in runtime mode.
    ok(&mut env, proc_("g1", vec![gp("g", x("i64"))], x("i64"), loop_(vec![glv("w", x("i64"), x("g"))], x("i64"), brk(int(0)))));
    rejects(
        &mut env,
        proc_("g2", vec![gp("g", x("i64"))], x("i64"), loop_(vec![lv("w", x("i64"), x("g"))], x("i64"), brk(int(0)))),
        "E2012",
    );
    rejects(&mut env, proc_("g3", vec![], x("i64"), loop_(vec![glv("w", x("i64"), int(0))], x("i64"), brk(x("w")))), "E2012");
    // `R` is outside the loop: it cannot name a loop variable (here `i` resolves to an
    // unknown global), and the initial values cannot either.
    let r = loop_(vec![lv("i", x("i64"), int(0))], eq(x("i64"), x("i"), x("i")), brk(refl(x("i64"), int(0))));
    rejects(&mut env, proc_("r", vec![], x("i64"), let_("q", r, int(0))), "E2004");
    let init = loop_(vec![lv("i", x("i64"), int(0)), lv("j", x("i64"), x("i"))], x("i64"), brk(x("j")));
    rejects(&mut env, proc_("s", vec![], x("i64"), init), "E2004");
}

/// A `let` bound to a loop is opaque: its value is never known definitionally.
#[test]
fn attack_loop_let_is_opaque() {
    let mut env = linear_prelude();
    let body = |v: N| let_("r", v, glet_t("e", eq(x("i64"), x("r"), int(1)), refl(x("i64"), int(1)), x("r")));
    ok(&mut env, proc_("t1", vec![], x("i64"), body(int(1))));
    rejects(&mut env, proc_("t2", vec![], x("i64"), body(loop_(vec![], x("i64"), brk(int(1))))), "E2002");
    // Also when the loop is nested in a match that is the let's value.
    let m = if_(x("Bool.true"), loop_(vec![], x("i64"), brk(int(1))), int(1));
    rejects(&mut env, proc_("t3", vec![], x("i64"), body(m)), "E2002");
}

#[test]
fn deep_loop_bodies() {
    let checked = watchdog(60, || {
        let mut body = brk(x("i"));
        for k in 0..5_000i64 {
            body = let_(&format!("v{k}"), int(k), body);
        }
        let lp = loop_(vec![lv("i", x("i64"), int(0))], x("i64"), body);
        let d = proc_("deep", vec![], x("i64"), lp);
        let mut env = linear_prelude();
        env.check_decl(&d).map(|e| pretty(&e.clone_body(), &[]).len()).is_ok()
    });
    assert!(checked);
}

trait Body {
    fn clone_body(&self) -> TermRef;
}

impl Body for Decl {
    fn clone_body(&self) -> TermRef {
        match self {
            Decl::Fn(f) => f.body.clone(),
            _ => panic!(),
        }
    }
}

// ---------------------------------------------------------------------------------------
// `auto` (8.1): translation and the rejections that do not depend on the solver

fn closed(n: N, scope: &[&str]) -> TermRef {
    n.core(&mut scope.iter().map(|s| s.to_string()).collect())
}

#[test]
fn fact_translation() {
    let sc = ["a", "b", "h"];
    let a = || x("a");
    let b = || x("b");
    let tys = [
        lt_t(a(), b()),
        eq(x("Bool"), x("Bool.false"), bin("i64.le", int(1), a())),
        eq(x("i64"), add_(a(), int(-1)), bin("i64.mul", b(), bin("i64.sub", a(), b()))),
        eq(x("Bool"), bin("i64.eq", ap(x("f"), vec![a()]), ap(x("f"), vec![a()])), x("Bool.false")),
        eq(x("i64"), ap(x("i64.div"), vec![a(), b(), x("h")]), a()),
        // Not facts.
        eq(x("Nat"), zero(), zero()),
        eq(x("i64"), a(), hole()),
        lt_t(a(), b()).clone(),
    ];
    let terms: Vec<TermRef> = tys.iter().map(|t| closed(t.clone(), &sc)).collect();
    let fs = arith_facts(&terms);
    let at = Expr::Atom;
    let bx = Box::new;
    assert_eq!(fs[0], Some(Fact { rel: Rel::Lt, lhs: at(0), rhs: at(1), holds: true }));
    assert_eq!(fs[1], Some(Fact { rel: Rel::Le, lhs: Expr::Const(1), rhs: at(0), holds: false }));
    assert_eq!(
        fs[2],
        Some(Fact {
            rel: Rel::Eq,
            lhs: Expr::Add(bx(at(0)), bx(Expr::Const(-1))),
            rhs: Expr::Mul(bx(at(1)), bx(Expr::Sub(bx(at(0)), bx(at(1))))),
            holds: true
        })
    );
    // `f(a)` is one atom, numbered after `a` and `b`; `i64.div(a, b, h)` is a division of
    // the two, its proof dropped.
    assert_eq!(fs[3], Some(Fact { rel: Rel::Eq, lhs: at(2), rhs: at(2), holds: false }));
    assert_eq!(fs[4], Some(Fact { rel: Rel::Eq, lhs: Expr::Div(bx(at(0)), bx(at(1))), rhs: at(0), holds: true }));
    assert!(fs[5..7].iter().all(Option::is_none), "{:?}", &fs[5..7]);
    assert_eq!(fs[7], fs[0]);
    // Atoms are identified by structure, not by spans or names.
    let spaced = Rc::new(Term::Var { idx: 2, span: Span::new(3, 4, 5) });
    let other = Rc::new(Term::Eq {
        ty: Rc::new(Term::Global { name: "i64".into(), span: Span::new(1, 1, 1) }),
        lhs: spaced,
        rhs: Rc::new(Term::Int { value: 7, span: Span::NONE }),
        span: Span::new(9, 9, 9),
    });
    let fs = arith_facts(&[terms[0].clone(), other]);
    assert_eq!(fs[1], Some(Fact { rel: Rel::Eq, lhs: at(0), rhs: Expr::Const(7), holds: true }));
}

/// Truth values are numbers: a comparison is 1 or 0, `match` on a `Bool` one of its arms, and
/// anything else a flag.
#[test]
fn truth_translation() {
    let sc = ["a", "b", "p", "q"];
    let (a, b, p, q) = (|| x("a"), || x("b"), || x("p"), || x("q"));
    let tt = || x("Bool.true");
    let ff = || x("Bool.false");
    let lt = || bin("i64.lt", a(), b());
    // What the kernel makes of `if c with h { yes } else { no }`, its type filled in; the
    // proof `h`, when there is one, is the innermost variable.
    let choose = |c: N, h: Option<&str>, yes: N, no: N| -> TermRef {
        let mut names: Vec<&str> = sc.to_vec();
        names.extend(h);
        let bool_ty = || closed(x("Bool"), &[]);
        let arm = |c: &str, body: N| vow_core::Arm {
            ctor: c.into(),
            binders: vec![],
            mults: vec![],
            body: closed(body, &names),
            span: Span::NONE,
        };
        Rc::new(Term::Match {
            scrut: closed(c, &sc),
            scrut_ty: Some(bool_ty()),
            eq_name: h.map(Into::into),
            motive: Some(vow_core::Motive { name: "_".into(), body: bool_ty() }),
            arms: vec![arm("true", yes), arm("false", no)],
            borrow: false,
            span: Span::NONE,
        })
    };
    let boolean = |lhs: TermRef, rhs: N| -> TermRef {
        Rc::new(Term::Eq { ty: closed(x("Bool"), &[]), lhs, rhs: closed(rhs, &sc), span: Span::NONE })
    };
    let plain = |n: N| closed(n, &sc);
    let of = |arg: N| ap(x("f"), vec![arg]);
    let terms = [
        boolean(plain(p()), tt()),
        boolean(plain(ff()), q()),
        boolean(plain(p()), q()),
        boolean(plain(lt()), p()),
        boolean(plain(tt()), ff()),
        boolean(choose(p(), None, lt(), ff()), tt()),
        // The proof is in scope of the arms and not used there.
        boolean(choose(p(), Some("h"), lt(), ff()), tt()),
        // The arm depends on the proof, so the whole is one unknown.
        boolean(choose(p(), Some("h"), of(x("h")), ff()), tt()),
        boolean(choose(p(), Some("h"), of(x("h")), ff()), ff()),
        // The same function of something else is another unknown.
        boolean(choose(p(), Some("h"), of(a()), ff()), tt()),
        boolean(plain(of(a())), tt()),
    ];
    let fs: Vec<Fact> = arith_facts(&terms).into_iter().map(|f| f.expect("a fact")).collect();
    let (flag, num) = (Expr::Flag, Expr::Const);
    let is = |lhs: Expr, rhs: Expr| Fact { rel: Rel::Eq, lhs, rhs, holds: true };
    let less = || Fact { rel: Rel::Lt, lhs: Expr::Atom(0), rhs: Expr::Atom(1), holds: true };
    let ite = |c: Fact, t: Expr, e: Expr| Expr::If(Box::new(c), Box::new(t), Box::new(e));
    let truth = || ite(less(), num(1), num(0));
    assert_eq!(fs[0], is(flag(0), num(1)));
    assert_eq!(fs[1], is(flag(1), num(0)));
    assert_eq!(fs[2], is(flag(0), flag(1)));
    assert_eq!(fs[3], is(truth(), flag(0)));
    assert_eq!(fs[4], is(num(1), num(0)));
    assert_eq!(fs[5], is(ite(is(flag(0), num(1)), truth(), num(0)), num(1)));
    assert_eq!(fs[6], fs[5]);
    assert_eq!(fs[7], is(flag(2), num(1)));
    assert_eq!(fs[8], is(flag(2), num(0)));
    assert_eq!(fs[9], is(ite(is(flag(0), num(1)), flag(3), num(0)), num(1)));
    assert_eq!(fs[10], is(flag(3), num(1)));
}

#[test]
fn auto_goal_shape() {
    let mut env = linear_prelude();
    // An equation of another type is proved by computing, or not at all.
    ok(&mut env, func("same", vec![], eq(x("Nat"), zero(), zero()), auto()));
    rejects(&mut env, func("a", vec![], eq(x("Nat"), zero(), ap(x("Nat.succ"), vec![zero()])), auto()), "E2034");
    rejects(&mut env, func("b", vec![p("c", x("Bool"))], eq(x("Bool"), x("c"), x("Bool.true")), auto()), "E2035");
    rejects(&mut env, func("c", vec![], x("Unit"), glet("h", auto(), unit())), "E2034");
    rejects(&mut env, func("d", vec![], x("i64"), auto()), "E2034");
}

/// A fact about literals normalises to `Eq(Bool, true, true)`, which is not a comparison;
/// `auto` proves it (and any arithmetic goal whose sides are equal) by `refl`, and the
/// elaborated term is that `refl`. A false one is still refused.
#[test]
fn auto_proves_closed_facts_by_refl() {
    let mut env = linear_prelude();
    let d = ok(&mut env, func("lit", vec![], le_t(int(0), int(4)), auto()));
    assert!(matches!(&*fn_of(d).body, Term::Refl { .. }), "elaborated to refl");
    ok(&mut env, func("lit_eq", vec![], eq(x("i64"), bin("i64.add", int(2), int(2)), int(4)), auto()));
    rejects(&mut env, func("lit_false", vec![], le_t(int(4), int(0)), auto()), "E2035");
    // An argument position: `Array.get(i64, 5, a, 0, auto, auto)`.
    let get = ap(x("Array.get"), vec![x("i64"), int(5), x("a"), int(0), auto(), auto()]);
    ok(&mut env, func("first", vec![rp("a", ap(x("Array"), vec![x("i64"), int(5)]))], x("i64"), get));
}

/// A goal the solver cannot prove (also a real solver: it does not follow) lists the
/// goal and the facts available.
#[test]
fn auto_unproved_lists_goal_and_facts() {
    let mut env = linear_prelude();
    let d = func(
        "a",
        vec![p("u", x("i64")), p("v", x("i64")), gp("h", lt_t(x("u"), x("v"))), gp("k", eq(x("Nat"), zero(), zero()))],
        lt_t(x("v"), x("u")),
        auto(),
    );
    let ds = rejects(&mut env, d, "E2035");
    let notes = &ds[0].notes;
    assert_eq!(notes[0], "goal: Eq(Bool, v < u, true)");
    assert_eq!(notes[1], "fact: h: Eq(Bool, u < v, true)");
    assert_eq!(notes[2], "the goal is false, and the facts hold, when v = 1, u = 0");
    assert!(notes[3].starts_with("hint: `auto` knows"), "{notes:?}");
}

// ---------------------------------------------------------------------------------------
// `decreases` (8.1): the rejections that do not depend on the solver, and the lemma

#[test]
fn decreases_misuse() {
    let mut env = linear_prelude();
    // A proc may have one, as `ends by`, and has no equation for it.
    let mut d = fn_of(func_dec("p", vec![p("n", x("i64"))], x("i64"), x("n"), x("n")));
    d.kind = FnKind::Proc;
    ok(&mut env, Decl::Fn(d));
    assert!(env.decl("p").is_some() && env.decl("p.unfold").is_none());
    rejects(&mut env, func_dec("m", vec![p("n", x("Nat"))], x("i64"), x("n"), int(0)), "E2002");
    // The measure cannot mention the function.
    rejects(&mut env, func_dec("r", vec![p("n", x("i64"))], x("i64"), ap(x("r"), vec![x("n")]), int(0)), "E2004");
    // A recursive occurrence must be a full call.
    let not_call = glet_t("g", pi("n", x("i64"), x("i64")), x("f"), int(0));
    rejects(&mut env, func_dec("f", vec![p("n", x("i64"))], x("i64"), x("n"), not_call), "E2036");
    let partial = glet_t("g", pi("m", x("i64"), x("i64")), ap(x("f2"), vec![x("n")]), int(0));
    rejects(&mut env, func_dec("f2", vec![p("n", x("i64")), p("m", x("i64"))], x("i64"), x("n"), partial), "E2036");
    let in_lambda = let_("g", x("f3"), int(0));
    rejects(&mut env, func_dec("f3", vec![p("n", x("i64"))], x("i64"), x("n"), in_lambda), "E2036");
}

/// A call whose measure does not decrease is rejected, listing both goals.
#[test]
fn decreases_rejected_when_not_proved() {
    let mut env = linear_prelude();
    let d = func_dec("f", vec![p("n", x("i64"))], x("i64"), x("n"), ap(x("f"), vec![x("n")]));
    let ds = rejects(&mut env, d, "E2037");
    assert_eq!(ds[0].notes[..2].to_vec(), vec!["goal: n < n".to_string(), "goal: 0 <= n".to_string()]);
    // Also when the call is in ghost code or under a lambda in the body.
    let ghost =
        glet_t("e", eq(x("i64"), ap(x("g"), vec![x("n")]), ap(x("g"), vec![x("n")])), refl(x("i64"), ap(x("g"), vec![x("n")])), int(0));
    rejects(&mut env, func_dec("g", vec![p("n", x("i64"))], x("i64"), x("n"), ghost), "E2037");
    let lam_call = let_("k", lam("u", x("Unit"), ap(x("h"), vec![x("n")])), int(0));
    rejects(&mut env, func_dec("h", vec![p("n", x("i64"))], x("i64"), x("n"), lam_call), "E2037");
    // And when the call hides inside a match type annotation.
    let in_type = glet_t("e", eq(x("i64"), ap(x("k2"), vec![int(5)]), int(0)), hole(), int(0));
    assert!(env.check_decl(&func_dec("k2", vec![p("n", x("i64"))], x("i64"), x("n"), in_type)).is_err());
}

#[test]
fn decreases_lemma_and_opacity() {
    let mut env = linear_prelude();
    let d = func_dec("c", vec![p("n", x("i64"))], x("i64"), x("n"), add_(x("n"), int(1)));
    let e = ok(&mut env, d.clone());
    assert!(env.is_derived("c.unfold") && !env.is_derived("c"));
    assert!(env.axioms().is_empty());
    assert!(env.is_checked("c.unfold"));
    assert!(matches!(env.decl("c.unfold"), Some(Decl::Fn(f)) if &*f.name == "c"));
    assert_eq!(env.rec_arg("c"), None);
    assert_eq!(pretty(&env.global_type("c.unfold").unwrap(), &[]), "(ghost n: i64) -> Eq(i64, c(n), n + 1)");
    // `c` never unfolds; the lemma states its equation.
    rejects(&mut env, func("t1", vec![], eq(x("i64"), ap(x("c"), vec![int(1)]), int(2)), refl(x("i64"), int(2))), "E2002");
    ok(&mut env, func("t2", vec![], eq(x("i64"), ap(x("c"), vec![int(1)]), int(2)), ap(x("c.unfold"), vec![int(1)])));
    // The lemma's parameters are ghost.
    assert!(pretty(&env.global_type("c.unfold").unwrap(), &[]).starts_with("(ghost n: i64)"));
    // The lemma's name is taken, before and after.
    rejects(&mut env, func("c.unfold", vec![], x("i64"), int(0)), "E2005");
    let mut env2 = linear_prelude();
    ok(&mut env2, func("c.unfold", vec![], x("i64"), int(0)));
    rejects(&mut env2, d.clone(), "E2005");
    // `assume_decl` recreates the lemma, and refuses when its name is taken.
    let mut env3 = linear_prelude();
    env3.assume_decl(&e).unwrap();
    assert!(env3.is_derived("c.unfold") && env3.axioms().is_empty());
    ok(&mut env3, func("t2", vec![], eq(x("i64"), ap(x("c"), vec![int(1)]), int(2)), ap(x("c.unfold"), vec![int(1)])));
    assert_eq!(env2.assume_decl(&e).unwrap_err().code, "E2005");
    // The measure is part of the hash and of the dependencies.
    let plain = func("c", vec![p("n", x("i64"))], x("i64"), add_(x("n"), int(1)));
    assert_ne!(decl_hash(&plain, &|_| None), decl_hash(&d, &|_| None));
    let dm = func_dec("c", vec![p("n", x("i64"))], x("i64"), ap(x("add"), vec![x("n")]), int(0));
    assert!(deps(&dm).contains(&"add".into()));
}

/// A structurally recursive function is unaffected, and a non-recursive `decreases`
/// function needs no solver.
#[test]
fn decreases_without_recursion_needs_no_solver() {
    let mut env = linear_prelude();
    ok(&mut env, func_dec("z", vec![p("n", x("i64")), gp("h", lt_t(int(0), x("n")))], x("i64"), x("n"), int(0)));
    assert_eq!(env.rec_arg("add"), Some(0));
}

// ---------------------------------------------------------------------------------------
// Hashing and assume of the new fields

#[test]
fn hash_covers_new_fields() {
    let mut env = linear_prelude();
    ok(&mut env, boxd());
    let d = func("bl", vec![rp("b", x("Box"))], x("i64"), mat(x("b"), vec![arm("mk", &["s", "n", "g"], x("n"))]));
    let r = ok(&mut env, d);
    // The arm multiplicities are part of the hash.
    let with_mults = |m: Vec<Mult>| {
        let mut f = fn_of(r.clone());
        if let Term::Match { scrut, scrut_ty, eq_name, motive, arms, borrow, span } = &*f.body {
            let arms = arms.iter().map(|a| vow_core::Arm { mults: m.clone(), ..a.clone() }).collect();
            f.body = Rc::new(Term::Match {
                scrut: scrut.clone(),
                scrut_ty: scrut_ty.clone(),
                eq_name: eq_name.clone(),
                motive: motive.clone(),
                arms,
                borrow: *borrow,
                span: *span,
            });
        }
        Decl::Fn(f)
    };
    let l = with_mults(vec![Mult::Linear, Mult::Many, Mult::Ghost]);
    assert_eq!(decl_hash(&r, &|_| None), decl_hash(&with_mults(vec![Mult::Ref, Mult::Many, Mult::Ghost]), &|_| None));
    assert_ne!(decl_hash(&r, &|_| None), decl_hash(&l, &|_| None));
    let s1 = func("s", vec![], x("Str"), str_("a"));
    let s2 = func("s", vec![], x("Str"), str_("b"));
    assert_ne!(decl_hash(&s1, &|_| None), decl_hash(&s2, &|_| None));
    let mut e = fn_of(func("s", vec![], x("Str"), str_("a")));
    let h1 = decl_hash(&Decl::Fn(e.clone()), &|_| None);
    e.export = true;
    assert_ne!(h1, decl_hash(&Decl::Fn(e), &|_| None));
    // So is what the result is a part of.
    let lends = |of: Option<Vec<u32>>| {
        let f = fn_of(func("s", vec![rp("a", x("Str")), rp("b", x("Str"))], x("Str"), str_("a")));
        decl_hash(&Decl::Fn(vow_core::FnDecl { lends: of, ..f }), &|_| None)
    };
    let all = [lends(None), lends(Some(vec![0])), lends(Some(vec![1])), lends(Some(vec![0, 1]))];
    assert!((0..4).all(|i| (0..i).all(|j| all[i] != all[j])), "{all:?}");
    assert_ne!(decl_hash(&data_own("D", vec![], vec![]), &|_| None), decl_hash(&data("D", vec![], 0, vec![]), &|_| None));
    // `assume_decl` refuses a match whose arms lack their multiplicities.
    let mut env2 = linear_prelude();
    ok(&mut env2, boxd());
    assert_eq!(env2.assume_decl(&with_mults(vec![])).unwrap_err().code, "E2099");
    env2.assume_decl(&r).unwrap();
}

#[test]
fn normalize_and_global_types_with_new_terms() {
    let env = linear_prelude();
    let t = ap(x("Str.clone"), vec![str_("ab")]);
    assert_eq!(pretty(&env.normalize(&t.clone().closed()), &[]), "Str.clone(\"ab\")");
    assert_eq!(pretty(&env.normalize(&ap(x("Str.len"), vec![t]).closed()), &[]), "Str.len(Str.clone(\"ab\"))");
    assert_eq!(pretty(&env.normalize(&ap(x("Str.len"), vec![str_("ab")]).closed()), &[]), "2");
    let o = own().closed();
    assert_eq!(pretty(&env.normalize(&o), &[]), "Own");
    let _ = Env::new();
}

#[test]
fn decls_lists_each_checked_declaration_once_by_name() {
    let mut env = linear_prelude();
    ok(&mut env, boxd());
    ok(&mut env, data_own("SList2", vec![], vec![("nil", vec![]), ("cons", vec![p("h", x("i64")), p("t", x("SList2"))])]));
    let names: Vec<String> = env.decls().iter().map(|d| d.name().to_string()).collect();
    // Constructors share their data type's declaration and are not listed separately.
    assert!(names.iter().any(|n| n == "Box") && names.iter().any(|n| n == "SList2"), "{names:?}");
    assert!(!names.iter().any(|n| n == "Box.mk" || n == "SList2.cons"), "{names:?}");
    let mut sorted = names.clone();
    sorted.sort();
    sorted.dedup();
    assert_eq!(names, sorted);
    // A declaration that failed to check is not listed.
    rejects(&mut env, data("Bad", vec![], 0, vec![("mk", vec![p("s", x("Str"))])]), "E2028");
    assert!(!env.decls().iter().any(|d| &**d.name() == "Bad"));
}
