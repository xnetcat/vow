//! Test 2: wrong elaborated declarations, one or more per rule, each rejected by the
//! rechecker with the expected code. Each is also given to the kernel: `Kernel::Rejects`
//! asserts that it rejects too; `Kernel::Recomputes` marks a documented difference (the
//! kernel is an elaborator and recomputes the annotation that was corrupted).

mod common;

#[path = "../../kernel/tests/common/mod.rs"]
#[allow(unused_imports, clippy::duplicated_attributes)]
mod kc;

use common::terms::*;
use common::*;
use kc::{ap, arr, data, eq, func, func_dec, gp, int as nint, lam, p, typ, x, N};
use vow_core::{Decl, ExternDecl, FnDecl, FnKind, Link, Mult, Param, Run, Sort, Span, Term, TermRef};
use vow_kernel::Env;
use vow_recheck::Rechecker;
use vow_syntax::{parse_file, Globals, ParseOptions};

#[derive(Debug, PartialEq, Eq)]
enum Kernel {
    Rejects,
    Recomputes,
}

struct S {
    rc: Rechecker,
    env: Env,
    target: Vec<Decl>,
}

/// Std plus `prelude` loaded into both checkers; `target` elaborated by the kernel (in a
/// separate environment) and returned, not loaded.
fn setup(prelude: &str, target: &str) -> S {
    let mut all = std_sources();
    all.push((prelude.to_string(), false));
    all.push((target.to_string(), false));
    let mut g = Globals::with_builtins();
    let mut files = Vec::new();
    for (i, (src, b)) in all.iter().enumerate() {
        let opts = ParseOptions { allow_builtin: *b, visible: None };
        files.push(parse_file(&mut g, i as u32, src, &opts).unwrap_or_else(|e| panic!("parse: {e:?}")));
    }
    let tgt = files.pop().unwrap();
    let mut env = Env::new();
    let mut env2 = Env::new();
    let mut rc = Rechecker::new();
    for f in &files {
        for d in f {
            let e = env.check_decl(d).unwrap_or_else(|e| panic!("prelude `{}`: {e:?}", d.name()));
            env2.check_decl(d).unwrap();
            rc.add(&e).unwrap_or_else(|e| panic!("rechecker prelude `{}`: {e:?}", d.name()));
        }
    }
    let target = tgt.iter().map(|d| env2.check_decl(d).unwrap_or_else(|e| panic!("target `{}`: {e:?}", d.name()))).collect();
    S { rc, env, target }
}

/// Asserts the rechecker rejects `d` with `code`, and the kernel's verdict is `k`.
fn rejects(s: &mut S, d: &Decl, code: &str, k: Kernel) {
    match s.rc.add(d) {
        Ok(()) => panic!("rechecker accepted `{}`", d.name()),
        Err(e) => assert!(e.iter().any(|x| x.code == code), "expected {code}, got {e:?}"),
    }
    let kernel = if s.env.check_decl(d).is_err() { Kernel::Rejects } else { Kernel::Recomputes };
    assert_eq!(kernel, k, "kernel verdict on `{}`", d.name());
}

/// The target's first declaration, mutated by `f`, must be rejected; the unmutated one
/// is then accepted (so the rejection is due to the mutation).
fn mutant(prelude: &str, target: &str, f: impl Fn(&Decl) -> Decl, code: &str, k: Kernel) {
    let mut s = setup(prelude, target);
    let orig = s.target[0].clone();
    let m = f(&orig);
    rejects(&mut s, &m, code, k);
    s.rc.add(&orig).unwrap_or_else(|e| panic!("unmutated declaration rejected: {e:?}"));
}

/// A declaration built directly (no annotations needed), after std and `prelude`.
fn direct(prelude: &str, d: Decl, code: &str, k: Kernel) {
    let mut s = setup(prelude, "");
    rejects(&mut s, &d, code, k);
}

fn body_edit(f: impl Fn(&TermRef) -> Option<TermRef> + Clone) -> impl Fn(&Decl) -> Decl {
    move |d| {
        let g = f.clone();
        with_body(d, rewrite_first(&body(d), &mut |t| g(t)))
    }
}

fn is_global(t: &Term, n: &str) -> bool {
    matches!(t, Term::Global { name, .. } if &**name == n)
}

fn fn_decl(d: &Decl) -> FnDecl {
    match d {
        Decl::Fn(f) => f.clone(),
        _ => panic!("not a fn"),
    }
}

const NAT: &str = "type Nat { zero, succ(n: Nat) }";
const COUNT: &str = "fn count(n: i64) -> i64 decreases n { if 0 < n with h { count(n - 1) } else { 0 } }";

// ----- application and conversion -----

#[test]
fn app_wrong_argument_type() {
    direct("", func("f", vec![], x("i64"), ap(x("i64.add"), vec![nint(1), x("Bool.true")])), "E2602", Kernel::Rejects);
}

#[test]
fn app_of_non_function() {
    direct("", func("f", vec![], x("i64"), ap(nint(1), vec![nint(2)])), "E2607", Kernel::Rejects);
}

#[test]
fn app_too_many_arguments() {
    direct("", func("f", vec![], x("i64"), ap(x("i64.add"), vec![nint(1), nint(2), nint(3)])), "E2607", Kernel::Rejects);
}

#[test]
fn body_of_wrong_type() {
    direct("", func("f", vec![], x("Bool"), nint(1)), "E2602", Kernel::Rejects);
}

#[test]
fn unbound_variable() {
    direct("", func("f", vec![], x("i64"), kc::idx(3)), "E2603", Kernel::Rejects);
}

#[test]
fn unknown_global() {
    direct("", func("f", vec![], x("i64"), x("nope")), "E2604", Kernel::Rejects);
}

#[test]
fn redeclared_name() {
    direct("", kc::axiom("i64", typ()), "E2605", Kernel::Rejects);
}

#[test]
fn constructor_redeclared() {
    direct("", data("T", vec![], 0, vec![("a", vec![]), ("a", vec![])]), "E2605", Kernel::Rejects);
}

#[test]
fn constructor_applied_to_too_much() {
    direct(NAT, func("f", vec![], x("Nat"), ap(x("Nat.succ"), vec![x("Nat.zero"), x("Nat.zero")])), "E2607", Kernel::Rejects);
}

#[test]
fn division_without_a_true_nonzero_proof() {
    let b = ap(x("i64.div"), vec![nint(1), nint(0), kc::refl(x("Bool"), x("Bool.false"))]);
    direct("", func("f", vec![], x("i64"), b), "E2602", Kernel::Rejects);
}

// ----- universes -----

#[test]
fn type_in_type() {
    direct("", func("f", vec![], typ(), typ()), "E2602", Kernel::Rejects);
}

#[test]
fn no_cumulativity_upwards() {
    direct("", func("f", vec![], kc::ty(1), x("i64")), "E2602", Kernel::Rejects);
}

#[test]
fn no_cumulativity_in_arguments() {
    let pre = "fn big(A: Type(1)) -> Type(1) { A }";
    direct(pre, func("g", vec![], kc::ty(1), ap(x("big"), vec![x("i64")])), "E2602", Kernel::Rejects);
}

#[test]
fn girard_impredicative_field() {
    // A small type packing any small type: the start of Girard's paradox.
    direct("", data("U", vec![], 0, vec![("mk", vec![p("A", typ()), p("a", x("A"))])]), "E2608", Kernel::Rejects);
}

#[test]
fn girard_impredicative_pi_field() {
    let f = kc::pi("A", typ(), x("A"));
    direct("", data("U", vec![], 0, vec![("mk", vec![p("f", f)])]), "E2608", Kernel::Rejects);
}

#[test]
fn universe_level_overflow() {
    direct("", kc::axiom("a", kc::ty(u32::MAX)), "E2609", Kernel::Rejects);
}

#[test]
fn data_sort_overflow() {
    direct("", data("T", vec![], u32::MAX, vec![]), "E2609", Kernel::Rejects);
}

// ----- data types and positivity -----

#[test]
fn negative_occurrence() {
    let f = arr(x("Bad"), x("std.Empty"));
    direct("", data("Bad", vec![], 0, vec![("mk", vec![p("f", f)])]), "E2610", Kernel::Rejects);
}

#[test]
fn negative_recursion_paradox_cannot_build_empty() {
    // `type Bad { mk(f: Bad -> Empty) }` with `fn loop(b) = match b { mk(f) => f(b) }`
    // would inhabit Empty. The type is rejected, so the function cannot be written.
    let mut s = setup("", "");
    let f = arr(x("Bad"), x("std.Empty"));
    rejects(&mut s, &data("Bad", vec![], 0, vec![("mk", vec![p("f", f)])]), "E2610", Kernel::Rejects);
    let lp = func("loop", vec![p("b", x("Bad"))], x("std.Empty"), ap(x("loop"), vec![x("b")]));
    assert!(s.rc.add(&lp).is_err());
}

#[test]
fn nested_occurrence() {
    // A parameter of another type that is more than carried, by itself and one type further.
    let pre = "type Fact(A: Type) { mk(a: A, ghost e: Eq(A, a, a)) } type Box(A: Type) { mk(a: Fact(A)) }";
    for outer in ["Fact", "Box"] {
        direct(pre, data("T", vec![], 0, vec![("mk", vec![p("b", ap(x(outer), vec![x("T")]))])]), "E2610", Kernel::Rejects);
    }
}

#[test]
fn occurrence_on_other_parameters() {
    let d = data("T", vec![p("A", typ())], 0, vec![("mk", vec![p("x", ap(x("T"), vec![x("i64")]))])]);
    direct("", d, "E2610", Kernel::Rejects);
}

#[test]
fn occurrence_with_swapped_parameters() {
    let d = data("T", vec![p("A", typ()), p("B", typ())], 0, vec![("mk", vec![p("x", ap(x("T"), vec![x("B"), x("A")]))])]);
    direct("", d, "E2610", Kernel::Rejects);
}

#[test]
fn occurrence_inside_an_equation() {
    let d = data("T", vec![], 1, vec![("mk", vec![gp("e", eq(typ(), x("T"), x("T")))])]);
    direct("", d, "E2610", Kernel::Rejects);
}

#[test]
fn linear_field_in_a_type() {
    let mut d = data("Box", vec![], 0, vec![("mk", vec![p("s", x("Str"))])]);
    if let Decl::Data(dd) = &mut d {
        dd.ctors[0].fields[0].mult = Mult::Linear;
    }
    direct("", d, "E2624", Kernel::Rejects);
}

#[test]
fn data_parameter_ref() {
    let mut d = data("T", vec![p("s", x("Str"))], 0, vec![]);
    if let Decl::Data(dd) = &mut d {
        dd.params[0].mult = Mult::Ref;
    }
    direct("", d, "E2625", Kernel::Rejects);
}

// ----- match -----

const SWITCH: &str = "fn sw(b: Bool) -> i64 { match b { true => 1, false => 2 } }";

fn edit_match(f: impl Fn(&Term) -> Term + Clone) -> impl Fn(&Decl) -> Decl {
    body_edit(move |t| matches!(&**t, Term::Match { .. }).then(|| std::rc::Rc::new(f(t))))
}

#[test]
fn match_missing_arm() {
    let f = edit_match(|t| match t {
        Term::Match { arms, .. } => {
            let mut t2 = t.clone();
            if let Term::Match { arms: a, .. } = &mut t2 {
                *a = arms[..1].to_vec();
            }
            t2
        }
        _ => unreachable!(),
    });
    mutant("", SWITCH, f, "E2617", Kernel::Rejects);
}

#[test]
fn match_duplicate_arm() {
    let f = edit_match(|t| {
        let mut t2 = t.clone();
        if let Term::Match { arms, .. } = &mut t2 {
            let first = arms[0].clone();
            arms[1] = first;
        }
        t2
    });
    mutant("", SWITCH, f, "E2617", Kernel::Rejects);
}

#[test]
fn match_unknown_constructor() {
    let f = edit_match(|t| {
        let mut t2 = t.clone();
        if let Term::Match { arms, .. } = &mut t2 {
            arms[0].ctor = "maybe".into();
        }
        t2
    });
    mutant("", SWITCH, f, "E2617", Kernel::Rejects);
}

#[test]
fn match_arm_binds_too_few_fields() {
    let pre = NAT;
    let tgt = "fn pred(n: Nat) -> Nat { match n { zero => Nat.zero, succ(m) => m } }";
    let f = edit_match(|t| {
        let mut t2 = t.clone();
        if let Term::Match { arms, .. } = &mut t2 {
            for a in arms.iter_mut().filter(|a| &*a.ctor == "succ") {
                a.binders.clear();
                a.mults.clear();
            }
        }
        t2
    });
    mutant(pre, tgt, f, "E2617", Kernel::Rejects);
}

#[test]
fn match_wrong_motive() {
    let f = edit_match(|t| {
        let mut t2 = t.clone();
        if let Term::Match { motive: Some(m), .. } = &mut t2 {
            m.body = gl("Bool");
        }
        t2
    });
    mutant("", SWITCH, f, "E2602", Kernel::Rejects);
}

#[test]
fn match_motive_not_a_type() {
    let f = edit_match(|t| {
        let mut t2 = t.clone();
        if let Term::Match { motive: Some(m), .. } = &mut t2 {
            m.body = int(3);
        }
        t2
    });
    mutant("", SWITCH, f, "E2606", Kernel::Rejects);
}

#[test]
fn match_dependent_motive_wrong_arm() {
    // `returns Eq(Bool, z, z)`: arms must prove the instance for their constructor.
    let tgt =
        "fn r(b: Bool) -> Eq(Bool, b, b) { match b as z returns Eq(Bool, z, z) { true => refl(Bool, true), false => refl(Bool, false) } }";
    let f = edit_match(|t| {
        let mut t2 = t.clone();
        if let Term::Match { arms, .. } = &mut t2 {
            let b0 = arms[0].body.clone();
            let b1 = arms[1].body.clone();
            arms[0].body = b1;
            arms[1].body = b0;
        }
        t2
    });
    mutant("", tgt, f, "E2602", Kernel::Rejects);
}

#[test]
fn match_on_non_data() {
    let f = edit_match(|t| {
        let mut t2 = t.clone();
        if let Term::Match { scrut, scrut_ty, .. } = &mut t2 {
            *scrut = int(1);
            *scrut_ty = Some(gl("i64"));
        }
        t2
    });
    mutant("", SWITCH, f, "E2616", Kernel::Rejects);
}

#[test]
fn match_scrutinee_type_record_wrong() {
    let f = edit_match(|t| {
        let mut t2 = t.clone();
        if let Term::Match { scrut_ty, .. } = &mut t2 {
            *scrut_ty = Some(gl("Unit"));
        }
        t2
    });
    mutant("", SWITCH, f, "E2634", Kernel::Recomputes);
}

#[test]
fn match_without_motive() {
    let f = edit_match(|t| {
        let mut t2 = t.clone();
        if let Term::Match { motive, .. } = &mut t2 {
            *motive = None;
        }
        t2
    });
    mutant("", SWITCH, f, "E2621", Kernel::Recomputes);
}

#[test]
fn match_arm_multiplicity_wrong() {
    let tgt = "fn pred(n: Nat) -> Nat { match n { zero => Nat.zero, succ(m) => m } }";
    let f = edit_match(|t| {
        let mut t2 = t.clone();
        if let Term::Match { arms, .. } = &mut t2 {
            for a in arms.iter_mut().filter(|a| &*a.ctor == "succ") {
                a.mults = vec![Mult::Ghost];
            }
        }
        t2
    });
    mutant(NAT, tgt, f, "E2618", Kernel::Recomputes);
}

#[test]
fn match_equation_wrong_use() {
    // The `with` equation is ghost: returning it at run time is refused.
    let tgt = "fn w(b: Bool) -> Eq(Bool, b, b) { match b with h { true => refl(Bool, true), false => refl(Bool, false) } }";
    let f = body_edit(|t| match &**t {
        Term::Match { .. } => {
            let mut t2 = (**t).clone();
            if let Term::Match { arms: a, .. } = &mut t2 {
                a[0].body = var(0); // h, ghost
            }
            Some(std::rc::Rc::new(t2))
        }
        _ => None,
    });
    mutant("", tgt, f, "E2612", Kernel::Rejects);
}

// ----- let -----

#[test]
fn let_without_type() {
    let tgt = "fn l() -> i64 { let a: i64 = 1; a }";
    let f = body_edit(|t| match &**t {
        Term::Let { mult, name, val, body, span, run, .. } => {
            Some(mk(Term::Let { mult: *mult, name: name.clone(), ty: None, val: val.clone(), body: body.clone(), span: *span, run: *run }))
        }
        _ => None,
    });
    mutant("", tgt, f, "E2621", Kernel::Recomputes);
}

#[test]
fn let_value_of_wrong_type() {
    let tgt = "fn l() -> i64 { let a: i64 = 1; a }";
    let f = body_edit(|t| match &**t {
        Term::Let { mult, name, ty, body, span, run, .. } => Some(mk(Term::Let {
            mult: *mult,
            name: name.clone(),
            ty: ty.clone(),
            val: gl("Bool.true"),
            body: body.clone(),
            span: *span,
            run: *run,
        })),
        _ => None,
    });
    mutant("", tgt, f, "E2602", Kernel::Rejects);
}

#[test]
fn let_ref() {
    let tgt = "fn l() -> i64 { let a: i64 = 1; a }";
    let f = body_edit(|t| match &**t {
        Term::Let { name, ty, val, body, span, run, .. } => Some(mk(Term::Let {
            mult: Mult::Ref,
            name: name.clone(),
            ty: ty.clone(),
            val: val.clone(),
            body: body.clone(),
            span: *span,
            run: *run,
        })),
        _ => None,
    });
    mutant("", tgt, f, "E2625", Kernel::Recomputes);
}

#[test]
fn ghost_let_used_at_run_time() {
    let tgt = "fn l() -> i64 { let a: i64 = 1; a }";
    let f = body_edit(|t| match &**t {
        Term::Let { name, ty, val, body, span, run, .. } => Some(mk(Term::Let {
            mult: Mult::Ghost,
            name: name.clone(),
            ty: ty.clone(),
            val: val.clone(),
            body: body.clone(),
            span: *span,
            run: *run,
        })),
        _ => None,
    });
    mutant("", tgt, f, "E2612", Kernel::Rejects);
}

#[test]
fn opaque_let_does_not_unfold() {
    let pre = "proc q() -> i64 { 1 }";
    let tgt = "proc p() -> i64 { let a: i64 = q(); let h: Eq(i64, 1, 1) = refl(i64, 1); a }";
    // Make h claim Eq(i64, a, 1): true only if the proc call's result unfolded.
    let f = body_edit(|t| match &**t {
        Term::Let { mult, name, val, body, span, run, .. } if matches!(&**val, Term::Refl { .. }) => Some(mk(Term::Let {
            mult: *mult,
            name: name.clone(),
            ty: Some(mk(Term::Eq { ty: gl("i64"), lhs: var(0), rhs: int(1), span: Span::NONE })),
            val: val.clone(),
            body: body.clone(),
            span: *span,
            run: *run,
        })),
        _ => None,
    });
    mutant(pre, tgt, f, "E2602", Kernel::Rejects);
}

// ----- equality -----

#[test]
fn refl_at_unequal_terms() {
    direct("", func("f", vec![], eq(x("i64"), nint(1), nint(2)), kc::refl(x("i64"), nint(1))), "E2602", Kernel::Rejects);
}

#[test]
fn refl_at_wrong_type() {
    direct("", func("f", vec![], eq(x("Bool"), nint(1), nint(1)), kc::refl(x("Bool"), nint(1))), "E2602", Kernel::Rejects);
}

#[test]
fn refl_unequal_after_computation() {
    let t = eq(x("i64"), kc::bin("i64.mul", nint(6), nint(7)), nint(43));
    direct("", func("f", vec![], t, kc::refl(x("i64"), nint(43))), "E2602", Kernel::Rejects);
}

#[test]
fn eq_elim_motive_wrong_shape() {
    let m = lam("y", x("i64"), x("i64"));
    let e = kc::elim(x("i64"), nint(1), nint(1), m, kc::refl(x("i64"), nint(1)), nint(0));
    direct("", func("f", vec![], x("i64"), e), "E2620", Kernel::Rejects);
}

#[test]
fn eq_elim_proof_of_other_equation() {
    let m = lam("y", x("i64"), lam("e", eq(x("i64"), nint(1), x("y")), x("i64")));
    let e = kc::elim(x("i64"), nint(1), nint(2), m, kc::refl(x("i64"), nint(1)), nint(0));
    direct("", func("f", vec![], x("i64"), e), "E2602", Kernel::Rejects);
}

#[test]
fn eq_elim_base_of_wrong_type() {
    let m = lam("y", x("i64"), lam("e", eq(x("i64"), nint(1), x("y")), eq(x("i64"), x("y"), nint(1))));
    let e = kc::elim(x("i64"), nint(1), nint(1), m, kc::refl(x("i64"), nint(1)), kc::refl(x("i64"), nint(2)));
    direct("", func("f", vec![], eq(x("i64"), nint(1), nint(1)), e), "E2602", Kernel::Rejects);
}

#[test]
fn eq_elim_ghost_proof_returned_at_runtime() {
    // The base is checked in the current mode: a ghost hypothesis cannot be the base.
    let m = lam("y", x("i64"), lam("e", eq(x("i64"), x("a"), x("y")), eq(x("i64"), x("a"), x("y"))));
    let e = kc::elim(x("i64"), x("a"), x("a"), m, x("h"), x("h"));
    let d = func("f", vec![p("a", x("i64")), gp("h", eq(x("i64"), x("a"), x("a")))], eq(x("i64"), x("a"), x("a")), e);
    direct("", d, "E2612", Kernel::Rejects);
}

// ----- modes and procs -----

#[test]
fn ghost_parameter_at_runtime() {
    direct("", func("f", vec![gp("a", x("i64"))], x("i64"), x("a")), "E2612", Kernel::Rejects);
}

#[test]
fn ghost_lambda_binder_at_runtime() {
    let l = kc::glam("y", x("i64"), x("y"));
    direct("", func("f", vec![], x("i64"), ap(l, vec![nint(1)])), "E2612", Kernel::Rejects);
}

#[test]
fn ghost_field_at_runtime() {
    let pre = "type G { mk(v: i64, ghost w: i64) }";
    let tgt = "fn get(g: G) -> i64 { match g { mk(v, w) => v } }";
    let f = body_edit(|t| match &**t {
        Term::Match { .. } => {
            let mut t2 = (**t).clone();
            if let Term::Match { arms, .. } = &mut t2 {
                arms[0].body = var(0);
            }
            Some(std::rc::Rc::new(t2))
        }
        _ => None,
    });
    mutant(pre, tgt, f, "E2612", Kernel::Rejects);
}

#[test]
fn lambda_ghostness_mismatch() {
    let ret = kc::gpi("a", x("i64"), x("i64"));
    direct("", func("f", vec![], ret, lam("a", x("i64"), nint(1))), "E2619", Kernel::Rejects);
}

#[test]
fn proc_in_fn() {
    direct("", func("f", vec![], x("Unit"), ap(x("io.print_i64"), vec![nint(1)])), "E2614", Kernel::Rejects);
}

#[test]
fn proc_in_ghost_let() {
    let pre = "";
    let tgt = "proc p() -> Unit { let u: Unit = io.print_i64(1); u }";
    let f = body_edit(|t| match &**t {
        Term::Let { name, ty, val, span, run, .. } => Some(mk(Term::Let {
            mult: Mult::Ghost,
            name: name.clone(),
            ty: ty.clone(),
            val: val.clone(),
            body: mk(Term::Global { name: "Unit.unit".into(), span: Span::NONE }),
            span: *span,
            run: *run,
        })),
        _ => None,
    });
    mutant(pre, tgt, f, "E2613", Kernel::Rejects);
}

#[test]
fn proc_in_a_type() {
    let pre = "proc q() -> i64 { 1 }";
    direct(pre, kc::axiom("a", eq(x("i64"), ap(x("q"), vec![]), nint(1))), "E2613", Kernel::Rejects);
}

#[test]
fn proc_call_nested_in_an_expression() {
    let pre = "proc q() -> i64 { 1 }";
    let d = kc::proc_("p", vec![], x("i64"), ap(x("i64.add"), vec![ap(x("q"), vec![]), nint(1)]));
    direct(pre, d, "E2615", Kernel::Rejects);
}

#[test]
fn proc_call_under_a_lambda() {
    let l = lam("a", x("i64"), ap(x("io.print_i64"), vec![x("a")]));
    direct("", kc::proc_("p", vec![], x("Unit"), ap(l, vec![nint(1)])), "E2615", Kernel::Rejects);
}

#[test]
fn proc_unsaturated() {
    let d = kc::proc_("p", vec![], arr(x("i64"), x("Unit")), x("io.print_i64"));
    direct("", d, "E2615", Kernel::Rejects);
}

#[test]
fn proc_argument_is_a_proc_call() {
    let pre = "proc q() -> i64 { 1 }";
    let d = kc::proc_("p", vec![], x("Unit"), ap(x("io.print_i64"), vec![ap(x("q"), vec![])]));
    direct(pre, d, "E2615", Kernel::Rejects);
}

#[test]
fn extern_fn_rejected() {
    let d = Decl::Extern(ExternDecl {
        kind: FnKind::Total,
        name: "h".into(),
        params: vec![],
        ret: gl("i64"),
        link: Link::Import { module: "m".into(), name: "h".into() },
        span: Span::NONE,
        lends: None,
    });
    direct("", d, "E2626", Kernel::Rejects);
}

#[test]
fn ref_on_non_linear_parameter() {
    let mut f = fn_decl(&func("f", vec![p("a", x("i64"))], x("i64"), x("a")));
    f.params[0].mult = Mult::Ref;
    direct("", Decl::Fn(f), "E2625", Kernel::Rejects);
}

/// What a function lends is a claim that callers rely on.
#[test]
fn what_a_function_lends() {
    let lends = |of: Option<Vec<u32>>| {
        move |d: &Decl| {
            let mut f = fn_decl(d);
            f.lends = of.clone();
            Decl::Fn(f)
        }
    };
    let two = "fn f(ref a: Str, ref b: Str, n: i64) -> ref(b) Str { b }";
    // It gives a part of `b`, and says that it is one of `a`.
    mutant("", two, lends(Some(vec![0])), "E2560", Kernel::Rejects);
    // It says that it is a new value.
    mutant("", two, lends(None), "E4103", Kernel::Rejects);
    // Of nothing, of what is copied, of what is not there.
    for of in [vec![], vec![2], vec![1, 2], vec![3]] {
        mutant("", two, lends(Some(of)), "E2625", Kernel::Rejects);
    }
    // More than it needs is allowed; its callers know less.
    let mut s = setup("", two);
    let more = lends(Some(vec![0, 1]))(&s.target[0]);
    s.rc.add(&more).unwrap_or_else(|e| panic!("{e:?}"));
    // Nobody frees what is new, and what is copied is no part of anything.
    mutant("", "fn f(ref a: Str) -> Str { Str.clone(a) }", lends(Some(vec![0])), "E4104", Kernel::Rejects);
    mutant("", "fn f(ref a: Str) -> i64 { Str.len(a) }", lends(Some(vec![0])), "E2625", Kernel::Rejects);
    mutant("", "export fn f(ref a: Str) -> i64 { Str.len(a) }", lends(Some(vec![0])), "E2625", Kernel::Rejects);
}

/// The host and C know nothing of borrowing: no view goes to them or comes from them. The parser says so (`E2550`); each
/// checker says it, too.
#[test]
fn no_view_at_the_border() {
    use vow_core::foreign::{CArg, CType, Foreign};
    let part = "fn f(ref a: Str) -> ref Str { a }";
    let exported = |d: &Decl| Decl::Fn(FnDecl { export: true, ..fn_decl(d) });
    mutant("", part, exported, "E2625", Kernel::Rejects);
    mutant("", "proc f(ref a: Str) -> ref Str { a }", exported, "E2625", Kernel::Rejects);
    let text = CArg::Text;
    let c = Foreign { library: "c".into(), symbol: "f".into(), args: vec![text], ret: Some(CType::Text { maybe: false }) };
    let from = |link: &Link, lends: Option<Vec<u32>>| {
        let params = fn_decl(&func("f", vec![p("a", x("Str"))], x("Str"), x("a"))).params;
        let params = params.into_iter().map(|p| vow_core::Param { mult: Mult::Ref, ..p }).collect();
        let (kind, name, ret) = (FnKind::Proc, "g".into(), gl("Str"));
        Decl::Extern(ExternDecl { kind, name, params, ret, link: link.clone(), span: Span::NONE, lends })
    };
    for link in [Link::Import { module: "m".into(), name: "g".into() }, Link::C(std::rc::Rc::new(c))] {
        direct("", from(&link, Some(vec![0])), "E2625", Kernel::Rejects);
        // Without the arrow the caller owns what it gets.
        let mut s = setup("", "");
        let made = s.env.check_decl(&from(&link, None)).unwrap_or_else(|e| panic!("{e:?}"));
        s.rc.add(&made).unwrap_or_else(|e| panic!("{e:?}"));
    }
    // A proc that somebody else calls, such as C: its type does not say that the result is lent, so it may not be.
    let taken = "proc copy(ref s: Str) -> Str { Str.clone(s) } proc part(ref s: Str) -> ref Str { s } \
                 proc take(f: proc(ref s: Str) -> Str) -> Unit { Unit.unit }";
    let other = |t: &TermRef| is_global(t, "copy").then(|| gl("part"));
    mutant(taken, "proc go() -> Unit { take(copy) }", body_edit(other), "E2650", Kernel::Rejects);
    let itself = |t: &TermRef| matches!(&**t, Term::App { fun, .. } if is_global(fun, "Str.clone")).then(|| var(0));
    mutant(taken, "proc go() -> Unit { take(proc(ref s: Str) => Str.clone(s)) }", body_edit(itself), "E4103", Kernel::Rejects);
}

#[test]
fn ref_in_a_pi() {
    // Allowed on a parameter of linear type (docs/LANGUAGE.md 5.5), like in a
    // declaration, and without a meaning on one that may be copied.
    let pi = |ty: &str| kc::axiom("a", kc::pi_m(Mult::Ref, "s", x(ty), x("i64")));
    direct("", kc::axiom("a", kc::pi_m(Mult::Ref, "s", typ(), x("i64"))), "E2625", Kernel::Rejects);
    let mut s = setup("", "");
    s.rc.add(&pi("i64")).unwrap_or_else(|e| panic!("{e:?}"));
    let mut s = setup("", "");
    s.rc.add(&pi("Str")).unwrap_or_else(|e| panic!("{e:?}"));
    s.env.check_decl(&pi("Str")).unwrap_or_else(|e| panic!("{e:?}"));
}

#[test]
fn linear_parameter_marked_many() {
    let tgt = "fn d(s: Str) -> Unit { Str.drop(s) }";
    let f = |d: &Decl| {
        let mut f = fn_decl(d);
        f.params[0].mult = Mult::Many;
        Decl::Fn(f)
    };
    mutant("", tgt, f, "E2618", Kernel::Recomputes);
}

#[test]
fn non_linear_parameter_marked_linear_is_harmless() {
    // A value that may be copied may also be used exactly once, and the types of generic
    // functions contain such binders in their instances (docs/LANGUAGE.md 7.1).
    let mut s = setup("", "fn d(a: i64) -> i64 { a }");
    let mut f = fn_decl(&s.target[0]);
    f.params[0].mult = Mult::Linear;
    s.rc.add(&Decl::Fn(f)).unwrap_or_else(|e| panic!("{e:?}"));
}

#[test]
fn string_literal_without_str() {
    let mut rc = Rechecker::new();
    let mut env = Env::new();
    let d = func("f", vec![], x("i64"), kc::str_("abc"));
    let e = rc.add(&d).expect_err("rejected");
    assert!(e.iter().any(|x| x.code == "E2623"), "{e:?}");
    assert!(env.check_decl(&d).is_err());
}

#[test]
fn hole_rejected() {
    direct("", func("f", vec![], x("i64"), kc::hole()), "E2601", Kernel::Rejects);
}

// ----- loops -----

const LOOP: &str =
    "proc s(n: i64) -> i64 { loop (i: i64 = 0, acc: i64 = 0) -> i64 { if i < n { continue(i + 1, acc + i) } else { break(acc) } } }";

fn edit_loop_body(f: impl Fn(&TermRef) -> Option<TermRef> + Clone) -> impl Fn(&Decl) -> Decl {
    move |d| {
        let g = f.clone();
        with_body(d, rewrite(&body(d), &mut |t| g(t)))
    }
}

#[test]
fn loop_in_a_fn() {
    let f = |d: &Decl| {
        let mut f = fn_decl(d);
        f.kind = FnKind::Total;
        Decl::Fn(f)
    };
    mutant("", LOOP, f, "E2627", Kernel::Rejects);
}

#[test]
fn loop_tail_not_a_jump() {
    let f = edit_loop_body(|t| match &**t {
        Term::Break { value, .. } => Some(value.clone()),
        _ => None,
    });
    mutant("", LOOP, f, "E2628", Kernel::Rejects);
}

#[test]
fn continue_with_wrong_arity() {
    let f = edit_loop_body(|t| match &**t {
        Term::Continue { args, span } => Some(mk(Term::Continue { args: args[..1].to_vec(), span: *span })),
        _ => None,
    });
    mutant("", LOOP, f, "E2629", Kernel::Rejects);
}

#[test]
fn continue_with_wrong_type() {
    let f = edit_loop_body(|t| match &**t {
        Term::Continue { args, span } => Some(mk(Term::Continue { args: vec![args[0].clone(), gl("Bool.true")], span: *span })),
        _ => None,
    });
    mutant("", LOOP, f, "E2602", Kernel::Rejects);
}

#[test]
fn break_outside_a_loop() {
    let d = kc::proc_("p", vec![], x("i64"), kc::brk(nint(1)));
    direct("", d, "E2628", Kernel::Rejects);
}

// ----- termination -----

#[test]
fn recursion_on_the_same_argument() {
    direct(NAT, func("f", vec![p("n", x("Nat"))], x("Nat"), ap(x("f"), vec![x("n")])), "E2611", Kernel::Rejects);
}

#[test]
fn empty_from_nontermination() {
    direct("", func("bot", vec![p("n", x("i64"))], x("std.Empty"), ap(x("bot"), vec![x("n")])), "E2611", Kernel::Rejects);
}

#[test]
fn recursion_unapplied() {
    let pre = format!("{NAT} fn ap1(h: (m: Nat) -> Nat, n: Nat) -> Nat {{ h(n) }}");
    direct(&pre, func("f", vec![p("n", x("Nat"))], x("Nat"), ap(x("ap1"), vec![x("f"), x("n")])), "E2611", Kernel::Rejects);
}

#[test]
fn recursion_on_a_rebuilt_value() {
    let tgt = "fn f(n: Nat) -> Nat { match n { zero => Nat.zero, succ(m) => f(m) } }";
    let f = body_edit(|t| match &**t {
        Term::App { fun, arg, .. } if is_global(fun, "f") => Some(app(fun.clone(), &[app(gl("Nat.succ"), std::slice::from_ref(arg))])),
        _ => None,
    });
    mutant(NAT, tgt, f, "E2611", Kernel::Rejects);
}

#[test]
fn recursion_with_swapped_arguments() {
    let tgt = "fn f(n: Nat, k: Nat) -> Nat { match n { zero => k, succ(m) => f(m, k) } }";
    let f = body_edit(|t| match &**t {
        Term::App { fun, arg, .. } => match &**fun {
            Term::App { fun: g, arg: a1, .. } if is_global(g, "f") => Some(app(g.clone(), &[arg.clone(), a1.clone()])),
            _ => None,
        },
        _ => None,
    });
    mutant(NAT, tgt, f, "E2611", Kernel::Rejects);
}

#[test]
fn decreases_measure_not_decreasing() {
    let d = func_dec("bot", vec![p("n", x("i64"))], x("std.Empty"), x("n"), ap(x("bot"), vec![x("n")]));
    direct("", d, "E2633", Kernel::Rejects);
}

#[test]
fn decreases_measure_goes_negative() {
    let call = ap(x("bot"), vec![kc::bin("i64.sub", x("n"), nint(1))]);
    let d = func_dec("bot", vec![p("n", x("i64"))], x("std.Empty"), x("n"), call);
    direct("", d, "E2633", Kernel::Rejects);
}

#[test]
fn decreases_wrapping_square() {
    // (n - 1) * (n - 1) < n * n fails for large n under wrapping.
    let tgt = "fn sq(n: i64) -> i64 decreases n * n { if 0 < n with h { sq(n - 1) } else { 0 } }";
    let mut s = setup("", "");
    let r = std::panic::catch_unwind(|| setup("", tgt));
    assert!(r.is_err(), "the kernel should reject the wrapping square measure");
    let d = func_dec(
        "sq",
        vec![p("n", x("i64"))],
        x("i64"),
        kc::bin("i64.mul", x("n"), x("n")),
        ap(x("sq"), vec![kc::bin("i64.sub", x("n"), nint(1))]),
    );
    rejects(&mut s, &d, "E2633", Kernel::Rejects);
}

#[test]
fn decreases_on_a_proc() {
    let mut f = fn_decl(&kc::proc_("p", vec![p("n", x("i64"))], x("i64"), x("n")));
    f.decreases = Some(var(0));
    let mut s = setup("", "");
    s.rc.add(&Decl::Fn(f)).expect("it is `ends by n`");
    // It has no equation.
    let mut f = fn_decl(&kc::proc_("q", vec![p("n", x("i64"))], x("i64"), x("n")));
    f.body = gl("p.unfold");
    let said = s.rc.add(&Decl::Fn(f)).expect_err("a name that is not there");
    assert!(said.iter().any(|d| d.code == "E2604"), "{said:?}");
}

#[test]
fn decreases_measure_not_i64() {
    let d = func_dec("f", vec![p("n", x("i64"))], x("i64"), x("Bool.true"), x("n"));
    direct("", d, "E2602", Kernel::Rejects);
}

#[test]
fn decreases_recursion_unapplied() {
    let d = func_dec("f", vec![p("n", x("i64"))], arr(x("i64"), x("i64")), x("n"), x("f"));
    direct("", d, "E2632", Kernel::Rejects);
}

#[test]
fn decreases_function_never_unfolds() {
    let d = func("t", vec![], eq(x("i64"), ap(x("count"), vec![nint(0)]), nint(0)), kc::refl(x("i64"), nint(0)));
    direct(COUNT, d, "E2602", Kernel::Rejects);
}

#[test]
fn unfold_lemma_at_the_wrong_type() {
    let d = func("t", vec![p("n", x("i64"))], eq(x("i64"), ap(x("count"), vec![x("n")]), nint(0)), ap(x("count.unfold"), vec![x("n")]));
    direct(COUNT, d, "E2602", Kernel::Rejects);
}

#[test]
fn unfold_lemma_name_taken() {
    let pre = "axiom count.unfold: i64;";
    let d = func_dec("count", vec![p("n", x("i64"))], x("i64"), x("n"), nint(0));
    direct(pre, d, "E2605", Kernel::Rejects);
}

// ----- auto -----

#[test]
fn auto_false_under_wrapping() {
    let goal = eq(x("Bool"), kc::bin("i64.lt", x("a"), kc::bin("i64.add", x("a"), nint(1))), x("Bool.true"));
    direct("", func("f", vec![p("a", x("i64"))], goal, kc::auto()), "E2631", Kernel::Rejects);
}

#[test]
fn auto_false_equation() {
    direct("", func("f", vec![], eq(x("i64"), nint(2), nint(3)), kc::auto()), "E2631", Kernel::Rejects);
}

#[test]
fn auto_goal_not_a_fact() {
    // The kernel writes `refl` for it; the rechecker takes no `auto` for a goal of another type.
    direct("", func("f", vec![], eq(x("Unit"), x("Unit.unit"), x("Unit.unit")), kc::auto()), "E2630", Kernel::Recomputes);
    direct("", func("f", vec![], x("Unit"), kc::auto()), "E2630", Kernel::Rejects);
}

#[test]
fn auto_on_a_false_closed_goal() {
    direct("", func("f", vec![], eq(x("Bool"), x("Bool.true"), x("Bool.false")), kc::auto()), "E2631", Kernel::Rejects);
}

#[test]
fn auto_without_the_branch_hypothesis() {
    let goal = eq(x("Bool"), kc::bin("i64.lt", x("a"), nint(10)), x("Bool.true"));
    direct("", func("f", vec![p("a", x("i64"))], goal, kc::auto()), "E2631", Kernel::Rejects);
}

#[test]
fn auto_needs_a_known_goal() {
    direct("", func("f", vec![], x("i64"), ap(kc::auto(), vec![nint(1)])), "E2622", Kernel::Rejects);
}

#[test]
fn proof_replaced_by_auto_on_non_arithmetic_goal() {
    let tgt = "fn r(u: Unit) -> Eq(Unit, u, u) { refl(Unit, u) }";
    let f = |d: &Decl| with_body(d, mk(Term::Auto { span: Span::NONE }));
    mutant("", tgt, f, "E2630", Kernel::Recomputes);
}

#[test]
fn auto_on_equal_sides_of_bool_is_accepted() {
    // LANGUAGE.md 8.1: equal sides at Bool or i64 are accepted (the kernel writes refl).
    let mut s = setup("", "fn r(b: Bool) -> Eq(Bool, b, b) { refl(Bool, b) }");
    let d = with_body(&s.target[0], mk(Term::Auto { span: Span::NONE }));
    s.rc.add(&d).expect("accepted");
    let mut s = setup("", "fn r(b: Bool) -> Eq(Bool, b, b) { refl(Bool, b) }");
    let mut d = fn_decl(&d);
    d.ret = mk(Term::Eq { ty: gl("Bool"), lhs: var(0), rhs: gl("Bool.true"), span: Span::NONE });
    assert!(s.rc.add(&Decl::Fn(d)).is_err());
}

/// The kernel writes out what a call leaves out and what `a[i]` and a text stand for. None of it is
/// anything to this checker, also where the kernel would find it.
#[test]
fn short_forms_are_not_elaborated_terms() {
    let left_out = || mk(Term::LeftOut { span: Span::NONE });
    let same = "fn same(ghost n: i64, h: Eq(i64, n, n)) -> i64 { 1 }\n";
    mutant(
        same,
        "fn f(a: i64) -> i64 { same(a, refl(i64, a)) }",
        |d| {
            let call = |fun, arg| mk(Term::App { fun, arg, span: Span::NONE });
            with_body(d, call(call(gl("same"), left_out()), mk(Term::Refl { ty: gl("i64"), val: var(0), span: Span::NONE })))
        },
        "E2621",
        Kernel::Recomputes,
    );
    let shown = |d: &Decl| {
        let args = [mk(Term::Str { bytes: (*b"a").into(), span: Span::NONE }), var(0)];
        with_body(d, mk(Term::ByType { form: vow_core::Form::Show { floats: true }, args, span: Span::NONE }))
    };
    mutant("", "fn f(a: i64) -> Str { std.push_i64(\"a\", a) }", shown, "E2621", Kernel::Recomputes);
    let element = |d: &Decl| {
        with_body(
            d,
            mk(Term::ByType { form: vow_core::Form::At, args: [var(0), mk(Term::Int { value: 1, span: Span::NONE })], span: Span::NONE }),
        )
    };
    mutant("", "fn f(ref a: Array(i64, 3)) -> i64 { Array.get(i64, 3, a, 1, auto, auto) }", element, "E2621", Kernel::Recomputes);
}

#[test]
fn unused_params_helpers_compile() {
    // Keeps helper imports used in every configuration.
    let _ = (Sort::Own, Param { mult: Mult::Many, name: "x".into(), ty: gl("i64"), span: Span::NONE });
    let _: Option<N> = None;
}

// ----- marks of `par let` and `spawn` (docs/THREADS.md) -----

const RUNS: &str = "proc one() -> i64 { 1 } proc nop() -> Unit { Unit.unit } fn two(n: i64) -> i64 { n + n }
proc eat(s: Str) -> Unit { Str.drop(s) } proc see(ref s: Str) -> Unit { io.print_str(s) }";

/// Marks the first `let` whose value has the head `head` with `run`.
fn mark(head: &'static str, run: Run) -> impl Fn(&Decl) -> Decl {
    body_edit(move |t| match &**t {
        Term::Let { mult, name, ty, val, body, span, .. } if is_global(head_of(val), head) => {
            Some(mk(Term::Let { mult: *mult, name: name.clone(), ty: ty.clone(), val: val.clone(), body: body.clone(), span: *span, run }))
        }
        _ => None,
    })
}

fn head_of(t: &Term) -> &Term {
    let mut t = t;
    while let Term::App { fun, .. } = t {
        t = fun;
    }
    t
}

/// The kernel only asks that no branch rests on an earlier one (the next test). Its ownership
/// checker, which these tests do not run, rejects each of these too
/// (`crates/linear/tests/rules.rs`).
#[test]
fn marks_on_lets_that_are_no_branches() {
    let bad = |target: &str, head, run| {
        let mut s = setup(RUNS, target);
        let orig = s.target[0].clone();
        let e = s.rc.add(&mark(head, run)(&orig)).expect_err(target);
        assert!(e.iter().any(|d| d.code == "E2538"), "{target}: {e:?}");
        s.rc.add(&orig).unwrap_or_else(|e| panic!("unmutated declaration rejected: {e:?}"));
    };
    // The next one is missing, is no `let`, or runs elsewhere.
    bad("proc t() -> i64 { let a = one(); 0 }", "one", Run::WithNext);
    bad("proc t() -> i64 { let a = one(); let b = 1; 0 }", "one", Run::WithNext);
    bad("proc t() -> i64 { let a = one(); spawn nop(); 0 }", "one", Run::WithNext);
    bad("proc t() -> i64 { let a = one(); ghost let b = two(1); 0 }", "one", Run::WithNext);
    bad("proc t() -> i64 { ghost let b = two(1); let a = one(); 0 }", "two", Run::WithNext);
    // Not a call of a function.
    bad("proc t() -> i64 { let a = i64.add(1, 2); let b = one(); 0 }", "i64.add", Run::WithNext);
    bad("proc t() -> i64 { let a = one(); let b = i64.add(1, 2); 0 }", "one", Run::WithNext);
    // The result of the first.
    bad("proc t() -> i64 { let a = one(); let b = two(a); 0 }", "one", Run::WithNext);
    bad("proc t() -> i64 { let a = one(); par let b = one(), c = two({ let d = 1; a + d }); 0 }", "one", Run::WithNext);
    // What cannot be spawned: a value, a pure function, a borrow.
    bad("proc t() -> i64 { let a = one(); 0 }", "one", Run::Spawn);
    bad("proc t() -> i64 { let a = two(1); 0 }", "two", Run::Spawn);
    bad("proc t(s: Str) -> i64 { let a = see(s); eat(s); 0 }", "see", Run::Spawn);
}

/// A proc need not return, so a proof that one returns may never exist. One after the other,
/// each second call below is fine: the first has returned. At the same time, both checkers
/// have to say no to it, each on its own.
#[test]
fn no_branch_rests_on_the_result_of_an_earlier_one() {
    const PRE: &str = "proc one() -> i64 { 1 }
proc lie(n: i64) -> Eq(Bool, true, false) { lie(n + 1) }
proc less(a: i64, b: i64) -> Eq(Bool, a < b, true) { less(a, b) }
type Small { small(v: i64, ghost h: Eq(Bool, v < 10, true)) }
proc get(n: i64) -> Small { get(n) }
proc mk(n: i64) -> Array(i64, n) { mk(n) }
proc need(n: i64, ghost h: Eq(Bool, n < 10, true)) -> i64 { n }
proc size(n: i64, ghost h: Eq(Bool, 0 <= n, true)) -> i64 { n }
proc same(n: i64, ghost h: Eq(Bool, n < 10, true), ghost k: Eq(Eq(Bool, n < 10, true), h, h)) -> i64 { n }
proc run(f: proc(x: i64) -> i64) -> i64 { f(1) }
fn down(n: i64, ghost h: Eq(Bool, 0 <= n, true)) -> i64 decreases n { if n == 0 { 0 } else { down(n - 1, auto) } }";
    for (target, head) in [
        // A fact that `auto` finds, about nothing, about a number, from a law, from a field.
        ("proc t() -> i64 { let h = lie(0); let y = need(50, auto); y }", "lie"),
        ("proc t(n: i64) -> i64 { let h = less(n, 10); let y = need(n, auto); y }", "less"),
        ("proc t(n: i64) -> i64 { let a = mk(n); let y = size(n, auto); Array.drop(i64, n, a); y }", "mk"),
        ("proc t(n: i64) -> i64 { let h = less(n, 5); let y = need(n + 1, auto); y }", "less"),
        // In a function that the second branch gets, in a block, and in what a `ghost let` says.
        ("proc t() -> i64 { let h = lie(0); let y = run(proc(x: i64) => i64.div(x, 0, auto)); y }", "lie"),
        ("proc t() -> i64 { let h = lie(0); let y = need({ ghost let g: Eq(Bool, 50 < 10, true) = auto; 50 }, auto); y }", "lie"),
        // By name: as a proof, in a type, and where only the type of a proof says it.
        ("proc t(n: i64) -> i64 { let h = less(n, 10); let y = need(n, h); y }", "less"),
        ("proc t(n: i64) -> i64 { let a = one(); let y: i64 = need({ ghost let b: Eq(i64, a, a) = refl(i64, a); 1 }, auto); y }", "one"),
        ("proc t(n: i64) -> i64 { let h = less(n, 10); let y = same(n, h, refl(Eq(Bool, n < 10, true), h)); y }", "less"),
        // With another branch in between, and from outside of a `par let` in a branch.
        ("proc t() -> i64 { let h = lie(0); par let x = one(), y = need(50, auto); y }", "lie"),
        // That recursion ends.
        ("proc t(n: i64) -> i64 { let h = less(0 - 1, n); let y = down(n, auto); y }", "less"),
        // Where nothing runs, the mark means the same.
        ("fn low(n: i64) -> i64 { n } fn t(n: i64) -> i64 { ghost let u: i64 = { let a = low(n); let b: Eq(i64, a, a) = refl(i64, a); 1 }; 0 }", "low"),
    ] {
        let mut s = setup(PRE, target);
        let n = s.target.len() - 1;
        for d in &s.target[..n] {
            s.env.check_decl(d).unwrap_or_else(|e| panic!("{target}: {e:?}"));
            s.rc.add(d).unwrap_or_else(|e| panic!("{target}: {e:?}"));
        }
        let orig = s.target[n].clone();
        let d = mark(head, Run::WithNext)(&orig);
        let codes = |e: Vec<vow_core::Diag>| e.iter().map(|d| d.code.to_string()).collect::<Vec<_>>();
        let k = codes(s.env.check_decl(&d).expect_err(target));
        assert!(k.iter().all(|c| ["E2539", "E2035", "E2037"].contains(&c.as_str())), "kernel: {target}: {k:?}");
        let r = codes(s.rc.add(&d).expect_err(target));
        assert!(r.iter().all(|c| ["E2538", "E2631", "E2633"].contains(&c.as_str())), "second checker: {target}: {r:?}");
        // One after the other: `setup` gave that to the kernel.
        s.rc.add(&orig).unwrap_or_else(|e| panic!("{target}: one after the other: {e:?}"));
    }
}

/// What a branch may rest on: what was known before the statement, whatever the branches
/// around it return. And after the statement every result is there.
#[test]
fn what_a_branch_may_rest_on() {
    const PRE: &str = "proc less(a: i64, b: i64) -> Eq(Bool, a < b, true) { less(a, b) }
proc need(n: i64, ghost h: Eq(Bool, n < 10, true)) -> i64 { n }
proc id(A: Type, x: A) -> A { x }
proc one() -> i64 { 1 }";
    for (target, head) in [
        ("proc t(n: i64) -> i64 { let h = less(n, 10); let a = one(); let y = need(n, auto); a + y }", "one"),
        ("proc t(n: i64) -> i64 { let h = less(n, 10); let a = one(); let y = need(n, h); a + y }", "one"),
        (
            "proc t(n: i64) -> i64 { let k = 4; let a = one(); par let y = need(k, auto), z = id(Eq(i64, k, 4), refl(i64, 4)); a + y }",
            "one",
        ),
        ("proc t(n: i64) -> i64 { let h = less(n, 10); let a = one(); need(n, auto) }", "less"),
        ("proc t(n: i64) -> i64 { let h = less(n, 9); let k = less(n, 8); let g = less(n, 10); need(n, g) }", "less"),
        ("proc t(n: i64) -> i64 { let a = one(); par let h = less(a, 10), b = one(); need(a, h) }", "less"),
    ] {
        let mut s = setup(PRE, target);
        let d = mark(head, Run::WithNext)(&s.target[0].clone());
        let e = s.env.check_decl(&d).unwrap_or_else(|e| panic!("kernel: {target}: {e:?}"));
        s.rc.add(&e).unwrap_or_else(|e| panic!("second checker: {target}: {e:?}"));
    }
}

/// Looking for earlier results costs each branch one walk over its terms, not one for each
/// earlier branch.
#[test]
fn very_many_branches() {
    let branches: Vec<String> = (0..2000).map(|i| format!("a{i} = two(n + {i})")).collect();
    let mut s = setup(RUNS, &format!("fn t(n: i64) -> i64 {{ par let {}; a0 + a1999 }}", branches.join(", ")));
    s.rc.add(&s.target[0].clone()).unwrap_or_else(|e| panic!("second checker: {e:?}"));
}

/// The same marks where they belong.
#[test]
fn marks_that_are_right() {
    for (target, head, run) in [
        ("proc t() -> i64 { let a = one(); let b = two(1); a + b }", "one", Run::WithNext),
        ("proc t(a: i64) -> i64 { let b = one(); let c = two(a); b + c }", "one", Run::WithNext),
        ("proc t(s: Str) -> i64 { let a = eat(s); 0 }", "eat", Run::Spawn),
        ("proc t() -> i64 { let a = nop(); 0 }", "nop", Run::Spawn),
    ] {
        let mut s = setup(RUNS, target);
        let d = mark(head, run)(&s.target[0].clone());
        s.rc.add(&d).unwrap_or_else(|e| panic!("{target}: {e:?}"));
        assert!(s.env.check_decl(&d).is_ok(), "{target}");
    }
}

// ----- instances -----

const RANK: &str = "interface Rank(T: Own) { fn le(ref a: T, ref b: T) -> Bool; law le_total(a: T, b: T) -> le(a, b) || le(b, a); }
    type S { s } fn never(a: i64, b: i64) -> Bool { false }
    fn least(ghost T: Type, a: T, b: T) -> T where T: Rank { if Rank.le(a, b) { a } else { b } }";

/// The proof of a law is about the function that the instance has, not about one that was there when it was made.
#[test]
fn a_law_of_an_instance_for_another_function() {
    let mut s = setup("", &format!("{RANK} instance Rank(i64) {{ fn le(a, b) {{ a <= b }} }}"));
    let find = |name: &str| s.target.iter().find(|d| &**d.name() == name).expect(name).clone();
    let (le, law) = (find("i64.Rank.le"), find("i64.Rank.le_total"));
    let false_ = body_edit(|t| matches!(&**t, Term::App { .. }).then(|| x("Bool.false").closed()))(&le);
    let interface: Vec<Decl> = s.target.iter().take_while(|d| d.name() != le.name()).cloned().collect();
    for d in interface.iter().chain([&false_]) {
        s.rc.add(d).expect("a function of the right type");
        s.env.check_decl(d).expect("a function of the right type");
    }
    rejects(&mut s, &law, "E2631", Kernel::Rejects);
}

/// A call takes the functions and the laws of one instance: neither the function of another type nor a law about another function.
#[test]
fn a_call_with_a_part_of_another_instance() {
    let prelude = format!("{RANK} instance Rank(i64) {{ fn le(a, b) {{ a <= b }} }} instance Rank(S) {{ fn le(a, b) {{ true }} }}");
    for other in ["never", "S.Rank.le", "i64.Rank.le_total"] {
        let swap = move |t: &TermRef| is_global(t, "i64.Rank.le").then(|| x(other).closed());
        mutant(&prelude, "fn f(a: i64) -> i64 { least(a, 3) }", body_edit(swap), "E2602", Kernel::Rejects);
    }
}
