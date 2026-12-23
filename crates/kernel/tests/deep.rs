//! Terms nested thousands deep, as the parser may produce, must check on a caller with a
//! default 2 MiB stack; deeper ones are refused with a diagnostic.

mod common;
use common::*;

use std::rc::Rc;

use vow_core::{Decl, FnDecl, FnKind, Mult, Param, Span, Term, TermRef};
use vow_kernel::{decl_hash, deps, pretty, Env};

const DEPTH: usize = 4000;

fn t(t: Term) -> TermRef {
    Rc::new(t)
}
fn g(n: &str) -> TermRef {
    t(Term::Global { name: n.into(), span: Span::NONE })
}
fn lit(v: i64) -> TermRef {
    t(Term::Int { value: v, span: Span::NONE })
}
fn app(f: TermRef, a: TermRef) -> TermRef {
    t(Term::App { fun: f, arg: a, span: Span::NONE })
}
fn add(a: TermRef, b: TermRef) -> TermRef {
    app(app(g("i64.add"), a), b)
}
fn func_raw(name: &str, params: Vec<Param>, ret: TermRef, body: TermRef) -> Decl {
    Decl::Fn(FnDecl { kind: FnKind::Total, name: name.into(), params, ret, body, export: false, decreases: None, span: Span::NONE })
}

/// `((0 + 1) + 1) + ..`, `n` deep.
fn sum_chain(n: usize) -> TermRef {
    (0..n).fold(lit(0), |acc, _| add(acc, lit(1)))
}

/// `{ let x0 = 0; let x1 = x0 + 1; ..; x(n-1) }`.
fn let_chain(n: usize) -> TermRef {
    let var0 = || t(Term::Var { idx: 0, span: Span::NONE });
    (0..n).rev().fold(var0(), |body, i| {
        let val = if i == 0 { lit(0) } else { add(var0(), lit(1)) };
        t(Term::Let { mult: Mult::Many, name: "x".into(), ty: None, val, body, span: Span::NONE, run: Default::default() })
    })
}

/// `match true { true => match true { .. 7 .. }, false => 0 }`, `n` deep.
fn match_chain(n: usize) -> TermRef {
    (0..n).fold(lit(7), |inner, _| {
        let arm = |c: &str, body| vow_core::Arm { ctor: c.into(), binders: vec![], mults: vec![], body, span: Span::NONE };
        t(Term::Match {
            scrut: g("Bool.true"),
            scrut_ty: None,
            eq_name: None,
            motive: None,
            arms: vec![arm("true", inner), arm("false", lit(0))],
            borrow: false,
            span: Span::NONE,
        })
    })
}

#[test]
fn deep_terms_check_on_a_small_stack() {
    watchdog(120, || {
        let mut env = Env::new();
        let i64t = || g("i64");
        let eq_sum = t(Term::Eq { ty: i64t(), lhs: sum_chain(DEPTH), rhs: lit(DEPTH as i64), span: Span::NONE });
        let refl = t(Term::Refl { ty: i64t(), val: lit(DEPTH as i64), span: Span::NONE });
        let d = func_raw("sum", vec![], eq_sum, refl);
        ok(&mut env, d.clone());
        ok(&mut env, func_raw("lets", vec![], i64t(), let_chain(DEPTH)));
        ok(&mut env, func_raw("matches", vec![], i64t(), match_chain(DEPTH)));
        // Thousands of parameters.
        let params: Vec<Param> = (0..3000)
            .map(|i| Param { mult: Mult::Many, name: format!("p{i}").into(), ty: i64t(), span: Span::NONE })
            .collect();
        ok(&mut env, func_raw("many", params, i64t(), t(Term::Var { idx: 2999, span: Span::NONE })));
        let call = (0..3000).fold(g("many"), |f, i| app(f, lit(i)));
        assert_eq!(pretty(&env.normalize(&call), &[]), "0");
        assert!(env.global_type("many").is_some());
        // The other entry points too.
        assert_eq!(pretty(&env.normalize(&sum_chain(DEPTH)), &[]), DEPTH.to_string());
        assert_eq!(pretty(&env.normalize(&g("lets")), &[]), (DEPTH - 1).to_string());
        assert_eq!(pretty(&env.normalize(&g("matches")), &[]), "7");
        assert!(pretty(&let_chain(DEPTH), &[]).len() > DEPTH);
        let _ = decl_hash(&d, &|_| None);
        assert_eq!(deps(&d), vec!["i64".into(), "i64.add".into()] as Vec<vow_core::Name>);
    });
}

#[test]
fn too_deep_is_a_diagnostic() {
    // Building and dropping a 50 000-deep term recurses in the test itself, so give the
    // test (not the kernel) a big stack.
    let h = std::thread::Builder::new().stack_size(256 << 20).spawn(|| {
        let mut env = Env::new();
        let deep = sum_chain(50_000);
        let ds = errs(&mut env, func_raw("deep", vec![], g("i64"), deep.clone()));
        assert_eq!(codes(&ds), vec!["E2026"]);
        assert!(env.has_errors());
        // `normalize` returns a too-deep term unchanged.
        assert!(Rc::ptr_eq(&env.normalize(&deep), &deep));
    });
    h.expect("spawn").join().expect("too-deep test");
}

fn deep_sum_decl(name: &str) -> Decl {
    let eq_sum = t(Term::Eq { ty: g("i64"), lhs: sum_chain(DEPTH), rhs: lit(DEPTH as i64), span: Span::NONE });
    let refl = t(Term::Refl { ty: g("i64"), val: lit(DEPTH as i64), span: Span::NONE });
    func_raw(name, vec![], eq_sum, refl)
}

#[test]
fn deep_declaration_inside_with_big_stack() {
    watchdog(60, || {
        vow_kernel::with_big_stack(|| {
            let mut env = Env::new();
            ok(&mut env, deep_sum_decl("sum"));
            ok(&mut env, func_raw("lets", vec![], g("i64"), let_chain(DEPTH)));
            assert_eq!(pretty(&env.normalize(&g("lets")), &[]), (DEPTH - 1).to_string());
        })
    });
    // And the same without the scope (each call gets its own big-stack thread).
    watchdog(60, || {
        let mut env = Env::new();
        ok(&mut env, deep_sum_decl("sum"));
    });
}

#[test]
fn nested_with_big_stack_runs_inline_and_propagates_panics() {
    watchdog(60, || {
        let caller = std::thread::current().id();
        let (outer, inner, value) = vow_kernel::with_big_stack(move || {
            let outer = std::thread::current().id();
            let (inner, value) = vow_kernel::with_big_stack(|| (std::thread::current().id(), vow_kernel::with_big_stack(|| 42)));
            (outer, inner, value)
        });
        assert_ne!(caller, outer, "the outermost call moves to a big-stack thread");
        assert_eq!(outer, inner, "nested calls run inline");
        assert_eq!(value, 42);
        // A panic inside propagates to the caller, nested or not.
        let r = std::panic::catch_unwind(|| vow_kernel::with_big_stack(|| -> u8 { panic!("inner failure") }));
        assert!(r.is_err());
        let r = std::panic::catch_unwind(|| vow_kernel::with_big_stack(|| vow_kernel::with_big_stack(|| -> u8 { panic!("nested failure") })));
        assert!(r.is_err());
        // The kernel still works afterwards.
        vow_kernel::with_big_stack(|| {
            let mut env = Env::new();
            ok(&mut env, deep_sum_decl("sum"));
        });
    });
}

#[test]
fn many_small_declarations_timing() {
    const N: usize = 2_000;
    let run = || {
        let mut env = Env::new();
        for i in 0..N {
            ok(&mut env, func_raw(&format!("f{i}"), vec![], g("i64"), add(lit(1), lit(i as i64))));
        }
    };
    let inside = watchdog(120, move || {
        let t0 = std::time::Instant::now();
        vow_kernel::with_big_stack(run);
        t0.elapsed()
    });
    let outside = watchdog(120, move || {
        let t0 = std::time::Instant::now();
        run();
        t0.elapsed()
    });
    eprintln!("{N} small declarations: inside with_big_stack {inside:?}, outside {outside:?}");
    assert!(inside < outside, "inside {inside:?} should beat outside {outside:?}");
}

/// A hole's context is printed in time linear in the number of variables in scope, also
/// when they all share one name and every one has to be renamed.
#[test]
fn a_hole_in_a_wide_declaration_reports_quickly() {
    for same_name in [true, false] {
        let started = std::time::Instant::now();
        let diags = watchdog(60, move || {
            let mut env = Env::new();
            let params: Vec<Param> = (0..3990)
                .map(|i| Param {
                    mult: if i % 2 == 0 { Mult::Many } else { Mult::Ghost },
                    name: if same_name { "x".into() } else { format!("p{i}").into() },
                    ty: g("i64"),
                    span: Span::NONE,
                })
                .collect();
            env.check_decl(&func_raw("wide", params, g("i64"), t(Term::Hole { span: Span::NONE }))).unwrap_err()
        });
        assert!(started.elapsed() < std::time::Duration::from_secs(10), "took {:?}", started.elapsed());
        assert_eq!(diags.len(), 1);
        let d = &diags[0];
        assert_eq!(d.code, "E2001");
        assert_eq!(d.notes.len(), 3991);
        assert_eq!(d.notes[0], "goal: i64");
        if same_name {
            assert_eq!(d.notes[1], "x: i64");
            assert_eq!(d.notes[2], "ghost x1: i64");
            assert_eq!(d.notes[3990], "ghost x3989: i64");
        } else {
            assert_eq!(d.notes[1], "p0: i64");
            assert_eq!(d.notes[3990], "ghost p3989: i64");
        }
    }
}
