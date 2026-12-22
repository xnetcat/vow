//! Part C of version 2 (docs/v2/types.md): each rule is accepted by both checkers where it
//! should be, the kernel (with the ownership checker) rejects programs that break it, and
//! the second checker rejects elaborated declarations in which it was broken.

mod common;

use std::rc::Rc;

use common::std_sources;
use vow_core::{Decl, Mult, Span, Term, TermRef};
use vow_kernel::Env;
use vow_recheck::Rechecker;
use vow_syntax::{parse_file, Globals, ParseOptions};

/// Std and `src`: the elaborated declarations of `src`, both checkers loaded with
/// everything before them, or the first diagnostic of the kernel.
fn elaborate(src: &str) -> Result<(Vec<Decl>, Env, Rechecker), (&'static str, String)> {
    let mut g = Globals::with_builtins();
    let mut env = Env::new();
    let mut rc = Rechecker::new();
    for (i, (s, b)) in std_sources().iter().enumerate() {
        for d in parse_file(&mut g, i as u32, s, &ParseOptions { allow_builtin: *b, visible: None }).expect("std parses") {
            let e = env.check_decl(&d).unwrap_or_else(|e| panic!("std: {e:?}"));
            rc.add(&e).unwrap_or_else(|e| panic!("std: {e:?}"));
        }
    }
    let first = |d: Vec<vow_core::Diag>| (d[0].code, format!("{d:?}"));
    let opts = ParseOptions { allow_builtin: false, visible: None };
    let decls = parse_file(&mut g, 9, src, &opts).map_err(first)?;
    let mut out = Vec::new();
    for d in &decls {
        out.push(env.check_decl(d).map_err(first)?);
    }
    Ok((out, env, rc))
}

/// Both checkers accept `src`; returns its elaborated declarations.
fn both(src: &str) -> Vec<Decl> {
    let (decls, _, mut rc) = elaborate(src).unwrap_or_else(|(_, d)| panic!("the kernel rejects:\n{src}\n{d}"));
    for d in &decls {
        rc.add(d).unwrap_or_else(|e| panic!("the second checker rejects `{}`: {e:?}\n{src}", d.name()));
    }
    decls
}

/// The kernel, or the ownership checker it runs, rejects `src` with `code` first.
fn rejects(src: &str, code: &str) {
    match elaborate(src) {
        Ok(_) => panic!("accepted, expected {code}:\n{src}"),
        Err((c, d)) => assert_eq!(c, code, "{src}\n{d}"),
    }
}

/// Both accept `src`; then `corrupt` changes the last declaration, and the second checker
/// rejects the result with `code`.
fn recheck_rejects(src: &str, code: &str, corrupt: impl Fn(&mut Term)) {
    let (mut decls, _, mut rc) = elaborate(src).unwrap_or_else(|(_, d)| panic!("{src}\n{d}"));
    let last = decls.pop().expect("a declaration");
    for d in &decls {
        rc.add(d).unwrap();
    }
    rc.clone().add(&last).unwrap_or_else(|e| panic!("before corrupting: {e:?}"));
    let Decl::Fn(mut f) = last else { panic!("not a function") };
    corrupt(Rc::make_mut(&mut f.body));
    let r = rc.add(&Decl::Fn(f));
    let e = r.expect_err("the corrupted declaration is accepted");
    assert_eq!(e[0].code, code, "{e:?}\n{src}");
}

fn global(n: &str) -> TermRef {
    Rc::new(Term::Global { name: n.into(), span: Span::NONE })
}

const BOX: &str = "
type Box(T: Own) : Own { box(x: T) }
type List(T: Own) : Own { nil, cons(head: T, tail: List(T)) }
fn id(ghost T: Own, x: T) -> T { x }
fn unbox(ghost T: Own, b: Box(T)) -> T { match b { box(x) => x } }
proc peek(ghost T: Own, ref x: T) -> i64 { 1 }
fn take(b: Box(Str)) -> Unit { match b { box(s) => Str.drop(s) } }
";

// ----- 1. `Type(0)` where `Own` is asked for -----

#[test]
fn a_copyable_type_is_an_argument_for_own() {
    let copies = [
        // The result of a call at `i64` may be copied, and dropped.
        "fn f() -> i64 { let x = id(i64, 5); x + x }",
        "fn f() -> i64 { let x = id(i64, 5); 3 }",
        "fn f(b: Box(i64)) -> i64 { match b { box(x) => x + x } }",
        "fn f(b: Box(i64)) -> i64 { match b { box(x) => 0 } }",
        "fn f(b: Box(Unit)) -> Unit { match b { box(u) => u } }",
        "type P { p(a: i64, b: Bool) } fn f(l: Box(P)) -> P { unbox(P, l) }",
        // Nested, and a linear type at the same parameter.
        "fn f(b: Box(Box(i64))) -> i64 { unbox(i64, unbox(Box(i64), b)) }",
        "fn f(b: Box(Box(Str))) -> Unit { Str.drop(unbox(Str, unbox(Box(Str), b))) }",
        // A borrowed parameter takes a variable that may be copied, twice in a call.
        "proc f() -> i64 { let x = 5; let a = peek(i64, x); let b = peek(i64, x); a + b + x }",
        "proc f2(ghost T: Own, ref x: T, ref y: T) -> i64 { 1 } proc f(x: i64) -> i64 { f2(i64, x, x) }",
        // The fields of a borrowed value in an instance: one copied, one borrowed.
        "type Two(A: Own, B: Own) : Own { two(a: A, b: B) }
         proc f(ref t: Two(i64, Str)) -> i64 { match t { two(a, b) => a + a + Str.len(b) } }",
        // The type computes to a copyable one.
        "fn Id(T: Own) -> Own { T } fn f(b: Box(Id(i64))) -> i64 { match b { box(x) => x + x } }",
        "fn Id(T: Own) -> Own { T } fn f(x: Id(i64)) -> i64 { let y: i64 = x; y + y }",
        // A type parameter of sort `Type` is one of sort `Own` for the callee.
        "fn f(ghost T: Type, x: T) -> T { let y = id(T, x); y }",
        "type Opt(T: Type) { none, some(x: T) } fn f(ghost T: Type, b: Box(Opt(T))) -> Opt(T) { unbox(Opt(T), b) }",
        // A function over types, applied to one.
        "fn f(ghost F: Own -> Own, ghost T: Type, x: F(T)) -> F(T) { id(F(T), x) }",
        "fn f(b: Box(i64)) -> Box(i64) { let g: Box(i64) = id((fn(ghost T: Own) => Box(T))(i64), b); g }",
        // Normal forms with the argument substituted where it cannot be written.
        "fn lem(ghost T: Own) -> Eq(Own, T, T) { refl(Own, T) } fn f() -> i64 { let h = lem(i64); 1 }",
        "fn part(ghost T: Own) -> (T -> T) { fn(x: T) => x } fn f() -> i64 { ghost let g = part(i64); 1 }",
        "fn Pick(b: Bool, T: Own) -> Own { if b { T } else { Str } }
         fn g(ghost T: Own, ghost x: T) -> i64 { 0 } fn f(b: Bool, ghost x: Pick(b, i64)) -> i64 { ghost let y = x; 1 }",
    ];
    for c in copies {
        both(&format!("{BOX}{c}"));
    }
}

#[test]
fn nothing_else_is_cumulative() {
    for (src, code) in [
        // The sides of an equation, the arms of a match, a let, a result.
        ("fn f(ghost h: Eq(Own, i64, i64)) -> i64 { 0 }", "E2002"),
        ("fn F(b: Bool) -> Own { if b { i64 } else { Str } }", "E2002"),
        ("fn F() -> Own { i64 }", "E2002"),
        ("fn f() -> i64 { ghost let T: Own = i64; 0 }", "E2002"),
        // Inside a function type.
        ("fn g(ghost F: i64 -> Own) -> i64 { 0 } fn f() -> i64 { g(fn(x: i64) => i64) }", "E2002"),
        ("fn g(ghost F: Own -> Own) -> i64 { 0 } type L(T: Own) { l } fn f() -> i64 { g(L) }", "E2002"),
        ("fn g(ghost F: Type -> Own) -> i64 { 0 } fn f() -> i64 { g(Box) }", "E2002"),
        // The other way round, and higher universes.
        ("fn g(ghost T: Type) -> i64 { 0 } fn f() -> i64 { g(Str) }", "E2002"),
        ("fn g(ghost T: Type) -> i64 { 0 } fn f(ghost T: Own) -> i64 { g(T) }", "E2002"),
        ("fn f() -> i64 { id(Type, i64); 0 }", "E2002"),
        ("fn g(ghost T: Own) -> i64 { 0 } fn f() -> i64 { g(Own) }", "E2002"),
        ("fn g(ghost T: Own) -> i64 { 0 } fn f() -> i64 { g(5) }", "E2002"),
        // A copyable data type still cannot own a value of an `Own` parameter.
        ("type Bad(T: Own) { bad(x: T) }", "E2028"),
    ] {
        rejects(&format!("{BOX}{src}"), code);
    }
}

/// The ownership rules at the types that stay linear: what the rule must not loosen.
#[test]
fn linear_values_stay_linear() {
    for (src, code) in [
        // In a declaration over `T: Own` a value is used exactly once, whatever `T` will be.
        ("fn f(ghost T: Own, x: T) -> Unit { Unit.unit }", "E2503"),
        ("type Two(T: Own) : Own { two(a: T, b: T) } fn f(ghost T: Own, x: T) -> Two(T) { Two.two(T, x, x) }", "E2502"),
        ("fn f(ghost T: Own, ref x: T) -> T { x }", "E2505"),
        ("fn f(ghost T: Own, b: Box(T)) -> Unit { match b { box(x) => Unit.unit } }", "E2503"),
        // `Box(i64)` is linear, although what is in it is not.
        ("fn f(b: Box(i64)) -> i64 { 0 }", "E2503"),
        ("fn f(b: Box(i64)) -> i64 { unbox(i64, b) + unbox(i64, b) }", "E2502"),
        // An instance at a linear type.
        ("fn f(b: Box(Str)) -> Unit { match b { box(x) => Unit.unit } }", "E2503"),
        ("fn f(ref b: Box(Str)) -> Str { match b { box(x) => x } }", "E2505"),
        ("fn f() -> Unit { let s = id(Str, \"a\"); Str.drop(s); Str.drop(s) }", "E2502"),
        ("fn Id(T: Own) -> Own { T } fn f(x: Id(Str)) -> Unit { let y: Str = x; Unit.unit }", "E2503"),
        ("fn Pick(b: Bool, T: Own) -> Own { if b { T } else { Str } } fn f(b: Bool, x: Pick(b, i64)) -> i64 { 1 }", "E2503"),
        // A `ref` argument that is not a variable would leak at a linear type.
        ("proc f() -> i64 { peek(Str, \"a\") }", "E2506"),
        // A borrow and a use of the same linear variable.
        ("proc g(ghost T: Own, ref a: T, b: T) -> T { b } proc f(s: Str) -> Str { g(Str, s, s) }", "E2507"),
        // `Eq.elim` moves a value: from `Str` to an unknown `T` it stays linear.
        ("fn f(ghost T: Own, ghost h: Eq(Own, Str, T), s: Str) -> Unit {
            let t = Eq.elim(Own, Str, T, fn(X: Own, e: Eq(Own, Str, X)) => X, h, s); Unit.unit }", "E2503"),
    ] {
        rejects(&format!("{BOX}{src}"), code);
    }
}

fn arm_mult(t: &mut Term, to: Mult) {
    match t {
        Term::Match { arms, .. } => arms[0].mults[0] = to,
        Term::Let { val, .. } if matches!(**val, Term::Match { .. }) => arm_mult(Rc::make_mut(val), to),
        Term::Let { body, .. } => arm_mult(Rc::make_mut(body), to),
        t => panic!("no match in {t:?}"),
    }
}

#[test]
fn the_second_checker_computes_multiplicities_itself() {
    let str_ = format!("{BOX}fn f(b: Box(Str)) -> Str {{ match b {{ box(x) => x }} }}");
    let int = format!("{BOX}fn f(b: Box(i64)) -> i64 {{ match b {{ box(x) => x }} }}");
    let borrowed = format!("{BOX}proc f(ref b: Box(Str)) -> i64 {{ match b {{ box(x) => Str.len(x) }} }}");
    let var = format!("{BOX}fn f(ghost T: Own, b: Box(T)) -> T {{ match b {{ box(x) => x }} }}");
    // A linear or borrowed field passed off as copyable is the unsound direction.
    for src in [&str_, &borrowed, &var] {
        recheck_rejects(src, "E2618", |b| arm_mult(b, Mult::Many));
        recheck_rejects(src, "E2618", |b| arm_mult(b, Mult::Ghost));
    }
    recheck_rejects(&str_, "E2618", |b| arm_mult(b, Mult::Ref));
    recheck_rejects(&borrowed, "E2618", |b| arm_mult(b, Mult::Linear));
    // The kernel computes `many` here. Anything else is not its output.
    recheck_rejects(&int, "E2618", |b| arm_mult(b, Mult::Linear));
    // A `let` of a linear value marked as copyable.
    recheck_rejects(&format!("{BOX}fn f(b: Box(Str)) -> Box(Str) {{ let c = b; c }}"), "E2618", |b| {
        let Term::Let { mult, .. } = b else { panic!() };
        *mult = Mult::Many;
    });
    // An `Own` argument for a `Type` parameter.
    recheck_rejects(&format!("{BOX}fn g(ghost T: Type) -> i64 {{ 0 }} fn f() -> i64 {{ g(i64) }}"), "E2602", |b| {
        let Term::App { arg, .. } = b else { panic!() };
        *arg = global("Str");
    });
    // A higher universe for an `Own` parameter.
    recheck_rejects(&format!("{BOX}fn g(ghost T: Own) -> i64 {{ 0 }} fn f() -> i64 {{ g(i64) }}"), "E2602", |b| {
        let Term::App { arg, .. } = b else { panic!() };
        *arg = Rc::new(Term::Type { level: 0, span: Span::NONE });
    });
}
