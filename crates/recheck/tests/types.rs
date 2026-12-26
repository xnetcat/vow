//! The type system for containers (docs/LANGUAGE.md 5 to 7): each rule is accepted by both checkers where it
//! should be, the kernel (with the ownership checker) rejects programs that break it, and
//! the second checker rejects elaborated declarations in which it was broken.

mod common;

use std::rc::Rc;

use common::std_sources;
use vow_core::{Decl, Mult, Span, Term, TermRef};
use vow_kernel::Env;
use vow_recheck::Rechecker;
use vow_syntax::{parse_file, Globals, ParseOptions};

/// What a source may import; the harness takes it off the front, in this order.
const IMPORTS: [(&str, &[&str]); 3] = [
    ("import \"std/vec.vow\";\n", &["std/eq.vow", "std/vec.vow"]),
    ("import \"std/chan.vow\";\n", &["std/chan.vow"]),
    ("import \"std/fun.vow\";\n", &["std/fun.vow"]),
];
const IMPORT_VEC: &str = IMPORTS[0].0;
const IMPORT_CHAN: &str = IMPORTS[1].0;

/// Std and `src`: the elaborated declarations of `src`, both checkers loaded with
/// everything before them, or the first diagnostic of the kernel.
fn elaborate(src: &str) -> Result<(Vec<Decl>, Env, Rechecker), (&'static str, String)> {
    let mut g = Globals::with_builtins();
    let mut env = Env::new();
    let mut rc = Rechecker::new();
    let mut files = std_sources();
    let mut src = src;
    for (import, paths) in IMPORTS {
        if let Some(rest) = src.strip_prefix(import) {
            files.extend(paths.iter().map(|f| (std::fs::read_to_string(common::repo().join(f)).expect(f), true)));
            src = rest;
        }
    }
    for (i, (s, b)) in files.iter().enumerate() {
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
        ("proc f() -> i64 { peek(Str, Str.clone(\"a\")) }", "E2506"),
        ("proc f(c: Bool) -> i64 { peek(Str, if c { \"a\" } else { Str.clone(\"b\") }) }", "E2506"),
        ("proc f() -> i64 { peek(Box(Str), Box.box(Str, Str.clone(\"a\"))) }", "E2506"),
        // A borrowed literal is not a value to keep.
        ("proc g(ref s: Str) -> Str { s } proc f() -> Str { g(\"a\") }", "E2505"),
        // A borrow and a use of the same linear variable.
        ("proc g(ghost T: Own, ref a: T, b: T) -> T { b } proc f(s: Str) -> Str { g(Str, s, s) }", "E2507"),
        // `Eq.elim` moves a value: from `Str` to an unknown `T` it stays linear.
        (
            "fn f(ghost T: Own, ghost h: Eq(Own, Str, T), s: Str) -> Unit {
            let t = Eq.elim(Own, Str, T, fn(X: Own, e: Eq(Own, Str, X)) => X, h, s); Unit.unit }",
            "E2503",
        ),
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

// ----- 3. Vectors -----

/// Vectors of strings and of records, and functions to use on them.
const PEOPLE: &str = "import \"std/vec.vow\";
type P : Own { p(name: Str, age: i64) }
type Box(T: Own) : Own { box(x: T) }
fn drop_p(x: P) -> Unit { match x { p(name, age) => Str.drop(name) } }
fn len2(ref a: Str, ref b: Str) -> i64 { Str.len(a) + Str.len(b) }
fn both_of(ref a: Str, v: vec.Vec(Str)) -> vec.Vec(Str) { v }
fn end(v: vec.Vec(Str), ghost h: Eq(i64, vec.len(Str, v), 0)) -> Unit { vec.free(Str, v, h) }
";

#[test]
fn laws_of_vectors_prove_facts() {
    let good = [
        "fn one(ghost T: Own, ghost x: T) -> Eq(i64, vec.len(T, vec.push(T, vec.new(T), x)), 1) {
           ghost let a = vec.len_new(T);
           ghost let b = vec.len_push(T, vec.new(T), x, auto);
           auto }",
        // A string pushed is the last element.
        "fn last(ghost v: vec.Vec(Str), ghost s: Str, ghost lo: Eq(Bool, 0 <= vec.len(Str, v), true),
                 ghost hi: Eq(Bool, vec.len(Str, v) < vec.len(Str, vec.push(Str, v, s)), true))
           -> Eq(Str, vec.at(Str, vec.push(Str, v, s), vec.len(Str, v), lo, hi), s) { vec.at_push_last(Str, v, s, lo, hi) }",
        "fn give(ghost T: Own, v: vec.Vec(T), x: T, ghost room: Eq(Bool, vec.len(T, v) < 100, true)) -> Box(vec.Vec(T)) {
           ghost let a = vec.len_push(T, v, x, auto);
           ghost let b: Eq(Bool, vec.len(T, vec.push(T, v, x)) <= 100, true) = auto;
           Box.box(vec.Vec(T), vec.push(T, v, x)) }",
    ];
    for g in good {
        both(&format!("{PEOPLE}{g}"));
    }
}

#[test]
fn a_vector_of_linear_values_is_not_dropped() {
    for (src, code) in [
        ("fn f(v: vec.Vec(Str)) -> Unit { vec.free(Str, v, auto) }", "E2035"),
        ("fn f(v: vec.Vec(Str)) -> Unit { vec.drop(Str, v) }", "E2002"),
        ("fn f(ghost T: Own, v: vec.Vec(T)) -> Unit { vec.drop(T, v) }", "E2002"),
        ("fn f(v: vec.Vec(Str)) -> Unit { Unit.unit }", "E2503"),
        ("fn f(v: vec.Vec(i64)) -> i64 { 0 }", "E2503"),
        (
            "fn f(v: vec.Vec(Str), ghost h: Eq(Bool, 0 < vec.len(Str, v), true)) -> vec.Vec(Str) { vec.set(Str, v, 0, \"\", auto, h) }",
            "E2002",
        ),
        // The element taken out must be used.
        (
            "fn f(v: vec.Vec(Str), ghost h: Eq(Bool, 0 < vec.len(Str, v), true)) -> vec.Vec(Str) {
               match vec.pop(Str, v, h) { taken(rest, x) => rest } }",
            "E2503",
        ),
        // An index out of range, and one that only looks in range.
        ("fn f(ref v: vec.Vec(i64)) -> i64 { vec.at(i64, v, 0, auto, auto) }", "E2035"),
        ("fn f(ref v: vec.Vec(i64), i: i64, ghost h: Eq(Bool, i < vec.len(i64, v), true)) -> i64 { vec.at(i64, v, i, auto, h) }", "E2035"),
        // A vector is linear, so it cannot be part of a copyable type.
        ("type D { d(v: vec.Vec(i64)) }", "E2028"),
    ] {
        rejects(&format!("{PEOPLE}{src}"), code);
    }
}

#[test]
fn a_type_may_contain_vectors_of_itself() {
    for src in [
        "type Tree : Own { node(value: i64, kids: vec.Vec(Tree)) }",
        "type Tree(T: Own) : Own { leaf(x: T), node(kids: vec.Vec(Tree(T))) }",
        "type Deep : Own { deep(grid: vec.Vec(vec.Vec(Deep)), up: vec.Vec(Deep)) }",
        "type Mix : Own { stop, mix(next: Mix, all: vec.Vec(Mix), ghost n: i64) }",
        "type G : Own { g(ghost all: vec.Vec(G)) }",
    ] {
        both(&format!("{PEOPLE}{src}"));
    }
}

/// A type may be an argument of another one that carries the parameter: contains values of it, in
/// itself, in vectors and in other such types, and does nothing else with it.
#[test]
fn a_type_may_contain_itself_through_another_type() {
    for src in [
        "type D : Own { d(v: vec.Vec(Box(D))) }",
        "type D : Own { d(v: Box(vec.Vec(D))) }",
        "type List(T: Own) : Own { nil, cons(head: T, tail: List(T)) } type D : Own { d(n: i64, kids: List(D)) }",
        "type Stmt(E: Own) : Own { eval(e: E), if_(c: E, then: vec.Vec(Stmt(E))) }
         type Expr : Own { num(n: i64), block(all: vec.Vec(Stmt(Expr)), last: Box(Expr)) }",
        // Its own parameters go along, in order; and it carries them again.
        "type Two(A: Own, B: Own) : Own { a(x: A), b(x: B), more(all: vec.Vec(Two(A, B))) }
         type D(T: Own) : Own { d(x: T, t: Two(D(T), Box(T))) } type E : Own { e(d: D(Box(E))) }",
        // Copyable types, and a mix of both.
        "type L(T: Type) { nil, cons(head: T, tail: L(T)) } type D { d(n: i64, kids: L(D)) }",
        // A parameter that occurs in handles only, in ghost fields, or nowhere.
        "type W(T: Own) : Own { w(ghost x: T, ghost l: vec.Vec(T)) } type D : Own { d(x: W(D)) }",
        "type W(T: Own) : Own { w(n: i64) } type D : Own { d(x: W(D)) }",
    ] {
        both(&format!("{PEOPLE}{src}"));
    }
}

/// The type itself is looked for in the types of the fields as they were elaborated, by both checkers: a
/// `let` has the type of its value in it, and a field access and a `match` the type that they look at.
#[test]
fn a_type_that_was_left_out_is_an_occurrence() {
    let helpers = "fn same(n: i64) -> Type { i64 } fn id(ghost T: Own, ghost x: T) -> i64 { 0 }
        type W(A: Type) { w(a: A, b: { let y = a; i64 }) } type Q(T: Type) { q(n: T) }\n";
    for field in [
        "n: { let y = x; i64 }",
        "n: { let y = 3; let z = x; i64 }",
        "n: same({ let y = x; 3 })",
        "ghost n: Eq(i64, { ghost let y = x; 3 }, 3)",
        "ghost n: Eq(i64, id(D, x), 0)",
        "ghost n: (k: i64) -> { let y = x; i64 }",
        "n: W({ let y = x; i64 })",
        "w: W(D)",
    ] {
        // `W` is for types that may be copied.
        for sort in ["", " : Own"].iter().take(if field == "w: W(D)" { 1 } else { 2 }) {
            rejects(&format!("{PEOPLE}{helpers}type D{sort} {{ c(ghost x: D, {field}), e }}"), "E2010");
        }
    }
    for field in [
        "n: { let y = 3; i64 }",
        "n: same({ let y = k; y })",
        "ghost n: Eq(i64, { let y = k; y }, k)",
        "n: { let y = Q.q(i64, 3); i64 }",
        "w: W(i64)",
    ] {
        both(&format!("{PEOPLE}{helpers}type D {{ c(x: D, k: i64, {field}), e }}"));
    }
}

/// Everything else that a type can do with a parameter keeps other types out of it.
#[test]
fn a_type_that_does_more_with_a_parameter_carries_it_not() {
    for (params, field) in [
        ("T: Own", "ghost f: T -> i64"),
        ("T: Own", "ghost f: i64 -> T"),
        ("T: Own", "ghost f: (T -> std.Empty) -> std.Empty"),
        ("T: Own", "v: vec.Vec(T), ghost f: vec.Vec(T) -> i64"),
        ("T: Own", "x: T, ghost e: Eq(T, x, x)"),
        ("T: Own", "v: vec.Vec(T), ghost e: Eq(i64, vec.len(T, v), 0)"),
        ("T: Own", "x: Id(T)"),
        ("T: Own", "x: Const(T)"),
        ("T: Own", "x: Neg(T)"),
        ("T: Own", "x: vec.Vec(Neg(T))"),
        ("T: Own", "x: Neg(Box(T))"),
        ("T: Own", "x: Keyed(T)"),
        ("T: Own, ghost x: T", "n: i64"),
        ("T: Own, ghost f: T -> i64", "n: i64"),
        ("T: Own, ghost F: T -> Own", "n: i64"),
        ("ghost F: Own -> Own, T: Own", "x: F(T)"),
    ] {
        let helpers = "fn Id(T: Own) -> Own { T } fn Const(T: Own) -> Own { Str }
            type Neg(T: Own) : Own { neg(ghost f: T -> std.Empty) }
            type Keyed(T: Own) : Own { keyed(x: T, ghost e: Eq(T, x, x)) }\n";
        // The other arguments are such that only the first matters.
        let (more, arg) = match params {
            "T: Own" => ("", "W(D)"),
            "T: Own, ghost x: T" => ("(ghost x: D) -> ", "W(D, x)"),
            "T: Own, ghost f: T -> i64" => ("(ghost f: D -> i64) -> ", "W(D, f)"),
            "T: Own, ghost F: T -> Own" => ("(ghost F: D -> Own) -> ", "W(D, F)"),
            _ => ("", "W(fn(T: Own) => T, D)"),
        };
        let src = format!("{PEOPLE}{helpers}type W({params}) : Own {{ w({field}) }}\n");
        both(&src);
        rejects(&format!("{src}type D : Own {{ d(ghost x: {more}{arg}) }}"), "E2010");
        // What takes a function to `Own` is in a higher universe, so it is no element of a vector at all.
        let code = if params.ends_with("-> Own") { "E2002" } else { "E2010" };
        rejects(&format!("{src}type D : Own {{ d(ghost x: vec.Vec({more}{arg})) }}"), code);
    }
}

/// What a program declares under the name of a vector or a handle is judged by what it is.
#[test]
fn a_type_of_the_name_of_a_builtin_carries_what_its_fields_say() {
    both("type vec.Vec(T: Own) : Own { mk(x: T) } type D : Own { d(v: vec.Vec(vec.Vec(D))) }");
    both("type chan.Sender(T: Own) : Own { mk(x: T) } type D : Own { d(v: chan.Sender(D)) }");
    rejects("type vec.Vec(T: Own) : Own { mk(ghost f: T -> i64) } type D : Own { d(v: vec.Vec(D)) }", "E2010");
    rejects("type chan.Sender(T: Own) : Own { mk(ghost f: T -> i64) } type D : Own { d(v: chan.Sender(D)) }", "E2010");
}

#[test]
fn negative_occurrences_through_vectors_are_rejected() {
    for src in [
        "type D : Own { d(f: vec.Vec(D) -> i64) }",
        "type D : Own { d(ghost f: vec.Vec(D) -> i64) }",
        "type D : Own { d(ghost f: i64 -> vec.Vec(D)) }",
        "type D : Own { d(v: vec.Vec(vec.Vec(D) -> i64)) }",
        "type D(T: Own) : Own { d(v: vec.Vec(D(Box(T)))) }",
        "type D(T: Own) : Own { d(v: vec.Vec(D(vec.Vec(T)))) }",
        "type D : Own { d(ghost v: vec.Vec(Str), ghost h: Eq(vec.Vec(D), vec.new(D), vec.new(D))) }",
    ] {
        rejects(&format!("{PEOPLE}{src}"), "E2010");
    }
    // Without the import the name means what the program declares: here with its parameter
    // to the left of an arrow, or nothing at all.
    for vec in
        ["type vec.Vec(T: Own) : Own { mk(ghost f: T -> i64) }\n", "axiom vec.Vec: (T: Own) -> Own;\n", "fn vec.Vec(T: Own) -> Own { T }\n"]
    {
        for d in ["type D : Own { d(v: vec.Vec(D)) }", "type D : Own { d(v: vec.Vec(vec.Vec(D))) }"] {
            rejects(&format!("{vec}{d}"), "E2010");
        }
    }
}

const HANDLES: &str = "import \"std/chan.vow\";
import \"std/fun.vow\";
type Box(T: Own) : Own { box(x: T) }
";

/// An end of a channel and a stored function are one set, whatever their arguments are, so an
/// occurrence there is none (docs/LANGUAGE.md 5.3).
#[test]
fn a_type_may_mention_itself_in_a_handle() {
    for src in [
        "type Msg : Own { ask(reply: chan.Sender(Msg)), stop }",
        "type Msg : Own { box(all: chan.Receiver(Msg), next: Msg) }",
        "type State : Own { state(f: fun.Once(i64, State)) }",
        // To the left of the arrow, on both sides, and deeper inside.
        "type D : Own { d(f: fun.Proc(D, D)) }",
        "type D : Own { d(f: fun.Proc(vec.Vec(D), Box(D))) }",
        "type D : Own { d(ghost f: fun.Proc((x: D) -> std.Empty, i64)) }",
        "type D : Own { d(f: fun.Proc(fun.Proc(D, i64), chan.Sender(D))) }",
        // Inside another type, which gets one set as its argument.
        "type D : Own { d(all: vec.Vec(chan.Sender(D)), one: Box(fun.Proc(D, i64)), more: vec.Vec(D)) }",
        "type D : Own { d(ghost f: chan.Sender(D) -> i64) }",
        // Not only on its own parameters.
        "type D(T: Own) : Own { d(x: T, s: chan.Sender(D(vec.Vec(T))), f: fun.Proc(D(i64), T)) }",
        "type D { d(ghost s: chan.Sender(D)) }",
        "type D(ghost n: i64) : Own { d(x: chan.Sender(D(n + 1))) }",
        "fn W(T: Own) -> Own { Box(T) } type D : Own { d(x: chan.Sender(W(D))) }",
    ] {
        both(&format!("import \"std/vec.vow\";\n{HANDLES}{src}"));
    }
}

/// Everything beside the handle is an occurrence as before, and a type of the program that has
/// the name of a handle is none.
#[test]
fn a_handle_does_not_hide_other_occurrences() {
    for src in [
        "type D : Own { d(f: chan.Sender(D) -> D) }",
        "type D : Own { d(ghost f: D -> chan.Sender(D)) }",
        "type D : Own { d(b: Fact(D), s: chan.Sender(D)) }",
        "type D(T: Own) : Own { d(b: D(chan.Sender(T))) }",
        "type D(T: Own) : Own { d(b: D(chan.Sender(D(T)))) }",
        "type D : Own { d(ghost s: chan.Sender(i64), ghost h: Eq(Own, chan.Sender(D), D)) }",
        "type D : Own { d(f: Pick(fun.Proc(D, i64), D)) }",
        "type D : Own { d(p: proc(x: chan.Sender(D)) -> D) }",
        // Only the builtins themselves are known to be one set, not what a function of the program
        // does with its argument.
        "fn W(T: Own) -> Own { chan.Sender(T) } type D : Own { d(x: W(D)) }",
    ] {
        let helpers = "fn Pick(A: Own, B: Own) -> Own { B }\ntype Fact(T: Own) : Own { fact(x: T, ghost e: Eq(T, x, x)) }\n";
        rejects(&format!("{HANDLES}{helpers}{src}"), "E2010");
    }
    // A type of the program around a handle: its parameter occurs in the handle only.
    both(&format!("{HANDLES}type W(T: Own) : Own {{ w(s: chan.Sender(T)) }} type D : Own {{ d(x: W(D)) }}"));
    for (name, params, args) in [("chan.Sender", "T: Own", "D"), ("fun.Proc", "T: Own, R: Own", "D, i64")] {
        for own in [
            format!("type {name}({params}) : Own {{ mk(ghost f: T -> i64) }}"),
            format!("axiom {name}: ({params}) -> Own;"),
            format!("fn {name}({params}) -> Own {{ T }}"),
        ] {
            rejects(&format!("{own}\ntype D : Own {{ d(x: {name}({args})) }}"), "E2010");
        }
        // A type of that name that is declared here and mentions itself.
        rejects(&format!("type {name}(T: Own) : Own {{ mk(ghost f: {name}(T) -> i64) }}"), "E2010");
    }
}

/// What would be needed to get something false out of such a type: to look into a handle, to
/// call one in the logic, to go from equal handles to equal types, to recurse through one.
#[test]
fn nothing_comes_out_of_a_handle_in_the_logic() {
    let bad = "type Bad : Own { mk(f: fun.Proc(Bad, std.Empty)) }\n";
    for (src, code) in [
        ("fn f(b: Bad) -> std.Empty { match b { mk(f) => fun.call(Bad, std.Empty, f, b) } }", "E1010"),
        ("fn f(ghost b: Bad) -> Eq(i64, 0, 1) { match b { mk(f) => { ghost let e = fun.call(Bad, std.Empty, f, b); auto } } }", "E1010"),
        ("proc f(ref b: Bad) -> i64 { ghost let e = fun.call(Bad, std.Empty, b.f, b); 0 }", "E1010"),
        ("fn f(ghost g: fun.Proc(Bad, std.Empty)) -> Unit { ghost let h = g(Bad.mk(g)); Unit.unit }", "E2007"),
        ("fn f(g: fun.Proc(Bad, std.Empty)) -> Unit { match g { mk(x) => Unit.unit } }", "E2016"),
        ("fn f(b: Bad) -> std.Empty { match b { mk(g) => f(g) } }", "E2002"),
        ("fn f(b: Bad) -> std.Empty { match b { mk(g) => f(Bad.mk(g)) } }", "E2011"),
        ("fn f(ghost A: Own, ghost B: Own, h: Eq(Own, chan.Sender(A), chan.Sender(B))) -> Eq(Own, A, B) { h }", "E2002"),
        ("fn f(ghost A: Own, ghost B: Own, h: Eq(Own, chan.Sender(A), chan.Sender(B))) -> Eq(Own, A, B) { auto }", "E2034"),
        ("fn f(ghost A: Own, ghost B: Own, h: Eq(Own, chan.Sender(A), chan.Sender(B))) -> Eq(Own, A, B) { match h { refl => refl(Own, A) } }", "E2016"),
        ("fn f(ghost A: Own, h: Eq(Own, chan.Sender(A), chan.Receiver(A))) -> std.Empty { match h { } }", "E2016"),
        ("fn f(ghost A: Own, b: chan.Sender(A)) -> std.Empty { match b { } }", "E2016"),
        ("fn f(ghost A: Own) -> Eq(Own, chan.Sender(A), chan.Receiver(A)) { refl(Own, chan.Sender(A)) }", "E2002"),
        ("fn f(ghost A: Own, s: chan.Sender(A)) -> chan.Receiver(A) { s }", "E2002"),
        ("fn f(ghost a: chan.Sender(i64), ghost b: chan.Sender(i64)) -> Eq(chan.Sender(i64), a, b) { refl(chan.Sender(i64), a) }", "E2002"),
        ("fn f(ghost a: chan.Sender(i64), ghost b: chan.Sender(i64)) -> Eq(chan.Sender(i64), a, b) { auto }", "E2034"),
        ("fn f(ref a: chan.Sender(i64), ref b: chan.Sender(i64)) -> Bool { a == b }", "E1100"),
        // A handle of such a type is linear as ever.
        ("type C { c(f: fun.Proc(C, i64)) }", "E2028"),
        ("fn f(b: Bad) -> Unit { Unit.unit }", "E2503"),
    ] {
        rejects(&format!("{HANDLES}{bad}{src}"), code);
    }
}

/// The second checker decides positivity itself: declarations the kernel never made.
#[test]
fn the_second_checker_rejects_negative_occurrences_itself() {
    for (vec, d) in [
        (IMPORT_VEC, "type D : Own { d(f: vec.Vec(D) -> i64) }"),
        (IMPORT_VEC, "type D : Own { d(ghost f: i64 -> vec.Vec(D)) }"),
        (IMPORT_VEC, "type B(T: Own) : Own { b(x: T, ghost e: Eq(T, x, x)) } type D : Own { d(v: vec.Vec(B(D))) }"),
        (IMPORT_VEC, "type B(T: Own) : Own { b(x: T, ghost e: Eq(T, x, x)) } type C(T: Own) : Own { c(b: vec.Vec(B(T))) } type D : Own { d(c: C(D)) }"),
        (IMPORT_VEC, "type B(ghost F: i64 -> Own, T: Own) : Own { b(x: T, y: F(0)) } type D : Own { d(b: B(fn(ghost n: i64) => D, i64)) }"),
        (IMPORT_VEC, "type B(T: Own) : Own { b(x: T) } type D(T: Own) : Own { d(v: vec.Vec(D(B(T)))) }"),
        ("type vec.Vec(T: Own) : Own { mk(ghost f: T -> i64) }\n", "type D : Own { d(v: vec.Vec(D)) }"),
        ("axiom vec.Vec: (T: Own) -> Own;\n", "type D : Own { d(v: vec.Vec(D)) }"),
        (IMPORT_CHAN, "type D : Own { d(ghost f: chan.Sender(D) -> D) }"),
        (IMPORT_CHAN, "type D : Own { d(ghost f: D -> chan.Sender(D)) }"),
        (IMPORT_CHAN, "type B(T: Own) : Own { b(x: T, ghost e: Eq(T, x, x)) } type D : Own { d(s: chan.Receiver(D), v: B(D)) }"),
        (IMPORT_CHAN, "fn W(T: Own) -> Own { chan.Sender(T) } type D : Own { d(x: W(D)) }"),
        ("type chan.Sender(T: Own) : Own { mk(ghost f: T -> i64) }\n", "type D : Own { d(v: chan.Sender(D)) }"),
        ("axiom fun.Once: (T: Own, R: Own) -> Own;\n", "type D : Own { d(v: fun.Once(i64, D)) }"),
        ("fn fun.Proc(T: Own, R: Own) -> Own { R }\n", "type D : Own { d(v: fun.Proc(i64, D)) }"),
    ] {
        let (_, _, mut rc) = elaborate(vec).unwrap_or_else(|(_, d)| panic!("{d}"));
        let mut g = Globals::with_builtins();
        let mut sources = std_sources();
        let import = IMPORTS.iter().find(|i| i.0 == vec);
        if let Some((_, paths)) = import {
            sources.extend(paths.iter().map(|f| (std::fs::read_to_string(common::repo().join(f)).expect(f), true)));
        } else {
            sources.push((vec.to_string(), false));
        }
        for (i, (s, b)) in sources.iter().enumerate() {
            parse_file(&mut g, i as u32, s, &ParseOptions { allow_builtin: *b, visible: None }).unwrap();
        }
        if import.is_none() {
            for d in elaborate(vec).ok().unwrap().0 {
                rc.add(&d).unwrap();
            }
        }
        let decls = parse_file(&mut g, 9, d, &ParseOptions { allow_builtin: false, visible: None }).unwrap();
        // All that the kernel fills in here is that the fields are linear.
        let mut decls: Vec<Decl> = decls.into_iter().collect();
        for d in &mut decls {
            let Decl::Data(d) = d else { continue };
            for f in d.ctors.iter_mut().flat_map(|c| &mut c.fields).filter(|f| f.mult == Mult::Many) {
                f.mult = Mult::Linear;
            }
        }
        let (last, before) = decls.split_last().unwrap();
        for b in before {
            rc.add(b).unwrap_or_else(|e| panic!("{d}: {e:?}"));
        }
        let e = rc.add(last).expect_err(d);
        assert_eq!(e[0].code, "E2610", "{vec}{d}: {e:?}");
    }
}

// ----- 4. Places -----

/// The parameters of a function that gets a vector of strings with an element, and one of
/// records with an element.
const LENT: &str =
    "ref v: vec.Vec(Str), ref ps: vec.Vec(P), ghost h: Eq(Bool, 0 < vec.len(Str, v), true), ghost k: Eq(Bool, 0 < vec.len(P, ps), true)";
/// Element 0 of each.
const V0: &str = "vec.at(Str, v, 0, auto, h)";
const P0: &str = "vec.at(P, ps, 0, auto, k)";

#[test]
fn places_can_be_lent_matched_on_and_read() {
    for body in [
        format!("i64 {{ Str.len({V0}) }}"),
        format!("i64 {{ len2({V0}, {V0}) }}"),
        format!("i64 {{ len2({P0}.name, {V0}) }}"),
        format!("i64 {{ let a = {P0}.age; a + {P0}.age }}"),
        format!("i64 {{ match {P0} {{ p(name, age) => Str.len(name) + age }} }}"),
        format!("i64 {{ match {P0} {{ p(name, age) => len2(name, {V0}) }} }}"),
        // From inside a function value.
        format!("i64 {{ let g = fn(i: i64) => Str.len({V0}) + {P0}.age + i; g(1) + g(2) }}"),
        // An index that is itself read from a place.
        format!("i64 {{ let i = {P0}.age; if 0 <= i with a {{ if i < vec.len(Str, v) with b {{ Str.len(vec.at(Str, v, i, a, b)) }} else {{ 0 }} }} else {{ 0 }} }}"),
        // In ghost code a projection is a function like any other.
        format!("i64 {{ ghost let s = {V0}; ghost let t = fn(ghost i: i64) => {V0}; ghost let g = vec.at(Str, v, 0); 1 }}"),
        format!("i64 {{ ghost let e: Eq(Str, {P0}.name, match {P0} {{ p(name, age) => name }}) = refl(Str, {P0}.name); 1 }}"),
    ] {
        both(&format!("{PEOPLE}fn f({LENT}) -> {body}"));
    }
    // An owned vector, lent for some calls and then consumed.
    both(&format!(
        "{PEOPLE}fn f(v: vec.Vec(Str), ref ps: vec.Vec(P), ghost h: Eq(Bool, 0 < vec.len(Str, v), true), ghost k: Eq(Bool, 0 < vec.len(P, ps), true)) -> vec.Taken(Str) {{
           let n = match {P0} {{ p(name, age) => len2(name, {V0}) }};
           vec.swap(Str, v, 0, \"new\", auto, h) }}"
    ));
}

#[test]
fn a_part_is_never_a_value_of_its_own() {
    let v0 = V0;
    for (body, code) in [
        // Bound, returned, stored, passed on.
        (format!("Unit {{ let s = {v0}; Str.drop(s) }}"), "E2505"),
        (format!("Str {{ {v0} }}"), "E2050"),
        (format!("Box(Str) {{ Box.box(Str, {v0}) }}"), "E2050"),
        (format!("Unit {{ Str.drop({v0}) }}"), "E2050"),
        (format!("vec.Vec(Str) {{ vec.push(Str, vec.new(Str), {v0}) }}"), "E2050"),
        (format!("Str {{ if 1 < 2 {{ {v0} }} else {{ \"\" }} }}"), "E2050"),
        (format!("Str {{ Eq.elim(Own, Str, Str, fn(X: Own, e: Eq(Own, Str, X)) => X, refl(Own, Str), {v0}) }}"), "E2050"),
        // The same for a field.
        (format!("Str {{ {P0}.name }}"), "E2050"),
        (format!("Unit {{ let s = {P0}.name; Str.drop(s) }}"), "E2505"),
        (format!("Unit {{ let s = {P0}; drop_p(s) }}"), "E2505"),
        // Through the match that a field is short for.
        (format!("Str {{ match {P0} {{ p(name, age) => name }} }}"), "E2505"),
        (format!("Unit {{ match {P0} {{ p(name, age) => Str.drop(name) }} }}"), "E2505"),
        (format!("Box(Str) {{ match {P0} {{ p(name, age) => Box.box(Str, name) }} }}"), "E2505"),
        // A function value cannot hold one.
        ("i64 { let g = vec.at(Str, v); 0 }".to_string(), "E2051"),
        ("i64 { let g = vec.at(Str); 0 }".to_string(), "E2051"),
        ("i64 { let g = vec.at; 0 }".to_string(), "E2051"),
        // With the last proof left out it is a whole call, whose result is no function.
        ("i64 { let g = vec.at(Str, v, 0, auto); Str.drop(g); 0 }".to_string(), "E2505"),
        (format!("i64 {{ let g = if true {{ fn(i: i64) => Str.len({v0}) }} else {{ fn(i: i64) => i }}; g(1) }}"), "E2509"),
        (format!("i64 {{ let g = if true {{ fn(i: i64) => {P0}.age }} else {{ fn(i: i64) => i }}; g(1) }}"), "E2509"),
        // A place needs a variable that lives long enough.
        ("i64 { Str.len(vec.at(Str, vec.new(Str), 0, auto, ?)) }".to_string(), "E2001"),
        ("i64 { Str.len(Box.box(Str, Str.clone(\"a\")).x) }".to_string(), "E2503"),
        ("i64 { Str.len(Box.box(Str, \"a\").x) }".to_string(), "E2503"),
    ] {
        rejects(&format!("{PEOPLE}fn f({LENT}) -> {body}"), code);
    }
    // Named, or at the end of a block, it is a view (7.5).
    for body in [
        format!("Unit {{ {v0}; Unit.unit }}"),
        format!("i64 {{ let s = {v0}; Str.len(s) }}"),
        "i64 { Str.len({ let i = 0; vec.at(Str, v, i, auto, h) }) }".to_string(),
        format!("i64 {{ let s = {P0}; s.age }}"),
    ] {
        both(&format!("{PEOPLE}fn f({LENT}) -> {body}"));
    }
    for (src, code) in [
        // The type of the elements is a parameter, or computes to a linear type.
        ("fn f(ghost T: Own, ref v: vec.Vec(T), ghost h: Eq(Bool, 0 < vec.len(T, v), true)) -> T { vec.at(T, v, 0, auto, h) }", "E2050"),
        ("fn Id(T: Own) -> Own { T } fn f(ref v: vec.Vec(Id(Str)), ghost h: Eq(Bool, 0 < vec.len(Str, v), true)) -> Unit { let s = vec.at(Id(Str), v, 0, auto, h); Str.drop(s) }", "E2505"),
        // As a proc that somebody else calls, such as C: its type would not say that the result is lent.
        ("proc g(ref s: Str) -> ref Str { s } proc take(f: proc(ref s: Str) -> Str) { } proc f() { take(g); }", "E2050"),
        ("proc take(f: proc(ref s: Str) -> Str) { } proc f() { take(proc(ref s: Str) => s); }", "E2505"),
        // In a loop: its start value, its result.
        ("proc f(ref v: vec.Vec(Str), ghost h: Eq(Bool, 0 < vec.len(Str, v), true)) -> Str { loop (s: Str = vec.at(Str, v, 0, auto, h)) -> Str { break(s) } }", "E2050"),
        ("proc f(ref v: vec.Vec(Str), ghost h: Eq(Bool, 0 < vec.len(Str, v), true)) -> Str { loop (i: i64 = 0) -> Str { break(vec.at(Str, v, 0, auto, h)) } }", "E2050"),
    ] {
        rejects(&format!("{PEOPLE}{src}"), code);
    }
}

#[test]
fn no_use_after_free_through_a_place() {
    const OWN: &str = "v: vec.Vec(Str), ghost h: Eq(Bool, 0 < vec.len(Str, v), true), ghost e: Eq(i64, vec.len(Str, v), 0)";
    let v0 = V0;
    for (src, code) in [
        // The vector is consumed by the call that borrows its element, on either side of it.
        (format!("fn f({OWN}) -> vec.Vec(Str) {{ both_of({v0}, v) }}"), "E2507"),
        (format!("fn g(v: vec.Vec(Str), ref a: Str) -> vec.Vec(Str) {{ v }} fn f({OWN}) -> vec.Vec(Str) {{ g(v, {v0}) }}"), "E2501"),
        // By the index, which is evaluated after the vector is looked up.
        (
            "fn g(v: vec.Vec(Str), ghost e: Eq(i64, vec.len(Str, v), 0)) -> i64 { match vec.free(Str, v, e) { unit => 0 } }
             fn f(v: vec.Vec(Str), ghost e: Eq(i64, vec.len(Str, v), 0), ghost lo: Eq(Bool, 0 <= g(v, e), true), ghost hi: Eq(Bool, g(v, e) < vec.len(Str, v), true)) -> i64 {
               Str.len(vec.at(Str, v, g(v, e), lo, hi)) }"
                .to_string(),
            "E2507",
        ),
        // Freed in the arm that sees the element, and used after that.
        (
            "fn f(ps: vec.Vec(P), ghost h: Eq(Bool, 0 < vec.len(P, ps), true), ghost e: Eq(i64, vec.len(P, ps), 0)) -> i64 {
               match vec.at(P, ps, 0, auto, h) { p(name, age) => { let u = vec.free(P, ps, e); Str.len(name) } } }"
                .to_string(),
            "E2510",
        ),
        // Replaced in it: the element that `name` was part of has left the vector.
        (
            "fn f(ps: vec.Vec(P), new: P, ghost h: Eq(Bool, 0 < vec.len(P, ps), true)) -> Box(vec.Vec(P)) {
               match vec.at(P, ps, 0, auto, h) { p(name, age) => {
                 match vec.swap(P, ps, 0, new, auto, h) { taken(rest, old) => {
                   let u = drop_p(old); let n = Str.len(name); Box.box(vec.Vec(P), rest) } } } } }"
                .to_string(),
            "E2510",
        ),
        // The vector grows and moves.
        (
            "fn f(ps: vec.Vec(P), new: P, ghost h: Eq(Bool, 0 < vec.len(P, ps), true)) -> vec.Vec(P) {
               match vec.at(P, ps, 0, auto, h) { p(name, age) => {
                 let ps2 = vec.push(P, ps, new); let n = Str.len(name); ps2 } } }"
                .to_string(),
            "E2510",
        ),
        // A field of an owned record, in one call with the record.
        ("fn g(ref a: Str, x: P) -> P { x } fn f(x: P) -> P { g(x.name, x) }".to_string(), "E2507"),
        // A record whose field was only looked at is still owned.
        ("fn f(x: P) -> i64 { Str.len(x.name) }".to_string(), "E2503"),
        ("fn f(x: P) -> i64 { x.age }".to_string(), "E2503"),
        ("fn f(x: P) -> i64 { let u = drop_p(x); x.age }".to_string(), "E2501"),
        ("fn f(x: P) -> i64 { let u = drop_p(x); Str.len(x.name) }".to_string(), "E2501"),
    ] {
        rejects(&format!("{PEOPLE}{src}"), code);
    }
    // What is allowed: the owner consumed after the last use of the part, and copies kept.
    both(&format!(
        "{PEOPLE}fn f(ps: vec.Vec(P), ghost h: Eq(Bool, 0 < vec.len(P, ps), true), ghost e: Eq(i64, vec.len(P, ps), 0)) -> i64 {{
           match vec.at(P, ps, 0, auto, h) {{ p(name, age) => {{ let n = Str.len(name); let u = vec.free(P, ps, e); n + age }} }} }}
         fn g(x: P) -> i64 {{ let a = x.age; let n = Str.len(x.name); let u = drop_p(x); a + n }}"
    ));
}

/// The first `match` in a term, following the bodies and values of lets.
fn first_match(t: &mut Term) -> &mut Term {
    let val_matches = matches!(t, Term::Let { val, .. } if matches!(**val, Term::Match { .. }));
    match t {
        Term::Match { .. } => t,
        Term::Let { val, .. } if val_matches => Rc::make_mut(val),
        Term::Let { body, .. } => first_match(Rc::make_mut(body)),
        _ => panic!("no match"),
    }
}

#[test]
fn the_second_checker_checks_places_itself() {
    let flip = |b: &mut Term| {
        let Term::Match { borrow, .. } = first_match(b) else { panic!() };
        *borrow = !*borrow;
    };
    // A match on a borrowed variable or a projection that says it takes the value.
    recheck_rejects(&format!("{PEOPLE}fn f(ref x: P) -> i64 {{ match x {{ p(name, age) => age }} }}"), "E2651", flip);
    recheck_rejects(&format!("{PEOPLE}fn f({LENT}) -> i64 {{ match {P0} {{ p(name, age) => age }} }}"), "E2650", flip);
    recheck_rejects(&format!("{PEOPLE}fn f({LENT}) -> i64 {{ {P0}.age }}"), "E2650", flip);
    // One on a value that says it borrows, so that nobody would free it.
    let on_value = "fn mk() -> P { P.p(\"a\", 1) } fn f() -> i64 { match mk() { p(name, age) => match Str.drop(name) { unit => age } } }";
    recheck_rejects(&format!("{PEOPLE}{on_value}"), "E2651", flip);
    recheck_rejects("type Q { q(a: i64) } fn f(x: Q) -> i64 { match x { q(a) => a } }", "E2651", flip);
    // One on an owned variable may borrow, but then its fields are borrowed.
    let owned = format!("{PEOPLE}fn f(x: P) -> Unit {{ match x {{ p(name, age) => Str.drop(name) }} }}");
    recheck_rejects(&owned, "E2618", flip);

    // The projection in the first let as the value of the second.
    let src = format!("{PEOPLE}fn f({LENT}) -> Unit {{ let n = Str.len({V0}); let s = \"\"; Str.drop(s) }}");
    recheck_rejects(&src, "E2650", |b| {
        let Term::Let { val, body, .. } = b else { panic!() };
        let Term::App { arg, .. } = &**val else { panic!() };
        // One more variable is in scope there.
        let part = parse_shifted(arg);
        let Term::Let { val, .. } = Rc::make_mut(body) else { panic!() };
        *val = part;
    });
    // A constant that is not only lent.
    let src = "const S: Str = \"s\"; fn f() -> Str { \"t\" }";
    recheck_rejects(src, "E2650", |b| *b = Term::Global { name: "S".into(), span: Span::NONE });
    // A projection without its last argument.
    let src = format!("{PEOPLE}fn f({LENT}) -> i64 {{ let a = {P0}.age; a }}");
    recheck_rejects(&src, "E2650", |b| {
        let Term::Match { scrut, .. } = first_match(b) else { panic!() };
        let Term::App { fun, .. } = &**scrut else { panic!() };
        *scrut = fun.clone();
    });
}

/// Only a `fn` without parameters is a constant: nothing owns its value, which is there before the program runs.
#[test]
fn a_constant_is_a_function_without_parameters() {
    for (src, right) in [("const S: Str = \"s\";", true), ("fn f(x: i64) -> Str { \"s\" }", false), ("proc f() -> Str { \"s\" }", false)] {
        let (mut decls, _, mut rc) = elaborate(src).unwrap_or_else(|(_, d)| panic!("{src}\n{d}"));
        let Some(Decl::Fn(mut f)) = decls.pop() else { panic!("not a function") };
        f.constant = true;
        let r = rc.add(&Decl::Fn(f)).map(|_| ()).map_err(|e| e[0].code);
        assert_eq!(r, if right { Ok(()) } else { Err("E2650") }, "{src}");
    }
}

/// `t` under one more binder. Only for calls whose arguments are variables, constants and
/// calls.
fn parse_shifted(t: &TermRef) -> TermRef {
    match &**t {
        Term::Var { idx, span } => Rc::new(Term::Var { idx: idx + 1, span: *span }),
        Term::App { fun, arg, span } => Rc::new(Term::App { fun: parse_shifted(fun), arg: parse_shifted(arg), span: *span }),
        _ => t.clone(),
    }
}

// ----- 5. Field access -----

const RECORDS: &str = "
type Bounded { bounded(v: i64, ghost lo: Eq(Bool, 0 <= v, true)) }
type Two(A: Own, B: Own) : Own { two(a: A, b: B) }
type Pair { pair(x: Bounded, y: Bounded, ghost le: Eq(Bool, x.v <= y.v, true)) }
type Dep(P: i64 -> Type) { dep(n: i64, ghost h: P(n), k: i64, ghost both: Eq(i64, k, n) ) }
type Shape { dot, line(len: i64) }
type S : Own { s(name: Str, tag: Bounded, ghost note: Str) }
fn get(p: Pair) -> Bounded { p.y }
";

#[test]
fn fields_by_name() {
    for src in [
        "fn f(b: Bounded) -> i64 { b.v }",
        // The fact about `v` is about `b.v`.
        "fn f(b: Bounded) -> i64 { ghost let h: Eq(Bool, 0 <= b.v, true) = b.lo; 1 }",
        "fn f(b: Bounded) -> i64 { ghost let lo = b.lo; if b.v < 9 with h { ghost let x: Eq(Bool, 0 <= b.v + 1, true) = auto; 1 } else { 0 } }",
        "fn f(p: Pair) -> Eq(Bool, 0 <= p.x.v + 0, true) { ghost let a = p.x.lo; auto }",
        "fn f(p: Pair) -> i64 { ghost let h: Eq(Bool, p.x.v <= p.y.v, true) = p.le; 1 }",
        // After a call, and in chains.
        "fn f(p: Pair) -> i64 { get(p).v + p.x.v }",
        "fn f(p: Pair) -> Eq(i64, get(p).v, p.y.v) { refl(i64, p.y.v) }",
        // It is the match, and it computes.
        "fn f(b: Bounded) -> Eq(i64, b.v, match b { bounded(v, lo) => v }) { refl(i64, b.v) }",
        "fn f(ghost h: Eq(Bool, 0 <= 7, true)) -> Eq(i64, Bounded.bounded(7, h).v, 7) { refl(i64, 7) }",
        // The types of later fields mention earlier ones and parameters.
        "fn f(ghost P: i64 -> Type, d: Dep(P)) -> i64 { ghost let h: P(d.n) = d.h; 1 }",
        "fn f(ghost P: i64 -> Type, d: Dep(P)) -> i64 {
           ghost let h: P(d.k) = Eq.elim(i64, d.n, d.k, fn(z: i64, e: Eq(i64, d.n, z)) => P(z), std.sym(i64, d.k, d.n, d.both), d.h); 1 }",
        // Of a variable of linear type: a copy, ghost fields in proofs.
        "fn f(ref x: S) -> i64 { ghost let n = x.note; ghost let lo = x.tag.lo; x.tag.v }",
        "fn f(ref x: Two(i64, Str)) -> i64 { x.a + x.a + Str.len(x.b) }",
        "fn f(ref x: Two(Two(Str, i64), Str)) -> i64 { Str.len(x.a.a) + x.a.b }",
        // A name that is bound twice: the inner one.
        "fn f(b: Bounded, p: Pair) -> i64 { let b = p.x; b.v }",
        "fn f(b: Pair) -> i64 { let g = fn(b: Bounded) => b.v; g(b.x) }",
    ] {
        both(&format!("{RECORDS}{src}"));
    }
}

#[test]
fn field_errors() {
    for (src, code) in [
        ("fn f(b: Bounded) -> i64 { b.w }", "E2053"),
        ("fn f(s: Shape) -> i64 { s.len }", "E2052"),
        ("fn f(n: i64) -> i64 { n.v }", "E2052"),
        ("fn f(ghost T: Type, n: T) -> i64 { n.v }", "E2052"),
        ("fn f(g: i64 -> Bounded) -> i64 { g.v }", "E2052"),
        ("fn f(s: Str) -> i64 { s.len }", "E2052"),
        ("fn f(ghost T: Type) -> i64 { ghost let x = T.v; 0 }", "E2052"),
        // Ghost fields and ghost variables do not exist at run time.
        ("fn f(b: Bounded) -> Eq(Bool, 0 <= b.v, true) { let h = b.lo; h }", "E2012"),
        ("fn f(ghost b: Bounded) -> i64 { b.v }", "E2012"),
        // A linear field stays where it is.
        ("fn f(x: S) -> Str { x.name }", "E2050"),
        ("fn f(ref x: S) -> Str { x.name }", "E2050"),
        ("fn f(ref x: Two(Str, i64)) -> Unit { Str.drop(x.a) }", "E2050"),
        ("fn f(ghost T: Own, ref x: Two(T, T)) -> T { x.a }", "E2050"),
        // The wrong fact.
        ("fn f(p: Pair) -> i64 { ghost let h: Eq(Bool, p.y.v <= p.x.v, true) = p.le; 1 }", "E2002"),
    ] {
        rejects(&format!("{RECORDS}{src}"), code);
    }
}

#[test]
fn the_error_for_an_unknown_field_lists_the_fields() {
    let (_, d) = elaborate(&format!("{RECORDS}fn f(p: Pair) -> i64 {{ p.x.value }}")).err().expect("an error");
    assert!(d.contains("`Bounded` has no field `value`") && d.contains("fields: v, lo"), "{d}");
    let (_, d) = elaborate(&format!("{RECORDS}fn f(p: Shape) -> i64 {{ p.len }}")).err().expect("an error");
    assert!(d.contains("dot, line") && d.contains("match"), "{d}");
}

// ----- 6. Functions as arguments -----

const HOFS: &str = "
fn apply(f: (x: i64) -> i64, x: i64) -> i64 { f(x) }
fn look(ghost T: Own, f: (ref x: T) -> i64, ref x: T) -> i64 { f(x) }
fn give(ghost T: Own, ghost U: Own, f: (x: T) -> U, x: T) -> U { f(x) }
proc run(f: proc(x: i64) -> i64, x: i64) -> i64 { f(x) }
proc visit(ghost T: Own, ref x: T, f: proc(i: i64, ref x: T) -> Unit) -> Unit { f(0, x) }
proc shout(x: i64) -> i64 { io.print_i64(x); x + 1 }
fn double(x: i64) -> i64 { x + x }
type Even { even(n: i64, ghost ok: Eq(i64, n, n)) }
";

/// Checks every source and reports all that are judged wrongly.
fn all_rejected(cases: &[(&str, &str)]) {
    let mut wrong = Vec::new();
    for (src, code) in cases {
        match elaborate(&format!("{HOFS}{src}")) {
            Ok(_) => wrong.push(format!("accepted, expected {code}: {src}")),
            Err((c, d)) if c != *code => wrong.push(format!("expected {code}: {src}\n  {d}")),
            Err(_) => {}
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

fn all_accepted(cases: &[&str]) {
    let mut wrong = Vec::new();
    for src in cases {
        match elaborate(&format!("{HOFS}{src}")) {
            Ok((decls, _, mut rc)) => {
                wrong.extend(decls.iter().filter_map(|d| rc.add(d).err().map(|e| format!("second checker: {src}\n  {e:?}"))));
            }
            Err((_, d)) => wrong.push(format!("{src}\n  {d}")),
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn functions_as_arguments() {
    all_accepted(&[
        "fn f(k: i64) -> i64 { apply(fn(x: i64) => x + k, 1) + apply(double, k) }",
        "fn f(ref s: Str) -> i64 { look(Str, Str.len, s) + look(Str, fn(ref x: Str) => Str.len(x) + 1, s) }",
        // At a type that may be copied `ref` says nothing.
        "fn f(n: i64) -> i64 { look(i64, double, n) + look(i64, fn(x: i64) => x, n) }",
        "fn f(n: i64) -> i64 { look(i64, fn(ref x: i64) => x, n) }",
        "fn f(g: (ref x: i64) -> i64) -> i64 { g(1 + 2) }",
        // Also when it comes from a type that is named, in a function over types that may
        // be copied: the argument need not be a variable.
        "fn By(T: Own) -> Type { (ref x: T, ref y: T) -> Bool }
type Min(T: Type, le: By(T)) { min(x: T, ghost least: (y: T) -> Eq(Bool, le(x, y), true)) }
fn min(ghost T: Type, le: By(T), f: (n: i64) -> T) -> T { if le(f(0), f(1)) { f(0) } else { f(1) } }
fn f() -> i64 { min(i64, fn(ref a: i64, ref b: i64) => a <= b, double) }",
        "fn f(s: Str) -> Unit { give(Str, Unit, Str.drop, s) }",
        "fn f(s: Str) -> Str { give(Str, Str, fn(x: Str) => x, s) }",
        "fn f(h: (x: i64) -> i64, g: (x: i64) -> i64) -> i64 { let c = fn(x: i64) => h(g(x)); apply(c, 1) }",
        // They compute in proofs.
        "fn f(x: i64) -> Eq(i64, apply(double, x), x + x) { refl(i64, x + x) }",
        "fn f(g: (x: i64) -> i64, ghost law: (x: i64) -> Eq(i64, g(x), x)) -> i64 { ghost let h: Eq(i64, apply(g, 3), 3) = law(3); 1 }",
        // Procs, for each kind of argument.
        "proc f(k: i64) -> i64 { let a = run(shout, k); run(double, a) + run(proc(x: i64) => shout(shout(x) + k), 2) }",
        "proc f(k: i64) -> i64 { run(fn(x: i64) => x + k, 2) }",
        "proc f(g: proc(x: i64) -> i64) -> i64 { run(g, 1) + run(proc(x: i64) => { let y = g(x); g(y) }, 2) }",
        "proc f(ref s: Str) -> Unit { visit(Str, s, proc(i: i64, ref x: Str) => { io.print_i64(i); io.print_str(x) }) }",
        "proc f(n: i64) -> Unit { visit(i64, n, proc(i: i64, x: i64) => io.print_i64(i + x)) }",
        "proc f(k: proc(g: proc(x: i64) -> i64) -> i64) -> i64 { k(shout) + k(proc(x: i64) => run(shout, x)) }",
        "proc f(n: i64) -> i64 { let g: proc(x: i64) -> i64 = proc(x: i64) => shout(x + n); let h = g; h(1) + g(2) }",
        // A callback inside a loop, and a loop inside a callback.
        "proc f(g: proc(x: i64) -> Unit) -> i64 {
           loop (i: i64 = 0) -> i64 { if i < 3 { g(i); continue(i + 1) } else { break(i) } } }",
        "proc f() -> i64 { run(proc(x: i64) => loop (i: i64 = 0) -> i64 { if i < x { continue(i + 1) } else { break(i) } }, 4) }",
        // The result may depend on the argument, and may be a proof or a function again.
        "proc f(g: proc(x: i64) -> proc(y: i64) -> i64) -> i64 { let h = g(1); h(2) }",
        "proc f(g: proc(x: i64) -> Eq(i64, x, x)) -> i64 { let h = g(3); 1 }",
        "proc f(g: proc(n: i64) -> Even) -> i64 { match g(1) { even(n, ok) => n } }",
        // A type that computes to a proc type is one.
        "fn Handler(T: Own) -> Type { proc(x: T) -> Unit }
         proc f(ghost T: Own, h: Handler(T), x: T) -> Unit { let g: proc(x: T) -> Unit = h; g(x) }",
    ]);
}

/// A function with effects does not get into types, proofs, ghost code or a `fn`, and a call
/// of one stands where a proc call may stand.
#[test]
fn effects_stay_in_procs() {
    all_rejected(&[
        // The words for it, seen by the parser.
        ("fn f(g: proc(x: i64) -> i64) -> i64 { g(1) }", "E1010"),
        ("proc f(g: proc(x: i64) -> i64) -> i64 { ghost let y = g(1); 0 }", "E1010"),
        ("proc f(g: proc(x: i64) -> i64) -> i64 { apply(fn(x: i64) => g(x), 1) }", "E1010"),
        ("proc f() -> i64 { apply(fn(x: i64) => shout(x), 1) }", "E1010"),
        // Under another name.
        ("fn f(g: proc(x: i64) -> i64) -> i64 { let h = g; h(1) }", "E1010"),
        ("fn f(g: proc(x: i64) -> i64) -> i64 { let h = g; 0 }", "E2014"),
        ("fn f() -> i64 { let g: proc(x: i64) -> i64 = fn(x: i64) => x; 0 }", "E2014"),
        ("proc f(g: proc(x: i64) -> i64) -> i64 { let h = { let k = g; k }; ghost let y = h(1); 0 }", "E2013"),
        ("fn f(g: proc(x: i64) -> i64) -> i64 { let h = { let k = g; k }; h(1) }", "E2014"),
        ("proc f(g: proc(x: i64) -> i64) -> i64 { ghost let h = g; 0 }", "E2013"),
        ("proc f(ghost g: proc(x: i64) -> i64) -> i64 { let h = g; 0 }", "E2012"),
        ("proc f(ghost g: proc(x: i64) -> i64) -> i64 { ghost let h = g; 0 }", "E2013"),
        // A proof that a callback promises is not one in ghost code.
        ("proc f(g: proc(x: i64) -> Eq(Bool, true, false)) -> i64 { let h = { let k = g; k }; ghost let no: Eq(Bool, true, false) = h(1); 0 }", "E2013"),
        ("proc f(g: proc(x: i64) -> i64, ghost h: Eq(i64, 1, 1)) -> Eq(proc(x: i64) -> i64, g, g) { refl(proc(x: i64) -> i64, g) }", "E2013"),
        // A proc for a pure parameter: neither by name nor in a lambda.
        ("proc f() -> i64 { apply(shout, 1) }", "E2015"),
        ("proc f() -> i64 { apply(proc(x: i64) => shout(x), 1) }", "E2015"),
        ("proc f(g: proc(x: i64) -> i64) -> i64 { apply(g, 1) }", "E2002"),
        ("proc f(g: proc(x: i64) -> i64) -> i64 { apply(proc(x: i64) => g(x), 1) }", "E2015"),
        ("fn f() -> i64 { let g = shout; 0 }", "E1008"),
        ("fn f() -> i64 { apply(shout, 1) }", "E2014"),
        // Two calls are two results.
        ("proc f(g: proc(x: i64) -> i64) -> i64 { let a = g(1); let b = g(1); ghost let h: Eq(i64, a, b) = refl(i64, a); 0 }", "E2002"),
        ("proc f(g: proc(x: i64) -> i64) -> i64 { let h: proc(x: i64) -> i64 = proc(x: i64) => 3; let a = h(1); ghost let e: Eq(i64, a, 3) = refl(i64, 3); 0 }", "E2002"),
        // Some of the arguments.
        ("proc f(g: proc(x: i64, y: i64) -> i64) -> i64 { let h = g(1); 0 }", "E2015"),
        // A jump out of a callback.
        ("proc f() -> i64 { loop (i: i64 = 0) -> i64 { let a = run(proc(x: i64) => break(1), 1); continue(i) } }", "E1013"),
        // A proc lambda whose type nobody says.
        ("proc f() -> i64 { let g = proc(x: i64) => shout(x); g(1) }", "E1016"),
        // The name `proc` is not one.
        ("fn f(x: proc) -> i64 { 0 }", "E0100"),
        ("fn f(x: proc(i64)) -> i64 { 0 }", "E0100"),
        ("proc f(g: proc() -> i64) -> i64 { 0 }", "E0100"),
    ]);
}

/// A `fn` ends, whatever it is given.
#[test]
fn no_endless_fn_through_a_function() {
    all_rejected(&[
        // Itself, as a value: no argument is shown to get smaller.
        ("fn bad(x: i64) -> i64 { apply(bad, x) }", "E2011"),
        ("fn bad(x: i64) -> i64 decreases x { apply(bad, x) }", "E2036"),
        ("fn bad(x: i64) -> i64 { apply(fn(y: i64) => bad(y), x) }", "E2011"),
        ("fn bad(x: i64) -> i64 decreases x { apply(fn(y: i64) => bad(y), x) }", "E2037"),
        ("fn bad(x: i64) -> Eq(Bool, true, false) decreases x { give(i64, Eq(Bool, true, false), fn(y: i64) => bad(y), x) }", "E2037"),
        // Self application needs a type that contains its own functions.
        ("type D { d(f: (x: D) -> i64) }", "E2010"),
        ("type D : Own { d(f: (ref x: D) -> i64) }", "E2010"),
        ("type D : Own { d(ghost f: (x: D) -> proc(y: i64) -> Unit) }", "E2010"),
        ("proc run2(ghost T: Own, f: proc(x: T) -> i64, x: T) -> i64 { f(x) } type D { d(f: proc(x: D) -> i64) }", "E2010"),
    ]);
}

#[test]
fn ownership_through_functions() {
    all_rejected(&[
        // Captures: the function may be called twice, or never.
        ("fn f(s: Str) -> Unit { give(i64, Unit, fn(x: i64) => Str.drop(s), 1) }", "E2509"),
        ("fn f(ref s: Str) -> i64 { apply(fn(x: i64) => match Str.drop(s) { unit => x }, 1) }", "E2509"),
        // Borrowing is for the time of a call.
        ("type K { k(f: (x: i64) -> i64) } fn f(ref s: Str) -> K { K.k(fn(x: i64) => Str.len(s)) }", "E2509"),
        ("fn f(s: Str) -> i64 { let g = fn(x: i64) => Str.len(s); match Str.drop(s) { unit => g(1) } }", "E2520"),
        ("proc f(s: Str) -> i64 { let a = run(proc(x: i64) => { Str.drop(s); x }, 1); a }", "E2509"),
        ("proc f(ref s: Str) -> i64 { let g = if true { proc(x: i64) => Str.len(s) } else { proc(x: i64) => x }; run(g, 1) }", "E2509"),
        // A parameter that is borrowed given a function that takes, and the other way round.
        ("fn f(ref s: Str) -> i64 { look(Str, fn(x: Str) => match Str.drop(x) { unit => 1 }, s) }", "E2023"),
        ("fn f(ref s: Str) -> i64 { look(Str, fn(x: i64) => 1, s) }", "E2002"),
        ("fn f(s: Str) -> i64 { give(Str, i64, Str.len, s) }", "E2002"),
        ("fn f(s: Str) -> i64 { give(Str, i64, fn(ref x: Str) => 1, s) }", "E2023"),
        ("proc f(s: Str) -> Unit { give(Str, Unit, io.print_str, s) }", "E2015"),
        // The body of a lambda owns what it is given.
        ("fn f(s: Str) -> i64 { give(Str, i64, fn(x: Str) => 1, s) }", "E2503"),
        ("fn f(ref s: Str) -> i64 { look(Str, fn(ref x: Str) => match Str.drop(x) { unit => 1 }, s) }", "E2505"),
        // A call of a parameter takes or borrows what its type says.
        ("fn f(g: (x: Str) -> i64, s: Str) -> i64 { g(s) + g(s) }", "E2502"),
        ("fn f(g: (ref x: Str) -> i64, s: Str) -> i64 { g(s) }", "E2503"),
        ("fn f(g: (x: Str) -> i64, ref s: Str) -> i64 { g(s) }", "E2505"),
        ("fn f(g: (ref x: Str, y: Str) -> i64, s: Str) -> i64 { g(s, s) }", "E2507"),
        ("fn f(g: (x: Str, y: i64) -> i64, s: Str) -> i64 { let h = g(s); 1 }", "E2509"),
        ("fn f(g: (ref x: Str) -> i64) -> i64 { g(Str.clone(\"abc\")) }", "E2506"),
    ]);
}

/// Changes to elaborated declarations that would let an effect or a lie in.
#[test]
fn the_second_checker_checks_effects_itself() {
    let last = |src: &str| {
        let (mut decls, _, mut rc) = elaborate(&format!("{HOFS}{src}")).unwrap_or_else(|(_, d)| panic!("{src}\n{d}"));
        let last = decls.pop().expect("a declaration");
        decls.iter().for_each(|d| rc.add(d).unwrap());
        rc.clone().add(&last).unwrap_or_else(|e| panic!("before the change: {e:?}"));
        let Decl::Fn(f) = last else { panic!("not a function") };
        (f, rc)
    };
    let code = |rc: &mut Rechecker, f: vow_core::FnDecl| rc.add(&Decl::Fn(f)).expect_err("accepted")[0].code;

    // The proc says it is a fn.
    for body in ["g(1)", "run(g, 1)", "{ let h = g; 0 }", "run(proc(x: i64) => x, 1)"] {
        let (mut f, mut rc) = last(&format!("proc f(g: proc(x: i64) -> i64) -> i64 {{ {body} }}"));
        f.kind = vow_core::FnKind::Total;
        assert_eq!(code(&mut rc, f), "E2614", "{body}");
    }
    // The let of a call says it is ghost.
    let (mut f, mut rc) = last("proc f(g: proc(x: i64) -> i64) -> i64 { let a = g(1); 0 }");
    let Term::Let { mult, .. } = Rc::make_mut(&mut f.body) else { panic!() };
    *mult = Mult::Ghost;
    assert_eq!(code(&mut rc, f), "E2613");
    // A call inside a larger term.
    let (mut f, mut rc) = last("proc f(g: proc(x: i64) -> i64) -> i64 { let a = g(1); double(a) }");
    let Term::Let { val, body, .. } = Rc::make_mut(&mut f.body) else { panic!() };
    let call = parse_shifted(val);
    let Term::App { arg, .. } = Rc::make_mut(body) else { panic!() };
    *arg = call;
    assert_eq!(code(&mut rc, f), "E2615");
    // Two calls said to be equal.
    let (mut f, mut rc) =
        last("proc f(g: proc(x: i64) -> i64) -> i64 { let a = g(1); let b = g(1); ghost let h: Eq(i64, b, b) = refl(i64, b); 0 }");
    let Term::Let { body, .. } = Rc::make_mut(&mut f.body) else { panic!() };
    let Term::Let { body, .. } = Rc::make_mut(body) else { panic!() };
    let Term::Let { ty: Some(ty), .. } = Rc::make_mut(body) else { panic!() };
    let Term::Eq { lhs, .. } = Rc::make_mut(ty) else { panic!() };
    *lhs = Rc::new(Term::Var { idx: 1, span: Span::NONE });
    assert_eq!(code(&mut rc, f), "E2602");
    // The body of a pure lambda calls a proc.
    let (mut f, mut rc) = last("proc f() -> i64 { let a = shout(1); apply(fn(x: i64) => double(x), 1) }");
    fn change(t: &mut Term) {
        match t {
            Term::Global { name, .. } if &**name == "double" => *name = "shout".into(),
            Term::App { fun, arg, .. } => {
                change(Rc::make_mut(fun));
                change(Rc::make_mut(arg));
            }
            Term::Let { body, .. } | Term::Lam { body, .. } => change(Rc::make_mut(body)),
            _ => {}
        }
    }
    change(Rc::make_mut(&mut f.body));
    assert_eq!(code(&mut rc, f), "E2615");
}

/// `x` clipped at zero is an index of `P` that only the lemma `clip_ok` shows to be a `Nat`.
const COMPUTED: &str = "
type Nat { nat(v: i64, ghost lo: Eq(Bool, 0 <= v, true)) }
type P(n: Nat) { p(x: i64) }
fn raise(a: i64, b: i64, ghost h: Eq(Bool, a <= b, true), ghost g: Eq(Bool, 0 <= a, true)) -> Nat { Nat.nat(b, auto) }
fn wrap(n: Nat) -> P(n) { P.p(n, match n { nat(v, lo) => v }) }
fn clip(x: i64) -> i64 { if x < 0 { 0 } else { x } }
fn clip_ok(x: i64) -> Eq(Bool, 0 <= clip(x), true) {
  match x < 0 as b with h returns Eq(Bool, 0 <= (if b { 0 } else { x }), true) { true => auto, false => auto }
}
";

/// The type `P(raise(..))` computes to `P(Nat.nat(clip(x), auto))`, where the `auto` stands
/// outside `raise`, the only place where it was proved.
#[test]
fn a_type_that_was_computed_is_not_proved_again() {
    let clipped = "wrap(raise(clip(x), clip(x), auto, clip_ok(x)))";
    let in_match = format!("{COMPUTED}fn f(x: i64) -> i64 {{ match {clipped} {{ p(y) => y }} }}");
    let in_let = format!("{COMPUTED}fn f(x: i64) -> i64 {{ let q = {clipped}; match q {{ p(y) => y }} }}");
    let in_motive = format!(
        "{COMPUTED}fn f(b: Bool, x: i64) -> i64 {{
           let q: P(raise(clip(x), clip(x), auto, clip_ok(x))) = match b {{ true => {clipped}, false => {clipped} }};
           match q {{ p(y) => y }} }}"
    );
    both(&in_match);
    both(&in_let);
    both(&in_motive);

    // The recorded type is still compared with the one the second checker finds: here it
    // says that the index is `x` itself.
    fn index_is(t: &mut TermRef, v: u32) {
        let Term::App { arg, .. } = Rc::make_mut(t) else { panic!("not applied") };
        let Term::App { fun, .. } = Rc::make_mut(arg) else { panic!("not applied") };
        let Term::App { arg, .. } = Rc::make_mut(fun) else { panic!("not applied") };
        *arg = Rc::new(Term::Var { idx: v, span: Span::NONE });
    }
    recheck_rejects(&in_match, "E2634", |b| {
        let Term::Match { scrut_ty: Some(t), .. } = b else { panic!() };
        index_is(t, 0);
    });
    recheck_rejects(&in_let, "E2631", |b| {
        let Term::Let { ty: Some(t), .. } = b else { panic!() };
        index_is(t, 0);
    });
    recheck_rejects(&in_motive, "E2631", |b| {
        let Term::Let { val, .. } = b else { panic!() };
        let Term::Match { motive: Some(m), .. } = Rc::make_mut(val) else { panic!() };
        index_is(&mut m.body, 1);
    });
    // Nor may the let say that a value whose type is linear can be copied.
    let owned = "type Q(n: Nat) : Own { q(s: Str) } fn mk(n: Nat) -> Q(n) { Q.q(n, \"a\") } fn end(ghost n: Nat, x: Q(n)) -> Unit { match x { q(s) => Str.drop(s) } }";
    let linear = format!(
        "{COMPUTED}{owned} fn f(x: i64) -> Unit {{ let q = mk(raise(clip(x), clip(x), auto, clip_ok(x))); end(raise(clip(x), clip(x), auto, clip_ok(x)), q) }}"
    );
    recheck_rejects(&linear, "E2618", |b| {
        let Term::Let { mult, .. } = b else { panic!() };
        *mult = Mult::Many;
    });
}

/// The type of each version of a value mentions the version before it. Written out in full
/// it would double with every step; the kernel names the versions instead.
#[test]
fn the_type_of_the_last_of_many_versions_is_small() {
    let steps: String = (0..40).map(|_| "let q = step(if b { false } else { true }, q); ").collect();
    let source = |end: &str| {
        format!(
            "type T {{ t(a: i64, b: i64) }}
             fn step(b: Bool, x: T) -> T {{ if b {{ T.t(x.b, x.a + x.b) }} else {{ x }} }}
             type Of(x: T) {{ of(n: i64) }}
             fn see(x: T) -> Of(x) {{ Of.of(x, x.a) }}
             fn less(ghost a: i64, ghost b: i64, ghost h: Eq(Bool, a < b, true)) -> i64 {{ 1 }}
             fn f(b: Bool, q: T) -> i64 {{ {steps} {end} }}"
        )
    };
    let decls = both(&source("match see(q) { of(n) => n }"));
    let size = format!("{:?}", decls.last()).len();
    assert!(size < 200_000, "{size}");
    // The solver takes the versions as unknowns with a name too.
    both(&source("let n = q.a; if 0 < n with some { less(n - 1, q.a, auto) } else { 0 }"));
    let end = "let n = q.a; if 0 < n with some { less(1, q.a, auto) } else { 0 }";
    let (code, text) = elaborate(&source(end)).err().expect("it is not true");
    assert_eq!(code, "E2035", "{text}");
    assert!(text.contains("fact: some:") && text.len() < 2_000, "{text}");
}

/// A measure with a value of many cases in it: computing the value in full gives the solver more
/// conditions than it takes, so both checkers first ask it with the call left as it is.
#[test]
fn a_measure_that_mentions_a_computed_value() {
    let cases =
        "if i < 1 { -1 } else { if i < 2 { 1 } else { if i < 3 { 2 } else { if i < 4 { 3 } else { if i < 5 { 4 } else { -2 } } } } }";
    both(&format!(
        "fn step(i: i64) -> i64 {{ {cases} }}
fn walk(n: i64, i: i64, ghost lo: Eq(Bool, 0 <= i, true)) -> i64 decreases n - i {{
  if i < n {{
    let k = step(i);
    if 0 < k && k <= n - i {{ walk(n, i + k, auto) }} else {{ i }}
  }} else {{ n }}
}}"
    ));
}
