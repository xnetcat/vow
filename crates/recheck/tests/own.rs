//! Ownership in the second checker, rule by rule (docs/LANGUAGE.md 7.2 to 7.4, docs/THREADS.md 1 and 2).
//! Each program is refused with the code of the rule it breaks, or accepted; and the first checker,
//! `vow-linear`, says the same.

mod common;

use common::{read, repo};
use vow_core::Diag;
use vow_kernel::Env;
use vow_recheck::Rechecker;
use vow_syntax::{parse_file, Globals, ParseOptions};

/// The library with vectors, stored functions and channels, for both checkers.
#[derive(Clone)]
struct Base {
    globals: Globals,
    env: Env,
    second: Rechecker,
}

fn base() -> Base {
    let mut b = Base { globals: Globals::with_builtins(), env: Env::new().with_ownership_aside(), second: Rechecker::new() };
    for (i, name) in ["builtins", "std", "eq", "vec", "fun", "chan"].iter().enumerate() {
        let src = read(&repo().join(format!("std/{name}.vow")));
        let decls = parse_file(&mut b.globals, i as u32, &src, &ParseOptions { allow_builtin: true, visible: None }).expect("parses");
        for d in &decls {
            let e = b.env.check_decl(d).unwrap_or_else(|e| panic!("{name}: {e:?}"));
            assert_eq!(b.env.take_ownership(), [], "{name}");
            b.second.add(&e).unwrap_or_else(|e| panic!("{name}: `{}`: {e:?}", d.name()));
        }
    }
    b
}

/// What the first ownership checker says of `src`, and what the second does. Everything else has to be right.
fn verdicts(b: &Base, src: &str) -> (Vec<Diag>, Vec<Diag>) {
    let mut b = b.clone();
    let decls = parse_file(&mut b.globals, 9, src, &ParseOptions { allow_builtin: false, visible: None });
    let (mut first, mut second) = (Vec::new(), Vec::new());
    for d in &decls.unwrap_or_else(|e| panic!("{e:?}\n{src}")) {
        let e = b.env.check_decl(d).unwrap_or_else(|e| panic!("{e:?}\n{src}"));
        first.extend(b.env.take_ownership());
        if let Err(e) = b.second.add(&e) {
            second.extend(e);
            // What follows may call it.
            let _ = b.second.assume(&e_of(&b.env, d.name()));
        }
    }
    (first, second)
}

fn e_of(env: &Env, name: &str) -> vow_core::Decl {
    env.decl(name).expect("declared").clone()
}

/// Programs, each with the code of the rule that the second checker refuses it with, or `ok`.
fn all(cases: &[(&str, &str)]) {
    let bad = vow_kernel::with_big_stack(|| {
        let b = base();
        let mut bad = Vec::new();
        for (want, src) in cases {
            let (first, second) = verdicts(&b, src);
            let got = second.first().map_or("ok", |d| d.code);
            let said = first.first().map_or("ok", |d| d.code);
            if got != *want || (said == "ok") != (*want == "ok") {
                let why = second.first().map_or("", |d| &d.message);
                bad.push(format!("wanted {want}; the second says {got} ({why}), the first {said}\n{src}"));
            }
        }
        bad
    });
    assert!(bad.is_empty(), "{} of {}:\n\n{}", bad.len(), cases.len(), bad.join("\n\n"));
}

#[test]
fn a_variable_is_consumed_once_on_every_path() {
    all(&[
        ("ok", "fn f(s: Str) -> Str { s }"),
        ("ok", "fn f(s: Str) -> Unit { Str.drop(s) }"),
        ("ok", "fn f(s: Str) -> Str { let t = s; t }"),
        ("ok", "fn f(s: Str) -> i64 { let n = Str.len(s); Str.drop(s); n }"),
        ("ok", "fn f(b: Bool, s: Str) -> Unit { if b { Str.drop(s) } else { Str.drop(s) } }"),
        ("ok", "fn f(b: Bool, s: Str, t: Str) -> Str { if b { Str.drop(s); t } else { Str.drop(t); s } }"),
        ("ok", "fn f(ghost s: Str, x: Str) -> Str { x }"),
        ("E4101", "fn f(s: Str) -> i64 { 0 }"),
        ("E4101", "fn f(s: Str) -> i64 { Str.len(s) }"),
        ("E4101", "fn f(n: i64) -> i64 { let s = Str.from_i64(n); n }"),
        ("E4101", "fn f(n: i64) -> i64 { Str.from_i64(n); n }"),
        ("E4101", "fn f(ghost n: i64, s: Str, ghost h: Eq(Str, s, s)) -> Eq(Str, s, s) { refl(Str, s) }"),
        ("E4102", "fn f(b: Bool, s: Str) -> Unit { if b { Str.drop(s) } else { Unit.unit } }"),
        ("E4102", "fn f(b: Bool, s: Str) -> Unit { if b { Unit.unit } else { Str.drop(s) } }"),
        ("E4102", "fn f(b: Bool, s: Str, t: Str) -> Str { if b { s } else { t } }"),
        ("E4102", "fn f(b: Bool, s: Str) -> Str { let u = if b { Str.drop(s) } else { Unit.unit }; \"\" }"),
        ("E4100", "fn f(s: Str) -> Unit { Str.drop(s); Str.drop(s) }"),
        ("E4100", "fn f(s: Str) -> Str { Str.concat(s, s) }"),
        ("E4100", "fn f(s: Str) -> i64 { Str.drop(s); Str.len(s) }"),
        ("E4100", "fn f(s: Str) -> Str { let t = s; Str.drop(s); t }"),
        ("E4100", "fn f(b: Bool, s: Str) -> i64 { if b { Str.drop(s) } else { Str.drop(s) }; Str.len(s) }"),
        ("E4100", "fn f(b: Bool, s: Str) -> i64 { Str.drop(s); if b { Str.len(s) } else { 0 } }"),
        // A proof and a type may mention it at any time.
        ("ok", "fn f(s: Str) -> Unit { Str.drop(s); ghost let h = refl(Str, s); Unit.unit }"),
        ("ok", "fn g(ghost s: Str) -> i64 { 1 } fn f(s: Str) -> i64 { Str.drop(s); g(s) }"),
    ]);
}

#[test]
fn a_borrowed_variable_is_not_consumed() {
    all(&[
        ("ok", "fn f(ref s: Str) -> i64 { Str.len(s) + Str.len(s) }"),
        ("ok", "fn f(ref s: Str) -> i64 { 0 }"),
        ("ok", "fn g(ref a: Str, ref b: Str) -> i64 { Str.len(a) } fn f(s: Str) -> i64 { let n = g(s, s); Str.drop(s); n }"),
        ("E4103", "fn f(ref s: Str) -> Str { s }"),
        ("E4103", "fn f(ref s: Str) -> Unit { Str.drop(s) }"),
        ("E4103", "fn f(ref s: Str) -> i64 { let t = s; 0 }"),
        ("E4103", "type B : Own { b(s: Str) } fn f(ref s: Str) -> B { B.b(s) }"),
        ("E4103", "fn f(b: Bool, ref s: Str) -> Str { if b { s } else { \"\" } }"),
    ]);
}

#[test]
fn a_call_does_not_consume_what_it_borrows() {
    let g = "fn g(ref a: Str, b: Str) -> i64 { let n = Str.len(a); Str.drop(b); n } \
             fn h(b: Str, ref a: Str) -> i64 { g(a, b) } \
             fn drop_n(b: Str) -> i64 { Str.drop(b); 0 } fn two(ref a: Str, n: i64) -> i64 { n }";
    let with = |f: &str| format!("{g} {f}");
    let cases = [
        ("ok", with("fn f(s: Str, t: Str) -> i64 { let n = g(s, t); Str.drop(s); n }")),
        ("E4105", with("fn f(s: Str) -> i64 { g(s, s) }")),
        // The consumption comes first here, and it is no better.
        ("E4100", with("fn f(s: Str) -> i64 { h(s, s) }")),
        ("E4105", with("fn f(s: Str) -> i64 { two(s, drop_n(s)) }")),
        ("E4104", with("fn f(s: Str) -> i64 { Str.drop(s); Str.len(Str.from_i64(3)) }")),
        ("ok", with("fn f(b: Bool) -> i64 { Str.len(if b { \"one\" } else { \"three\" }) }")),
        ("E4104", with("fn f(b: Bool, s: Str) -> i64 { Str.len(if b { Str.drop(s); \"one\" } else { s }) }")),
        ("ok", with("fn f(b: Bool, s: Str) -> i64 { Str.len(if b { Str.drop(s); \"one\" } else { Str.drop(s); \"two\" }) }")),
    ];
    all(&cases.iter().map(|(c, s)| (*c, s.as_str())).collect::<Vec<_>>());
}

#[test]
fn matches_take_apart_or_borrow() {
    let t = "import \"std/vec.vow\"; type P : Own { p(a: Str, b: Str, n: i64) } type Q : Own { q(x: P, y: P) } type O : Own { none, some(s: Str) } \
             fn free(x: P) -> Unit { let p(a, b, n) = x; Str.drop(a); Str.drop(b) }";
    let with = |f: &str| format!("{t} {f}");
    let cases = [
        ("ok", with("fn f(x: P) -> i64 { match x { p(a, b, n) => { Str.drop(a); Str.drop(b); n } } }")),
        ("E4101", with("fn f(x: P) -> i64 { match x { p(a, b, n) => { Str.drop(a); n } } }")),
        ("E4100", with("fn f(x: P) -> i64 { match x { p(a, b, n) => { Str.drop(a); Str.drop(b); free(x); n } } }")),
        ("ok", with("fn f(x: P) -> i64 { let n = Str.len(x.a) + x.n; free(x); n }")),
        ("E4101", with("fn f(x: P) -> i64 { Str.len(x.a) }")),
        ("E4103", with("fn f(ref x: P) -> Str { match x { p(a, b, n) => a } }")),
        ("ok", with("fn f(ref x: P) -> i64 { match x { p(a, b, n) => Str.len(a) + n } }")),
        ("E4100", with("fn f(x: P) -> i64 { free(x); x.n }")),
        // Parts are used only while what they are parts of is there.
        ("ok", with("fn f(q: Q) -> i64 { match q { q(x, y) => { let n = x.n; free(x); free(y); n } } }")),
        ("ok", with("fn g(ref a: Str, ref b: Str) -> i64 { Str.len(a) } fn f(ref z: Q) -> i64 { match z.x { p(a, b, n) => g(a, b) + n } }")),
        ("ok", with("fn end(z: Q) -> Unit { let q(x, y) = z; free(x); free(y) } fn f(z: Q) -> i64 { let n = match z.x { p(a, b, n) => Str.len(a) }; end(z); n }")),
        ("ok", with("fn end(z: Q) -> Unit { let q(x, y) = z; free(x); free(y) } fn f(z: Q) -> i64 { match z.x { p(a, b, n) => { let k = Str.len(a); end(z); k } } }")),
        ("E4100", with("fn end(z: Q) -> Unit { let q(x, y) = z; free(x); free(y) } fn f(z: Q) -> i64 { match z.x { p(a, b, n) => { end(z); Str.len(a) } } }")),
        ("ok", with("fn end(z: Q) -> Unit { let q(x, y) = z; free(x); free(y) } fn f(z: Q) -> i64 { match z.x { p(a, b, n) => { end(z); n } } }")),
        ("E4102", with("fn f(o: O) -> i64 { match o { none => 0, some(s) => { Str.drop(s); 1 } } } fn g(b: Bool, o: O) -> i64 { match b { true => f(o), false => 1 } }")),
        ("E4101", with("fn f(o: O) -> i64 { match o { none => 0, some(s) => 1 } }")),
        // Elements.
        ("ok", with("fn f(v: vec.Vec(P), ghost h: 0 < vec.len(v)) -> vec.Vec(P) { let n = v[0].n; vec.push(v, P.p(\"\", \"\", n)) }")),
        ("ok", with("fn f(ref v: vec.Vec(P)) -> i64 where 0 < vec.len(v) { Str.len(v[0].a) }")),
        ("E4105", with("fn g(ref a: Str, v: vec.Vec(P)) -> vec.Vec(P) { v } fn f(v: vec.Vec(P)) -> vec.Vec(P) where 0 < vec.len(v) { g(v[0].a, v) }")),
    ];
    all(&cases.iter().map(|(c, s)| (*c, s.as_str())).collect::<Vec<_>>());
}

#[test]
fn a_loop_keeps_what_is_outside() {
    all(&[
        ("ok", "proc f(s: Str) -> i64 { let n = loop (i: i64 = 0, n: i64 = 0) -> i64 { if i < 3 { continue(i + 1, n + Str.len(s)) } else { break(n) } }; Str.drop(s); n }"),
        ("ok", "proc f(s: Str) -> Str { loop (i: i64 = 0, t: Str = s) -> Str { if i < 3 { continue(i + 1, Str.push(t, 'a')) } else { break(t) } } }"),
        ("E4106", "proc f(s: Str) -> i64 { loop (i: i64 = 0) -> i64 { Str.drop(s); break(i) } }"),
        ("E4106", "proc f(s: Str) -> i64 { loop (i: i64 = 0) -> i64 { if i < 3 { Str.drop(s); continue(i + 1) } else { Str.drop(s); break(0) } } }"),
        // Where the ways out differ, that is said first.
        ("E4102", "proc f(s: Str) -> i64 { loop (i: i64 = 0) -> i64 { if i < 3 { continue(i + 1) } else { Str.drop(s); break(0) } } }"),
        ("E4102", "proc f(s: Str) -> i64 { loop (i: i64 = 0, t: Str = s) -> i64 { if i < 3 { continue(i + 1, t) } else { break(0) } } }"),
        ("E4100", "proc f(s: Str) -> i64 { loop (i: i64 = 0, t: Str = s) -> i64 { if i < 3 { Str.drop(t); continue(i + 1, t) } else { Str.drop(t); break(0) } } }"),
        ("E4100", "proc f(s: Str) -> i64 { let n = loop (i: i64 = 0, t: Str = s) -> i64 { if i < 3 { continue(i + 1, t) } else { Str.drop(t); break(0) } }; Str.drop(s); n }"),
        ("E4100", "proc f(s: Str) -> i64 { loop (i: i64 = 0, t: Str = s) -> i64 { if i < Str.len(s) { continue(i + 1, t) } else { Str.drop(t); break(0) } } }"),
        ("E4101", "proc f(s: Str) -> Unit { loop (i: i64 = 0) -> Unit { let t = Str.clone(s); if i < 3 { continue(i + 1) } else { break(Unit.unit) } }; Str.drop(s) }"),
        ("E4103", "proc f(ref s: Str) -> Str { loop (i: i64 = 0, t: Str = s) -> Str { break(t) } }"),
        ("ok", "proc f(ref s: Str) -> i64 { loop (i: i64 = 0) -> i64 { if i < Str.len(s) { continue(i + 1) } else { break(i) } } }"),
    ]);
}

#[test]
fn functions_borrow_only_where_it_shows_for_how_long() {
    let g = "import \"std/fun.vow\"; fn twice(f: (x: i64) -> i64) -> i64 { f(1) + f(2) } proc run(f: proc(x: i64) -> i64) -> i64 { f(1) } \
             fn both(f: (x: i64) -> i64, s: Str) -> i64 { Str.drop(s); f(1) } type F { f(g: (x: i64) -> i64) } \
             fn drop_n(b: Str) -> i64 { Str.drop(b); 0 } fn nothing(e: Unit) -> Unit { e } \
             fn eats(f: (s: Str) -> i64) -> i64 { f(\"\") } fn own(ghost T: Own, x: T) -> T { x }";
    let with = |f: &str| format!("{g} {f}");
    let cases = [
        ("ok", with("fn f(s: Str) -> i64 { let n = twice(fn(x) => x + Str.len(s)); Str.drop(s); n }")),
        ("ok", with("fn f(ref s: Str) -> i64 { twice(fn(x) => x + Str.len(s)) }")),
        ("ok", with("proc f(s: Str) -> i64 { let n = run(proc(x) => x + Str.len(s)); Str.drop(s); n }")),
        ("E4107", with("fn f(s: Str) -> i64 { twice(fn(x) => x + drop_n(s)) }")),
        ("E4100", with("fn f(s: Str) -> i64 { Str.drop(s); twice(fn(x) => x + Str.len(s)) }")),
        ("E4105", with("fn f(s: Str) -> i64 { both(fn(x) => x + Str.len(s), s) }")),
        ("ok", with("fn f(s: Str, t: Str) -> i64 { let n = both(fn(x) => x + Str.len(s), t); Str.drop(s); n }")),
        ("ok", with("fn f(s: Str) -> i64 { let g = fn(x: i64) => x + Str.len(s); let n = g(1) + twice(g); Str.drop(s); n }")),
        ("ok", with("fn f(s: Str) -> i64 { let g = fn(x: i64) => x + Str.len(s); let h = g; let n = h(1); Str.drop(s); n }")),
        ("E4100", with("fn f(s: Str) -> i64 { let g = fn(x: i64) => x + Str.len(s); Str.drop(s); g(1) }")),
        ("E4100", with("fn f(s: Str) -> i64 { let g = fn(x: i64) => x + Str.len(s); let h = g; Str.drop(s); h(1) }")),
        ("E4100", with("fn f(s: Str) -> i64 { let g = fn(x: i64) => x + Str.len(s); Str.drop(s); twice(fn(x) => g(x)) }")),
        ("E4105", with("fn f(s: Str) -> i64 { let g = fn(x: i64) => x + Str.len(s); g(drop_n(s)) }")),
        ("E4107", with("fn f(ref s: Str) -> (x: i64) -> i64 { fn(x: i64) => x + Str.len(s) }")),
        ("E4107", with("fn f(ref s: Str) -> (x: i64) -> i64 { let g = fn(x: i64) => x + Str.len(s); g }")),
        ("E4107", with("fn f(ref s: Str) -> F { F.f(fn(x: i64) => x + Str.len(s)) }")),
        (
            "E4107",
            with("fn f(b: Bool, ref s: Str) -> i64 { let g = if b { fn(x: i64) => x + Str.len(s) } else { fn(x: i64) => x }; g(1) }"),
        ),
        ("E4107", with("fn f(ref s: Str) -> i64 { let g = own((x: i64) -> i64, fn(x: i64) => x + Str.len(s)); g(1) }")),
        (
            "E4107",
            with("proc f(ref s: Str) -> fun.Proc(i64, i64) { fun.new(Unit.unit, proc(ref e: Unit, a: i64) => a + Str.len(s), nothing) }"),
        ),
        // Its own parameters are its own.
        ("ok", with("fn f(n: i64) -> i64 { eats(fn(s) => { let k = Str.len(s); Str.drop(s); k + n }) }")),
        ("E4101", with("fn f(n: i64) -> i64 { eats(fn(s) => Str.len(s)) }")),
        ("E4100", with("fn f(n: i64) -> i64 { eats(fn(s) => { Str.drop(s); drop_n(s) }) }")),
        // One in another.
        ("ok", with("fn f(s: Str) -> i64 { let n = twice(fn(x) => twice(fn(y) => x + y + Str.len(s))); Str.drop(s); n }")),
        ("E4107", with("fn f(ref s: Str) -> i64 { twice(fn(x) => { let k = F.f(fn(y: i64) => y + Str.len(s)); x }) }")),
        // A parameter that is a function holds nothing that is known here.
        ("ok", with("fn f(g: (x: i64) -> i64, s: Str) -> i64 { let n = g(Str.len(s)); Str.drop(s); n }")),
        ("E4107", with("fn add(a: i64, ref s: Str) -> i64 { a } fn f(ref s: Str) -> i64 { let g = both(fn(x: i64) => Str.len(s)); 0 }")),
        // What it holds has no name: found by the changed programs of `crates/cli/tests/mutants.rs`.
        ("E4107", with("fn f(n: i64) -> i64 { let g = Str.concat(Str.from_i64(n)); n }")),
        ("E4107", with("fn f(n: i64) -> Str { { let k = n; Str.concat(Str.from_i64(k)) }(\"b\") }")),
        ("E4107", with("type P : Own { p(a: Str, n: i64) } fn f(n: i64) -> i64 { let g = P.p(Str.from_i64(n)); n }")),
    ];
    all(&cases.iter().map(|(c, s)| (*c, s.as_str())).collect::<Vec<_>>());
}

/// Rule 9 where the function that is called was computed, returned or read from a field, or where the
/// result of a call is a function. `vow check` accepted most of these before the second checker came.
#[test]
fn what_a_call_returns_keeps_nothing_and_borrows_nothing() {
    let g = "fn h(n: i64) -> (a: Str, ref b: Str) -> Str { Str.concat } fn len(n: i64) -> (ref s: Str) -> i64 { Str.len } \
             fn part(ghost A: Own, f: (x: Str) -> A, s: Str) -> A { f(s) } fn idt(ghost T: Type, x: T) -> T { x } fn id(ghost T: Own, x: T) -> T { x } \
             fn unused(n: i64) -> (ghost t: Str) -> i64 { fn(ghost t: Str) => n } \
             type Len { l(g: (ref s: Str) -> i64) } type Eat { e(g: (s: Str) -> i64) } type Add { a(g: (a: Str, n: i64) -> Str) } ";
    let with = |f: &str| format!("{g} {f}");
    let cases = [
        ("E4107", with("fn f(n: i64) -> i64 { let g = { let k = n; Str.concat }(Str.from_i64(n)); n }")),
        ("E4107", with("fn f(n: i64) -> i64 { let g = h(1)(Str.from_i64(n)); n }")),
        ("E4107", with("fn f(s: Str) -> i64 { let g = h(1)(s); 0 }")),
        ("E4107", with("fn f(s: Str) -> i64 { let g = part((ref b: Str) -> Str, Str.concat, s); 0 }")),
        ("ok", with("fn f(s: Str) -> Str { part(Str, fn(x: Str) => x, s) }")),
        // Who would free what is lent to a function that nobody can name?
        ("E4107", with("fn f(s: Str) -> i64 { let k = { let x = 1; Str.len }(s); Str.drop(s); k }")),
        ("E4107", with("fn f(s: Str) -> i64 { { let x = 1; Str.len }(s) }")),
        ("E4107", with("fn f(b: Bool, s: Str) -> i64 { (if b { Str.len } else { Str.len })(s) }")),
        ("E4107", with("fn f(ref s: Str) -> i64 { len(3)(s) }")),
        ("E4107", with("fn f(s: Str) -> Str { h(1)(s, \"b\") }")),
        ("E4107", with("fn f(x: Len, ref s: Str) -> i64 { match x { l(g) => g(s) } }")),
        ("E4107", with("fn f(x: Add, s: Str) -> i64 { match x { a(g) => { let k = g(s); 0 } } }")),
        ("ok", with("fn f(x: Eat, s: Str) -> i64 { match x { e(g) => g(s) } }")),
        ("E4101", with("fn f(x: Eat, s: Str) -> i64 { match x { e(g) => 0 } }")),
        ("ok", with("fn f(x: Add, s: Str) -> Str { match x { a(g) => g(s, 1) } }")),
        ("E4100", with("fn f(x: Eat, s: Str) -> i64 { match x { e(g) => g(s) + g(s) } }")),
        ("ok", with("fn f(n: i64) -> i64 { { let x = n; i64.add(n) }(1) }")),
        // What is ghost does not exist when it runs.
        ("ok", with("fn f(n: i64, s: Str) -> Str { let k = unused(n)(s); s }")),
        ("ok", with("fn f(n: i64, s: Str) -> Str { let k = { let x = n; unused(x) }(s); s }")),
        ("ok", with("fn f(n: i64, s: Str) -> Str { let k = (if n < 0 { unused(n) } else { unused(1) })(s); s }")),
        ("ok", with("axiom ax: (ghost s: Str) -> (n: i64) -> Eq(i64, n, n); fn f(n: i64, s: Str) -> Str { let k = ax(s, n); s }")),
        ("E4107", with("axiom ax: (s: Str) -> (n: i64) -> Eq(i64, n, n); fn f(n: i64, s: Str) -> i64 { let k = ax(s); n }")),
        // The type of what is called is written down; the proof in it does not follow from the types around it.
        (
            "ok",
            with("fn f(ref s: Str, i: i64, ghost lo: 0 <= i) -> i64 { if i < Str.len(s) { { let b = Str.byte(s, i, auto, auto); i64.add(b) }(1) } else { 0 } }"),
        ),
        // Evaluated once, when the function is made.
        ("ok", "fn f(s: Str) -> i64 { let g = i64.add({ let n = Str.len(s); Str.drop(s); n }); g(1) + g(2) }".into()),
        ("ok", with("fn f(s: Str) -> i64 { let g = id((x: i64) -> i64, fn(x: i64) => x); Str.drop(s); g(1) }")),
        // The limit of rules that see one declaration: `idt` gives back what it was given. Such a
        // program is not built (E3003, `crates/cli/tests/mutants.rs`).
        ("ok", with("fn f(s: Str) -> i64 { let g = idt((x: i64) -> i64, fn(x: i64) => x + Str.len(s)); Str.drop(s); g(1) }")),
    ];
    all(&cases.iter().map(|(c, s)| (*c, s.as_str())).collect::<Vec<_>>());
}

#[test]
fn threads_share_only_what_is_borrowed() {
    let g = "proc count(ref s: Str) -> i64 { Str.len(s) } proc done(s: Str) -> i64 { let n = Str.len(s); Str.drop(s); n } proc end(s: Str) -> Unit { Str.drop(s) } \
             proc run(f: proc(x: i64) -> i64) -> i64 { f(1) } proc start(f: proc(x: i64) -> i64) -> Unit { let n = f(1); Unit.unit } proc num(n: i64) -> i64 { n } ";
    let with = |f: &str| format!("{g} {f}");
    let cases = [
        ("ok", with("proc f(s: Str) -> i64 { par let a = count(s), b = count(s); Str.drop(s); a + b }")),
        ("ok", with("proc f(s: Str, t: Str) -> i64 { par let a = done(s), b = done(t); a + b }")),
        ("E4100", with("proc f(s: Str) -> i64 { par let a = done(s), b = done(s); a + b }")),
        ("E4105", with("proc f(s: Str) -> i64 { par let a = count(s), b = done(s); a + b }")),
        ("E4100", with("proc f(s: Str) -> i64 { par let a = done(s), b = count(s); a + b }")),
        // Read before anything starts.
        ("ok", with("proc f(s: Str) -> i64 { par let a = num(Str.len(s)), b = done(s); a + b }")),
        ("ok", with("proc f(s: Str) -> i64 { let a = count(s); let b = done(s); a + b }")),
        ("ok", with("proc f(s: Str) -> i64 { par let a = run(proc(x) => x + Str.len(s)), b = count(s); Str.drop(s); a + b }")),
        ("E4105", with("proc f(s: Str) -> i64 { par let a = run(proc(x) => x + Str.len(s)), b = done(s); a + b }")),
        (
            "E4105",
            with("proc f(s: Str) -> i64 { let g: proc(x: i64) -> i64 = proc(x) => x + Str.len(s); par let a = g(1), b = done(s); a + b }"),
        ),
        ("E4100", with("proc f(s: Str) -> i64 { par let a = count(s), b = count(s); end(s); Str.drop(s); a + b }")),
        ("E4101", with("proc f(s: Str) -> i64 { par let a = count(s), b = count(s); a + b }")),
        ("ok", with("proc f(s: Str) { spawn end(s); }")),
        ("E4100", with("proc f(s: Str) { spawn end(s); Str.drop(s) }")),
        ("E4108", with("proc f(s: Str) { spawn start(proc(x) => x + Str.len(s)); Str.drop(s) }")),
        ("E4108", with("proc f(s: Str) { let g: proc(x: i64) -> i64 = proc(x) => x + Str.len(s); spawn start(g); Str.drop(s) }")),
        ("ok", with("proc f(n: i64) { spawn start(proc(x) => x + n); }")),
        // Only what has a body runs beside something else.
        ("E2538", with("proc f(s: Str) { spawn Str.drop(s); }")),
        ("E2538", with("proc f(s: chan.Sender(Str)) { spawn chan.close(s); }")),
        ("E2538", with("proc f(n: i64) -> i64 { par let a = chan.new(i64, 1, auto), b = num(n); match a { ends(x, y) => { chan.close(x); chan.drop(y); b } } }")),
        ("E2538", with("proc f(n: i64) -> i64 { par let b = num(n), a = io.print_i64(n); b }")),
    ];
    all(&cases.iter().map(|(c, s)| (*c, s.as_str())).collect::<Vec<_>>());
}

#[test]
fn code_for_every_type_uses_each_value_once() {
    all(&[
        ("ok", "fn id(ghost T: Own, x: T) -> T { x } fn f(s: Str) -> Str { id(s) } fn g(n: i64) -> i64 { let m = id(n); m + m + n }"),
        ("E4100", "type Two(T: Own) : Own { two(a: T, b: T) } fn f(ghost T: Own, x: T) -> Two(T) { Two.two(x, x) }"),
        ("E4101", "fn f(ghost T: Own, x: T) -> Unit { Unit.unit }"),
        ("E4103", "fn f(ghost T: Own, ref x: T) -> T { x }"),
        ("ok", "type Box(T: Own) : Own { box(x: T) } fn f(b: Box(i64)) -> i64 { match b { box(x) => x + x } } fn g(b: Box(Str)) -> Str { match b { box(x) => x } }"),
        ("E4101", "type Box(T: Own) : Own { box(x: T) } fn g(b: Box(Str)) -> i64 { match b { box(x) => 1 } }"),
        ("E4101", "type Box(T: Own) : Own { box(x: T) } fn f(b: Box(i64)) -> i64 { 1 }"),
        ("ok", "fn see(ghost T: Own, ref x: T) -> i64 { 1 } fn f(n: i64) -> i64 { see(n) + see(n + 1) + n }"),
        ("ok", "fn each(ghost T: Own, ref x: T, f: (ref x: T) -> i64) -> i64 { f(x) + f(x) } fn f(n: i64) -> i64 { each(n, fn(ref x) => x + x) }"),
        ("E4103", "fn each(ghost T: Own, ref x: T, f: (ref x: T) -> i64) -> i64 { f(x) } fn f(ref s: Str) -> i64 { each(s, fn(ref x) => { Str.drop(x); 1 }) }"),
        ("E4100", "fn f(s: Str) -> Str { let t = Eq.elim(Str, s, s, fn(y: Str, e: Eq(Str, s, y)) => Str, refl(Str, s), s); Str.drop(s); t }"),
    ]);
}

#[test]
fn services_are_functions_like_others() {
    let g = "service Log { say(ref s: Str), keep(s: Str) } proc free(s: Str) { Str.drop(s) } \
             proc work(ref s: Str) needs Log { Log.say(s); Log.keep(Str.clone(s)) } ";
    let with = |f: &str| format!("{g} {f}");
    let cases = [
        ("ok", with("proc f(s: Str) { provide Log { say(x) => { let n = Str.len(x) + Str.len(s); }, keep(x) => Str.drop(x) } { work(s) }; Str.drop(s) }")),
        ("E4101", with("proc f(ref s: Str) { provide Log { say(x) => {}, keep(x) => {} } { work(s) } }")),
        ("E4107", with("proc f(s: Str) { provide Log { say(x) => Str.drop(s), keep(x) => Str.drop(x) } { work(\"\") } }")),
        ("E4103", with("proc f(ref s: Str) { provide Log { say(x) => Str.drop(x), keep(x) => Str.drop(x) } { work(s) } }")),
        ("E4100", with("proc f(s: Str) needs Log { Log.keep(s); Log.say(s) }")),
    ];
    all(&cases.iter().map(|(c, s)| (*c, s.as_str())).collect::<Vec<_>>());
}
