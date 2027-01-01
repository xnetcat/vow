//! Ownership in the second checker, rule by rule (docs/LANGUAGE.md 7.2 to 7.4, docs/THREADS.md 1 and 2).
//! Each program is refused with the code of the rule it breaks, or accepted; and the first checker,
//! `vow-linear`, says the same.

mod common;

use common::{read, repo, with_functions};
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
        ("ok", "fn f(ref s: Str) -> i64 { let t = s; 0 }"),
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
        ("E4102", with("fn f(b: Bool, s: Str) -> i64 { Str.len(if b { Str.drop(s); \"one\" } else { s }) }")),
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
        ("ok", "proc f(s: Str) -> i64 { loop (i: i64 = 0) -> i64 { Str.drop(s); break(i) } }"),
        ("E4106", "proc f(s: Str) -> i64 { loop (i: i64 = 0) -> i64 { if i < 3 { Str.drop(s); continue(i + 1) } else { Str.drop(s); break(0) } } }"),
        ("ok", "proc f(s: Str) -> i64 { loop (i: i64 = 0) -> i64 { if i < 3 { continue(i + 1) } else { Str.drop(s); break(0) } } }"),
        // Where the ways out differ, that is said first.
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
        // What is called is neither a declaration nor a variable, so nothing says how long a function given to it is there.
        ("E4107", with("fn f(ref s: Str) -> i64 { { let k = 1; twice }(fn(x: i64) => x + Str.len(s)) }")),
        ("E4107", with("fn f(s: Str) -> i64 { let n = { let k = 1; twice }(fn(x: i64) => x + Str.len(s)); Str.drop(s); n }")),
        ("E4107", with("fn f(b: Bool, ref s: Str) -> i64 { (if b { twice } else { twice })(fn(x: i64) => x + Str.len(s)) }")),
        ("E4107", with("fn f(ref s: Str) -> i64 { let g = fn(x: i64) => x + Str.len(s); { let k = 1; twice }(g) }")),
        ("E4107", with("fn at(n: i64, f: (x: i64) -> i64) -> i64 { f(n) } fn f(n: i64, ref s: Str) -> i64 { { let k = n; at(k) }(fn(x: i64) => x + Str.len(s)) }")),
        ("E4107", with("type T { t(g: (f: (x: i64) -> i64) -> i64) } fn f(t: T, ref s: Str) -> i64 { t.g(fn(x: i64) => x + Str.len(s)) }")),
        ("ok", with("fn f(n: i64) -> i64 { { let k = n; twice }(fn(x: i64) => x + n) }")),
        ("ok", with("fn f(ref s: Str) -> i64 { let t = { let k = 1; twice }; t(fn(x: i64) => x + Str.len(s)) }")),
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
        // `idt` gives back what it was given: nobody says so, but the type of its result has a function in it.
        ("E4107", with("fn f(s: Str) -> i64 { let g = idt((x: i64) -> i64, fn(x: i64) => x + Str.len(s)); Str.drop(s); g(1) }")),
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

/// Rule 9 where the function type is given for a type variable: the code that uses the result cannot see that it
/// is a function, so the place that gives the type is refused. Code that could not go wrong with a function takes one.
#[test]
fn a_type_that_is_given_hides_no_function() {
    let g = "fn len(s: Str) -> i64 { let n = Str.len(s); Str.drop(s); n } \
             fn twice(ghost T: Type, s: Str, f: (a: Str) -> T, h: (x: T) -> i64) -> i64 { let g = f(s); h(g) + h(g) } \
             fn copies(ghost T: Type, n: i64, f: (a: i64) -> T, h: (x: T) -> i64) -> i64 { let g = f(n); h(g) + h(g) } \
             fn lent(ghost T: Type, ref s: Str, f: (ref a: Str) -> T) -> T { f(s) } \
             type Maker(T: Type) { m(f: (a: Str) -> T, h: (x: T) -> i64) } type Some : Type(1) { e(ghost T: Type, f: (a: Str) -> T) } \
             type Runs(T: Type) { r(run: (s: Str, f: (a: Str) -> T) -> i64) } type Opt(T: Type) { no, yes(x: T) } type N { z, s(n: N) } \
             fn runs(ghost T: Type, h: (x: T) -> i64) -> Runs(T) { Runs.r(T, fn(s: Str, f: (a: Str) -> T) => { let g = f(s); h(g) + h(g) }) } \
             fn W(T: Type) -> Type { (a: Str) -> T } fn Op(c: Bool) -> Type { if c { (ref b: Str) -> Str } else { i64 } } \
             fn Fam(n: N) -> Type { match n { z => (ref b: Str) -> Str, s(m) => Fam(m) } } fn Pick(T: Type, n: N) -> Type { match n { z => T, s(m) => Pick(T, m) } } \
             fn Either(T: Type, c: Bool) -> Type { if c { (a: Str) -> T } else { i64 } } ";
    let with = |f: &str| format!("{g} {f}");
    let f = "(ref b: Str) -> Str";
    let h = "fn(g: (ref b: Str) -> Str) => len(g(\"x\"))";
    let cases = [
        ("E4107", with(&format!("fn f(s: Str) -> i64 {{ twice({f}, s, Str.concat, {h}) }}"))),
        ("E4107", with(&format!("fn f(s: Str) -> i64 {{ twice({f}, s, fn(a: Str) => fn(ref b: Str) => Str.concat(a, b), {h}) }}"))),
        // An alias, a part of the arguments, and a parameter that is generic itself.
        ("E4107", with(&format!("fn f(s: Str) -> i64 {{ let T: Type = {f}; twice(T, s, Str.concat, {h}) }}"))),
        ("E4107", with(&format!("fn f(s: Str) -> i64 {{ let t = twice({f}); t(s, Str.concat, {h}) }}"))),
        ("ok", with(&format!("fn f(s: Str, k: (ghost T: Type, s: Str, f: (a: Str) -> T) -> i64) -> i64 {{ k({f}, s, Str.concat) }}"))),
        ("E4107", with(&format!("fn f(s: Str, k: (ghost T: Type, s: Str, f: (a: Str) -> T) -> i64) -> i64 {{ k({f}, s, Str.concat) }} \
                                 fn t(ghost T: Type, s: Str, f: (a: Str) -> T) -> i64 {{ let g = f(s); 0 }} fn b(s: Str) -> i64 {{ f(s, t) }}"))),
        ("E4107", with(&format!("fn t(ghost T: Type, s: Str, f: W(T)) -> i64 {{ let g = f(s); 0 }} fn f(s: Str) -> i64 {{ t({f}, s, Str.concat) }}"))),
        ("ok", with(&format!("fn t(ghost T: Type, s: Str, f: W(T)) -> i64 {{ len(s) }} fn f(s: Str) -> i64 {{ t({f}, s, Str.concat) }}"))),
        ("E4107", with(&format!("fn t(ghost P: i64 -> Type, s: Str, f: (a: Str) -> P(1)) -> i64 {{ let g = f(s); 0 }} \
                                 fn f(s: Str) -> i64 {{ t(fn(n: i64) => {f}, s, Str.concat) }}"))),
        ("ok", with(&format!("fn t(ghost P: i64 -> Type, s: Str, f: (a: Str) -> P(1)) -> i64 {{ len(s) }} \
                              fn f(s: Str) -> i64 {{ t(fn(n: i64) => {f}, s, Str.concat) }}"))),
        ("E4107", with(&format!("fn f(ref s: Str) -> i64 {{ let g = lent({f}, s, fn(ref a: Str) => fn(ref b: Str) => Str.concat(Str.clone(a), b)); 0 }}"))),
        // In a value.
        ("ok", with(&format!("fn f(n: i64) -> Maker({f}) {{ Maker.m({f}, Str.concat, {h}) }}"))),
        ("E4107", with(&format!("fn t(ghost T: Type, s: Str, x: Maker(T)) -> i64 {{ match x {{ m(f, h) => {{ let g = f(s); h(g) + h(g) }} }} }} \
                                 fn f(s: Str) -> i64 {{ t({f}, s, Maker.m({f}, Str.concat, {h})) }}"))),
        ("ok", with(&format!("fn f(n: i64) -> Some {{ Some.e({f}, Str.concat) }}"))),
        ("E4107", with("fn t(s: Str, x: Some) -> i64 { match x { e(T, f) => { let g = f(s); 0 } } }")),
        ("E4107", with(&format!("fn f(s: Str) -> i64 {{ match runs({f}, {h}) {{ r(run) => run(s, Str.concat) }} }}"))),
        ("ok", with(&format!("fn f(s: Str, k: Runs({f})) -> i64 {{ match k {{ r(run) => run(s, Str.concat) }} }}"))),
        // By an equation of types.
        (
            "E4107",
            with(&format!(
                "fn f(ghost T: Type, ghost e: Eq(Type, {f}, T), s: Str, h: (x: T) -> i64) -> i64 {{ \
                 let k: (a: Str) -> T = Eq.elim(Type, {f}, T, fn(X: Type, p: Eq(Type, {f}, X)) => (a: Str) -> X, e, Str.concat); let g = k(s); h(g) + h(g) }} \
                 fn b(s: Str) -> i64 {{ f({f}, refl(Type, {f}), s, {h}) }}"
            )),
        ),
        // By the variables of a loop: nobody is asked what they become.
        ("ok", with(&format!("proc f(n: i64) -> i64 {{ loop (ghost T: Type = {f}, f: (a: Str) -> T = Str.concat) -> i64 {{ break(1) }} }}"))),
        ("E4107", with(&format!("proc f(n: i64) -> i64 {{ loop (ghost T: Type = {f}, f: (a: Str) -> T = Str.concat) -> i64 {{ let g = f(Str.from_i64(1)); break(1) }} }}"))),
        ("E4107", with(&format!("proc f(n: i64) -> i64 {{ loop (ghost T: Type = i64, f: (a: Str) -> T = len) -> i64 {{ \
                                 if n < 0 {{ let g = f(Str.from_i64(1)); break(1) }} else {{ continue({f}, Str.concat) }} }} }}"))),
        // The result of a proc is not a function type to the eye.
        ("E4107", with(&format!("proc f(s: Str, k: proc(a: Str) -> ({f})) -> i64 {{ let g = k(s); 0 }}"))),
        ("E4107", with(&format!("proc t(ghost T: Type, f: proc(a: Str) -> T) {{ let g = f(Str.from_i64(1)); }} proc f() {{ t({f}, proc(a: Str) => fn(ref b: Str) => Str.concat(a, b)); }}"))),
        // A type that nothing decides yet, and what is found out about it later.
        ("E4107", with("fn f(c: Bool, s: Str, k: (a: Str) -> Op(c)) -> i64 { let g = k(s); 0 }")),
        ("E4107", with("fn f(n: N, s: Str, k: (a: Str) -> Fam(n)) -> i64 { let g = k(s); 0 }")),
        ("E4107", with(&format!("fn t(ghost T: Type, n: N, s: Str, f: (a: Str) -> Pick(T, n)) -> i64 {{ let g = f(s); 0 }} fn f(n: N, s: Str, k: (a: Str) -> Pick({f}, n)) -> i64 {{ t({f}, n, s, k) }}"))),
        ("ok", with("fn t(ghost T: Type, n: N, s: Str, f: (a: Str) -> Pick(T, n)) -> i64 { let g = f(s); 0 } fn f(n: N, s: Str, k: (a: Str) -> Pick(i64, n)) -> i64 { t(i64, n, s, k) }")),
        ("E4107", with(&format!("fn t(ghost T: Type, s: Str, f: Either(T, true)) -> i64 {{ let g = f(s); 0 }} fn f(s: Str, k: Either({f}, true)) -> i64 {{ t({f}, s, k) }}"))),
        // Nothing is hidden: no function type, nothing that is owned, or the function is a part of what is returned.
        ("ok", with("fn f(s: Str) -> i64 { twice(i64, s, len, fn(n: i64) => n) }")),
        ("ok", with("fn f(ghost T: Type, s: Str, k: (a: Str) -> T, h: (x: T) -> i64) -> i64 { twice(T, s, k, h) }")),
        ("ok", with("fn f(n: i64) -> i64 { copies((b: i64) -> i64, n, i64.add, fn(g: (b: i64) -> i64) => g(1)) }")),
        ("ok", with(&format!("fn f(s: Str, k: (a: Str) -> Opt({f}), h: (x: Opt({f})) -> i64) -> i64 {{ twice(Opt({f}), s, k, h) }}"))),
        ("ok", with(&format!("fn t(ghost T: Type, x: T, s: Str, h: (a: Str, x: T) -> i64) -> i64 {{ h(s, x) }} fn f(s: Str, k: {f}) -> i64 {{ t({f}, k, s, fn(a: Str, x: {f}) => len(x(a))) }}")).replace("len(x(a))", "len(a)")),
        ("ok", with(&format!("proc f(n: i64) -> i64 {{ loop (ghost T: Type = {f}, x: T = Str.clone, i: i64 = 0) -> i64 {{ if i < n {{ continue(T, x, i + 1) }} else {{ break(i) }} }} }}"))),
        ("ok", with("fn f(s: Str, k: (a: Str) -> Pick(i64, N.z)) -> i64 { k(s) }")),
        // A fold that collects a function: its step borrows an element, which may be a text.
        ("E4107", with("fn w(ref v: vec.Vec(i64)) -> i64 { vec.fold(i64, (a: i64) -> i64, v, fn(a: i64) => a, fn(acc: (a: i64) -> i64, ref x: i64) => fn(a: i64) => acc(a) + x)(1) }")),
        ("E4107", with("fn w(ref v: vec.Vec(Str)) -> i64 { vec.fold(Str, (a: i64) -> i64, v, fn(a: i64) => a, fn(acc: (a: i64) -> i64, ref x: Str) => fn(a: i64) => acc(a) + 1)(1) }")),
        ("ok", with("fn map(T: Type, U: Type, x: T, f: (x: T) -> U) -> U { f(x) } fn m(n: i64) -> i64 { map(i64, (a: i64) -> i64, n, fn(x: i64) => fn(a: i64) => a + x)(2) }")),
        ("ok", with("proc p() -> fun.Proc(i64, i64) { fun.new(Unit.unit, proc(ref e: Unit, a: i64) => a + 1, fn(e: Unit) => Unit.unit) }")),
    ];
    all(&cases.iter().map(|(c, s)| (*c, s.as_str())).collect::<Vec<_>>());
}

/// 7.2: a path that reaches a match without arms does not exist, and neither does what stands after it.
#[test]
fn nothing_is_after_a_match_without_arms() {
    let with = |f: &str| format!("type E {{ }} fn len(s: Str) -> i64 {{ let n = Str.len(s); Str.drop(s); n }} {f}");
    let cases = [
        ("ok", with("fn f(s: Str, h: E) -> i64 { let k: i64 = { Str.drop(s); match h { } }; Str.drop(s); k }")),
        ("ok", with("fn f(s: Str, h: E) -> i64 { Str.drop(s); let k: i64 = match h { }; Str.len(s) }")),
        ("ok", with("fn f(s: Str, h: E) -> i64 { let k: i64 = match h { }; k }")),
        ("ok", with("fn f(s: Str, h: E) -> i64 { let k: i64 = match h { }; let t = Str.from_i64(k); k }")),
        ("ok", with("fn f(s: Str, h: E, c: Bool) -> i64 { let k: i64 = if c { Str.drop(s); match h { } } else { 1 }; Str.drop(s); k }")),
        ("ok", with("fn f(s: Str, h: E, c: Bool) -> i64 { let k: i64 = if c { match h { } } else { len(s) }; k }")),
        ("ok", with("fn f(s: Str, h: E) -> i64 { i64.add({ Str.drop(s); match h { } }, Str.len(s)) }")),
        ("ok", with("fn f(h: E) -> i64 { let k: i64 = match h { }; let t = Str.from_i64(k); Str.drop(t); Str.drop(t); k }")),
        ("ok", with("fn f(h: E) -> i64 { i64.add(match h { }, { let t = Str.from_i64(1); 1 }) }")),
        ("ok", with("fn f(h: E, ref s: Str) -> i64 { let k: i64 = match h { }; Str.drop(s); k }")),
        ("ok", with("proc f(h: E, s: Str) -> i64 { let k: i64 = match h { }; loop (i: i64 = 0) -> i64 { Str.drop(s); break(i) } }")),
        ("ok", with("proc f(h: E, s: Str) -> i64 { par let a = len(match h { }), b = len(s); Str.drop(s); a }")),
        ("ok", with("fn f(h: E, s: Str) -> i64 { let k = i64.add(match h { }, len(s)); Str.len(s) }")),
        // A function is called or not, so what is in it says nothing about what is around it.
        ("E4101", with("fn f(h: E, s: Str) -> i64 { let g = fn(n: i64) => { let k: i64 = match h { }; len(s) }; g(1) }")),
        ("E4101", with("fn f(h: E, s: Str) -> i64 { let k: i64 = { let t = Str.from_i64(1); let g = fn(n: i64) => { let k: i64 = match h { }; k }; 1 }; len(s) }")),
        ("E4100", with("fn f(s: Str, h: E, c: Bool) -> i64 { let k: i64 = if c { match h { } } else { len(s) }; Str.drop(s); k }")),
        ("E4100", with("fn f(s: Str, h: E) -> i64 { Str.drop(s); Str.drop(s); match h { } }")),
        ("E4101", with("fn f(s: Str, h: E, c: Bool) -> i64 { let k: i64 = if c { match h { } } else { 1 }; k }")),
    ];
    all(&cases.iter().map(|(c, s)| (*c, s.as_str())).collect::<Vec<_>>());
}

/// Whether an argument is a function type is seen from its type. The value of `a40` here has 2^40 parts.
#[test]
fn no_large_value_is_computed_to_find_a_function_type() {
    let lets: String = (0..40).map(|i| format!("let a{} = a{i} * a{i} + 1; ", i + 1)).collect();
    let same = "fn same(ghost T: Type, x: T) -> T { x } type P(T: Type) { p(x: T) } ";
    let cases = [
        format!("{same} fn f(a0: i64) -> i64 {{ {lets} same(i64, a40) }}"),
        format!("{same} fn f(a0: i64) -> i64 {{ {lets} same(i64, if a40 < 1 {{ 1 }} else {{ a40 }}) }}"),
        format!("{same} fn f(a0: i64) -> P(i64) {{ {lets} P.p(i64, a40) }}"),
        format!(
            "{same} proc f(a0: i64) -> i64 {{ {lets} loop (i: i64 = a40) -> i64 {{ if i < 1 {{ continue(a40) }} else {{ break(i) }} }} }}"
        ),
    ];
    all(&cases.iter().map(|s| ("ok", s.as_str())).collect::<Vec<_>>());
}

/// The short forms (docs/LANGUAGE.md 3.4 and 3.7) with owned values: what each consumes, and where it does so twice, never or
/// on one path only.
#[test]
fn short_forms_of_owned_values() {
    let t = "type P { p(x: i64, y: i64) } type L : Own { l(a: Str, b: Str, n: i64) } type N : Own { n(l: L, items: vec.Vec(i64)) } \
             type T : Own { leaf, node(s: Str), two(a: Str, b: Str) } type R : Own { r(s: Str, lo: i64, hi: i64, ghost ok: lo <= hi) } \
             fn free(x: L) -> Unit { let l(a, b, n) = x; Str.drop(a); Str.drop(b) } fn size(ref t: T) -> i64 { 1 } \
             fn T.free(t: T) -> Unit { match t { leaf => Unit.unit, node(s) => Str.drop(s), two(a, b) => { Str.drop(a); Str.drop(b) } } } \
             fn both(ref t: T, u: T) -> T { u } ";
    let cases = [
        // `x with { .. }` takes an owned `x` apart: the other fields go into the new value.
        ("ok", "fn f(x: L) -> L { x with { n = 1 } }"),
        ("ok", "fn f(x: L) -> L { x with { n = Str.len(x.a) } }"),
        ("ok", "fn f(x: L) -> L { x with { a = Str.push(x.a, 'a'), n = x.n } }"),
        ("ok", "fn f(x: L) -> L { x with { a = x.b, b = x.a } }"),
        ("ok", "fn f(x: L, s: Str) -> L { x with { a = { Str.drop(x.a); s } } }"),
        ("ok", "fn f(v: N) -> N { v with { items = vec.push(v.items, 1) } }"),
        ("ok", "fn f(v: N) -> N { v with { l = v.l with { a = Str.push(v.l.a, 'a') } } }"),
        ("ok", "fn f(x: R) -> R { x with { lo = x.hi } }"),
        ("E4101", "fn f(x: L) -> L { x with { a = \"x\" } }"),
        ("E4101", "fn f(x: L, s: Str) -> L { x with { n = 1 } }"),
        ("E4101", "fn f(v: N) -> N { v with { l = L.l(\"\", \"\", 0) } }"),
        ("E4100", "fn f(x: L, s: Str) -> L { x with { a = { Str.drop(s); x.a }, b = { Str.drop(x.b); s } } }"),
        ("E4100", "fn f(x: L) -> L { x with { a = x.b } }"),
        ("E4100", "fn f(x: L) -> L { let y = x with { n = 1 }; free(x); y }"),
        ("E4100", "fn f(x: L) -> L { free(x); x with { n = 1 } }"),
        ("E4103", "fn f(ref x: L) -> L { x with { n = 1 } }"),
        ("E4102", "fn f(b: Bool, x: L) -> L { x with { a = if b { x.a } else { \"\" } } }"),
        // `match ref x` leaves `x` with its owner.
        ("ok", "fn f(x: T) -> i64 { let n = match ref x { node(s) => Str.len(s), two(a, _) => Str.len(a), _ => 0 }; T.free(x); n }"),
        ("ok", "fn f(x: T) -> T { let n = match ref x { leaf => 0, more => size(more) }; x }"),
        ("ok", "fn f(x: L) -> i64 { let n = match ref x { l(a, _, n) => n + 0 }; free(x); n }"),
        ("E4101", "fn f(x: T) -> i64 { match ref x { node(s) => Str.len(s), _ => 0 } }"),
        ("E4103", "fn f(x: T) -> Str { let s = match ref x { node(s) => s, _ => \"\" }; T.free(x); s }"),
        ("E4100", "fn f(x: T) -> i64 { T.free(x); match ref x { node(s) => Str.len(s), _ => 0 } }"),
        ("E4100", "fn f(x: T) -> i64 { match ref x { node(s) => { T.free(x); Str.len(s) }, _ => { T.free(x); 0 } } }"),
        // `other` is the whole value, which the arm owns.
        ("ok", "fn f(x: T) -> T { match x { leaf => T.node(\"\"), other => other } }"),
        ("ok", "fn f(x: T) -> i64 { match x { leaf => 0, other => { let n = size(other); T.free(other); n } } }"),
        ("ok", "fn f(ref x: T) -> i64 { match x { leaf => 0, other => size(other) } }"),
        ("ok", "fn f(x: T) -> T { match T.node(\"\") { leaf => x, other => { T.free(x); other } } }"),
        ("E4101", "fn f(x: T) -> i64 { match x { leaf => 0, other => size(other) } }"),
        ("E4100", "fn f(x: T) -> T { match x { leaf => T.leaf, other => { T.free(other); other } } }"),
        ("E4102", "fn f(x: T) -> T { match x { leaf => T.leaf, other => { T.free(x); other } } }"),
        ("E4103", "fn f(ref x: T) -> T { match x { leaf => T.leaf, other => other } }"),
        ("E4105", "fn f(x: T) -> T { match x { leaf => T.leaf, other => both(other, other) } }"),
    ];
    let cases = cases.map(|(c, s)| (c, format!("{t}{s}")));
    all(&cases.iter().map(|(c, s)| (*c, s.as_str())).collect::<Vec<_>>());
}

/// What a call takes is read first, and `break`, `&&` and `||` may consume what is outside (docs/LANGUAGE.md 7.3).
#[test]
fn reads_before_a_value_is_given_away() {
    let t = "fn put(v: vec.Vec(i64), i: i64, x: i64) -> vec.Vec(i64) where i in 0..vec.len(v) { vec.set(v, i, x) } \
             fn keep(ref a: Str, b: Str) -> Str { b } fn use(a: Str, n: i64) -> Unit { Str.drop(a) } \
             fn drop_n(a: Str) -> i64 { Str.drop(a); 0 } fn sum(a: i64, b: i64) -> i64 { a } ";
    let cases = [
        ("ok", "fn f(v: vec.Vec(i64), i: i64) -> vec.Vec(i64) where i in 0..vec.len(v), v[i] in 0..9 { put(v, i, v[i] + 1) }"),
        ("ok", "fn f(s: Str) -> Unit { use(s, Str.len(s)) }"),
        ("ok", "fn f(s: Str) -> i64 { sum(drop_n(s), Str.len(s)) }"),
        ("ok", "proc f(s: Str) -> Unit { let n = loop (i: i64 = 0, t: Str = s) -> i64 { if i in 0..3 { continue(Str.len(t) * 0 + i + 1, t) } else { Str.drop(t); break(i) } }; Unit.unit }"),
        ("E4105", "fn f(s: Str) -> Str { keep(s, s) }"),
        ("E4100", "fn f(s: Str) -> Unit { use(s, drop_n(s)) }"),
        ("E4103", "fn f(ref s: Str) -> Unit { use(s, Str.len(s)) }"),
        ("ok", "proc f(s: Str) -> Str { loop (i: i64 = 0) -> Str { if i < 3 { continue(i + 1) } else { break(s) } } }"),
        ("ok", "proc f(s: Str, t: Str) -> Str { loop (i: i64 = 0) -> Str { if i < 3 { continue(i + 1) } else { Str.drop(t); break(s) } } }"),
        ("ok", "proc f(s: Str) -> i64 { loop (i: i64 = 0) -> i64 { if i < Str.len(s) { continue(i + 1) } else { let n = Str.len(s); Str.drop(s); break(n) } } }"),
        ("E4102", "proc f(s: Str) -> Str { loop (i: i64 = 0) -> Str { if i < 3 { break(\"\") } else { break(s) } } }"),
        ("E4100", "proc f(s: Str) -> Str { let t = loop (i: i64 = 0) -> Str { if i < 3 { continue(i + 1) } else { break(s) } }; Str.drop(s); t }"),
        ("E4106", "proc f(s: Str) -> Str { loop (i: i64 = 0) -> Str { if i < 3 { Str.drop(s); continue(i + 1) } else { break(s) } } }"),
        ("E4103", "proc f(ref s: Str) -> Str { loop (i: i64 = 0) -> Str { if i < 3 { continue(i + 1) } else { break(s) } } }"),
        ("ok", "fn f(b: Bool, s: Str) -> Bool { b && { Str.drop(s); true } }"),
        ("ok", "fn f(b: Bool, s: Str) -> Bool { b || { let n = Str.len(s); Str.drop(s); n == 2 } }"),
        ("ok", "fn f(b: Bool, s: Str, t: Str) -> Bool { b && { Str.drop(s); b } && { Str.drop(t); true } }"),
        ("E4100", "fn f(b: Bool, s: Str) -> Bool { let c = b && { Str.drop(s); true }; Str.drop(s); c }"),
        ("E4101", "fn f(b: Bool, s: Str) -> Bool { b && Str.len(s) == 2 }"),
        ("E4100", "fn f(b: Bool, s: Str) -> Bool { b && { Str.drop(s); Str.drop(s); true } }"),
        ("E4103", "fn f(b: Bool, ref s: Str) -> Bool { b && { Str.drop(s); true } }"),
        // The first part always runs, so nothing is made up for the second one.
        ("E4101", "fn f(b: Bool, s: Str) -> Bool { b && true }"),
    ];
    let cases = cases.map(|(c, s)| (c, format!("{t}{s}")));
    all(&cases.iter().map(|(c, s)| (*c, s.as_str())).collect::<Vec<_>>());
}

/// `for` is a loop (docs/LANGUAGE.md 6.6): it carries what stands after `with`, looks at the elements, and keeps what is outside.
#[test]
fn rounds_of_owned_values() {
    all(&[
        ("ok", "proc f(v: vec.Vec(i64)) -> vec.Vec(i64) { for i in 0..3 with w: vec.Vec(i64) = v { vec.push(w, i) } }"),
        ("ok", "proc f(s: Str) -> i64 { let n = for i in 0..3 with n: i64 = 0 { Str.len(s) }; Str.drop(s); n }"),
        ("ok", "proc f(v: vec.Vec(Str)) -> vec.Vec(Str) { let n = for x in v with n: i64 = 0 { Str.len(x) }; v }"),
        ("ok", "proc f(ref v: vec.Vec(Str)) -> Str { for x in v with s: Str = \"\" { Str.drop(s); Str.clone(x) } }"),
        ("ok", "proc f(ref v: vec.Vec(i64)) -> vec.Vec(i64) { for x in v with w: vec.Vec(i64) = vec.new() { if x == 3 { break(w) } else { vec.push(w, x) } } }"),
        ("ok", "proc f(s: Str) -> Str { for i in 0..=9 with t: Str = s { if i == 3 { continue(t) } else { Str.push(t, 'a') } } }"),
        ("E4102", "proc f(s: Str) { for i in 0..3 { Str.drop(s) } }"),
        ("E4101", "proc f(s: Str) { for i in 0..3 { Str.len(s); } }"),
        ("E4102", "proc f(s: Str) -> Str { for i in 0..3 with t: Str = s { \"\" } }"),
        ("E4100", "proc f(s: Str) -> Str { for i in 0..3 with t: Str = s { Str.drop(t); t } }"),
        ("E4100", "proc f(s: Str) -> Str { let r = for i in 0..3 with t: Str = s { t }; Str.drop(s); r }"),
        ("E4102", "proc f(s: Str) -> Str { for i in 0..3 with t: Str = s { if i == 1 { break(\"\") } else { t } } }"),
        ("E4103", "proc f(ref s: Str) -> Str { for i in 0..3 with t: Str = s { t } }"),
        ("E4101", "proc f(v: vec.Vec(Str)) { for x in v { Str.len(x); } }"),
    ]);
}

/// A value goes into a refinement of an owned type and out of it (docs/LANGUAGE.md 5.11), and has one owner all the way.
#[test]
fn refinements_of_owned_types() {
    let t = "type Full : Own = vec.Vec(i64) where 0 < vec.len(self) type Big : Own = Full where 2 <= vec.len(self) \
             type L : Own { l(s: Str, n: i64) } type One : Own = L where self.n == 1 type M = i64 where 0 <= self \
             fn len(ref v: Full) -> i64 { vec.len(v) } fn free(v: Full) -> Unit { vec.drop(v) } fn two(a: Full, b: Full) -> Unit { free(a); free(b) } ";
    let cases = [
        ("ok", "fn f(v: vec.Vec(i64)) -> Full where 0 < vec.len(v) { v }"),
        ("ok", "fn f(v: Full) -> vec.Vec(i64) { v }"),
        ("ok", "fn f(v: Big) -> Unit { let n = len(v); vec.drop(v) }"),
        ("ok", "fn f(ref v: Big) -> i64 { v[0] + 0 * v[1] }"),
        ("ok", "fn f(v: vec.Vec(i64)) -> Full { let w: Full = vec.push(v, 1); w }"),
        ("ok", "fn f(x: One) -> L { x with { n = 2 } }"),
        ("ok", "fn f(x: One, s: Str) -> One { x with { s = { Str.drop(x.s); s } } }"),
        ("ok", "fn f(x: One) -> i64 { match x { l(s, n) => { Str.drop(s); n } } }"),
        ("ok", "fn f(v: Str, m: M) -> M { Str.drop(v); m }"),
        ("ok", "proc f(v: Full) -> Full { for i in 0..3 with w: Full = v { w } }"),
        ("E4101", "fn f(v: Full) -> i64 { len(v) }"),
        ("E4101", "fn f(v: Full) -> i64 { v[0] }"),
        ("E4101", "fn f(x: One) -> i64 { x.n }"),
        ("E4100", "fn f(v: Full) -> Unit { two(v, v) }"),
        ("E4100", "fn f(v: Full) -> vec.Vec(i64) { free(v); v }"),
        ("E4100", "fn f(v: vec.Vec(i64)) -> Full where 0 < vec.len(v) { vec.drop(v); v }"),
        ("E4100", "fn f(v: Full) -> Unit { let w: vec.Vec(i64) = v; vec.drop(w); free(v) }"),
        ("E4103", "fn f(ref v: vec.Vec(i64)) -> Full where 0 < vec.len(v) { v }"),
        ("E4102", "fn f(b: Bool, v: Full) -> i64 { if b { free(v); 1 } else { 0 } }"),
    ];
    let cases = cases.map(|(c, s)| (c, format!("{t}{s}")));
    all(&cases.iter().map(|(c, s)| (*c, s.as_str())).collect::<Vec<_>>());
}

/// What the tests of views use.
const VIEWS: &str = r#"
type Pair : Own { pair(a: Str, b: Str) }
type Holds : Own { holds(x: Str) }
type Held : Own { held(x: Str, u: Unit) }
type Maybe(T: Own) : Own { none, some(value: T) }
type List : Own { nil, cons(head: Str, tail: List) }
type Part : Own { part(s: Str, from: i64, to: i64) where 0 <= from && from <= to && to <= Str.len(s) }
fn first(ref p: Pair) -> ref Str { p.a }
fn longer(ref a: Str, ref b: Str) -> ref Str { if Str.len(a) < Str.len(b) { b } else { a } }
fn key(ref a: Str, ref by: Str) -> ref(a) Str { a }
fn slice(ref s: Str, i: i64, j: i64) -> ref Part where 0 <= i, i <= j, j <= Str.len(s) { Part.part(s, i, j) }
fn both(ref a: Str, ref b: Str) -> ref Pair { Pair.pair(a, b) }
fn new(n: i64) -> Pair { Pair.pair(Str.from_i64(n), Str.from_i64(n + 1)) }
fn free(p: Pair) -> Unit { let pair(a, b) = p; Str.drop(a); Str.drop(b) }
fn length(ref s: Str) -> i64 { Str.len(s) }
"#;

fn views(cases: &[(&str, &str)]) {
    let cases: Vec<(&str, String)> = cases.iter().map(|(c, s)| (*c, format!("{VIEWS}{s}"))).collect();
    all(&cases.iter().map(|(c, s)| (*c, s.as_str())).collect::<Vec<_>>());
}

#[test]
fn a_function_returns_a_part_of_what_it_borrows() {
    views(&[
        ("ok", "fn f(p: Pair) -> i64 { let x = first(p); let n = length(x); free(p); n }"),
        ("ok", "fn f(p: Pair) -> i64 { let n = length(first(p)) + length(longer(p.a, p.b)); free(p); n }"),
        ("ok", "fn f(ref p: Pair) -> ref Str { let x = first(p); let y = x; y }"),
        ("ok", "fn f(ref p: Pair, b: Bool) -> ref Str { match p { pair(a, c) => if b { a } else { c } } }"),
        ("ok", "fn f(ref m: Maybe(Str)) -> ref Str { match m { none => \"\", some(value) => value } }"),
        ("ok", "fn f(ref l: List) -> ref Str { match l { nil => \"\", cons(head, tail) => match tail { nil => head, cons(h, t) => f(tail) } } }"),
        ("ok", "fn f(ref l: List) -> ref Maybe(Str) { match l { nil => Maybe.none(), cons(head, tail) => Maybe.some(head) } }"),
        ("ok", "fn f(ref l: List) -> ref List { match l { nil => l, cons(head, tail) => tail } }"),
        ("ok", "fn f(ref v: vec.Vec(Pair), i: i64) -> ref Str where 0 <= i, i < vec.len(v) { v[i].b }"),
        ("ok", "fn f(s: Str) -> i64 where 3 <= Str.len(s) { let p = slice(s, 1, 3); let n = p.to - p.from + length(p.s); Str.drop(s); n }"),
        ("ok", "fn f(a: Str, b: Str) -> Str { let x = key(a, b); Str.drop(b); let n = length(x); Str.drop(a); Str.from_i64(n) }"),
        ("ok", "proc f(ref v: vec.Vec(Str)) -> ref Str { let n = vec.len(v); loop (i: i64 = 0) -> Str where 0 <= i { if i < n { if length(v[i]) == 3 { break(v[i]) } else { continue(i + 1) } } else { break(\"\") } } }"),
        ("ok", "rec { proc f(ref p: Pair, n: i64) -> ref Str { if n < 1 { p.a } else { g(p, n - 1) } } proc g(ref p: Pair, n: i64) -> ref Str { f(p, n) } }"),
        // A function that is a block with a name at its end: the type of the name says which arguments are ghost.
        ("ok", "type Q { q(n: i64, ghost g: (a: Str) -> i64) } fn f() -> Q { ({ let x = Q.q; x(1) })(fn(a: Str) => 1) }"),
        ("E4101", "type Q { q(n: i64, g: (a: Str) -> i64) } fn f() -> Q { ({ let x = Q.q; x(1) })(fn(a: Str) => 1) }"),
        // Only a field of the type itself is in a block.
        ("ok", "fn f(ref a: Str) -> ref List { List.nil }"),
        ("ok", "type E : Own { num(n: i64), add(a: E, b: E) } type P : Own { ok(e: E, n: i64), none } fn f(ref s: Str, n: i64) -> ref P { if n < 0 { P.none } else { P.ok(E.num(n), n) } }"),
        ("ok", "type G : Own { z, g(s: Str, ghost o: G) } fn f(ref a: Str) -> ref G { G.g(a, G.z) }"),
        ("E2560", "type E : Own { num(n: i64), add(a: E, b: E) } fn f(ref e: E) -> ref E { E.add(e, e) }"),
        ("E2560", "type S(E: Own) : Own { skip, set(e: E) } type C : Own { stop, one(s: S(C)) } fn f(ref a: Str) -> ref C { C.one(S.skip()) }"),
        ("ok", "type S(E: Own) : Own { skip, set(e: E) } type C : Own { stop, one(s: S(C)) } fn f(ref a: Str) -> ref S(C) { S.set(C.stop) }"),
        ("E2560", "type T : Own { tip, many(all: vec.Vec(T)) } fn f(ref v: vec.Vec(T)) -> ref T { T.many(v) }"),
        // What it says is in the signature, also for the one who knows better.
        ("E4100", "fn f(a: Str, b: Str) -> i64 { let x = longer(a, b); Str.drop(b); let n = length(x); Str.drop(a); n }"),
        // A new value, or something that is not named, is none.
        ("E4104", "fn f(ref p: Pair) -> ref Str { Str.from_i64(1) }"),
        ("E4104", "fn f(ref p: Pair, b: Bool) -> ref Str { if b { p.a } else { Str.from_i64(1) } }"),
        ("E4104", "fn f(ref p: Pair) -> ref Pair { new(1) }"),
        ("E4104", "fn f(ref p: Pair) -> ref Pair { Pair.pair(p.a, Str.from_i64(1)) }"),
        ("E2560", "fn f(ref a: Str, ref b: Str) -> ref(a) Str { b }"),
        ("E2560", "fn f(ref a: Str, ref b: Str) -> ref(a) Str { longer(a, b) }"),
        ("E2560", "fn f(ref a: Str, ref b: Str) -> ref(a) Str { both(a, b).a }"),
        ("ok", "fn f(ref a: Str, ref b: Str) -> ref(a) Str { key(a, b) }"),
        ("E2560", "fn f(ref a: Str, ref b: Str, c: Bool) -> ref(a) Str { if c { a } else { b } }"),
        ("E2560", "proc f(ref a: Str, ref b: Str) -> ref(a) Str { loop (i: i64 = 0) -> Str { if i < 3 { continue(i + 1) } else { break(b) } } }"),
    ]);
}

/// A number out of a constant or a vector is copied into the value that is made with it, and makes it a view of nothing. `T` is `i64` in
/// these programs, and an owned type where the last ones are refused.
#[test]
fn what_is_copied_makes_no_view() {
    const DECLS: &str = "const N: i64 = 3;\nconst B: Bool = true;\nconst S: Str = \"s\";\ntype Q { q(a: i64, b: i64) }\nconst K: Q = Q.q(1, 2);\n\
        type Two(A: Own, C: Own) : Own { two(a: A, c: C) }\ntype One(A: Type) : Own { one(a: A) }\ntype P : Own { p(n: i64, s: Str) }\ntype Tag(A: Own) : Own { tag(k: i64, a: A, s: Str) }\n";
    let cases = [
        ("ok", "fn f() -> Maybe(i64) { let x = Maybe.some(N); x }"),
        ("ok", "fn f() -> Maybe(i64) { let x: Maybe(i64) = Maybe.some(N); x }"),
        ("ok", "fn f() -> i64 { let x = Maybe.some(N); match x { some(n) => n, none => 0 } }"),
        ("ok", "fn f() -> i64 { match Maybe.some(N) { some(n) => n, none => 0 } }"),
        ("ok", "fn f() -> Maybe(Q) { let x = Maybe.some(K); x }"),
        ("ok", "fn f() -> Maybe(i64) { let x = Maybe.some(K.a); x }"),
        ("ok", "fn f(ref v: vec.Vec(i64)) -> Maybe(i64) where 0 < vec.len(v) { let x = Maybe.some(v[0]); x }"),
        ("ok", "fn f(ref v: vec.Vec(i64)) -> Maybe(Maybe(i64)) where 0 < vec.len(v) { let x = Maybe.some(Maybe.some(v[0])); x }"),
        ("ok", "fn f(ref p: P) -> Maybe(i64) { let x = Maybe.some(p.n); x }"),
        ("ok", "fn f(b: Bool) -> Maybe(i64) { let x = if b { Maybe.some(N) } else { Maybe.none(i64) }; x }"),
        ("ok", "proc f(n: i64) -> Maybe(i64) { let x = loop (i: i64 = 0) -> Maybe(i64) { if i < 3 { continue(i + 1) } else { break(Maybe.some(N)) } }; x }"),
        ("ok", "fn f(s: Str) -> Two(Str, i64) { let x = Two.two(s, N); x }"),
        ("ok", "fn f(s: Str) -> Two(i64, Str) { let x = Two.two(N, s); x }"),
        ("ok", "fn f(s: Str) -> Two(Str, Maybe(Bool)) { let x = Two.two(s, Maybe.some(B)); x }"),
        ("ok", "fn f(s: Str) -> One(i64) { let x = One.one(N); Str.drop(s); x }"),
        ("ok", "fn f(s: Str) -> Tag(i64) { let x = Tag.tag(N, N, s); x }"),
        ("ok", "fn f(ghost T: Own, s: T) -> Two(T, i64) { let x = Two.two(s, N); x }"),
        ("ok", "proc f(s: Str) -> Maybe(i64) { loop (x: Maybe(i64) = Maybe.some(N), i: i64 = 0) -> Maybe(i64) { if i < 1 { match x { some(n) => continue(Maybe.some(N), i + n), none => continue(Maybe.none(i64), i + 1) } } else { Str.drop(s); break(x) } } }"),
        // With an owned part it is a view, whatever is copied next to it.
        ("ok", "fn f(ref p: Pair) -> i64 { let x = Two.two(p.a, N); Str.len(x.a) + x.c }"),
        ("ok", "fn f(ref p: Pair) -> ref Two(i64, Str) { Two.two(N, p.a) }"),
        ("ok", "fn f() -> i64 { let x = Maybe.some(S); match x { some(n) => Str.len(n), none => 0 } }"),
        ("E4103", "fn f() -> Maybe(Str) { let x = Maybe.some(S); x }"),
        ("E4103", "fn f(ref p: Pair) -> Two(Str, i64) { let x = Two.two(p.a, N); x }"),
        ("E4101", "fn f(ref p: Pair, s: Str) -> i64 { let x = Two.two(p.a, s); 0 }"),
    ];
    let cases = cases.map(|(c, s)| (c, format!("{DECLS}{s}")));
    views(&cases.iter().map(|(c, s)| (*c, s.as_str())).collect::<Vec<_>>());
}

/// A field may have the name of a constructor. A view of it, and the match that both checkers make for `b.left`, is no pattern that somebody wrote.
#[test]
fn a_field_with_the_name_of_a_constructor() {
    const DECLS: &str =
        "type Way { left, right }\ntype Box : Own { box(left: Way, s: Str) }\ntype Two : Own { two(left: Str, right: Box) }\n";
    let cases = [
        ("ok", "fn f(ref b: Box) -> ref Str { b.s }"),
        ("ok", "fn f(ref b: Box) -> Way { b.left }"),
        ("ok", "fn f(ref b: Box) -> ref Str { match b { box(w, s) => match w { left => s, right => \"r\" } } }"),
        ("ok", "fn f(ref b: Box) -> i64 { let x = b; let s = x.s; match x.left { left => Str.len(s), right => 0 } }"),
        ("ok", "fn f(ref b: Box) -> ref Box { Box.box(Way.right, b.s) }"),
        ("ok", "fn f(ref t: Two) -> ref Str { let l = t.left; if Str.len(l) < 3 { l } else { t.right.s } }"),
        ("ok", "fn f(ref t: Two) -> ref Box { let r = t.right; match r.left { left => r, right => Box.box(Way.left, t.left) } }"),
        ("ok", "fn f(ref t: Two) -> Maybe(Way) { let x = Maybe.some(t.right.left); x }"),
        ("ok", "proc f(ref t: Two) -> ref Str { loop (ref x: Box = t.right, i: i64 = 0) -> Str { if i < 2 { continue(Box.box(x.left, t.left), i + 1) } else { break(x.s) } } }"),
        ("E4100", "fn f(b: Box) -> i64 { let x = b.s; let box(w, s) = b; Str.drop(s); Str.len(x) }"),
        ("E4100", "fn f(t: Two) -> i64 { let x = t.left; let two(l, r) = t; let box(w, s) = r; Str.drop(l); Str.drop(s); Str.len(x) }"),
        ("E4103", "fn f(ref t: Two) -> Str { let x = t.left; x }"),
    ];
    let cases = cases.map(|(c, s)| (c, format!("{DECLS}{s}")));
    views(&cases.iter().map(|(c, s)| (*c, s.as_str())).collect::<Vec<_>>());
}

#[test]
fn a_loop_variable_is_a_part_of_the_same_in_every_round() {
    views(&[
        ("ok", "proc f(ref l: List) -> i64 { loop (ref r: List = l, n: i64 = 0) -> i64 { match r { nil => break(n), cons(head, tail) => continue(tail, n + length(head)) } } }"),
        ("ok", "proc f(ref l: List) -> ref Str { loop (ref r: List = l) -> Str { match r { nil => break(\"\"), cons(head, tail) => if length(head) < 3 { break(head) } else { continue(tail) } } } }"),
        ("ok", "proc f(p: Pair) -> i64 { let n = loop (ref x: Str = p.a, i: i64 = 0) -> i64 { if i < 3 { continue(longer(x, p.b), i + 1) } else { break(length(x)) } }; free(p); n }"),
        ("ok", "proc f(p: Pair) -> i64 { let n = loop (i: i64 = 0, ref q: Pair = p) -> i64 { if i < 3 { continue(i + 1, Pair.pair(q.b, q.a)) } else { break(length(q.a)) } }; free(p); n }"),
        ("ok", "proc f(ref a: Str, ref b: Str) -> ref(a) Str { loop (ref x: Str = a, ref y: Str = b) -> Str { if length(y) < length(x) { continue(\"\", y) } else { break(x) } } }"),
        // Of something else.
        ("E2560", "proc f(ref a: Str, ref b: Str) -> i64 { loop (ref x: Str = a) -> i64 { if length(x) < 3 { continue(b) } else { break(0) } } }"),
        ("E2560", "proc f(ref a: Str, ref b: Str) -> i64 { loop (ref x: Str = a, ref y: Str = b) -> i64 { if length(x) < 3 { continue(y, x) } else { break(0) } } }"),
        ("E2560", "proc f(ref a: Str, ref b: Str) -> ref(a) Str { loop (ref x: Str = b) -> Str { break(x) } }"),
        // Of a value of the round, or one that goes on.
        ("E4105", "proc f(p: Pair) -> i64 { loop (ref x: Str = \"\", q: Pair = p) -> i64 { if length(x) < 1 { continue(q.a, q) } else { free(q); break(0) } } }"),
        ("E2560", "proc f(p: Pair) -> i64 { loop (ref x: Str = \"\", q: Pair = p) -> i64 { let y = q.a; if length(x) < 1 { free(q); continue(y, new(1)) } else { free(q); break(0) } } }"),
        // Together with its owner.
        ("E4105", "proc f(p: Pair) -> i64 { loop (ref x: Str = p.a, q: Pair = p) -> i64 { free(q); break(0) } }"),
        ("E4100", "proc f(p: Pair) -> i64 { loop (q: Pair = p, ref x: Str = p.a) -> i64 { free(q); break(0) } }"),
        ("E4106", "proc f(p: Pair) -> i64 { loop (ref x: Str = p.a) -> i64 { free(p); if length(\"\") < 1 { continue(\"\") } else { break(0) } } }"),
        // Given away, or new.
        ("E4103", "proc f(ref p: Pair) -> i64 { loop (ref x: Str = p.a) -> i64 { Str.drop(x); break(0) } }"),
        ("E4103", "proc f(ref p: Pair) -> Str { loop (ref x: Str = p.a) -> Str { break(x) } }"),
        ("E4104", "proc f(n: i64) -> i64 { loop (ref x: Str = Str.from_i64(n)) -> i64 { break(0) } }"),
        ("E4104", "proc f(n: i64) -> i64 { loop (ref x: Str = \"\") -> i64 { if length(x) < 1 { continue(Str.from_i64(n)) } else { break(0) } } }"),
        ("E2560", "proc f(ref a: Str) -> i64 { loop (ref l: List = List.nil, i: i64 = 0) -> i64 { if i < 3 { continue(List.cons(a, l), i + 1) } else { break(0) } } }"),
        ("E4100", "proc f(p: Pair) -> i64 { let x = loop (ref x: Str = p.a) -> Str { break(x) }; free(p); length(x) }"),
    ]);
}

#[test]
fn a_view_does_not_outlive_what_it_is_a_part_of() {
    views(&[
        ("E4100", "fn f(p: Pair) -> i64 { let x = first(p); free(p); length(x) }"),
        ("E4100", "fn f(p: Pair) -> i64 { let x = p.b; free(p); length(x) }"),
        ("E4100", "fn f(p: Pair) -> i64 { let x = p.b; let pair(a, b) = p; let n = length(x); Str.drop(a); Str.drop(b); n }"),
        // Through other views.
        ("E4100", "fn f(p: Pair) -> i64 { let h = Holds.holds(first(p)); let y = h.x; free(p); length(y) }"),
        ("E4100", "fn f(p: Pair) -> i64 { let x = longer(first(p), \"abc\"); let y = x; free(p); length(y) }"),
        ("E4100", "fn f(a: Str, b: Str) -> i64 { match both(a, b) { pair(x, y) => { Str.drop(b); let n = length(x); Str.drop(a); n } } }"),
        ("E4100", "fn f(v: vec.Vec(Str), i: i64) -> vec.Vec(Str) where 0 <= i, i < vec.len(v) { let x = v[i]; let w = vec.push(v, Str.from_i64(1)); let n = length(x); w }"),
        ("E4100", "fn f(p: Pair, q: Pair, b: Bool) -> i64 { let x = if b { p.a } else { q.a }; free(p); let n = length(x); free(q); n }"),
        ("E4100", "proc f(p: Pair) -> i64 { let x = loop (i: i64 = 0) -> Str { if i < 3 { continue(i + 1) } else { break(p.a) } }; free(p); length(x) }"),
        // In a function.
        ("E4100", "fn f(p: Pair) -> i64 { let x = first(p); let g = fn(n: i64) => length(x) + n; free(p); g(1) }"),
        ("ok", "fn f(p: Pair) -> i64 { let x = first(p); let g = fn(n: i64) => length(x) + n; let n = g(1); free(p); n }"),
        // Out of the scope of the owner. When the owner is consumed the view is used too late, and when it is not, it is
        // left; both checkers see one of the two first.
        ("E4100", "fn f(ref p: Pair) -> ref Str { let q = new(1); let x = q.a; free(q); x }"),
        ("E2560", "fn f(ref p: Pair) -> ref Str { let q = new(1); q.a }"),
        ("E2560", "fn f(ref p: Pair, q: Pair) -> ref Str { q.a }"),
        ("E4100", "fn f(n: i64) -> i64 { let x = { let p = new(n); let y = first(p); free(p); y }; length(x) }"),
        ("E2560", "fn f(n: i64) -> i64 { let x = { let p = new(n); first(p) }; length(x) }"),
        ("E2560", "fn f(n: i64) -> i64 { let x = match new(n) { pair(a, b) => { Str.drop(b); longer(a, a) } }; 0 }"),
        ("E2560", "proc f(n: i64) -> i64 { let x = loop (p: Pair = new(n)) -> Str { break(p.a) }; length(x) }"),
        ("E4100", "proc f(n: i64) -> i64 { let x = loop (p: Pair = new(n)) -> Str { let y = p.a; free(p); break(y) }; length(x) }"),
        ("E4102", "proc f(n: i64) -> i64 { let x = loop (i: i64 = 0) -> Str { let p = new(i); if i < n { free(p); continue(i + 1) } else { break(p.a) } }; length(x) }"),
        // Every path leaves by a `break`, which takes the part with it. (Nobody frees the owner either, which would be the next thing to say.)
        ("E2560", "proc f(n: i64) -> i64 { let x = loop (i: i64 = 0) -> Str { let p = new(i); break(p.a) }; length(x) }"),
        ("E2560", "proc f(n: i64) -> i64 { let x = loop (i: i64 = 0) -> Str { match new(i) { pair(a, b) => { Str.drop(b); break(longer(a, a)) } } }; length(x) }"),
    ]);
}

#[test]
fn a_view_does_not_move_or_alias() {
    views(&[
        // Given away, stored, sent.
        ("E4103", "fn f(p: Pair) -> i64 { let x = first(p); Str.drop(x); free(p); 0 }"),
        ("E4103", "fn f(ref p: Pair) -> Str { let x = first(p); x }"),
        ("E4103", "fn f(ref p: Pair) -> Str { let h = Holds.holds(p.a); match h { holds(x) => x } }"),
        ("E4103", "fn f(ref p: Pair) -> Unit { match Holds.holds(p.a) { holds(x) => Str.drop(x) } }"),
        ("E4103", "proc f(p: Pair) -> i64 { let x = first(p); loop (s: Str = x) -> i64 { Str.drop(s); free(p); break(0) } }"),
        ("E4103", "fn f(ref p: Pair, v: vec.Vec(Str)) -> vec.Vec(Str) { let x = p.a; vec.push(v, x) }"),
        ("E4103", "fn f(p: Pair) -> i64 { let x = first(p); let g = fn(n: i64) => { Str.drop(x); n }; free(p); g(1) }"),
        // Consumed while it is lent, in one call or in one view.
        ("E4105", "fn two(ref a: Str, n: Unit) -> i64 { Str.len(a) } fn f(p: Pair) -> i64 { two(first(p), free(p)) }"),
        ("E4105", "fn f(p: Pair) -> i64 { let y = Held.held(first(p), free(p)); 0 }"),
        ("E4105", "fn f(p: Pair) -> i64 { match Held.held(first(p), free(p)) { held(x, u) => length(x) } }"),
        ("E4105", "fn f(p: Pair) -> i64 { length(Held.held(first(p), free(p)).x) }"),
        ("E4100", "fn two(n: Unit, ref a: Str) -> i64 { Str.len(a) } fn f(p: Pair) -> i64 { two(free(p), first(p)) }"),
        // A new value among parts would be lost.
        ("E4104", "fn f(p: Pair) -> i64 { let x = Pair.pair(p.a, Str.from_i64(1)); free(p); 0 }"),
        ("E4104", "fn f(p: Pair, b: Bool) -> i64 { let x = if b { p.a } else { Str.from_i64(1) }; free(p); 0 }"),
        ("E4104", "proc f(p: Pair) -> i64 { let x = loop (i: i64 = 0) -> Str { if i < 3 { break(p.a) } else { break(Str.from_i64(1)) } }; free(p); 0 }"),
        // So would the block of a list.
        ("E2560", "fn f(p: Pair) -> i64 { let x = List.cons(p.a, List.nil); free(p); 0 }"),
        ("E2560", "fn f(ref p: Pair, ref l: List) -> ref List { List.cons(p.a, l) }"),
        // For a thread nobody knows how long.
        ("E2538", "proc g(ref s: Str) -> Unit { let n = Str.len(s); Unit.unit } proc f(p: Pair) -> i64 { let x = first(p); spawn g(x); free(p); 0 }"),
        ("ok", "proc g(ref s: Str) -> i64 { Str.len(s) } proc f(p: Pair) -> i64 { let x = first(p); par let a = g(x), b = g(x); free(p); a + b }"),
        ("E4105", "proc g(ref s: Str) -> i64 { Str.len(s) } proc h(p: Pair) -> i64 { free(p); 0 } proc f(p: Pair) -> i64 { let x = first(p); par let a = g(x), b = h(p); a + b }"),
    ]);
}

#[test]
fn a_function_that_borrows_is_not_in_what_a_call_returns() {
    let decls = "type Op { op(run: (n: i64) -> i64) } type Both(T: Type) { both(a: T, n: i64) }
        fn same(ghost T: Type, x: T) -> T { x }
        fn twice(f: (n: i64) -> i64) -> (n: i64) -> i64 { fn(n: i64) => f(f(n)) }
        fn pack(f: (n: i64) -> i64) -> Op { Op.op(f) }
        fn pair(ghost T: Type, x: T) -> Both(T) { Both.both(x, 1) }
        fn call(f: (n: i64) -> i64) -> i64 { f(1) }";
    let cases = [
        ("ok", "fn f(ref s: Str) -> i64 { call(fn(n: i64) => n + Str.len(s)) }"),
        ("ok", "fn f(m: i64) -> i64 { let g = twice(fn(n: i64) => n + m); 0 }"),
        ("E4107", "fn f(ref s: Str) -> i64 { let g = twice(fn(n: i64) => n + Str.len(s)); 0 }"),
        ("E4107", "fn f(ref s: Str) -> i64 { let h = fn(n: i64) => n + Str.len(s); let g = twice(h); 0 }"),
        ("E4107", "fn f(s: Str) -> i64 { let g = same((n: i64) -> i64, fn(n: i64) => n + Str.len(s)); Str.drop(s); g(1) }"),
        ("E4107", "fn f(ref s: Str) -> i64 { let g = pack(fn(n: i64) => n + Str.len(s)); 0 }"),
        ("E4107", "fn f(ref s: Str) -> i64 { let g = pair((n: i64) -> i64, fn(n: i64) => n + Str.len(s)); 0 }"),
        ("ok", "fn f(ref s: Str) -> i64 { let n = Str.len(s); let g = pack(fn(m: i64) => n + m); 0 }"),
    ];
    let cases: Vec<(&str, String)> = cases.iter().map(|(c, s)| (*c, format!("{decls} {s}"))).collect();
    all(&cases.iter().map(|(c, s)| (*c, s.as_str())).collect::<Vec<_>>());
}

/// A data type computes the types of its fields, so with one argument it has a function in it and with another it has not. Both checkers
/// looked into it once, with the arguments that came first.
#[test]
fn a_type_is_another_one_with_other_arguments() {
    let decls = "fn G(n: i64) -> Type { if n == 0 { (a: i64) -> i64 } else { i64 } }
        type A(n: i64) : Type { a(x: G(n)) }
        type In(T: Type) : Type { in(x: T, n: i64) }
        type Of(n: i64) : Type { end, of(a: A(n), next: Of(n)) }
        type Next(n: i64) : Type { next(a: A(1), b: Of(n + 1)) }
        type Beside(n: i64, T: Type) : Type { beside(a: A(n), x: T) }
        type Two : Type { two(p: A(1), q: A(0)) }
        type Same : Type { same(p: A(1), q: A(1), r: A(2 - 1)) }
        type Far : Type { far(p: A(1), q: In(In(A(0)))) }
        type Deep : Type { deep(k: i64, p: In(A(1)), q: A(1)) }
        rec {
          fn Fun(n: i64) -> Type decreases n { if n <= 0 { (a: i64) -> i64 } else { Num(n - 1) } }
          fn Num(n: i64) -> Type decreases n { if n <= 0 { i64 } else { Fun(n - 1) } }
        }
        type Turn(n: i64) : Type { turn(x: Fun(n)) }
        type Lists : Type { lists(p: In(i64), q: In(Bool), r: In(In(i64))) }";
    let call = |ty: &str| {
        format!("{decls} proc g(f: (a: i64) -> i64) -> {ty} {{ g(f) }} proc f(ref s: Str) -> i64 {{ let r = g(fn(a: i64) => a + Str.len(s)); 0 }}")
    };
    let cases = [
        ("E4107", call("A(0)")),
        ("ok", call("A(1)")),
        // Computed by functions of a group.
        ("E4107", call("Turn(2)")),
        ("E4107", call("Two")),
        ("E4107", call("Far")),
        ("ok", call("Same")),
        // The second `A(1)` stands under fewer variables than the first.
        ("ok", call("Deep")),
        ("ok", call("Lists")),
        ("ok", call("Of(1)")),
        ("E4107", call("Of(0)")),
        ("E4107", call("Next(-1)")),
        ("ok", call("Next(1)")),
        // One in another one of the same name.
        ("ok", call("Beside(1, Beside(2, i64))")),
        ("E4107", call("Beside(1, Beside(0, i64))")),
        ("E4107", call("Beside(1, Beside(2, (a: i64) -> i64))")),
    ];
    all(&cases.iter().map(|(c, s)| (*c, s.as_str())).collect::<Vec<_>>());
}

/// Each line makes a view out of the one before in two ways. The list of what it is a part of got twice as long with each: 24 lines
/// took a gigabyte.
#[test]
fn a_view_of_a_view_has_no_more_owners() {
    let line = "let p = if length(p) < 9 { longer(p, p) } else { p }; let p = match both(p, p) { pair(a, b) => longer(a, b) };";
    let round = "loop (ref x: Str = p, i: i64 = 0) -> Str { if i < 3 { continue(longer(x, p), i + 1) } else if i < 4 { break(p) } else { break(x) } }";
    let start = std::time::Instant::now();
    views(&[("ok", &format!("proc f(ref s: Str) -> i64 {{ let p = s; {} let p = {round}; length(p) }}", line.repeat(200)))]);
    assert!(start.elapsed().as_secs() < 60, "{:?}", start.elapsed());
}

/// A constant is a place that nobody owns (3.7, 7.3).
#[test]
fn constants_are_only_lent() {
    const HEAD: &str = "type L : Own { l(name: Str, n: i64) }\nconst S: Str = \"s\";\nconst W: L = L.l(\"w\", 3);\nconst N: i64 = 3;\n\
                        const T: vec.Table(i64, _) = [2, 3];\nconst V: vec.Table(Str, _) = [\"a\", \"b\"];\nfn size(ref s: Str) -> i64 { Str.len(s) }\n";
    let cases = [
        ("ok", "fn f() -> i64 { T[1] + vec.len(T) + size(S) + size(W.name) + size(V[1]) + N }"),
        ("ok", "fn f() -> i64 { match W { l(name, n) => size(name) + n } }"),
        ("ok", "fn f() -> i64 { size(S) + size(S) }"),
        ("ok", "proc f() -> i64 { loop (i: i64 = 0) -> i64 where 0 <= i { if i < 2 { continue(i + size(S) + 1) } else { break(i) } } }"),
        ("ok", "proc g(ref s: Str) -> i64 { size(s) }\nproc f() -> i64 { par let a = g(S), b = g(S); a + b }"),
        // With a name, in a view, as the end of one, and as a result.
        ("ok", "fn f() -> i64 { let x = S; let y = x; let w = W; size(x) + size(y) + size(w.name) }"),
        ("ok", "fn f(ref l: L, b: Bool) -> ref Str { if b { l.name } else { S } }"),
        ("ok", "fn f(l: L, b: Bool) -> i64 { let x = if b { W } else { l }; let n = x.n; let l(name, m) = l; Str.drop(name); n }"),
        ("E4100", "fn f(l: L, b: Bool) -> i64 { let x = if b { W } else { l }; let l(name, m) = l; Str.drop(name); x.n }"),
        ("E4103", "fn f() -> Str { let x = S; x }"),
        ("E4103", "fn f() -> i64 { let x = W; match x { l(name, n) => { Str.drop(name); n } } }"),
        // What is around it keeps its rules.
        ("E4101", "fn f(s: Str) -> i64 { size(S) + size(s) }"),
    ];
    let texts: Vec<(&str, String)> = cases.iter().map(|(code, src)| (*code, format!("{HEAD}{src}"))).collect();
    all(&texts.iter().map(|(code, src)| (*code, src.as_str())).collect::<Vec<_>>());
}

/// Cases of code `g` that sees only `T`: refused where `T` gets a type with a function in it, and accepted with a number for it.
fn given(decls: &str, cases: &[(&str, &str, &str)]) {
    let mut all_of_them = Vec::new();
    for (g, bad, right) in cases {
        all_of_them.push(("E4107", with_functions(&format!("{decls} {g} fn bad() -> i64 {{ {bad} }}"))));
        all_of_them.push(("ok", with_functions(&format!("{decls} {g} fn right() -> i64 {{ {right} }}"))));
    }
    all(&all_of_them.iter().map(|(c, s)| (*c, s.as_str())).collect::<Vec<_>>());
}

const TYPES: &str = "type Hold { hold(f: $F) } type Two(A: Type, B: Type) { two(a: A, b: B) } type Opt(T: Type) { no, yes(x: T) } \
    type Is : Type(1) { is(T: Type) } fn un(b: Is) -> Type { match b { is(T) => T } }";

/// Rule 9 where a function gives back the one that it is given, and the code between sees only `T`. Both checkers accepted these.
#[test]
fn a_type_that_is_given_hides_no_function_that_is_handed_on() {
    let g = "fn g(ghost T: Type, k: (f: $F) -> T, use: (r: T) -> i64) -> i64 $<k($L); T; use(r)>$";
    let pair = "fn g(ghost T: Type, k: (ghost A: Type, x: A, f: $F) -> Two(A, T), use: (r: T) -> i64) -> i64 \
                $<k(i64, 1, $L); Two(i64, T); match r { two(a, b) => use(b) }>$";
    let family = "fn g(ghost W: (i: i64) -> Type, k: (f: $F) -> W(0), use: (r: W(0)) -> i64) -> i64 $<k($L); W(0); use(r)>$";
    let of_type = "fn g(ghost W: (X: Type) -> Type, k: (f: $F) -> W(i64), use: (r: W(i64)) -> i64) -> i64 $<k($L); W(i64); use(r)>$";
    let any = "type Any : Type(1) { any(A: Type, x: A, use: (x: A) -> i64) } \
               fn g(ghost T: Type(1), k: (f: $F) -> T, use: (r: T) -> i64) -> i64 $<k($L); T; use(r)>$";
    let twice = "fn g(ghost T: Type, k: (f: $F) -> T, use: (r: T) -> i64) -> i64 $<k($L); T; use(r)>$ \
                 fn mid(ghost T: Type, k: (f: $F) -> T, use: (r: T) -> i64) -> i64 { g(T, k, use) }";
    let other = "fn g(ghost T: Type, k: (ghost A: Type, x: A, back: (x: A) -> $F) -> T, use: (r: T) -> i64) -> i64 \
                 $<k($F, $L, fn(x: $F) => x); T; use(r)>$";
    let choice = "fn pick(b: Bool) -> Type { if b { $F } else { i64 } } \
                  fn at(ghost T: Type, k: (f: $F) -> Two(i64, T), use: (r: T) -> i64) -> i64 $<k($L); Two(i64, T); match r { two(a, b) => use(b) }>$ \
                  fn g(ghost T: Type, b: Bool, k: (f: $F) -> Two(pick(b), T), use: (r: T) -> i64) -> i64 { \
                  (match b as z returns (k: (f: $F) -> Two(pick(z), T)) -> i64 { true => fn(k: (f: $F) -> Two($F, T)) => 0, \
                  false => fn(k: (f: $F) -> Two(i64, T)) => at(T, k, use) })(k) }";
    // The code may see that a function comes back, and lose what comes with it.
    let beside = "fn g(ghost T: Type, k: (f: $F) -> Two($F, T), use: (r: T) -> i64) -> i64 { \
                  let c = fn(f: $F) => match k(f) { two(a, b) => b }; $<c($L); T; use(r)>$ }";
    let inside =
        "fn g(ghost T: Type, k: (h: Hold) -> T, use: (r: T) -> i64) -> i64 { let c = fn(f: $F) => k(Hold.hold(f)); $<c($L); T; use(r)>$ }";
    let own = "fn g(ghost T: Own, k: (f: $F) -> T, use: (r: T) -> i64) -> i64 $<k($L); T; use(r)>$";
    given(
        TYPES,
        &[
            (
                beside,
                "g($F, fn(f: $F) => Two.two($F, $F, f, f), $U)",
                "g(i64, fn(f: $F) => Two.two($F, i64, fn(n: i64) => n, f(1)), fn(r: i64) => r)",
            ),
            (
                inside,
                "g($F, fn(h: Hold) => match h { hold(f) => f }, $U)",
                "g(i64, fn(h: Hold) => match h { hold(f) => f(1) }, fn(r: i64) => r)",
            ),
            (own, "g($F, fn(f: $F) => f, $U)", "g(i64, fn(f: $F) => f(1), fn(r: i64) => r)"),
            // The function itself, a value that it is in, and one that only the code of the other function calls.
            (g, "g($F, fn(f: $F) => f, $U)", "g(i64, fn(f: $F) => f(1), fn(r: i64) => r)"),
            (
                g,
                "g(Hold, fn(f: $F) => Hold.hold(f), fn(h: Hold) => match h { hold(f) => f(1) })",
                "g(Bool, fn(f: $F) => f(1) == 2, fn(r: Bool) => 1)",
            ),
            (g, "g($F, fn(f: $F) => fn(n: i64) => f(n), $U)", "g(Opt(i64), fn(f: $F) => Opt.yes(i64, f(1)), fn(r: Opt(i64)) => 1)"),
            (g, "let p = g($F); p(fn(f: $F) => f, $U)", "let p = g(i64); p(fn(f: $F) => f(1), fn(r: i64) => r)"),
            (twice, "mid($F, fn(f: $F) => f, $U)", "mid(i64, fn(f: $F) => f(1), fn(r: i64) => r)"),
            // Beside another type, that each call chooses or that is decided later.
            (
                pair,
                "g($F, fn(ghost A: Type, x: A, f: $F) => Two.two(A, $F, x, f), $U)",
                "g(i64, fn(ghost A: Type, x: A, f: $F) => Two.two(A, i64, x, f(1)), fn(r: i64) => r)",
            ),
            (
                choice,
                "g($F, false, fn(f: $F) => Two.two(i64, $F, 1, f), $U)",
                "g(i64, false, fn(f: $F) => Two.two(i64, i64, 1, f(1)), fn(r: i64) => r)",
            ),
            // A function that gives types.
            (family, "g(fn(i: i64) => $F, fn(f: $F) => f, $U)", "g(fn(i: i64) => i64, fn(f: $F) => f(1), fn(r: i64) => r)"),
            (of_type, "g(fn(X: Type) => $F, fn(f: $F) => f, $U)", "g(fn(X: Type) => X, fn(f: $F) => f(1), fn(r: i64) => r)"),
            // A value with a type of its own in it, of which nobody says what it is.
            (
                any,
                "g(Any, fn(f: $F) => Any.any($F, f, $U), fn(r: Any) => match r { any(A, x, use) => use(x) })",
                "g(Is, fn(f: $F) => Is.is($F), fn(r: Is) => 1)",
            ),
            // The function is given as something of another type, with one that makes it what it was.
            (
                other,
                "g($F, fn(ghost A: Type, x: A, back: (x: A) -> $F) => back(x), $U)",
                "g(i64, fn(ghost A: Type, x: A, back: (x: A) -> $F) => back(x)(1), fn(r: i64) => r)",
            ),
        ],
    );
}

/// Rule 9 where nothing is given back, and another function gets the `T`: it returns it as whatever the call wants.
#[test]
fn a_type_that_is_given_hides_no_function_that_goes_to_another_one() {
    let g = "fn g(ghost T: Type, k: (ghost R: Type, f: $F, to: (r: T) -> R) -> R, use: (r: T) -> i64) -> i64 $<k(T, $L, fn(r: T) => r); T; use(r)>$";
    let curried = "fn g(ghost T: Type, k: (f: $F) -> ((ghost R: Type, to: (r: T) -> R) -> R), use: (r: T) -> i64) -> i64 \
                   $<k($L, T, fn(r: T) => r); T; use(r)>$";
    let data = "type Sink(T: Type, R: Type) { sink(to: (r: T) -> R) } \
                fn g(ghost T: Type, k: (ghost R: Type, f: $F, to: Sink(T, R)) -> R, use: (r: T) -> i64) -> i64 $<k(T, $L, Sink.sink(T, T, fn(r: T) => r)); T; use(r)>$";
    let chosen = "fn g(ghost T: Type, k: (ghost b: Is, f: $F, to: (r: T) -> un(b)) -> un(b), use: (r: T) -> i64) -> i64 \
                  $<k(Is.is(T), $L, fn(r: T) => r); T; use(r)>$";
    let beside = "fn g(ghost T: Type, k: (ghost R: Type, f: $F, to: (r: T) -> R) -> Two($F, R), use: (r: T) -> i64) -> i64 { \
                  let c = fn(f: $F) => match k(T, f, fn(r: T) => r) { two(a, b) => b }; $<c($L); T; use(r)>$ }";
    let in_data = "type Sink(T: Type, b: Is) { sink(c: (r: T) -> un(b)) } \
                   fn g(ghost T: Type, k: (ghost b: Is, f: $F, c: Sink(T, b)) -> un(b), use: (r: T) -> i64) -> i64 \
                   $<k(Is.is(T), $L, Sink.sink(T, Is.is(T), fn(r: T) => r)); T; use(r)>$";
    // What is lent here is the text, and `h` makes the function that borrows it.
    let lent = "fn g(ghost T: Type, k: (ghost R: Type, ref s: Str, to: (r: T) -> R) -> R, use: (r: T) -> i64) -> i64 $<k(T, s, fn(r: T) => r); T; use(r)>$ \
                fn h(ghost R: Type, ref s: Str, to: (r: $F) -> R) -> R { to($L) } fn n(ghost R: Type, ref s: Str, to: (r: i64) -> R) -> R { to(Str.len(s)) }";
    given(
        TYPES,
        &[
            (
                g,
                "g($F, fn(ghost R: Type, f: $F, to: (r: $F) -> R) => to(f), $U)",
                "g(i64, fn(ghost R: Type, f: $F, to: (r: i64) -> R) => to(f(1)), fn(r: i64) => r)",
            ),
            (
                curried,
                "g($F, fn(f: $F) => fn(ghost R: Type, to: (r: $F) -> R) => to(f), $U)",
                "g(i64, fn(f: $F) => fn(ghost R: Type, to: (r: i64) -> R) => to(f(1)), fn(r: i64) => r)",
            ),
            (
                data,
                "g($F, fn(ghost R: Type, f: $F, to: Sink($F, R)) => match to { sink(to) => to(f) }, $U)",
                "g(i64, fn(ghost R: Type, f: $F, to: Sink(i64, R)) => match to { sink(to) => to(f(1)) }, fn(r: i64) => r)",
            ),
            (
                chosen,
                "g($F, fn(ghost b: Is, f: $F, to: (r: $F) -> un(b)) => to(f), $U)",
                "g(i64, fn(ghost b: Is, f: $F, to: (r: i64) -> un(b)) => to(f(1)), fn(r: i64) => r)",
            ),
            (
                beside,
                "g($F, fn(ghost R: Type, f: $F, to: (r: $F) -> R) => Two.two($F, R, f, to(f)), $U)",
                "g(i64, fn(ghost R: Type, f: $F, to: (r: i64) -> R) => Two.two($F, R, fn(n: i64) => n, to(f(1))), fn(r: i64) => r)",
            ),
            (
                in_data,
                "g($F, fn(ghost b: Is, f: $F, c: Sink($F, b)) => match c { sink(c) => c(f) }, $U)",
                "g(i64, fn(ghost b: Is, f: $F, c: Sink(i64, b)) => match c { sink(c) => c(f(1)) }, fn(r: i64) => r)",
            ),
            (lent, "g($F, h, $U)", "g(i64, n, fn(r: i64) => r)"),
            (lent, "$<h(Hold, s, fn(r: $F) => Hold.hold(r)); Hold; match r { hold(f) => f(1) }>$", "$<h(i64, s, $U); i64; r>$"),
        ],
    );
}

/// Rule 9 where an equation, or a type that is not known, tells the code which type `T` is: it makes a `T` of a function by itself.
#[test]
fn a_type_with_a_function_is_not_told_to_code_that_cannot_see_it() {
    let decls = format!(
        "{TYPES} fn conv(ghost T: Type, ghost h: Eq(Type, $F, T), f: $F) -> T {{ Eq.elim(Type, $F, T, fn(X: Type, e: Eq(Type, $F, X)) => X, h, f) }} \
         type Same(T: Type) : Type(1) {{ same(ghost h: Eq(Type, $F, T)) }} type Box(A: Type, B: Type) : Type(1) {{ box(ghost p: Same(B), n: A) }} \
         type Of(b: Is) : Type(1) {{ of(ghost h: Eq(Type, $F, un(b))) }} type Num(T: Type) : Type(1) {{ num(ghost h: Eq(Type, i64, T)) }}"
    );
    let equation = "fn g(ghost T: Type, ghost h: Eq(Type, $F, T), use: (r: T) -> i64) -> i64 $<conv(T, h, $L); T; use(r)>$";
    let in_value = "fn g(ghost T: Type, ghost p: Same(T), use: (r: T) -> i64) -> i64 $<conv(T, match p { same(h) => h }, $L); T; use(r)>$";
    let deeper = "fn g(ghost T: Type, ghost p: Box(i64, T), use: (r: T) -> i64) -> i64 \
                  $<conv(T, match p { box(q, n) => match q { same(h) => h } }, $L); T; use(r)>$";
    let computed =
        "fn g(ghost T: Type, ghost p: Of(Is.is(T)), use: (r: T) -> i64) -> i64 $<conv(T, match p { of(h) => h }, $L); T; use(r)>$";
    let of_values = "fn g(ghost T: Type, ghost h: Eq(Is, Is.is($F), Is.is(T)), use: (r: T) -> i64) -> i64 \
                     $<conv(T, Eq.elim(Is, Is.is($F), Is.is(T), fn(X: Is, e: Eq(Is, Is.is($F), X)) => Eq(Type, $F, un(X)), h, refl(Type, $F)), $L); T; use(r)>$";
    let by_call = "fn g(ghost T: Type, ghost h: (n: i64) -> Eq(Type, $F, T), use: (r: T) -> i64) -> i64 $<conv(T, h(1), $L); T; use(r)>$";
    let family = "fn g(ghost T: Type, ghost h: Eq((i: i64) -> Type, fn(i: i64) => $F, fn(i: i64) => T), use: (r: T) -> i64) -> i64 \
                  $<conv(T, Eq.elim((i: i64) -> Type, fn(i: i64) => $F, fn(i: i64) => T, \
                  fn(X: (i: i64) -> Type, e: Eq((i: i64) -> Type, fn(i: i64) => $F, X)) => Eq(Type, $F, X(0)), h, refl(Type, $F)), $L); T; use(r)>$";
    let turned = "fn sym(ghost A: Type(1), ghost a: A, ghost b: A, ghost h: Eq(A, a, b)) -> Eq(A, b, a) { \
                  Eq.elim(A, a, b, fn(y: A, e: Eq(A, a, y)) => Eq(A, y, a), h, refl(A, a)) } \
                  fn g(ghost T: Type, ghost h: Eq(Type, T, $F), use: (r: T) -> i64) -> i64 $<conv(T, sym(Type, T, $F, h), $L); T; use(r)>$";
    let under = "fn g(ghost T: Type, ghost h: Eq(Type, (f: $F) -> $F, (f: $F) -> T), use: (r: T) -> i64) -> i64 { \
                 let c: (f: $F) -> T = Eq.elim(Type, (f: $F) -> $F, (f: $F) -> T, fn(X: Type, e: Eq(Type, (f: $F) -> $F, X)) => X, h, fn(f: $F) => f); \
                 $<c($L); T; use(r)>$ }";
    let leibniz = "fn g(ghost T: Type, l: (ghost Q: (X: Type) -> Type, x: Q($F)) -> Q(T), use: (r: T) -> i64) -> i64 { \
                   let c: (f: $F) -> T = l(fn(X: Type) => (f: $F) -> X, fn(f: $F) => f); $<c($L); T; use(r)>$ }";
    let unknown =
        "fn g(ghost W: (X: Type) -> Type, ghost T: Type, k: W(T), c: (ghost X: Type, k: W(X), f: $F) -> X, use: (r: T) -> i64) -> i64 \
                   $<c(T, k, $L); T; use(r)>$";
    let refused = [
        (equation, "g($F, refl(Type, $F), $U)"),
        (in_value, "g($F, Same.same($F, refl(Type, $F)), $U)"),
        (deeper, "g($F, Box.box(i64, $F, Same.same($F, refl(Type, $F)), 1), $U)"),
        (computed, "g($F, Of.of(Is.is($F), refl(Type, $F)), $U)"),
        (of_values, "g($F, refl(Is, Is.is($F)), $U)"),
        (by_call, "g($F, fn(n: i64) => refl(Type, $F), $U)"),
        (family, "g($F, refl((i: i64) -> Type, fn(i: i64) => $F), $U)"),
        (turned, "g($F, refl(Type, $F), $U)"),
        (under, "g($F, refl(Type, (f: $F) -> $F), $U)"),
        (leibniz, "g($F, fn(ghost Q: (X: Type) -> Type, x: Q($F)) => x, $U)"),
        (unknown, "g(fn(X: Type) => (f: $F) -> X, $F, fn(f: $F) => f, fn(ghost X: Type, k: (f: $F) -> X, f: $F) => k(f), $U)"),
    ];
    let to_number = "Eq.elim(Type, i64, T, fn(X: Type, e: Eq(Type, i64, X)) => X";
    let number = format!("fn g(ghost T: Type, ghost h: Eq(Type, i64, T), use: (r: T) -> i64) -> i64 {{ use({to_number}, h, 1)) }}");
    let kept =
        format!("fn g(ghost T: Type, ghost p: Num(T), use: (r: T) -> i64) -> i64 {{ use({to_number}, match p {{ num(h) => h }}, 1)) }}");
    let accepted = [
        (number.as_str(), "g(i64, refl(Type, i64), fn(r: i64) => r)"),
        (kept.as_str(), "g(i64, Num.num(i64, refl(Type, i64)), fn(r: i64) => r)"),
        (unknown, "g(fn(X: Type) => X, i64, 1, fn(ghost X: Type, k: X, f: $F) => k, fn(r: i64) => r)"),
        // An equation between numbers says nothing of a type that they were computed for, and neither does a type about a number.
        (
            "fn g(ghost T: Type, ref v: vec.Vec(T), ghost h: Eq(i64, vec.len(T, v), vec.len(T, v)), ghost P: (n: i64) -> Type, ghost p: P(vec.len(T, v))) -> i64 { 1 }",
            "{ let v = vec.new(Hold); let n = g(Hold, v, refl(i64, vec.len(Hold, v)), fn(n: i64) => Eq(i64, n, n), refl(i64, vec.len(Hold, v))); vec.drop(Hold, v); n }",
        ),
        // What is known here of `W` is not hidden in what it gives.
        (
            "fn g(ghost W: (X: Type) -> Type, ghost T: Type, x: W(T), use: (x: W(T)) -> i64) -> i64 { use(x) }",
            "g(fn(X: Type) => Opt(X), $F, Opt.no($F), fn(x: Opt($F)) => 1)",
        ),
    ];
    let of = |code: &'static str, (g, call): &(&str, &str)| (code, with_functions(&format!("{decls} {g} fn f() -> i64 {{ {call} }}")));
    let cases: Vec<_> = refused.iter().map(|c| of("E4107", c)).chain(accepted.iter().map(|c| of("ok", c))).collect();
    all(&cases.iter().map(|(c, s)| (*c, s.as_str())).collect::<Vec<_>>());
}

/// Rule 9 for a type that nobody can be asked about: it was read from a field. An unknown function may give one of these back.
#[test]
fn a_type_from_a_field_may_be_a_function() {
    let inner = "fn at(ghost T: Type, k: (f: $F) -> T, use: (r: T) -> i64) -> i64 $<k($L); T; use(r)>$";
    let over = |arm: &str| {
        format!(
            "fn f(b: Is, k: (f: $F) -> un(b), use: (r: un(b)) -> i64) -> i64 {{ \
             (match b as z returns (k: (f: $F) -> un(z), use: (r: un(z)) -> i64) -> i64 {{ is(T) => fn(k: (f: $F) -> T, use: (r: T) -> i64) => {arm} }})(k, use) }}"
        )
    };
    let lent = |arm: &str| {
        format!(
            "fn f(b: Is, k: (ref s: Str) -> un(b), use: (r: un(b)) -> i64) -> i64 {{ \
             (match b as z returns (k: (ref s: Str) -> un(z), use: (r: un(z)) -> i64) -> i64 {{ is(T) => fn(k: (ref s: Str) -> T, use: (r: T) -> i64) => {arm} }})(k, use) }}"
        )
    };
    let opt = "fn in_opt(b: Is) -> Type { match b { is(T) => Opt(T) } } \
               fn f(b: Is, k: (f: $F) -> in_opt(b), use: (r: in_opt(b)) -> i64) -> i64";
    let cases = [
        ("E4107", over("$<k($L); T; use(r)>$")),
        ("E4107", format!("{inner} {}", over("at(T, k, use)"))),
        ("E4107", lent("$<k(s); T; use(r)>$")),
        // This one is a parameter. Who gives it is asked.
        ("ok", format!("{opt} $<k($L); in_opt(b); use(r)>$")),
        ("ok", format!("{opt} $<k($L); in_opt(b); use(r)>$ fn g() -> i64 {{ f(Is.is(i64), fn(f: $F) => Opt.yes(i64, f(1)), fn(r: Opt(i64)) => 1) }}")),
        ("E4107", format!("{opt} $<k($L); in_opt(b); use(r)>$ fn g() -> i64 {{ f(Is.is($F), fn(f: $F) => Opt.yes($F, f), fn(r: Opt($F)) => 1) }}")),
        ("E4107", "type Any : Type(1) { any(A: Type, x: A) } fn f(k: (f: $F) -> Any) -> i64 $<k($L); Any; 1>$".into()),
        ("E4107", "type Any : Type(1) { any(ghost A: Type, x: A) } fn g(ghost T: Type(1), k: (ghost A: Type, x: A, f: $F) -> T) -> i64 $<k($F, fn(n: i64) => n, $L); T; 1>$ \
                   fn f() -> i64 { g(Any, fn(ghost A: Type, x: A, f: $F) => Any.any(A, x)) }".into()),
        // What nobody gives something that borrows.
        ("ok", over("use(k(fn(n: i64) => n))")),
        ("ok", format!("{opt} {{ use(k(fn(n: i64) => n)) }}")),
        // A declaration says itself what it does, for every type.
        ("ok", "type Kind : Type(1) { any(T: Type), number } fn Of(k: Kind) -> Type { match k { any(T) => T, number => i64 } } \
                fn same(ghost T: Type, ref s: Str, x: T) -> T { x } \
                fn f(k: Kind) -> (ref s: Str, x: Of(k)) -> Of(k) { match k as k returns (ref s: Str, x: Of(k)) -> Of(k) { \
                any(T) => fn(ref s: Str, x: T) => same(T, s, x), number => fn(ref s: Str, x: i64) => x } }".into()),
    ];
    let cases: Vec<_> = cases.iter().map(|(c, s)| (*c, with_functions(&format!("{TYPES} {s}")))).collect();
    all(&cases.iter().map(|(c, s)| (*c, s.as_str())).collect::<Vec<_>>());
}

/// The other places that give types: an interface, the variables of a loop, a type function that is not computed, a refinement, and a
/// type parameter that is itself the argument for one.
#[test]
fn every_place_that_gives_a_type_is_asked() {
    let g = "fn g(ghost T: Type, k: (f: $F) -> T, use: (r: T) -> i64) -> i64 $<k($L); T; use(r)>$";
    let keep = "interface Keep(T: Type) { fn keep(x: T, f: $F) -> T; fn ask(x: T) -> i64; } \
                fn all(ghost T: Type, x: T) -> i64 where T: Keep $<Keep.keep(x, $L); T; Keep.ask(r)>$";
    let wrap = "fn wrap(n: i64, T: Type) -> Type decreases n { if n <= 0 { T } else { wrap(n - 1, T) } } \
                fn w(ghost T: Type, n: i64, k: (f: $F) -> wrap(n, T), use: (r: wrap(n, T)) -> i64) -> i64 $<k($L); wrap(n, T); use(r)>$";
    let sel = "fn Sel(b: Bool, T: Type) -> Type { if b { $F } else { T } } \
               fn s(ghost T: Type, b: Bool, k: (f: $F) -> Sel(b, T)) -> i64 { \
               (match b as z returns (k: (f: $F) -> Sel(z, T)) -> i64 { true => fn(k: (f: $F) -> $F) => 0, false => fn(k: (f: $F) -> T) => $<k($L); T; 1>$ })(k) }";
    let procs = "proc g(ghost T: Type, k: proc(f: proc(n: i64) -> i64) -> T, use: proc(r: T) -> i64) -> i64 \
                 $<k(proc(n: i64) => Str.len(s) + n); T; use(r)>$";
    let tie =
        "fn conv(ghost T: Type, ghost h: Eq(Type, $F, T), f: $F) -> T { Eq.elim(Type, $F, T, fn(X: Type, e: Eq(Type, $F, X)) => X, h, f) }";
    let cases = [
        ("E4107", format!("{keep} instance Keep(Hold) {{ fn keep(x, f) {{ Hold.hold(f) }} fn ask(x) {{ match x {{ hold(f) => f(1) }} }} }} fn f() -> i64 {{ all(Hold.hold(fn(n: i64) => n)) }}")),
        ("ok", format!("{keep} instance Keep(i64) {{ fn keep(x, f) {{ f(x) }} fn ask(x) {{ x }} }} fn f() -> i64 {{ all(1) }}")),
        ("E4107", "proc f() -> i64 { loop (ghost T: Type = $F, k: (f: $F) -> T = fn(f: $F) => f, use: (r: T) -> i64 = $U) -> i64 { \
                   let s = Str.from_i64(1); let r: T = k($L); Str.drop(s); break(use(r)) } }".into()),
        // Here it is a number, and nobody looks.
        ("E4107", "proc f() -> i64 { loop (ghost T: Type = i64, k: (f: $F) -> T = fn(f: $F) => f(1), use: (r: T) -> i64 = fn(r: i64) => r) -> i64 { \
                let s = Str.from_i64(1); let r: T = k($L); Str.drop(s); break(use(r)) } }".into()),
        ("E4107", format!("{tie} proc f() -> i64 {{ loop (ghost T: Type = $F, ghost h: Eq(Type, $F, T) = refl(Type, $F), use: (r: T) -> i64 = $U) -> i64 {{ \
                   let s = Str.from_i64(1); let r: T = conv(T, h, $L); Str.drop(s); break(use(r)) }} }}")),
        ("E4107", format!("{wrap} fn f(n: i64, k: (f: $F) -> wrap(n, Hold), use: (r: wrap(n, Hold)) -> i64) -> i64 {{ w(Hold, n, k, use) }}")),
        ("ok", format!("{wrap} fn f(n: i64, k: (f: $F) -> wrap(n, i64), use: (r: wrap(n, i64)) -> i64) -> i64 {{ w(i64, n, k, use) }}")),
        ("E4107", format!("{g} type Good = Hold where match self {{ hold(f) => f(1) == f(1) }}; fn f(k: (f: $F) -> Good, use: (r: Good) -> i64) -> i64 {{ g(Good, k, use) }}").replace("}; fn f", "} fn f")),
        ("E4107", format!("{sel} fn f() -> i64 {{ s($F, false, fn(f: $F) => f) }}")),
        ("ok", format!("{sel} fn f() -> i64 {{ s(i64, false, fn(f: $F) => f(1)) }}")),
        ("E4107", format!("{procs} proc f() -> i64 {{ g(proc(n: i64) -> i64, proc(f: proc(n: i64) -> i64) => f, proc(r: proc(n: i64) -> i64) => r(1)) }}")),
        ("ok", format!("{procs} proc f() -> i64 {{ g(i64, proc(f: proc(n: i64) -> i64) => f(1), proc(r: i64) => r) }}")),
        // `T` is a type with a function in it, and no function that is given one gives it back.
        ("ok", "fn w(ref v: vec.Vec(i64)) -> Hold { vec.fold(i64, Hold, v, Hold.hold(fn(n: i64) => n), fn(acc: Hold, ref x: i64) => match acc { hold(f) => Hold.hold(fn(n: i64) => f(n) + x) }) }".into()),
        ("ok", "fn t(ghost T: Type, x: T, any: (x: T, p: (y: T) -> Bool) -> Bool) -> Bool { any(x, fn(y: T) => true) } \
                fn f(h: Hold) -> Bool { t(Hold, h, fn(x: Hold, p: (y: Hold) -> Bool) => p(x)) }".into()),
        ("ok", "fn t(ghost T: Type, x: T, all: (ghost R: Type, x: T, r: R, to: (r: R) -> R) -> R) -> i64 { all(i64, x, 1, fn(n: i64) => n) } \
                fn f(h: Hold) -> i64 { t(Hold, h, fn(ghost R: Type, x: Hold, r: R, to: (r: R) -> R) => to(r)) }".into()),
        ("ok", "fn t(ghost T: Type, n: i64, make: (n: i64) -> T, use: (r: T) -> i64) -> i64 { use(make(n)) } fn f() -> i64 { t($F, 1, fn(m: i64) => fn(n: i64) => n + m, $U) }".into()),
        // The function that owns a text gives a value with a function in it, which cannot be the function waiting for more.
        ("ok", "fn t(ghost T: Type, s: Str, make: (s: Str) -> T, use: (r: T) -> i64) -> i64 { use(make(s)) } \
                fn f(s: Str) -> i64 { t(Hold, s, fn(s: Str) => { let m = Str.len(s); Str.drop(s); Hold.hold(fn(n: i64) => n + m) }, fn(h: Hold) => 1) }".into()),
        // The code that is written for the function type sees it.
        ("E4107", "fn f(k: (f: $F) -> $F) -> i64 $<k($L); $F; r(1)>$".into()),
        ("ok", "fn f(k: (f: $F) -> $F) -> i64 { let m = 1; k(fn(n: i64) => n + m)(1) }".into()),
    ];
    let cases: Vec<_> = cases.iter().map(|(c, s)| (*c, with_functions(&format!("{TYPES} {s}")))).collect();
    all(&cases.iter().map(|(c, s)| (*c, s.as_str())).collect::<Vec<_>>());
}
