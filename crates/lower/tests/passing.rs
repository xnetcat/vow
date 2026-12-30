//! `e?` (docs/LANGUAGE.md 6.9) on all three targets: what it passes on, in which order things run,
//! and that nothing is lost or freed twice on any way out (the interpreter checks for leaks). Where a
//! `?` may stand is tested in `crates/syntax/tests/hoist.rs`.

mod common;
use common::*;
use vow_core::Diag;

const FILES: [&str; 6] = ["std/vec.vow", "std/option.vow", "std/list.vow", "std/table/key.vow", "std/table.vow", "std/map.vow"];

const TYPES: &str = r#"
type Num { ok(n: i64), error(code: i64) }
type Text : Own { ok(text: Str), error(code: i64) }
type Why : Own { ok(n: i64), error(why: Str) }
type Texts : Own { ok(all: vec.Vec(Str)), error(code: i64) }
type Done { ok, error(code: i64) }
type Opt { some(n: i64), none }
type Res(T: Own, E: Own) : Own { ok(value: T), error(why: E) }
// Says when it is freed, and is no result, so that nothing else frees it.
type Loud : Own { loud(name: i64, held: Str) }
proc Loud.free(x: Loud) -> Unit { let loud(name, held) = x; io.print_str("free "); io.print_i64(name); Str.drop(held) }
type Token : Own { token }

proc loud(name: i64) -> Loud { Loud.loud(name, Str.from_i64(name)) }
proc num(n: i64) -> Num { io.print_str("num "); io.print_i64(n); if n < 10 { Num.ok(n) } else { Num.error(n) } }
proc text(n: i64) -> Text { if n < 10 { Text.ok(Str.from_i64(n)) } else { Text.error(n) } }
proc why(n: i64) -> Why { if n < 10 { Why.ok(n) } else { Why.error(Str.from_i64(n)) } }
proc check(n: i64) -> Done { if n < 10 { Done.ok } else { Done.error(n) } }
fn small(n: i64) -> Num { if n < 10 { Num.ok(n) } else { Num.error(n) } }
fn less(n: i64) -> Opt { if n < 4 { Opt.none } else { Opt.some(n - 4) } }

proc show(r: Num) -> Unit { match r { ok(n) => io.print_i64(n), error(code) => { io.print_str("error "); io.print_i64(code) } } }
"#;

fn files(src: &str) -> Vec<&str> {
    FILES.iter().copied().chain([TYPES, src]).collect()
}

fn run(src: &str) -> String {
    let (out, code) = run_all_files(&files(src));
    assert_eq!(code, 0, "{out}");
    out.lines().collect::<Vec<_>>().join(", ")
}

fn wrong(src: &str) -> Vec<Diag> {
    match check_files(&files(src)) {
        Ok(_) => panic!("accepted: {src}"),
        Err(d) => d,
    }
}

/// `src` has exactly the error `code`, whose text has all of `words`.
fn refused(src: &str, code: &str, words: &[&str]) {
    let d = wrong(src);
    let text = d.iter().map(|d| format!("{}: {}\n{}", d.code, d.message, d.notes.join("\n"))).collect::<Vec<_>>().join("\n");
    assert_eq!(d.iter().map(|d| d.code).collect::<Vec<_>>(), [code], "{src}\n{text}");
    for w in words {
        assert!(text.contains(w), "no `{w}` for {src}\n{text}");
    }
}

/// The last value made is freed first, and only those that are alive.
#[test]
fn frees_what_is_alive() {
    let out = run("proc f(n: i64) -> Num {
  let a = loud(1);
  let x = num(n)?;
  let b = loud(2);
  let y = num(n + 5)?;
  Loud.free(a);
  let z = num(n + 9)?;
  Loud.free(b);
  Num.ok(x + y + z)
}
proc main() -> i64 { show(f(0)); show(f(3)); show(f(7)); show(f(11)); 0 }");
    let ok = "num 0, num 5, free 1, num 9, free 2, 14";
    let third = "num 3, num 8, free 1, num 12, free 2, error 12";
    let second = "num 7, num 12, free 2, free 1, error 12";
    assert_eq!(out, format!("{ok}, {third}, {second}, num 11, free 1, error 11"));
}

/// Everything before a `?` has run and nothing after it, and what an earlier argument owns is freed.
#[test]
fn arguments_run_in_order() {
    let out = run("proc both(a: Loud, n: i64, b: Loud) -> Num { Loud.free(a); Loud.free(b); Num.ok(n) }
proc f(n: i64, m: i64) -> Num { both(loud(n), num(n)? * num(m)?, loud(m)) }
proc main() -> i64 { show(f(2, 3)); show(f(2, 30)); show(f(20, 3)); 0 }");
    assert_eq!(out, "num 2, num 3, free 2, free 3, 6, num 2, num 30, free 2, error 30, num 20, free 20, error 20");
}

/// Containers with elements that are owned, copied or need a proc, and results in them.
#[test]
fn frees_containers() {
    let out = run("proc f(n: i64) -> Num {
  let numbers = vec.push(i64, vec.new(i64), 5);
  let louds = vec.push(Loud, vec.push(Loud, vec.new(Loud), loud(1)), loud(2));
  let deep = vec.push(vec.Vec(Str), vec.new(vec.Vec(Str)), vec.push(Str, vec.new(Str), Str.from_i64(n)));
  let listed: list.List(Loud) = list.List.cons(Loud, loud(3), list.List.nil(Loud));
  let some: option.Owned(Str) = option.Owned.some(Str, Str.from_i64(8));
  let map = map.set(i64, map.new(i64), \"a\", 1);
  let result: Res(Res(Loud, Str), vec.Vec(Loud)) = Res.ok(Res(Loud, Str), vec.Vec(Loud), Res.ok(Loud, Str, loud(5)));
  let other: Res(Loud, vec.Vec(Loud)) = Res.error(Loud, vec.Vec(Loud), vec.push(Loud, vec.new(Loud), loud(6)));
  let k = num(n)?;
  vec.drop(i64, numbers);
  vec.drain(Loud, louds, Loud.free);
  vec.free_all(vec.Vec(Str), deep, fn(v: vec.Vec(Str)) => vec.free_all(Str, v, Str.drop));
  list.drain(Loud, listed, Loud.free);
  option.free(Str, some, Str.drop);
  map.free(i64, map, fn(n: i64) => Unit.unit);
  match result { ok(r) => match r { ok(l) => Loud.free(l), error(s) => Str.drop(s) }, error(v) => vec.drain(Loud, v, Loud.free) };
  match other { ok(l) => Loud.free(l), error(v) => vec.drain(Loud, v, Loud.free) };
  Num.ok(k)
}
proc main() -> i64 { show(f(1)); show(f(10)); 0 }");
    let way = |n: i64, order: [i64; 5]| format!("num {n}, {}", order.map(|i| format!("free {i}")).join(", "));
    assert_eq!(out, [way(1, [2, 1, 3, 5, 6]), "1".into(), way(10, [6, 5, 3, 2, 1]), "error 10".into()].join(", "));
}

/// The failure may own something, and so may the success.
#[test]
fn passes_on_owned_values() {
    let out = run(
        "proc f(a: Loud, n: i64) -> Why { let x = why(n)?; let y = why(n + 5)?; Loud.free(a); Why.ok(x + y) }
proc shown(r: Why) -> Unit { match r { ok(n) => io.print_i64(n), error(why) => { io.print_str(\"why \"); io.print_str(why); io.print_str(\"\\n\"); Str.drop(why) } } }
proc g(n: i64) -> Text { let a = text(n)?; let b = text(n + 5)?; let c = Str.from_i64(Str.len(a) + Str.len(b) + 40); Str.drop(a); Str.drop(b); Text.ok(c) }
proc said(r: Text) -> Unit { match r { ok(s) => { io.print_i64(Str.len(s)); Str.drop(s) }, error(code) => { io.print_str(\"code \"); io.print_i64(code) } } }
proc main() -> i64 { shown(f(loud(1), 2)); shown(f(loud(2), 6)); shown(f(loud(3), 10)); said(g(1)); said(g(5)); said(g(12)); 0 }",
    );
    assert_eq!(out, "free 1, 9, free 2, why 11, free 3, why 10, 2, code 10, code 12");
}

/// A success without a value, one that is thrown away, one with a type written, and `some`.
#[test]
fn forms_of_let() {
    let out = run("proc f(n: i64) -> Num { check(n)?; num(n)?; let x: i64 = num(n + 1)?; let _ = check(n)?; Num.ok(num(x)? + 1) }
fn lesser(n: i64) -> Opt { Opt.some(less(less(n)?)?) }
fn sum(n: i64) -> Num { Num.ok(small(n)? + small(n + 1)?) }
proc opt(n: i64) -> Unit { match lesser(n) { some(n) => io.print_i64(n), none => io.print_str(\"none\\n\") } }
proc main() -> i64 { show(f(1)); show(f(9)); show(f(10)); opt(12); opt(6); opt(3); show(sum(2)); show(sum(9)); 0 }");
    assert_eq!(out, "num 1, num 2, num 2, 3, num 9, num 10, error 10, error 10, 4, none, none, 5, error 10");
}

/// A loop at the end of the function, one with a `?` after it, and one in another.
#[test]
fn loops() {
    let out = run(
        "proc tail(n: i64) -> Texts {
  let kept = loud(n);
  Loud.free(kept);
  loop (i: i64 = 0, all: vec.Vec(Str) = vec.new(Str)) -> Texts {
    if i < 3 { let t = text(n + i)?; check(n + i + 1)?; continue(i + 1, vec.push(Str, all, t)) } else { break(Texts.ok(all)) }
  }
}
proc after(n: i64) -> Num {
  let kept = loud(n);
  let all = loop (i: i64 = 0, all: vec.Vec(Str) = vec.new(Str)) -> Texts {
    if i < 3 { let t = text(n + i)?; continue(i + 1, vec.push(Str, all, t)) } else { break(Texts.ok(all)) }
  }?;
  let l = vec.len(Str, all);
  vec.free_all(Str, all, Str.drop);
  check(n + l)?;
  Loud.free(kept);
  Num.ok(l)
}
proc inner(n: i64) -> Num {
  loop (i: i64 = 0, l: Loud = loud(100)) -> Num {
    let m = loud(i);
    let k = loop (j: i64 = 0, held: Loud = loud(200 + i)) -> Num {
      if j < 2 { let x = small(n + i + j)?; continue(j + 1, held) } else { Loud.free(held); break(Num.ok(j)) }
    }?;
    Loud.free(m);
    if i < 1 { continue(i + 1, l) } else { Loud.free(l); break(Num.ok(k)) }
  }
}
proc count(r: Texts) -> Unit { match r { ok(v) => { io.print_i64(vec.len(Str, v)); vec.free_all(Str, v, Str.drop) }, error(c) => { io.print_str(\"code \"); io.print_i64(c) } } }
proc main() -> i64 {
  count(tail(1)); count(tail(7)); count(tail(8)); show(after(1)); show(after(7)); show(after(8));
  show(inner(1)); show(inner(8)); show(inner(9)); 0
}",
    );
    let tail = "free 1, 3, free 7, code 10, free 8, code 10";
    let after = "free 1, 3, free 7, error 10, free 8, error 10";
    let inner = "free 200, free 0, free 201, free 1, free 100, 2, free 200, free 0, free 201, free 1, free 100, error 10, free 200, free 0, free 100, error 10";
    assert_eq!(out, format!("{tail}, {after}, {inner}"));
}

/// All calls of a `par let` have ended before the first failure is passed on.
#[test]
fn parallel_calls() {
    let out = run(
        "proc make(name: i64, fails: Bool) -> Res(Loud, Str) { if fails { Res.error(Loud, Str, Str.from_i64(name)) } else { Res.ok(Loud, Str, loud(name)) } }
proc f(a: Bool, b: Bool) -> Res(i64, Str) {
  let kept = loud(3);
  par let x = make(1, a)?, y = make(2, b)?, z = make(0, false)?;
  Loud.free(x); Loud.free(y); Loud.free(kept);
  Loud.free(z);
  Res.ok(i64, Str, 4)
}
proc shown(r: Res(i64, Str)) -> Unit { match r { ok(n) => io.print_i64(n), error(s) => { io.print_str(s); io.print_str(\"\\n\"); Str.drop(s) } } }
proc main() -> i64 { shown(f(false, false)); shown(f(false, true)); shown(f(true, false)); shown(f(true, true)); 0 }",
    );
    assert_eq!(out, "free 1, free 2, free 3, free 0, 4, free 1, free 0, free 3, 2, free 0, free 2, free 3, 1, free 0, free 3, 1");
}

/// In a function that is an argument, `?` leaves that one.
#[test]
fn functions_as_arguments() {
    let out = run("proc apply(f: proc(n: i64, l: Loud) -> Num, n: i64) -> Num { let k = f(n, loud(n))?; Num.ok(k + 100) }
fn twice(f: (n: i64) -> Num, n: i64) -> Num { f(f(n)?) }
service Get { get(n: i64) -> Num = num }
proc user(n: i64) -> Num needs Get { let a = Get.get(n)?; let b = Get.get(n + a)?; Num.ok(a + b) }
proc main() -> i64 needs Get {
  show(apply(proc(n: i64, l: Loud) => { let x = num(n)?; let y = num(n + 5)?; Loud.free(l); Num.ok(x + y) }, 1));
  show(apply(proc(n: i64, l: Loud) => { let x = num(n)?; let y = num(n + 5)?; Loud.free(l); Num.ok(x + y) }, 6));
  show(twice(fn(n: i64) => Num.ok(small(n + 3)? * 2), -2));
  show(twice(fn(n: i64) => Num.ok(small(n + 3)? * 2), 5));
  show(user(2));
  show(provide Get { get(n) => Num.ok(num(n + 1)? * 2) } { user(3) });
  0
}");
    assert_eq!(out, "num 1, num 6, free 1, 107, num 6, num 11, free 6, error 11, 10, error 19, num 2, num 4, 6, num 4, num 12, error 12");
}

/// A part of a value that is borrowed, a function that borrows, and a value that outlives both.
#[test]
fn borrowed_values() {
    let out = run("type Pair : Own { pair(l: Loud, n: Num, t: Str) } derive (free)
proc f(ref p: Pair, n: i64) -> Num { let own = loud(n); let a = p.n?; let b = num(n)?; Loud.free(own); Num.ok(a + b + Str.len(p.t)) }
proc g(n: i64) -> Num {
  let p = Pair.pair(loud(7), small(n), Str.from_i64(n));
  let len = fn(k: i64) => Str.len(p.t) + k;
  let a = f(p, n + 5)?;
  let b = p.n?;
  let c = small(len(b))?;
  Pair.free(p);
  Num.ok(a + b + c)
}
proc main() -> i64 { show(g(1)); show(g(6)); show(g(10)); show(g(9)); 0 }");
    // `f` fails with its own `loud`, then `g` frees the pair.
    assert_eq!(
        out,
        "num 6, free 6, free 7, 11, num 11, free 11, free 7, error 11, free 15, free 7, error 10, num 14, free 14, free 7, error 14"
    );
}

/// The body of an arm that stands for several constructors is there several times, each with its own
/// variables; so is one behind a nested pattern.
#[test]
fn arms_that_are_copied() {
    let out = run("type Many : Own { a(l: Loud), b(l: Loud, n: i64), c, d(n: i64), e }
type Two : Own { two(x: option.Owned(Loud), y: option.Owned(Loud)) }
proc f(m: Many, n: i64) -> Num {
  let kept = loud(50);
  match m {
    a(l) => { let x = num(n)?; Loud.free(kept); Loud.free(l); Num.ok(x) },
    b(l, k) => { Loud.free(l); let x = num(n + k)?; Loud.free(kept); Num.ok(x) },
    _ => { let x = num(n + 1)?; Loud.free(kept); Num.ok(x) },
  }
}
proc g(t: Two, n: i64) -> Num {
  match t {
    two(some(x), some(y)) => { let k = num(n)?; Loud.free(x); Loud.free(y); Num.ok(k) },
    two(some(x), none) => { let k = num(n + 1)?; Loud.free(x); Num.ok(k) },
    two(none, some(y)) => { let k = num(n + 2)?; Loud.free(y); Num.ok(k) },
    _ => { let k = num(n + 1)?; Num.ok(k) },
  }
}
proc main() -> i64 {
  show(f(Many.a(loud(1)), 10)); show(f(Many.b(loud(2), 1), 9)); show(f(Many.c, 9)); show(f(Many.d(3), 3)); show(f(Many.e, 9));
  show(g(Two.two(option.Owned.some(Loud, loud(1)), option.Owned.some(Loud, loud(2))), 10));
  show(g(Two.two(option.Owned.some(Loud, loud(1)), option.Owned.none(Loud)), 9));
  show(g(Two.two(option.Owned.none(Loud), option.Owned.none(Loud)), 9));
  show(g(Two.two(option.Owned.none(Loud), option.Owned.some(Loud, loud(2))), 8));
  0
}");
    let f = "num 10, free 1, free 50, error 10, free 2, num 10, free 50, error 10, num 10, free 50, error 10, num 4, free 50, 4, num 10, free 50, error 10";
    let g = "num 10, free 2, free 1, error 10, num 10, free 1, error 10, num 10, error 10, num 10, free 2, error 10";
    assert_eq!(out, format!("{f}, {g}"));
}

/// A success and a failure may prove something: `auto` knows it in the rest, and it is passed on.
#[test]
fn proofs() {
    let out = run(
        "type Below(n: i64) { ok(i: i64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < n, true)), error(i: i64, ghost out: Eq(Bool, i < n, false)) }
type Found(n: i64) { found(i: i64, ghost lo: Eq(Bool, 0 <= i, true)), error(i: i64, ghost out: Eq(Bool, i < n, false)) }
fn below(n: i64, i: i64, ghost lo: Eq(Bool, 0 <= i, true)) -> Below(n) { if i < n { Below.ok(n, i) } else { Below.error(n, i) } }
fn f(n: i64, i: i64, ghost lo: Eq(Bool, 0 <= i, true)) -> Found(n) { let x = below(n, i)?; let y: i64 = x + 0; Found.found(n, y) }
fn g(a: Array(i64, 3), i: i64, ghost lo: Eq(Bool, 0 <= i, true)) -> Found(3) { let x = below(3, i)?; let y = Array.get(i64, 3, a, x); Array.drop(i64, 3, a); Found.found(3, if 0 <= y { y } else { 0 }) }
// A `?` in a `fn` means a `match`: proofs look through it.
fn one(n: i64) -> Num { let x = small(n)?; Num.ok(x + 1) }
fn one.of_4() -> Eq(Num, one(4), Num.ok(5)) { refl(Num, one(4)) }
fn one.of_12() -> Eq(Num, one(12), Num.error(12)) { refl(Num, one(12)) }
proc said(r: Found(3)) -> Unit { match r { found(i, _) => io.print_i64(i), error(i, _) => io.print_i64(-i) } }
proc main() -> i64 { said(f(3, 2)); said(f(3, 3)); said(g(Array.new(i64, 3, 8), 2)); said(g(Array.new(i64, 3, 8), 4)); 0 }",
    );
    assert_eq!(out, "2, -3, 8, -4");
}

/// The type before a `?` has one success, with one value, and something to pass on.
#[test]
fn what_is_no_result() {
    let f = |t: &str| format!("{t}\nfn f(v: V) -> Num {{ let x = v?; Num.ok(1) }}");
    for (ty, why) in [
        ("type V { ok(a: i64, b: i64), error(code: i64) }", "`ok` of `V` holds more than one"),
        ("type V { ok(a: i64) }", "`V` has no other constructor than `ok`"),
        ("type V { ok(a: i64), some(b: i64), error(code: i64) }", "`V` has both"),
        ("type V { yes(a: i64), error(code: i64) }", "its constructors: yes(a), error(code)"),
        ("type V { }", "`V` has neither"),
    ] {
        refused(&f(ty), "E2060", &[why, "actual: V"]);
    }
    refused("fn f(n: i64) -> Num { let x = n?; Num.ok(x) }", "E2060", &["`i64` has no constructors"]);
}

/// The result takes every other constructor, with fields of the same types.
#[test]
fn what_the_result_must_take() {
    let f = |t: &str, r: &str| format!("{t}\nfn f(v: V) -> {r} {{ let x = v?; f(v) }}");
    let v = "type V { ok(a: i64), error(code: i64), late }";
    for (t, result, missing) in [
        ("", "Num", "`late`"),
        ("type R { ok(n: i64), late }", "R", "`error(code: i64)`"),
        ("type R { ok(n: i64), error(code: Bool), late }", "R", "`error(code: i64)`"),
        ("type R { ok(n: i64), error(code: i64, more: i64), late(n: i64) }", "R", "`error(code: i64)` and `late`"),
        ("type R { ok(n: i64), error(ghost code: i64), late }", "R", "`error(code: i64)`"),
        ("", "i64", "which has no constructors"),
        ("", "Str", "which has no constructors"),
    ] {
        refused(
            &f(&format!("{v}\n{t}"), result),
            "E2061",
            &[missing, "passed on: V", "let ok(a) = .. else { error(code) => .., late => .. };"],
        );
    }
    // The types are those with the arguments put in, and a failure may depend on them.
    let at = "type At(n: i64) { ok(i: i64), error(i: i64, ghost out: Eq(Bool, i < n, false)) }";
    refused(&format!("{at}\nfn f(a: At(3)) -> At(4) {{ let i = a?; At.ok(4, i) }}"), "E2061", &["i < 3", "i < 4"]);
    refused("fn f(r: Res(i64, Str)) -> Res(i64, Bool) { let i = r?; Res.ok(i64, Bool, i) }", "E2061", &["`error(why: Str)`"]);
    check_files(&files(&format!("{at}\nfn f(a: At(1 + 2)) -> At(3) {{ let i = a?; At.ok(3, i) }}\nproc main() -> i64 {{ 0 }}")))
        .expect("the same types");
}

/// What a `?` cannot free is named. Nothing is taken apart that is not a result: `Token` has no
/// function that frees it on purpose.
#[test]
fn what_cannot_be_freed() {
    let f = |t: &str| {
        format!(
            "proc keep(ghost T: Own, v: T) -> Unit {{ keep(T, v) }}\nproc f(v: {t}) -> Num {{ let x = num(3)?; keep({t}, v); Num.ok(x) }}"
        )
    };
    for t in ["Token", "Res(Token, Str)", "Res(i64, Res(Token, i64))", "vec.Vec(Token)", "option.Owned(Res(Str, vec.Vec(Token)))"] {
        refused(&f(t), "E2062", &["there is no `Token.free`", &format!("variable: v: {t}")]);
    }
    // A type that says why there is no such function.
    let d = check_files(&["std/option.vow", "std/vec.vow", "std/text.vow", "std/io.vow", TYPES, &f("io.Handle")])
        .err()
        .expect("a file is left open");
    assert_eq!(d.iter().map(|d| d.code).collect::<Vec<_>>(), ["E2062"]);
    assert!(d[0].message.contains("closing an `io.Handle` can fail, and `io.close` says so"), "{d:?}");
    // The message says how the function is declared, and how it would have to be.
    for (free, t, is) in [
        ("fn V.free(ref v: V) -> Unit { Unit.unit }", "V", "V.free(ref v: V) -> Unit"),
        ("fn V.free(ghost v: V) -> Unit { Unit.unit }", "V", "V.free(ghost v: V) -> Unit"),
        ("fn V.free(v: V) -> Str { let v(s) = v; s }", "vec.Vec(V)", "V.free(v: V) -> Str"),
        // A result that says that something went wrong.
        ("fn V.free(v: V) -> Done { let v(s) = v; Str.drop(s); Done.ok }", "V", "V.free(v: V) -> Done"),
        ("fn V.free(v: V, n: i64) -> Unit { let v(s) = v; Str.drop(s) }", "Res(V, Str)", "V.free(v: V, n: i64) -> Unit"),
        ("fn V.free() -> Unit { Unit.unit }", "V", "V.free()"),
        (
            "fn V.free(v: V) -> Unit where 1 <= 2 { let v(s) = v; Str.drop(s) }",
            "V",
            "V.free(v: V, ghost _: Eq(Bool, 1 <= 2, true)) -> Unit`; nothing proves its condition `Eq(Bool, 1 <= 2, true)` where a value is freed",
        ),
    ] {
        let why = format!("cannot free it: it has to be `V.free(x: V) -> Unit`, and is `{is}");
        refused(&format!("type V : Own {{ v(s: Str) }}\n{free}\n{}", f(t)), "E2062", &[&why]);
    }
    // The parameters of the type come first, and what frees the elements last.
    let sized = "type S(ghost n: i64) : Own { s(b: Bytes(n)) }\nfn S.free(x: S(64)) -> Unit { let s(b) = x; Bytes.drop(64, b) }\n";
    let why = "it has to be `S.free(ghost n: i64, x: S(n)) -> Unit`, and is `S.free(x: S(64)) -> Unit`";
    refused(&format!("{sized}{}", f("S(64)")), "E2062", &[why]);
    let boxed = "type Box(A: Own) : Own { box(a: A) }\nfn Box.free(ghost A: Own, b: Box(A), n: i64, drop: (x: A) -> Unit) -> Unit { let box(a) = b; drop(a) }\n";
    let why = "it has to be `Box.free(ghost A: Own, x: Box(A), free_A: (x: A) -> Unit) -> Unit`, and is `Box.free(ghost A: Own, b: Box(A), n: i64,";
    for t in ["Box(Str)", "Box(Loud)"] {
        refused(&format!("{boxed}{}", f(t)), "E2062", &[why]);
    }
    // One that takes a `fn` for the elements, and only a proc frees them. The proc is the one that somebody wrote.
    let boxed = "type Box(A: Own) : Own { box(a: A) }\nfn Box.free(ghost A: Own, b: Box(A), drop: (x: A) -> Unit) -> Unit { let box(a) = b; drop(a) }\n";
    let why = "`Box.free` takes a `fn` for what it holds, which the proc `Loud.free` frees: make that a `fn`, or declare a proc `Box.free_with` that takes a proc, as `derive (free)` does";
    for t in ["Box(Loud)", "Box(vec.Vec(Loud))", "vec.Vec(Box(Loud))"] {
        refused(&format!("{boxed}{}", f(t)), "E2062", &[why]);
    }
    // `map.drain` takes a proc, and `deque` has none like it.
    check_files(&files(&f("map.Map(Loud)"))).expect("a proc frees them");
    let text = f("deque.Deque(Loud)");
    let d = check_files(&[&FILES[..], &["std/deque.vow", TYPES, &text]].concat()).err().expect("nothing frees them");
    let why = "`deque.free` takes a `fn` for what it holds, which the proc `Loud.free` frees: make that a `fn`, or hold the `deque.Deque(Loud)` in a type of your own, whose `T.free` takes it apart";
    assert!(d.len() == 1 && d[0].code == "E2062" && d[0].message.contains(why), "{d:?}");
    refused(
        &format!("type V : Own {{ v(s: Str) }}\nfn V.free(n: i64) -> Unit {{ Unit.unit }}\n{}", f("V")),
        "E2062",
        &["does not fit here"],
    );
    refused(
        "proc f(ghost T: Own, v: vec.Vec(T), free: proc(v: T) -> Unit) -> Num { let x = num(3)?; vec.drain(T, v, free); Num.ok(x) }",
        "E2062",
        &["no function is known that frees every `T`"],
    );
    // A result that holds itself.
    refused(&format!("type V : Own {{ ok(more: vec.Vec(V)), none }}\n{}", f("V")), "E2062", &["there is no `V.free`"]);
    // The proc that frees it cannot be called in a `fn`, nor in a `fn` lambda of a proc.
    refused("fn f(l: Loud, n: i64) -> Num { let x = small(n)?; f(l, x) }", "E2062", &["only the proc `Loud.free` frees it"]);
    refused(
        "fn twice(f: (l: Loud) -> Num, l: Loud) -> Num { f(l) }
fn end(l: Loud, n: i64) -> Num { let loud(k, s) = l; Str.drop(s); Num.ok(n) }
proc f(l: Loud) -> Num { twice(fn(l: Loud) => { let x = small(3)?; end(l, x) }, l) }",
        "E2062",
        &["only the proc `Loud.free` frees it"],
    );
}

/// Values that hold very many others take no unbounded time.
#[test]
fn freeing_is_bounded() {
    let mut src = String::from("type A0 : Own { ok(x: Str), none }\n");
    for i in 1..16 {
        let f: Vec<String> = ["a", "b", "c", "d", "e"].iter().map(|x| format!("{x}: A{}", i - 1)).collect();
        src += &format!("type A{i} : Own {{ ok(x: A{}), error({}) }}\n", i - 1, f.join(", "));
    }
    refused(&format!("{src}proc f(v: A15) -> Num {{ let x = num(3)?; f(v) }}"), "E2062", &["too many"]);
}

/// A failure that owns something cannot be taken out of a value that is only borrowed; a number can.
#[test]
fn what_is_borrowed() {
    let v = "type V : Own { v(w: Why, n: Num, t: Text) }";
    refused(&format!("{v}\nfn f(ref v: V) -> Why {{ let x = v.w?; Why.ok(x) }}"), "E2063", &["the field `why` of `error`"]);
    refused("fn f(ref w: Why) -> Why { let x = w?; Why.ok(x) }", "E2063", &["only borrowed"]);
    // The success is borrowed too, so it cannot be kept.
    let d = wrong(&format!("{v}\nfn f(ref v: V) -> Text {{ let x = v.t?; Text.ok(x) }}"));
    assert!(d.iter().all(|d| d.code.starts_with("E25")), "{d:#?}");
    check_files(&files(&format!("{v}\nfn f(ref v: V) -> Num {{ let x = v.t?; Num.ok(v.n? + Str.len(x)) }}\nproc main() -> i64 {{ 0 }}")))
        .expect("nothing owned leaves");
}

/// A lambda whose result type nothing says.
#[test]
fn result_type_unknown() {
    refused("fn f(n: i64) -> i64 { let g = fn(k: i64) => Num.ok(small(k)? + 1); n }", "E2064", &["result type is not known"]);
}

/// The last round may consume what is outside of the loop. A `?` that leaves an earlier one frees it.
#[test]
fn consumed_by_the_last_round() {
    let out = run("proc f(l: Loud, k: i64) -> Num {
  loop (i: i64 = k) -> Num {
    let x = num(i)?;
    if x < 5 { continue(x * 3) } else { Loud.free(l); break(Num.ok(x)) }
  }
}
proc main() -> i64 { show(f(loud(1), 2)); show(f(loud(2), 4)); show(f(loud(3), 11)); 0 }");
    assert_eq!(out, "num 2, num 6, free 1, 6, num 4, num 12, free 2, error 12, num 11, free 3, error 11");
}

/// The mistakes of the program are reported as they are without a `?`: the frees are neither blamed nor do
/// they hide any.
#[test]
fn mistakes_stay_mistakes() {
    for (src, code, name) in [
        // Never consumed, whatever the failure does.
        ("proc f(l: Loud) -> Num { let x = num(1)?; Num.ok(x) }", "E2503", "variable: l"),
        ("proc f(n: i64) -> Num { let l = loud(n); let x = num(1)?; let y = num(x)?; Num.ok(y) }", "E2503", "variable: l"),
        ("proc f(ref s: Str) -> Num { let t = text(1)?; let y = num(Str.len(t))?; Num.ok(y) }", "E2503", "variable: t"),
        // Consumed twice.
        ("proc f(l: Loud) -> Num { Loud.free(l); let x = num(1)?; Loud.free(l); Num.ok(x) }", "E2502", "variable: l"),
        ("proc f(s: Str) -> Num { let x = num(1)?; Str.drop(s); let y = num(1)?; Num.ok(Str.len(s)) }", "E2501", "variable: s"),
        // In a loop, whatever is outside of it.
        ("proc f(l: Loud) -> Num { loop (i: i64 = 0) -> Num { let x = num(i)?; Loud.free(l); if x < 3 { continue(x + 1) } else { break(Num.ok(x)) } } }", "E2508", "variable: l"),
        ("proc f(l: Loud) -> Num { loop (i: i64 = 0, l: Loud = l) -> Num { let x = num(i)?; if i < 3 { continue(x, loud(i)) } else { Loud.free(l); break(Num.ok(x)) } } }", "E2503", "variable: l"),
        // Consumed on one of two ways.
        ("proc f(l: Loud, n: i64) -> Num { let x = num(n)?; if n < 3 { Loud.free(l); Num.ok(x) } else { Num.ok(n) } }", "E2504", "variable: l"),
    ] {
        refused(src, code, &[name]);
    }
}

/// Random bodies with values that come and go, branches, loops, `par let` and `?` in every place where
/// one may stand. Each `?` fails in one run, and every value that was made is then freed once.
struct Bodies {
    seed: u64,
    /// The number of the next value and of the next `?`.
    value: usize,
    step: usize,
}

impl Bodies {
    fn below(&mut self, n: u64) -> usize {
        self.seed ^= self.seed << 13;
        self.seed ^= self.seed >> 7;
        self.seed ^= self.seed << 17;
        usize::try_from(self.seed % n).expect("small")
    }

    fn step(&mut self) -> String {
        self.step += 1;
        format!("step({}, k)?", self.step - 1)
    }

    fn make(&mut self) -> (String, String) {
        self.value += 1;
        let n = self.value;
        let text = match self.below(4) {
            0 => {
                self.step += 1;
                format!("let v{n} = made({}, {n}, k)?;\n", self.step - 1)
            }
            // Before the text that the same expression makes.
            1 => format!("let v{n} = Loud.loud({n} + 0 * {}, make({n}));\n", self.step()),
            _ => format!("let v{n} = loud({n});\n"),
        };
        (format!("v{n}"), text)
    }

    /// Statements and the end of a body that owns `alive`. In a loop the end is a `break`.
    fn body(&mut self, mut alive: Vec<String>, depth: usize, end: &str) -> String {
        let mut out = String::new();
        for _ in 0..self.below(5) {
            match self.below(8) {
                0 | 1 => {
                    let (name, text) = self.make();
                    out += &text;
                    alive.push(name);
                }
                2 if !alive.is_empty() => {
                    let i = self.below(alive.len() as u64);
                    out += &format!("Loud.free({});\n", alive.remove(i));
                }
                // Another name for the same value.
                3 if !alive.is_empty() => {
                    let i = self.below(alive.len() as u64);
                    self.value += 1;
                    let old = std::mem::replace(&mut alive[i], format!("v{}", self.value));
                    let step = self.step();
                    out += &format!("let v{} = same({old}, {step});\n", self.value);
                }
                4 if depth > 0 => {
                    let (a, b) = (self.make(), self.make());
                    let (x, y) = (self.step(), self.step());
                    out += &format!(
                        "let n = loop (i: i64 = 0) -> Num {{ if i < 2 {{\n{}{}Loud.free({}); let x = {x}; Loud.free({}); continue(i + 1)\n}} else {{ break(Num.ok({y})) }} }}?;\n",
                        a.1, b.1, a.0, b.0
                    );
                }
                5 => {
                    self.value += 2;
                    let (x, y) = (self.value - 1, self.value);
                    self.step += 2;
                    out += &format!("par let v{x} = made({}, {x}, k)?, v{y} = made({}, {y}, k)?;\n", self.step - 2, self.step - 1);
                    alive.extend([format!("v{x}"), format!("v{y}")]);
                }
                _ => {
                    let (x, y) = (self.step(), self.step());
                    out += &format!("let m = {x} + {y};\n");
                }
            }
        }
        if depth > 0 {
            let (a, b) = (self.body(alive.clone(), depth - 1, end), self.body(alive.clone(), depth - 1, end));
            match self.below(4) {
                0 => return format!("{out}if n < {} {{\n{a}}} else {{\n{b}}}\n", self.below(3)),
                1 => return format!("{out}match way(n) {{ left => {{\n{a}}}, _ => {{\n{b}}} }}\n"),
                2 if end == "Num.ok(1)" && !alive.is_empty() => {
                    // A loop that takes what is alive.
                    let vars: Vec<String> = alive.iter().map(|v| format!("{v}: Loud = {v}")).collect();
                    let inner = self.body(alive.clone(), depth - 1, "break(Num.ok(1))");
                    let next = format!("continue({})", ["i + 1".to_string()].into_iter().chain(alive).collect::<Vec<_>>().join(", "));
                    return format!(
                        "{out}loop (i: i64 = 0, {}) -> Num {{ if i < 2 {{ let q = {}; {next} }} else {{\n{inner}}} }}\n",
                        vars.join(", "),
                        self.step()
                    );
                }
                _ => {}
            }
        }
        while !alive.is_empty() {
            let i = self.below(alive.len() as u64);
            out += &format!("Loud.free({});\n", alive.remove(i));
        }
        format!("{out}{end}\n")
    }
}

#[test]
fn random_bodies() {
    const HELP: &str = "type Way { left, right, middle }
fn way(n: i64) -> Way { if n < 1 { Way.left } else if n < 2 { Way.right } else { Way.middle } }
proc make(n: i64) -> Str { Str.from_i64(n) }
proc step(i: i64, k: i64) -> Num { if i == k { Num.error(i) } else { Num.ok(i) } }
type Made : Own { ok(l: Loud), error(code: i64) }
proc made(i: i64, n: i64, k: i64) -> Made { if i == k { Made.error(i) } else { Made.ok(loud(n)) } }
fn same(l: Loud, n: i64) -> Loud { l }
";
    let mut passed_on = 0;
    for seed in 1..=60_u64 {
        let mut b = Bodies { seed: seed.wrapping_mul(0x9E37_79B9_7F4A_7C15), value: 0, step: 0 };
        let (name, first) = b.make();
        let body = first + &b.body(vec![name], 2, "Num.ok(1)");
        let steps = b.step;
        // Every `?` fails once, and once none does, on each way through the branches.
        let src = format!(
            "{HELP}proc f(n: i64, k: i64) -> Num {{\n{body}}}
proc main() -> i64 {{
  loop (k: i64 = 0, n: i64 = 0, sum: i64 = 0) -> i64 {{
    if n == 3 {{ break(sum) }} else if k > {steps} {{ continue(0, n + 1, sum) }} else {{
      let r = f(n, k);
      // The one that failed is the one that is told.
      let more = match r {{ ok(x) => 0, error(code) => if code == k {{ 1 }} else {{ 1000000 }} }};
      continue(k + 1, n, sum + more)
    }}
  }}
}}"
        );
        // The interpreter fails when something was not freed, or twice.
        let (_, failed) = run_interp_files(&files(&src));
        assert!(failed < 1_000_000, "seed {seed}\n{src}");
        passed_on += failed;
        if seed % 10 == 0 {
            run_all_files(&files(&src));
        }
    }
    assert!(passed_on > 500, "only {passed_on} failures were passed on");
}
