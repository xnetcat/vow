//! Refinement types, `x with { .. }`, `match ref`, `other => ..`, reads before a value is given away,
//! and `for` (LANGUAGE.md 3.7, 5.11, 6.6 and 7.3) in whole programs: what they do on both targets, and the
//! ways to misuse them.

mod common;
use common::*;
use std::process::Command;
use std::time::Duration;

/// Runs `src` on this machine and as WebAssembly, with and without the optimiser. The runner of the
/// module also fails when something is still allocated at the end.
#[track_caller]
fn prints(src: &str, expected: &str) {
    let dir = TempDir::new("short");
    let file = dir.path("p.vow");
    std::fs::write(&file, src).expect("write");
    for opt in [&[][..], &["--no-opt"]] {
        let run = vow(&[&["run", s(&file), "--no-cache"], opt].concat());
        assert_eq!(run.status, Some(0), "{}", run.stderr);
        assert_eq!(run.stdout, expected, "{opt:?}");
        let wasm = dir.path("p.wasm");
        let built = vow(&[&["build", s(&file), "--no-cache", "--target", "wasm", "-o", s(&wasm)], opt].concat());
        assert_eq!(built.status, Some(0), "{}", built.stderr);
        let runner = root().join("crates/cli/tests/run_wasm.mjs");
        let run = run_cmd(Command::new("node").arg(runner).arg(&wasm), Duration::from_secs(60));
        assert_eq!(run.status, Some(0), "{opt:?}: {}", run.stderr);
        assert_eq!(run.stdout.strip_suffix("main: 0\n").unwrap_or(&run.stdout), expected, "wasm {opt:?}");
    }
}

/// What `vow check` says about `src`: for each error its line, its code and the rest of its text.
fn errors(src: &str) -> Vec<(usize, String, String)> {
    let dir = TempDir::new("short");
    let file = dir.path("p.vow");
    std::fs::write(&file, src).expect("write");
    let out = vow(&["check", s(&file), "--no-cache"]);
    assert!(matches!(out.status, Some(0 | 1)), "{src}\n{:?} {}", out.status, out.stderr);
    assert_eq!(out.status == Some(0), !out.stderr.contains(": error["), "{src}\n{}", out.stderr);
    let mut all: Vec<(usize, String, String)> = Vec::new();
    for line in out.stderr.lines() {
        if let Some((at, rest)) = line.split_once(": error[") {
            let number = at.rsplit(':').nth(1).and_then(|n| n.parse().ok()).expect("a line number");
            let (code, text) = rest.split_once("]: ").expect("a code");
            all.push((number, code.to_string(), text.to_string()));
        } else if let Some((_, _, text)) = all.last_mut() {
            text.push('\n');
            text.push_str(line);
        }
    }
    all
}

/// Each line of `lines` after `before` is a program with it that has exactly one error, with this code and
/// this text in it.
#[track_caller]
fn wrong(before: &str, lines: &[(&str, &str, &str)]) {
    let handles: Vec<_> = lines
        .iter()
        .map(|&(line, ..)| {
            let src = format!("{before}{line}\n");
            std::thread::spawn(move || errors(&src))
        })
        .collect();
    let mut bad = String::new();
    for (h, (line, code, text)) in handles.into_iter().zip(lines) {
        let found = h.join().expect("no panic");
        if !matches!(found.as_slice(), [(_, c, t)] if c == code && t.contains(text)) {
            bad.push_str(&format!("{line}\n  expected {code} with {text:?}\n  found {found:?}\n"));
        }
    }
    assert!(bad.is_empty(), "{bad}");
}

/// `match ref x` leaves `x` with its owner; `other` is the whole value, owned or not.
#[test]
fn lent_whole_or_named() {
    prints(
        r#"import "std/vec.vow";
import "std/option.vow";


type Tree : Own {
  leaf,
  node(left: Tree, n: i64, items: vec.Vec(i64), right: Tree),
  one(items: vec.Vec(i64)),
}

fn count(ref t: Tree) -> i64 {
  match t {
    leaf => 0,
    one(items) => vec.len(items),
    node(l, _, v, r) => 1,
  }
}

fn free(t: Tree) -> Unit {
  match t {
    leaf => Unit.unit,
    one(items) => vec.drop(items),
    node(l, _, v, r) => { free(l); vec.drop(v); free(r) }
  }
}

fn flat(t: Tree) -> Tree {
  match t {
    leaf => Tree.one(vec.new(i64)),
    other => other,
  }
}

fn look(t: Tree) -> i64 {
  let n = match ref t { one(items) => vec.len(items), other => count(other) + 10, };
  free(t);
  n
}

fn first(v: option.Option(i64)) -> i64 {
  match v { some(3) => 30, some(x) => x, other => match other { some(_) => 0, none => 7 } }
}

fn number(n: i64) -> i64 {
  match n { 0 => 1, 1 => 5, other => other }
}

proc main() {
  print_line(look(flat(Tree.leaf)));
  print_line(look(flat(Tree.node(Tree.leaf, 2, vec.new(i64), Tree.leaf))));
  print_line(first(option.Option.some(3)) + first(option.Option.some(4)) + first(option.Option.none()));
  print_line(number(9));
}
"#,
        "0\n11\n41\n9\n",
    );
}

/// A `?` in an operation that a new value gives leaves the operation and not the function around the `with`, so the new value may still take what is
/// owned out of the old one.
#[test]
fn a_new_value_with_a_question_mark_of_its_own() {
    prints(
        "import \"std/vec.vow\";
type E { ok(n: i64), bad(w: i64) }
service O { go(n: i64) -> E }
type L : Own { l(items: vec.Vec(i64), n: i64) }
proc small(n: i64) -> E { if n < 9 { E.ok(n) } else { E.bad(n) } }
proc ask(n: i64) -> i64 needs O { match O.go(n) { ok(x) => x, bad(y) => 0 -% y } }
proc add(v: L, n: i64) -> L { v with { items = vec.push(v.items, provide O { go(x) => { let y = small(x)?; E.ok(y + 1) } } { ask(n) }) } }
proc main() {
  let l(items, n) = add(add(L.l(vec.new(i64), 2), 4), 10);
  for x in items { print_line(x); }
  print_line(n);
  vec.drop(items);
}
",
        "5\n-10\n2\n",
    );
}

/// `x with { .. }` for values that may be copied, that are owned, and that carry a proof.
#[test]
fn with_new_fields() {
    prints(
        r#"import "std/vec.vow";
type Point { point(x: i64, y: i64) } derive (eq, show)
type Range { range(lo: i64, hi: i64) where lo <= hi }
type Log : Own { log(items: vec.Vec(i64), n: i64, at: Point, limit: i64, ghost ok: n <= limit) }
type Pair(A: Type, B: Own) : Own { pair(a: A, b: B) }

fn right(p: Point, n: i64) -> Point where p.x in 0..100 && n in 0..100 { p with { x = n + p.x } }
fn swap(p: Point) -> Point { p with { x = p.y, y = p.x } }
fn widen(r: Range) -> Range where r.hi < 100 { r with { hi = r.hi + 1 } }
fn half(p: Pair(i64, Str)) -> Pair(i64, Str) { p with { a = 3 } }
fn add(l: Log, x: i64) -> Log where l.n < l.limit { l with { items = vec.push(l.items, x), n = l.n + 1 } }
fn move_(l: Log, n: i64) -> Log { l with { at = l.at with { y = n } } }
fn of_call(n: i64) -> Point where n in 0..100 { right(Point.point(1, 2), n) with { y = n } }
proc read(n: i64) -> i64 { print_line($"read {n}"); n }
proc log2(l: Log) -> Log { l with { at = l.at with { y = read(2), x = read(l.at.y) } } }
fn free(l: Log) -> Unit { match l { log(items, _, _, _) => vec.drop(items) } }

proc main() {
  let p = right(Point.point(1, 2), 5);
  print_line($"{p} {swap(p)} {of_call(9)} ");
  let l = Log.log(vec.new(), 0, p, 9);
  let l = move_(add(l, 4), 77);
  let l = log2(l);
  print_line($"{l.n} {l.at} {widen(Range.range(1, 2)).hi}");
  free(l);
}
"#,
        "point(6, 2) point(2, 6) point(10, 9) \nread 2\nread 77\n1 point(77, 2) 3\n",
    );
}

/// Fields and variables of the same names, in every order.
#[test]
fn with_and_other_names() {
    prints(
        r#"type Point { point(x: i64, y: i64) } derive (eq, show)
type W { w(p: Point, n: i64) } derive (eq, show)
fn f(x: Point, y: i64) -> Point { x with { x = y, y = x.x } }
fn shadow(p: Point) -> Point { p with { x = { let p = Point.point(p.y, 100); p.y } } }
fn lam(p: Point) -> i64 { let g = fn(x: i64) => (p with { x = x }).x; g(p.y) }
fn inner(a: W) -> W { a with { p = a.p with { x = a.n, y = a.p.x } } }
fn thm(p: Point) -> Eq(i64, (p with { x = 7 }).y, p.y) { refl(i64, p.y) }
fn chain(p: Point) -> Point { p with { x = 1 } with { y = p.x } }
proc main() {
  print_line($"{f(Point.point(1, 2), 9)} {shadow(Point.point(1, 2))} {lam(Point.point(1, 2))} {inner(W.w(Point.point(1, 2), 9))} {chain(Point.point(5, 6))}");
}
"#,
        "point(9, 1) point(100, 2) 2 w(point(9, 1), 9) point(1, 5)\n",
    );
}

/// A `?` in a new field leaves before the value is taken apart.
#[test]
fn with_and_early_return() {
    prints(
        r#"import "std/vec.vow"; import "std/option.vow";
type Log : Own { log(items: vec.Vec(i64), n: i64, limit: i64) } derive (free)
proc get(n: i64) -> option.Option(i64) { print_line($"get {n}"); if n > 3 { option.Option.none() } else { option.Option.some(n) } }
proc run(a: i64, b: i64) -> option.Option(i64) {
  let l = Log.log(vec.new(), a, b);
  let n = get(a)?;
  let l = l with { limit = b, n = n };
  match l { log(items, n, k) => { vec.drop(items); option.Option.some(n + 0) } }
}
type C { c(a: i64, b: i64) } derive (show)
proc run2(x: C) -> option.Option(C) {
  let y = x with { b = get(2)?, a = x.b };
  option.Option.some(y with { b = get(y.a)? })
}
proc main() {
  match run2(C.c(1, 3)) { some(x) => print_line($"{x}"), none => print_line("none") }
  match run2(C.c(1, 5)) { some(x) => print_line($"{x}"), none => print_line("none") }
}
"#,
        "get 2\nget 3\nc(3, 3)\nget 2\nget 5\nnone\n",
    );
}

/// A value that a call takes is read first; `break` and `&&` may use up what is outside.
#[test]
fn reads_come_first() {
    prints(
        r#"import "std/vec.vow";
type Two : Own { two(a: vec.Vec(i64), b: i64) }
fn put(v: vec.Vec(i64), i: i64, x: i64) -> vec.Vec(i64) where i in 0..vec.len(v) { vec.set(v, i, x) }
fn double(v: vec.Vec(i64), i: i64) -> vec.Vec(i64) where i in 0..vec.len(v) && v[i] in 0..1000 { put(v, i, v[i] + v[i]) }
fn sum(v: vec.Vec(i64), n: i64) -> Two { Two.two(v, vec.len(v)) }
fn pushed(v: vec.Vec(i64)) -> Two { Two.two(vec.push(v, 7), vec.len(v)) }
fn cross(v: vec.Vec(i64), w: vec.Vec(i64), k: (a: vec.Vec(i64), b: i64, c: vec.Vec(i64)) -> i64) -> i64 { k(vec.push(v, 1), vec.len(w) , w) }
fn free(t: Two) -> i64 { match t { two(a, b) => { let n = b; vec.drop(a); n } } }
fn done(v: vec.Vec(i64), b: Bool) -> Bool { b && { let n = vec.len(v); vec.drop(v); n == 2 } }
fn gone(v: vec.Vec(i64), b: Bool) -> Bool { vec.len(v) == 3 || { let n = vec.len(v); vec.drop(v); n == 2 && b } }
proc fill(n: i64) -> vec.Vec(i64) {
  loop (v: vec.Vec(i64) = vec.new(), i: i64 = 0) -> vec.Vec(i64) where 0 <= i {
    if i < n { continue(vec.push(v, vec.len(v) * 0 + i), i + 1) } else { break(v) }
  }
}
proc first_big(v: vec.Vec(i64), k: i64) -> Two {
  loop (i: i64 = 0) -> Two where i in 0..=vec.len(v) {
    if i == vec.len(v) { break(Two.two(v, 0 - 1)) }
    else if v[i] > k { break(Two.two(vec.set(v, i, 0), i)) }
    else { continue(i + 1) }
  }
}
proc main() {
  let v = fill(5);
  if 3 < vec.len(v) && v[3] in 0..1000 { let v = double(v, 3); if 3 < vec.len(v) { print_line($"{v[3]} {vec.len(v)}"); }; vec.drop(v); } else { vec.drop(v); }
  print_line($"{free(sum(fill(5), 1))} {free(pushed(fill(4)))} {free(first_big(fill(7), 4))} {free(first_big(fill(7), 40))}");
  print_line($"{done(fill(2), true)} {done(fill(2), false)} {done(fill(1), true)} {gone(fill(3), false)} {gone(fill(2), true)} {gone(fill(2), false)}");
}
"#,
        "6 5\n5 4 5 -1\ntrue false false true true false\n",
    );
}

/// Refinement types of numbers, records and owned values.
#[test]
fn refinements() {
    prints(
        r#"import "std/option.vow";
import "std/vec.vow";
type Month = i64 where 1 <= self && self <= 12
type Summer = Month where self in 6..9;
type Below(n: i64) = i64 where 0 <= self && self < n derive (eq, show)
type Person { person(name: i64, age: i64) } derive (show)
type Adult = Person where self.age >= 18
type Full : Own = vec.Vec(i64) where 0 < vec.len(self)

fn next(m: Month) -> Month { if m == 12 { 1 } else { m + 1 } }
fn days(m: Month) -> i64 { match m { 2 => 28, 4 => 30, 6 => 30, 9 => 30, 11 => 30, _ => 31 } }
fn first(ref v: Full) -> i64 { v[0] }
fn age(a: Adult) -> i64 { a.age }
fn older(a: Adult) -> Adult where a.age < 200 { a with { age = a.age + 1 } }
fn get(ref v: vec.Vec(i64), i: Below(vec.len(v))) -> i64 { v[i] }
fn month(n: i64) -> Month where n in 1..=12 { n }
fn quarter(m: Month) -> Below(4) { i64.div(m - 1, 3) }
fn back(s: Summer) -> i64 { s }
fn weird(m: Month) -> Summer { if m in 6..9 { m } else { 7 } }

proc main() {
  let d: Month = 12;
  print_line($"{next(d)} {days(next(next(d)))} {d} {quarter(9)} {back(weird(8))}");
  match Month.check(13) { some(m) => print_line($"{m}"), none => print_line("none") }
  match Month.check(5) { some(m) => print_line($"{m} {next(m)}"), none => print_line("none") }
  let v: Full = vec.push(vec.push(vec.new(i64), 3), 4);
  print_line($"{first(v)} {age(older(Person.person(1, 20)))} {older(Person.person(1, 20))}");
  if 1 < vec.len(v) { print_line($"{get(v, 1)}"); }
  vec.drop(v);
}
"#,
        "1 28 12 2 8\nnone\n5 6\n3 21 person(1, 21)\n4\n",
    );
}

/// `for` over numbers and elements, with and without a value that goes on.
#[test]
fn rounds() {
    prints(
        r#"import "std/vec.vow";

fn double(n: i64) -> i64 where 0 <= n, n <= 1000 { n * 2 }

proc main() -> i64 {
  for i in 0..3 {
    print($"{i} ");
  }
  print_line("");
  let s = for i in 0..=10 with sum: i64 = 0 where 0 <= sum, sum <= i * 100 {
    if sum + i <= (i + 1) * 100 { sum + i } else { 0 }
  };
  print_line($"{s}");
  for i in 1..5 {
    if i == 2 { continue() } else { print($"{double(i)} ") }
  }
  let n = 7;
  for i in n - 3..n {
    for j in 0..i {
      print($"{i - j}");
    }
    print_line("");
  }
  let v = vec.push(vec.push(vec.new(Str), Str.concat("ab", "c")), Str.concat("d", "ef"));
  for x in v {
    print_line(x);
  }
  let t = for x in v with n: i64 = 0 { if x == "def" { break(100) } else { n } };
  print_line($"{t}");
  for b in "xyz" { print($"{b} ") }
  vec.free_all(v, Str.drop);
  0
}
"#,
        "0 1 2 \n55\n2 6 8 4321\n54321\n654321\nabc\ndef\n100\n120 121 122 ",
    );
}

/// Elements that the vector goes on owning, and the ends of the numbers.
#[test]
fn rounds_over_owned() {
    prints(
        r#"import "std/vec.vow";
type Row : Own { row(name: Str, n: i64) } derive (show)
fn Row.free(r: Row) -> Unit { match r { row(name, _) => Str.drop(name) } }
type P { p(a: i64, b: i64) }

fn wrapping_add(a: i64, b: i64) -> i64 { if a in 0..1000 && b in 0..1000 { a + b } else { 0 } }
proc rows() {
  let v = vec.push(vec.push(vec.new(Row), Row.row(Str.concat("a", "b"), 1)), Row.row(Str.concat("c", "d"), 2));
  for r in v { print_line($"{r} {r.name} {r.n}") }
  let sum = for r in v with s: i64 = 0 { wrapping_add(s, r.n) };
  for r in v { match r { row(name, n) => print_line($"{name}{n}") } }
  let w = for i in 0..=3 with out: vec.Vec(P) = vec.new(P) { vec.push(out, P.p(i, i)) };
  for p in w { match p { p(a, b) => { let x = p; print($"{a}{x.b} ") } } }
  for p in w {
    if p.a == 1 { continue() }
    else if p.a == 3 { break() }
    else { print($"[{p.a}]") }
  }
  print_line($"{sum}");
  vec.free_all(v, Row.free);
  vec.drop(w);
}

proc main() -> i64 {
  rows();
  for i in 5..2 { print_line("never") }
  for i in 5..=5 { print_line("once") }
  for i in 5..=4 { print_line("never") }
  for i in 9223372036854775806..=9223372036854775807 { print_line($"{i}") }
  for i in 0..10 { if i == 3 { break() } else { print($"{i}") } }
  print_line("");
  0
}
"#,
        r#"row("ab", 1) ab 1
row("cd", 2) cd 2
ab1
cd2
00 11 22 33 [0][2]3
once
9223372036854775806
9223372036854775807
012
"#,
    );
}

/// What `auto` knows in the body, and what is computed once.
#[test]
fn rounds_and_bounds() {
    prints(
        r#"import "std/vec.vow";
proc zero(v: vec.Vec(i64)) -> vec.Vec(i64) {
  let n = vec.len(v);
  for i in 0..n with w: vec.Vec(i64) = v where vec.len(w) == n { vec.set(w, i, i) }
}
proc total(ref v: vec.Vec(i64)) -> i64 {
  for i in 0..vec.len(v) with s: i64 = 0 { if s in 0..1000 && v[i] in 0..1000 { s + v[i] } else { s } }
}
proc sum(ref v: vec.Vec(i64)) -> i64 {
  for x in v with s: i64 = 0 { if s in 0..1000 && x in 0..1000 { s + x } else { s } }
}
proc find(ref v: vec.Vec(i64), y: i64) -> Bool { for x in v with found: Bool = false { if x == y { break(true) } else { found } } }
proc noisy(n: i64) -> i64 { print($"<{n}>"); n }
proc lines(ref v: vec.Vec(vec.Vec(i64))) { for row in v { for x in row { print($"{x} ") } print_line("") } }
proc keep(v: vec.Vec(i64)) -> vec.Vec(i64) { for x in v { print($"{x};") } print_line(""); v }
proc main() {
  let v = zero(vec.push(vec.push(vec.push(vec.new(i64), 3), 4), 5));
  print_line($"{total(v)} {sum(v)} {find(v, 2)} {find(v, 3)}");
  for i in noisy(1)..noisy(4) { print($"{i}") }
  print_line("");
  let v = keep(v);
  let vv = vec.push(vec.push(vec.new(vec.Vec(i64)), v), vec.push(vec.new(i64), 9));
  lines(vv);
  vec.free_all(vv, fn(x: vec.Vec(i64)) => vec.drop(x));
  for i in 0..2 { for j in 0..2 { for i in 0..2 { print($"{i}{j} ") } } }
  let i = 5; for j in i..i + 2 with k: i64 = i { print($"{j}{k}"); j };
  print_line("");
}
"#,
        "3 3 true false\n<1><4>123\n0;1;2;\n0 1 2 \n9 \n00 10 01 11 00 10 01 11 5565\n",
    );
}

/// An operator for numbers between floats: the message has the one that is for them, and for `f32` too.
#[test]
fn floats_have_operators_of_their_own() {
    wrong(
        "import \"std/f32.vow\";\n",
        &[
            ("fn f(a: f32) -> f32 { a + a }", "E2002", "the operators on `f32` end with a dot, such as `+.` and `<.`"),
            ("fn f(a: f32) -> Bool { a < a }", "E2002", "the operators on `f32` end with a dot"),
            ("fn f(a: f64) -> f64 { a + a }", "E2002", "the operators on `f64` end with a dot, such as `+.` and `<.`"),
            ("fn f(a: f64) -> Bool { a < a }", "E2002", "the operators on `f64` end with a dot"),
        ],
    );
}

const MISUSED: &str = r#"import "std/option.vow";
import "std/vec.vow";
type Month = i64 where 1 <= self && self <= 12
type Below(n: i64) = i64 where 0 <= self && self < n
type Full : Own = vec.Vec(i64) where 0 < vec.len(self)
type P { p(x: i64, y: i64) }
type R { r(lo: i64, hi: i64) where lo <= hi }
type L : Own { l(a: Str, b: Str, n: i64) }
type T : Own { leaf, node(s: Str), two(a: Str, b: Str) }
type E { e1, e2 }
fn two(a: Str, b: Str) -> Unit { Str.drop(a); Str.drop(b) }
fn use(a: Str, n: i64) -> Unit { Str.drop(a) }
"#;

/// What each form refuses, and why: a value used twice or never, names that would capture others, facts that are not
/// known, types that do not fit.
#[test]
fn misused() {
    wrong(
        MISUSED,
        &[
            ("fn f(a: L) -> L { a with { a = \"x\" } }", "E2503", "`a` is never consumed"),
            // Only where the program itself has a `.` is the value before it what nothing frees.
            ("fn f() -> Str { L.l(\"x\", \"y\", 1).a }", "E2503", "nothing would free the value that `b` is a field of"),
            ("fn f(a: L) -> Str { a with { n = 1 }; \"x\" }", "E2503", "this `L` value is discarded"),
            ("fn f(a: L) -> Str { match a { l(x, y, n) => x } }", "E2503", "`y` is never consumed"),
            ("fn f(a: L) -> Str { match a { l(x, _, _) => x } }", "E2503", "the wildcard discards the linear field `b`; bind it"),
            ("fn f(a: L) -> Str { let l(x, y, n) = a; x }", "E2503", "`y` is never consumed"),
            ("fn f(a: T) -> Str { let node(s) = a else { leaf => \"x\", two(a, b) => a }; s }", "E2503", "`b` is never consumed"),
            ("fn f(a: T) -> Str { match a { node(s) => s, two(a, b) => a, _ => \"x\" } }", "E2503", "`b` is never consumed"),
            ("proc f(ref v: vec.Vec(i64)) -> i64 { for x in v with s: Str = \"\" { s }; 0 }", "E2503", "is discarded"),
            ("fn f(ref v: vec.Vec(i64), s: Str) -> i64 { match vec.len(v) == 0 { true => 0, false => 1 } }", "E2503", "`s` is never consumed"),
            ("fn f(a: L) -> L { a with { a = Str.concat(a.a, a.a) } }", "E2507", "`a` is borrowed and consumed in the same call"),
            ("fn f(a: L) -> L { a with { m = 1 } }", "E2053", "`L` has no field `m`"),
            ("fn f(a: E) -> E { a with { x = 1 } }", "E1103", "`with` needs a type with one constructor, and `E` has 2"),
            ("fn f(a: i64) -> i64 { a with { x = 1 } }", "E1103", "`with` changes fields: expected a value of a data type"),
            ("fn f(a: R) -> R { a with { hi = a.hi - 1 } }", "E2035", "goal: a.lo <= a.hi - 1"),
            ("fn f(a: R) -> R { a with { lo = 9 } }", "E2035", "goal: 9 <= a.hi"),
            ("fn f(a: P) -> P { a with { } }", "E0100", "expected the name of a field, found `}`"),
            ("fn f(a: P) -> P { a with { x = true } }", "E2002", "type mismatch"),
            ("fn f(a: T) -> i64 { match ref a { leaf => 0, _ => 1 } }", "E2503", "`a` is never consumed"),
            ("fn f() -> i64 { match ref T.leaf { leaf => 0, _ => 1 } }", "E1101", "`match ref` looks at a value that something else owns: expected a variable or a part of on"),
            ("fn f(a: T) -> T { match a { leaf => T.leaf, _ => T.leaf } }", "E2081", "the arm `_` would lose the field `s` of `node`, which must be used exactly once"),
            ("fn f(a: T) -> Unit { match a { leaf => Unit.unit, other => use(other, 1) } }", "E2002", "type mismatch"),
            ("fn f(a: Str) -> Unit { two(a, a) }", "E2502", "`a` is consumed twice"),
            ("fn f(a: Str, b: Str, g: (a: Str, b: Str, n: i64, m: i64) -> Unit) -> Unit { g(a, Str.push(b, Str.len(a)), Str.len(b), 1) }", "E2035", "goal: Str.len(a) < 256"),
            ("fn f(a: Str, b: Str, g: (a: Str, b: Str) -> Unit) -> Unit { g(Str.push(a, Str.len(b)), Str.push(b, Str.len(a))) }", "E2035", "goal: Str.len(b) < 256"),
            ("fn f(a: Str, ref b: Str, g: (ref a: Str, b: Str) -> Unit) -> Unit { g(a, a) }", "E2507", "`a` is borrowed and consumed in the same call"),
            ("proc f(a: Str) -> Str { loop (i: i64 = 0) -> Str { if i < 3 { Str.drop(a); continue(i + 1) } else { break(a) } } }", "E2508", "`a` is declared outside the loop and consumed inside it"),
            ("proc f(a: Str) -> Str { loop (i: i64 = 0) -> Str { if i < 3 { break(\"\") } else { break(a) } } }", "E2503", "`a` is not consumed before `break`"),
            ("fn f(a: Bool, s: Str) -> Bool { a && { true } }", "E2503", "`s` is never consumed"),
            ("fn f(v: vec.Vec(i64), i: i64) -> Bool { 0 <= i && i < vec.len(v) && { let x = v[i]; vec.drop(v); x == 1 } }", "E2035", "goal: i < vec.len(i64, v)"),
            ("proc f(s: Str) { for i in 0..3 { Str.drop(s) } }", "E2508", "`s` is declared outside the loop and consumed inside it"),
            ("proc f(s: Str) { for i in 0..3 { print(s) } }", "E2503", "`s` is never consumed"),
            ("proc f(v: vec.Vec(Str)) { for s in v { Str.drop(s) } vec.free_all(v, Str.drop) }", "E2050", "the result of `vec.at` still belongs to the value it is part of"),
            ("proc f(v: vec.Vec(Str)) { for s in v { print(s) } }", "E2503", "`v` is never consumed"),
            ("proc f() { for s in vec.push(vec.new(Str), \"a\") { print(s) } }", "E0125", "`for x in v` looks at the elements of `v`: expected a variable or a part of one, found a n"),
            ("proc f(ref v: vec.Vec(Str)) { let k = for s in v with last: Str = \"\" { s }; Str.drop(k) }", "E2050", "the result of `vec.at` still belongs to the value it is part of"),
            ("proc f(ref a: vec.Vec(i64)) -> i64 { for i in 0..vec.len(a) with s: i64 = 0 { a[i + 1] } }", "E2035", "goal: i + 1 < vec.len(i64, a)"),
            ("proc f(ref a: vec.Vec(i64)) -> i64 { for i in 0..=vec.len(a) with s: i64 = 0 { a[i] } }", "E2035", "goal: i < vec.len(i64, a)"),
            ("proc f() { for i in 0..3 { continue(1) } }", "E0124", "`continue` in a `for` goes on with the next number: expected no value, found 1"),
            ("proc f() -> i64 { for i in 0..3 with s: i64 = 0 { continue(1, 2) } }", "E0124", "`continue` in a `for` goes on with the next number: expected the next value of the variabl"),
            ("proc f() -> i64 { for i in 0..3 with i: i64 = 0 { i } }", "E1005", "two variables of one `for`: expected different names, found `i` twice"),
            ("proc f() -> i64 { for i in 0..3 with s: i64 = 0 { continue() } }", "E2002", "type mismatch"),
            ("proc f() -> i64 { for i in 0..3 with s: i64 = 0 { true } }", "E2002", "type mismatch"),
            ("proc f() { for i in 0..3 { let x = continue(); 1 } }", "E2032", "`continue` and `break` may appear only in tail position of a loop body"),
            ("proc f() -> i64 { for i in 0..3 with s: i64 = 5 where s <= i { s } }", "E2035", "the arithmetic solver could not prove `s <= i`, which has to hold when the loop starts"),
            ("proc f(n: i64) { for i in 0..3 { if true { break(1) } else { 2 } } }", "E2002", "type mismatch"),
            ("proc f(n: P) { for i in n { print(1) } }", "E2072", "`for x in a` needs a value that has elements by number"),
            ("fn f(n: i64) -> Bool { n in 5..5 }", "E0121", "no number is in this range: expected a first number below the last, found `5..5`"),
            ("fn f(n: i64) -> Bool { n in \"\" }", "E0121", "no byte is in this string: expected at least one, found none"),
            ("fn f(n: i64) -> Bool { n in \"é\" }", "E0121", "the string after `in` is a set of bytes: expected ASCII characters, found the byte 195"),
            ("fn f(n: Str) -> Bool { n in 0..3 }", "E2002", "type mismatch"),
            ("fn f(a: E, b: E) -> Bool { a == b }", "E1100", "`==` and `!=` do not compare values of this type"),
            ("type C { c(x: i64) }  fn f(a: C, b: C) -> Bool { a == b }", "E1100", "`fn C.eq(a: .., b: ..) -> Bool`"),
            ("type O: Own { o(x: Str) }  fn f(ref a: O, ref b: O) -> Bool { a == b }", "E1100", "`fn O.eq(ref a: .., ref b: ..) -> Bool`"),
            ("fn f(a: f64, b: f64) -> Bool { a == b }", "E1100", "`==` and `!=` do not compare values of this type"),
            ("fn f(a: Str, b: i64) -> Bool { a == b }", "E2002", "type mismatch"),
            ("type M = i64", "E0123", "a type that is another type with a condition: expected `where` after `type M = ..`, found "),
            ("type M = i64 where 0 < x", "E1001", "unknown name: expected a local variable or a global declared earlier, found `x`"),
            ("type M = Str where 0 < Str.len(self)", "E2028", "field `self` has a linear type but `M` is in Type(0); only a data type of sort Own may own"),
            ("type M(n: i64) = i64 where self < n && 0 <= m", "E1001", "unknown name: expected a local variable or a global declared earlier, found `m`"),
            ("type M = i64 where self", "E2002", "type mismatch"),
            ("fn f() -> Month { 13 }", "E1104", "13 is no `Month`"),
            ("fn f(n: i64) -> Month { n }", "E1104", "goal: 1 <= n && n <= 12"),
            ("fn f(m: Month) -> Month { m + 1 }", "E1104", "goal: 1 <= m + 1 && m + 1 <= 12"),
            ("fn f(v: vec.Vec(i64)) -> Full { v }", "E1104", "goal: 0 < vec.len(i64, v)"),
            ("fn f(v: Full) -> i64 { 1 }", "E2503", "`v` is never consumed"),
            ("fn f(v: Full) -> vec.Vec(i64) { two(v, v) }", "E2002", "type mismatch"),
            ("fn f(n: i64, x: Below(n)) -> Below(n - 1) { x }", "E1104", "goal: 0 <= x && x < n - 1"),
            ("fn f(v: vec.Vec(Month)) -> vec.Vec(i64) { v }", "E2002", "type mismatch"),
            ("fn f(g: (m: Month) -> i64, n: i64) -> i64 { g(n) }", "E1104", "goal: 1 <= n && n <= 12"),
            ("fn f(m: Month) -> Eq(Bool, m <= 11, true) { auto }", "E2035", "goal: m <= 11"),
            ("fn f(ghost h: Month) -> Eq(Bool, 1 < 0, true) { auto }", "E2035", "the arithmetic solver could not prove the goal of `auto`"),
            ("type No = i64 where 1 < 0 && 0 < self  fn f() -> No { 3 }", "E1104", "3 is no `No`"),
            // The function has no `check`: a value that is refused could not be freed.
            ("type No : Own = L where self.n == 1  fn f(a: L) -> No { a }", "E1104", "when a value of the type in `No` can be freed (`derive (free)`), `No.check(x)` gives"),
            // Only one side of an `if` runs, so what stands behind the first condition consumes too early.
            ("fn deep(n: i64) -> i64 decreases n { if n <= 0 { 0 } else { deep(n - 1) + 1 } }  fn f(v: Str, n: i64) -> Bool { if n < 1000 { Str.drop(v); deep(n) == 0 } else { false } }", "E2504", "`v`"),
            ("type N { n(x: i64) }  fn N.eq(a: N, b: N) -> i64 { a.x - b.x }  fn f(a: N, b: N) -> Bool { a == b }", "E1100", "`==` and `!=` do not compare values of this type"),
            // The values that make it false are written as in a program.
            ("fn next(m: Month) -> Month { if m == 12 { 1 } else { m + 1 } }  fn f(m: Month) -> Eq(i64, next(m), m + 1) { auto }", "E2035", "= the goal is false, and the facts hold, when m = 12"),
            ("fn next(m: Month) -> Month { if m == 12 { 1 } else { m + 1 } }  fn f(m: Month) -> Eq(Month, next(next(m)), m) { auto }", "E2034", "= the goal is false when m = 11"),
            // One error, which names nothing that the program does not.
            ("fn f(a: P) -> P { a with { x = 1, x = 2 } }", "E0122", "found `x` twice"),
        ],
    );
}

/// The nearest programs that are right.
#[test]
fn used_well() {
    for line in [
        "fn f(a: L) -> L { a with { n = 1 } }",
        "fn f(a: L) -> L { a with { a = a.b, b = a.a } }",
        "fn f(a: T) -> T { match a { leaf => T.leaf, nod => nod } }",
        "fn f(a: Str) -> Unit { use(a, Str.len(a)) }",
        "proc f(a: Str) -> Str { loop (i: i64 = 0) -> Str { if i < 3 { continue(i + 1) } else { break(a) } } }",
        "fn f(a: Bool, s: Str) -> Bool { a && { Str.drop(s); true } }",
        "proc f(ref a: vec.Vec(i64)) -> i64 { for i in 0..vec.len(a) with s: i64 = 0 { a[i] } }",
    ] {
        let found = errors(&format!("{MISUSED}{line}\n"));
        assert!(found.is_empty(), "{line}\n{found:?}");
    }
}

/// A call that leaves out a type takes a refinement from the type that is expected, also as an argument of a
/// call that leaves something out itself.
#[test]
fn refinements_from_what_is_expected() {
    let before = r#"import "std/option.vow";
import "std/vec.vow";
type Month = i64 where 1 <= self && self <= 12
type Two(T: Type) { two(a: T, b: T) }
type Year(n: i64) : Own { year(months: Array(Month, n), at: i64) }
fn free(ghost n: i64, y: Year(n)) -> Unit { match y { year(a, _) => Array.drop(a) } }
fn first(ghost n: i64, ref a: Array(Month, n), k: Month) -> i64 { k }
"#;
    prints(
        &format!(
            "{before}fn whole() -> Year(3) {{ Year.year(Array.new(3, 7), 0) }}
fn some() -> option.Option(Two(Month)) {{ option.Option.some(Two.two(1, 12)) }}
fn list() -> vec.Vec(Month) {{ vec.push(vec.push(vec.new(), 1), 2) }}
proc main() {{
  let y = Year.year(Array.new(3, 100 - 98), 4);
  match ref y {{ year(a, at) => print_line(a[2] + at) }}
  free(y);
  free(whole());
  match some() {{ some(two(a, b)) => print_line(a + b), none => {{}} }}
  let v = list();
  print_line(v[1] + vec.len(v));
  vec.drop(v);
}}
"
        ),
        "6\n13\n4\n",
    );
    wrong(
        before,
        &[
            ("fn f() -> Unit { free(Year.year(Array.new(3, 13), 0)) }", "E1104", "13 is no `Month`"),
            ("fn f(n: i64) -> Unit { free(Year.year(Array.new(3, n), 0)) }", "E1104", "`n` is not known to be a `Month`"),
            ("fn f() -> option.Option(Two(Month)) { option.Option.some(Two.two(1, 0)) }", "E1104", "0 is no `Month`"),
            ("fn f() -> Unit { free(Year.year(Array.new(3, \"a\"), 0)) }", "E2002", "expected: Month"),
            // One that is there keeps its type.
            ("fn f(a: Array(i64, 3)) -> Unit { free(Year.year(a, 0)) }", "E2002", "expected: Array(Month, 3)"),
            ("fn f(v: vec.Vec(i64)) -> vec.Vec(Month) { vec.push(v, 1) }", "E2002", "actual: vec.Vec(i64)"),
            // What the call around it leaves out as well says nothing.
            (
                "type W(T: Type) : Own { w(v: vec.Vec(T), x: T) }\nfn f() -> W(i64) { let w = W.w(vec.new(), 3); w }",
                "E2070",
                "cannot tell `T`",
            ),
        ],
    );
}

/// A name that the form binds, or that its body binds, hides nothing that is written outside of the form.
#[test]
fn a_form_means_what_it_says() {
    prints(
        r#"import "std/vec.vow";
type P { p(a: i64, b: i64) }

proc count(n: i64) -> i64 where 0 <= n { for n in 0..n with s: i64 = 0 { s + 1 } }
proc closed(n: i64) -> i64 where 0 <= n { for i in 0..=n with s: i64 = 0 { let n = -1; s + 1 + i64.and(n, 0) } }
proc from(s: i64) -> i64 where 0 <= s && s < 100 { for i in s..100 with s: i64 = 0 { s + 1 } }
proc to(s: i64) -> i64 where 0 <= s { for i in 0..s with s: i64 = 0 { s + 1 } }
proc both(n: i64) -> i64 where 0 <= n && n < 100 { for i in n..n + 3 with n: i64 = n { n + i } }
proc nested(n: i64) -> i64 where 0 <= n { for i in 0..=n with s: i64 = 0 { for i in 0..=i with s: i64 = s { s + i } } }
proc same(n: i64) -> i64 where 0 <= n { for i in 0..=n with s: i64 = 0 { for n in 0..=n with s: i64 = s { s + n } } }
proc unused(n: i64) -> i64 where 0 <= n { for _ in 0..n with s: i64 = 0 { s + 1 } }
proc element(ref v: vec.Vec(i64)) -> i64 { for v in v with s: i64 = 0 { s + v } }
proc hidden(ref v: vec.Vec(i64)) -> i64 { for x in v with s: i64 = 0 { let v = 1; s + x * v } }
proc carried(ref v: vec.Vec(i64)) -> i64 {
  let r = for x in v with v: vec.Vec(i64) = vec.push(vec.new(i64), 7) where vec.len(v) == 1 {
    let w = vec.push(vec.new(i64), v[0] * 10 + x);
    vec.drop(v);
    w
  };
  let n = if 0 < vec.len(r) { r[0] } else { -1 };
  vec.drop(r);
  n
}

fn inner(x: P, y: P) -> P { x with { b = (y with { a = x.a }).a } }
fn other_field(x: P, y: P) -> P { x with { a = 1, b = (y with { b = x.a }).b } }
fn swapped(x: P) -> P { x with { a = x.b, b = x.a } }
fn twice(x: P, y: P) -> P { x with { a = (x with { a = x.b, b = 5 }).a, b = (y with { a = y.b, b = x.b + y.a }).b } }
fn under(x: P, y: P) -> P { x with { a = { let x = y; x.a }, b = match y { p(a, b) => x.a + a } } }
fn shown(x: P) -> i64 { x.a * 100 + x.b }

type T { a(n: i64), b(n: i64), c }
fn last(n: i64, m: i64) -> i64 { match n { 5 => 1, m => match m { 6 => 2, k => k } } }
fn values(x: T, y: T) -> i64 {
  match x { a(0) => 0, y => match y { b(0) => 1, z => match z { a(n) => n, b(n) => n + 10, c => 20 } } }
}
fn within(x: T, y: T) -> i64 { match x { a(0) => 0, y => { let x = T.c; match y { a(n) => n, b(n) => n + 10, c => 20 } } } }
fn tested(x: i64) -> Bool { x + 1 in 0..(if x + 2 in 0..5 { 3 } else { 100 }) }

proc main() -> i64 {
  print_line($"{count(3)} {closed(3)} {from(90)} {to(5)} {both(5)} {nested(3)} {same(2)} {unused(4)}");
  let v = vec.push(vec.push(vec.new(i64), 1), 2);
  print_line($"{element(v)} {hidden(v)} {carried(v)}");
  vec.drop(v);
  let x = P.p(1, 2);
  let y = P.p(3, 4);
  print_line($"{shown(inner(x, y))} {shown(other_field(x, y))} {shown(swapped(x))} {shown(twice(x, y))} {shown(under(x, y))}");
  print_line($"{last(7, 70)} {values(T.b(1), T.c)} {within(T.b(1), T.c)} {tested(1)} {tested(3)}");
  0
}
"#,
        "3 4 10 5 23 10 9 4\n3 3 712\n101 101 201 205 304\n7 11 11 true true\n",
    );
}

/// The value before `with` is computed first and once, with and without a `?` in the fields, and freed when one fails.
#[test]
fn with_is_computed_as_written() {
    prints(
        r#"import "std/option.vow";
type P { p(a: i64, b: i64) }
type Q : Own { q(s: Str, n: i64) } derive (free)

proc make() -> P { print_line("make"); P.p(1, 2) }
proc owned(n: i64) -> Q { print_line($"make {n}"); Q.q(Str.from_i64(n), n) }
proc get(n: i64) -> option.Option(i64) { print_line($"get {n}"); if n == 0 { option.Option.none(i64) } else { option.Option.some(i64, n) } }
proc num(n: i64) -> i64 { print_line($"num {n}"); n }

proc go(n: i64) -> option.Option(P) { let q = make() with { a = get(n)?, b = num(7) }; option.Option.some(P, q) }
proc plain() -> P { make() with { b = num(1), a = num(2) } }
proc two(n: i64) -> option.Owned(Q) { option.Owned.some(owned(3) with { n = get(4)? } with { n = get(n)? }) }
proc hold(a: Q, n: i64) -> option.Owned(Q) { let r = a with { n = get(n)? + a.n }; option.Owned.some(r) }
proc end(o: option.Owned(Q)) -> i64 { match o { none => 0, some(q) => { let n = q.n; Q.free(q); n } } }

proc main() -> i64 {
  let _ = go(0);
  let _ = go(1);
  let _ = plain();
  print_line(end(two(0)));
  print_line(end(two(6)));
  print_line(end(hold(owned(8), 0)));
  print_line(end(hold(owned(8), 1)));
  0
}
"#,
        "make\nget 0\nmake\nget 1\nnum 7\nmake\nnum 1\nnum 2\nmake 3\nget 4\nget 0\n0\nmake 3\nget 4\nget 6\n6\nmake 8\nget 0\n0\nmake 8\nget 1\n9\n",
    );
}

/// The result of a proc goes into a refinement and out of it wherever it may stand.
#[test]
fn refinements_of_what_a_proc_gives() {
    prints(
        r#"type Any = i64 where true
type Pos = i64 where 0 < self
type Text : Own = Str where true

proc get() -> i64 { print_line("got"); 1 }
proc any() -> Any { get() }
proc a() -> i64 { let x: Any = get(); let y: i64 = any(); x + y }
proc b(c: Bool) -> Any { if c { get() } else { any() } }
proc c() -> i64 { match any() { 1 => 5, n => n } }
proc d() -> Any { let p: Any = loop (i: i64 = 0) -> i64 { if i < 3 { let _ = get(); continue(i + 1) } else { break(i) } }; p }
proc e() -> Pos { let g = get(); if 0 < g { g } else { 1 } }
proc take(a: Any, b: i64) -> i64 { a * 10 + b }
proc f() -> i64 { take(get(), any()) }
proc copy() -> Str { Str.clone("text") }
proc text() -> Text { copy() }
proc back() -> Str { text() }

proc main() -> i64 {
  print_line($"{a()} {b(true)} {b(false)} {c()} {d()} {e()} {f()}");
  let s = back();
  print_line(s);
  Str.drop(s);
  0
}
"#,
        &("got\n".repeat(11) + "2 1 1 5 3 1 11\ntext\n"),
    );
}

/// The result of a loop goes into a refinement type or out of it, too.
#[test]
fn refinements_of_what_a_loop_gives() {
    prints(
        r#"import "std/vec.vow";
type Any = i64 where true
type Two = Any where true
type Full : Own = vec.Vec(i64) where 0 < vec.len(self)
proc a() -> Any { loop (i: i64 = 0) -> i64 { if i < 3 { continue(i + 1) } else { break(i) } } }
proc b() -> Two { for i in 0..3 with s: i64 = 7 { s } }
proc c() -> i64 { let p: i64 = loop (i: i64 = 0) -> Two { if i < 3 { continue(i + 1) } else { break(i) } }; p }
proc d(yes: Bool) -> Any { if yes { loop (i: i64 = 0) -> i64 { if i < 5 { continue(i + 1) } else { break(i) } } } else { 4 } }
proc e(v: Full) -> vec.Vec(i64) { for i in 0..3 with w: Full = v { if i == 1 { break(w) } else { w } } }
proc f() -> i64 { match loop (i: i64 = 0) -> Any { if i < 3 { continue(i + 1) } else { break(i) } } { 3 => 30, n => n } }
proc g() -> Bool { (for i in 0..3 with s: Two = 7 { s }) == 7 }
proc main() {
  let v = e(vec.push(vec.new(i64), 1));
  print_line($"{a()} {b()} {c()} {d(true)} {d(false)} {vec.len(v)} {f()} {g()}");
  vec.drop(v);
}
"#,
        "3 7 3 5 4 1 30 true\n",
    );
}

/// `==` and a text look at the value in a refinement, whatever functions the refinement has.
#[test]
fn a_refinement_is_its_value() {
    prints(
        r#"import "std/option.vow";
type Early = i64 where self in 0..360
fn before(a: Early, b: Early) -> Bool { a == b }
fn Early.eq(a: Early, b: Early) -> Bool { i64.rem(a, 180) == i64.rem(b, 180) }
fn Early.show(a: Early) -> Str { Str.clone("early") }
fn after(a: Early, b: Early) -> Bool { a == b }
type M = i64 where self in 1..=12 derive (eq, show)
type S : Own = Str where 0 < Str.len(self) derive (eq, free)
type SS : Own = S where self == "ab"
type One = i64 where Eq(i64, self, 1)
fn m(m: M, n: i64) -> Bool { m == n && n == m }
fn s(ref s: S) -> Bool { s == "ab" }
fn is_one(n: i64) -> Bool { match One.check(n) { some(_) => true, none => false } }

proc main() -> i64 {
  let x: S = "ab";
  print_line($"{before(10, 190)} {after(10, 190)} {Early.eq(10, 190)} {m(3, 3)} {s(x)} {is_one(1)} {is_one(2)}");
  Str.drop(x);
  let e: Early = 7;
  print_line($"{e}");
  let b: S = "ab";
  match SS.check(b) { some(t) => { print_line(t); Str.drop(t) }, none => print_line("none") };
  0
}
"#,
        "false false true true true true false\n7\nab\n",
    );
}

/// Reading JSON tests a condition with a parameter of the type, also for a type inside another one.
#[test]
fn json_with_a_parameter() {
    prints(
        r##"import "std/option.vow";
import "std/json.vow";
import "std/vec.vow";
type Less(n: i64) = i64 where self < n derive (json)
type One = i64 where Eq(i64, self, 1) derive (json)
type Row(k: i64) : Own { row(a: Less(k), more: vec.Vec(Less(k)), o: One) } derive (free, json)

proc read(n: i64, ref s: Str) {
  match json.parse(s) {
    error(_) => print_line("no JSON"),
    ok(v) => {
      match Row.from_json(n, v) {
        ok(row) => { print_line(row.a); Row.free(n, row) },
        error(why) => { print_line(why); Str.drop(why) },
      };
      json.free(v)
    },
  }
}

proc main() -> i64 {
  read(5, r#"{"a": 3, "more": [1, 4], "o": 1}"#);
  read(5, r#"{"a": 3, "more": [1, 5], "o": 1}"#);
  read(5, r#"{"a": 3, "more": [], "o": 2}"#);
  0
}
"##,
        "3\n.more[1]: this does not hold: self < n\n.o: this does not hold: (self) == (1)\n",
    );
}

/// An argument that consumes a variable is computed after those that read it, whatever it gives. A `break` can consume
/// a variable whose type mentions another one that it consumes.
#[test]
fn what_is_consumed_last() {
    prints(
        r#"import "std/vec.vow";
type I : Own { wrap(n: i64, s: Str), empty } derive (free)
type B : Own { b(item: I, k: i64) } derive (free)
fn second(a: Unit, n: i64) -> i64 { n }
fn length(v: vec.Vec(i64)) -> i64 { second(vec.drop(v), vec.len(v)) }
proc carry(v: vec.Vec(i64), k: i64) -> i64 {
  let a = Array.new(vec.len(v), 7);
  loop (i: i64 = 0) -> i64 {
    if i < k { continue(i + 1) } else { let r = Array.len(a); Array.drop(a); vec.drop(v); break(r) }
  }
}
fn see(ref i: I) -> i64 { match i { wrap(n, s) => n + Str.len(s), empty => 0 } }
fn part(ref b: B) -> i64 { match ref (b).item { wrap(0, _) => 0, other => see(other) } }
fn path(ref b: B) -> i64 { match b.item { wrap(0, _) => 0, other => see(other) } }
fn field(ref b: B) -> i64 { match b.k { 0 => 0, k => k + 1 } }

proc main() -> i64 {
  let v = vec.push(vec.new(i64), 3);
  let w = vec.push(vec.new(i64), 3);
  let b = B.b(I.wrap(5, Str.clone("abc")), 6);
  print_line($"{length(v)} {carry(w, 3)} {part(b)} {path(b)} {field(b)}");
  B.free(b);
  0
}
"#,
        "1 1 8 8 7\n",
    );
}

/// Forms inside of each other cost what they are, and one that would need too much is refused at once.
#[test]
fn many_forms_in_each_other() {
    let changes: String = (0..60).map(|i| format!(" with {{ x = {i} }}")).collect();
    let matches = (0..40).fold("t".to_string(), |t, i| format!("match g({t}) {{ a => T.b({i}), other => other }}"));
    let deep = |n: usize| {
        (0..n).fold("n".to_string(), |b, i| format!("match w {{ wrap(zero()) => 0, other{i} => {{ let q{i} = other{i}; {b} }} }}"))
    };
    let src = format!(
        "type P {{ p(x: i64, y: i64) }}
type T {{ a, b(n: i64) }}
type N {{ zero, one(n: i64) }}
type W {{ wrap(n: N) }}
fn f(a: P) -> P {{ a{changes} }}
fn g(t: T) -> T {{ t }}
fn h(t: T) -> T {{ {matches} }}
fn k(w: W, n: i64) -> i64 {{ {} }}
proc main() -> i64 {{
  let p = f(P.p(0, 5));
  let n = match h(T.a) {{ a => -1, b(n) => n }};
  print_line($\"{{p.x}} {{p.y}} {{n}} {{k(W.wrap(N.one(1)), 5)}}\");
  0
}}
",
        deep(6)
    );
    prints(&src, "59 5 0 5\n");
    let src = format!("type N {{ zero, one(n: i64) }}\ntype W {{ wrap(n: N) }}\nfn k(w: W, n: i64) -> i64 {{ {} }}\n", deep(30));
    let found = errors(&src);
    assert!(matches!(found.as_slice(), [(3, code, _)] if code == "E0115"), "{found:?}");
}

/// The quotes and braces in a value of a `$\"\"\"` text do not end it.
#[test]
fn quotes_in_a_value() {
    prints(
        "proc main() -> i64 {
  let n = 3;
  print_line($\"\"\"
    {r#\"a\"\"\"b\"#} {if n == 3 { \"}\\\"{\" } else { \"x\" }} {{ {$\"<{n}>\"} {'\"'}
    \"\"\");
  0
}
",
        "a\"\"\"b }\"{ { <3> 34\n",
    );
}

/// `f(count = 3)` is `f(3)`: the name is compared with the declaration, and the place decides.
#[test]
fn arguments_with_names() {
    prints(
        r#"import "std/vec.vow";
type Point { at(x: i64, y: i64) } derive (show)
type Pair(A: Type, B: Type) { pair(a: A, b: B) }
type L : Own { l(items: vec.Vec(i64), n: i64) }
proc later(ms: i64, by: i64) -> i64 { ms + by }
service Clock { ahead(ms: i64, by: i64) -> i64 = later }
axiom same : (n: i64, m: i64) -> Eq(i64, n + m, n + m);
fn sub(from: i64, take: i64) -> i64 { from - take }
fn under(x: i64, limit: i64) -> i64 where lo: 0 <= x, hi: x < limit { x }
fn down(n: i64, acc: i64) -> i64 where 0 <= n decreases n {
    if n == 0 { acc } else { down(n = n - 1, acc = acc + n) }
}
fn known(k: i64) -> i64 where 0 < k { ghost let _ = down.unfold(n = k, acc = 0); k }
fn first(ref v: vec.Vec(i64), at: i64) -> i64 where at in 0..vec.len(v) { v[at] }
fn L.free(l: L) -> Unit { match l { l(items, _) => vec.drop(v = items) } }
rec {
proc even(n: i64) -> Bool where 0 <= n { if n == 0 { true } else { odd(n = n - 1) } }
proc odd(n: i64) -> Bool where 0 <= n { if n == 0 { false } else { even(n = n - 1) } }
}
proc say(what: Str, n: i64) -> i64 { print_line($"{what} {n}"); Str.drop(what); n }
proc main() needs Clock {
    print_line($"{Point.at(x = 3, y = 4)} {Point.at(3, y = 4)}");
    print_line($"{sub(from = 10, take = 3)} {sub(10, take = 3)} {sub(from = 10, 3)}");
    print_line($"{under(x = 3, limit = 5)} {under(3, limit = 5, lo = auto, hi = auto)} {under(3, 5, auto, hi = auto)}");
    print_line($"{down(n = 4, acc = 0)} {i64.div(a = 7, b = 2)} {i64.div(7, 2, nz = auto)} {even(n = 6)}");
    let p: Pair(A = i64, B = Bool) = Pair.pair(a = 1, b = true);
    let q = Pair.pair(A = i64, B = Bool, a = 1, b = true);
    print_line($"{p.a + q.a} {Clock.ahead(ms = 1, by = 2)}");
    // What is written first is computed first.
    print_line($"{sub(from = say("a", n = 1), take = say(what = "b", 2))}");
    let l = L.l(items = vec.push(vec.new(T = i64), 5), n = 2);
    print_line($"{first(v = l.items, at = 0)} {first(l.items, at = 0)}");
    L.free(l = l);
    let s = loop (i: i64 = 0, sum: i64 = 0) -> i64 where i in 0..=5 {
        if i < 5 { continue(i = i + 1, sum = sum + i) } else { break(sum) }
    };
    let t = for k in 0..5 with sum: i64 = 0 { if k == 2 { continue(sum = sum) } else { sum + k } };
    print_line($"{s} {t}");
    io.print_i64(x = s);
}
"#,
        "at(3, 4) at(3, 4)\n7 7 7\n3 3 3\n10 3 3 true\n2 3\na 1\nb 2\n-1\n5 5\n10 8\n10\n",
    );
}

/// The name of a function that has a parameter which calls leave out is no `proc` without it, and the message says what is.
#[test]
fn a_function_with_a_parameter_that_calls_leave_out_is_passed() {
    let before = "import \"std/chan.vow\";\nimport \"std/vec.vow\";\n";
    let hint = "hint: only a call can leave out `T`: write `proc(v) => vec.drop(v)`";
    let vectors = "proc f(r: chan.Receiver(vec.Vec(i64)))";
    wrong(
        before,
        &[
            (&format!("{vectors} {{ chan.finish(r, vec.drop) }}"), "E2002", hint),
            ("proc f(v: vec.Vec(vec.Vec(i64))) { vec.drain(v, vec.drop) }", "E2002", hint),
        ],
    );
    for free in ["proc(v) => vec.drop(v)", "vec.drop(i64)"] {
        let found = errors(&format!("{before}{vectors} {{ chan.finish(r, {free}) }}\n"));
        assert!(found.is_empty(), "{free}: {found:?}");
    }
    // Such a call has to be right: what no argument says cannot be left out, and what is wrong with an argument stays wrong.
    let functions = "fn f(ghost n: i64, x: i64) -> i64 { x }\nproc g(ghost T: Type, v: vec.Vec(T), n: i64) -> i64 { vec.drop(v); n }\n\
                     proc take(g: proc(a: i64) -> i64) -> i64 { g(1) }\nproc both(g: proc(a: Str, n: i64) -> i64) -> i64 { g(\"\", 1) }\n";
    for (line, expected) in [("proc h() -> i64 { take(f) }", "E2002"), ("proc h() -> i64 { both(g) }", "E2015")] {
        let found = errors(&format!("{before}{functions}{line}\n"));
        let [(_, code, text)] = &found[..] else { panic!("{line}: {found:?}") };
        assert!(code == expected && !text.contains("can leave out"), "{line}: {text}");
    }
    // A parameter without a name gets one, and what is written there is right, also for what is lent.
    let before = "import \"std/vec.vow\";\nfn size(ghost T: Type, ref _: vec.Vec(T), n: i64, ghost k: i64) -> i64 { n }\n\
                  proc take(g: proc(ref v: vec.Vec(i64), n: i64, ghost k: i64) -> i64) { }\n";
    let lambda = "proc(ref x0, n, ghost k) => size(x0, n, k)";
    wrong(before, &[("proc h() { take(size) }", "E2002", &format!("write `{lambda}`"))]);
    let found = errors(&format!("{before}proc h() {{ take({lambda}) }}\n"));
    assert!(found.is_empty(), "{found:?}");
}

/// The lambda that the message suggests has a name of its own for each parameter, none that the function already has.
#[test]
fn names_in_a_suggested_lambda_are_free() {
    let before = "import \"std/vec.vow\";\nfn two(ghost T: Type, v: T, n: i64, n: i64) -> i64 { n }\n\
                  fn beside(ghost T: Type, x1: T, _: i64, _: i64) -> i64 { x1 }\nfn vec.of(ghost T: Type, vec: T, vec1: i64, n: i64) -> i64 { n }\n\
                  proc three(g: proc(a: i64, b: i64, c: i64) -> i64) { }\n"
        .replace("{ x1 }", "{ 1 }");
    // A call through a variable leaves nothing out, so there is no such lambda.
    let variable = "proc one(g: proc(a: i64) -> i64) { }\nproc h(v: (ghost T: Type) -> (v: T) -> i64) { one(v) }\n";
    let found = errors(variable);
    let [(_, code, text)] = &found[..] else { panic!("{found:?}") };
    assert!(code == "E2002" && !text.contains("can leave out"), "{text}");
    for (call, lambda) in [
        // Two parameters of one name.
        ("proc h() { three(HERE) }", "proc(v, n, n1) => two(v, n, n1)"),
        // One without a name, which would get that of another.
        ("proc h() { three(HERE) }", "proc(x1, x2, x3) => beside(x1, x2, x3)"),
        // The first part of the function's name, and a number that a later one has.
        ("proc h() { three(HERE) }", "proc(vec2, vec1, n) => vec.of(vec2, vec1, n)"),
    ] {
        let name = lambda.split(['>', '(']).nth(2).expect("a call").trim();
        wrong(&before, &[(&call.replace("HERE", name), "E2002", &format!("write `{lambda}`"))]);
        let found = errors(&format!("{before}{}\n", call.replace("HERE", lambda)));
        assert!(found.is_empty(), "{lambda}: {found:?}");
    }
}

/// The place decides, so a name that is wrong there is an error, whatever else it is the name of.
#[test]
fn wrong_names_of_arguments() {
    wrong(
        "type P { p(x: i64, y: i64) }\ntype Q(A: Type) { q(a: A) }\nfn sub(from: i64, take: i64) -> i64 { from - take }\n\
         fn curry(a: i64) -> (b: i64) -> i64 { fn(b: i64) => a + b }\nfn flag(ok: Bool) -> i64 { if ok { 1 } else { 0 } }\n\
         fn low(x: i64) -> i64 where 0 <= x { x }\nfn any(_: i64) -> i64 { 1 }\n",
        &[
            ("fn f() -> i64 { sub(take = 3, from = 10) }", "E0126", "an argument of `sub`: expected `from` at this place, found `take`\n"),
            (
                "fn f() -> i64 { sub(take = 3, 10) }",
                "E0126",
                "hint: a name moves no argument: they stand in the order `from, take`, and `from` comes here",
            ),
            ("fn f() -> i64 { sub(form = 3, 10) }", "E0126", "hint: write `from = ..`, or only the value"),
            (
                "fn f() -> i64 { sub(3, take = 10, take = 3) }",
                "E0126",
                "an argument of `sub`: expected only a value, because there is no parameter at this place",
            ),
            ("fn f() -> i64 { sub(3, from = 10) }", "E0126", "an argument of `sub`: expected `take` at this place"),
            ("fn f() -> P { P.p(y = 3, x = 10) }", "E0126", "an argument of `P.p`: expected `x` at this place"),
            ("fn f() -> Q(i64) { Q.q(A = 3) }", "E0126", "an argument of `Q.q`: expected `a` at this place"),
            ("fn f() -> Q(B = i64) { Q.q(3) }", "E0126", "an argument of `Q`: expected `A` at this place"),
            ("fn f() -> i64 { curry(1)(b = 2) }", "E0126", "expected only a value after the first `(..)`, which goes to the result"),
            (
                "fn f() -> i64 { curry(a = 1, b = 2) }",
                "E0126",
                "an argument of `curry`: expected only a value, because there is no parameter at this place",
            ),
            ("fn f(x: i64) -> i64 { flag(x = 3) }", "E0126", "hint: write `ok = ..`; to compare `x` with a value, write `x == ..`"),
            (
                "fn f() -> i64 { low(3, _ = auto) }",
                "E0126",
                "an argument of `low`: expected only a value, because the parameter at this place has no name, found `_`",
            ),
            (
                "fn f() -> i64 { any(_ = 3) }",
                "E0126",
                "an argument of `any`: expected only a value, because the parameter at this place has no name, found `_`",
            ),
            ("fn f() -> Eq(a = i64, 1, 1) { refl(i64, 1) }", "E0126", "found one of a value or of a built-in form"),
            ("fn f() -> Eq(i64, 1, 1) { refl(i64, x = 1) }", "E0126", "found one of a value or of a built-in form"),
            ("fn f(g: (n: i64) -> i64) -> i64 { g(n = 3) }", "E0126", "found one of a value or of a built-in form"),
            (
                "fn f(sub: (from: i64, take: i64) -> i64) -> i64 { sub(from = 3, take = 1) }",
                "E0126",
                "found one of a value or of a built-in form",
            ),
            ("fn f() -> i64 { (fn(n: i64) => n)(n = 3) }", "E0126", "found one of a value or of a built-in form"),
            ("proc f() { print(x = 3) }", "E0126", "an argument of `print` with a name: expected only the value, found `x`"),
            ("fn f() -> i64 { nothing(n = 3) }", "E1001", "unknown name"),
            ("fn f() -> i64 { sub(from: 3, take: 1) }", "E0100", "hint: an argument with the name of its parameter is `name = value`"),
            ("fn f() -> i64 { sub(from = , 1) }", "E0100", "expected an expression"),
            ("fn f() -> i64 { sub(P.x = 1, 1) }", "E0100", "expected `,` or `)`, found `=`"),
            ("fn f() -> i64 { sub(from = 1) }", "E2002", "type mismatch"),
            (
                "proc f() -> i64 { loop (i: i64 = 0, s: i64 = 0) -> i64 { if i < 5 { continue(s = 1, i = 2) } else { break(s) } } }",
                "E0126",
                "an argument of `continue`: expected `i` at this place, found `s`",
            ),
            (
                "proc f() -> i64 { for i in 0..3 with s: i64 = 0 { continue(i = 1) } }",
                "E0126",
                "an argument of `continue`: expected `s` at this place, found `i`",
            ),
            ("proc f() { for i in 0..3 { continue(i = 1) } }", "E0124", "expected no value, found 1"),
            ("fn f() -> i64 { let sub = 1; sub(from = 3, take = 1) }", "E0126", "found one of a value or of a built-in form"),
        ],
    );
}

/// What the cache knows of a call stays true when the declaration that it calls gets other names.
#[test]
fn a_parameter_with_another_name_is_noticed() {
    let dir = TempDir::new("short");
    let file = dir.path("p.vow");
    let cache = dir.path("cache");
    let check = |parameters: &str| {
        let text =
            format!("fn sub({parameters}) -> i64 {{ from - take }}\nproc main() {{ print_line($\"{{sub(from = 3, take = 1)}}\"); }}\n");
        std::fs::write(&file, text).expect("write");
        run_cmd(Command::new(vow_bin()).arg("run").arg(&file).env(vow_cli::CACHE_DIR_VAR, &cache), Duration::from_secs(60))
    };
    for _ in 0..2 {
        assert_eq!(check("from: i64, take: i64").stdout, "2\n");
        let other = check("take: i64, from: i64");
        assert!(
            other.stderr.contains("error[E0126]: the name of an argument of `sub`: expected `take` at this place, found `from`"),
            "{}",
            other.stderr
        );
    }
}

/// `const`: values that are part of the program. The runner of the module fails when something is
/// still allocated, so nothing here is made where it is used.
#[test]
fn constants() {
    prints(
        r#"import "std/vec.vow";
import "std/float.vow";
type Planet : Own { planet(name: Str, moons: i64) }
type Point { point(x: i64, y: i64) }
type Shape { dot, box(w: f64, h: f64), named(p: Point) }
type Small = i64 where self < 10
type L : Own { nil, cons(h: Str, t: L) }
const LIMIT: i64 = 4 * 1024;
const MASK: i64 = i64.shl(1, 20) - 1;
const HALF: f64 = 1.0 /. 2.0;
const NAME: Str = "vow";
const HOME: Planet = Planet.planet("Earth", 1);
const PRIMES: vec.Table(i64, _) = [2, 3, 5, 7, LIMIT];
const WORDS: vec.Table(Str, 3) = ["a", "", "def"];
const PLANETS: vec.Table(Planet, _) = [HOME_COPY(), Planet.planet("Mars", 2)];
const SHAPES: vec.Table(Shape, _) = [Shape.dot, Shape.box(0.5, -1.5 *. 2.0), Shape.named(Point.point(3, -4))];
const FLAGS: vec.Table(Bool, _) = [true, 2 < 1, !false && true];
const SMALL: vec.Table(Small, _) = [1, 9];
const CHAIN: L = L.cons("p", L.cons("qr", L.nil));
const CHAINS: vec.Table(L, _) = [L.nil, L.cons("xyz", L.nil)];
const NOTHING: vec.Table(Str, _) = [];
fn total(ref v: vec.Vec(i64)) -> i64 { vec.fold(v, 0, fn(s, ref x) => s + x) }
fn size(ref l: L) -> i64 { match l { nil => 0, cons(h, t) => Str.len(h) + 10 * size(t) } }
fn area(s: Shape) -> f64 { match s { dot => 0.0, box(w, h) => w *. h, named(p) => f64.from_i64(p.x * p.y) } }
fn low(i: i64) -> i64 where i in 0..LIMIT { i }
fn nth(i: i64) -> i64 where i in 0..5 { PRIMES[i] }
proc add(i: i64) -> i64 { PRIMES[0] + i }
proc main() {
  par let a = add(1), b = add(2);
  print_line($"{nth(4)} {total(PRIMES)} {low(4095)} {MASK} {a + b} {HALF} {NAME} {HOME.name}{HOME.moons}");
  for w in WORDS { print($"[{w}]"); }
  for p in PLANETS { print($" {p.name}{p.moons}"); }
  for s in SHAPES { print($" {area(s)}"); }
  for f in FLAGS { print($" {f}"); }
  print_line($" {SMALL[1] + 1} {size(CHAIN)} {size(CHAINS[0])} {size(CHAINS[1])} {vec.len(NOTHING)}");
  match CHAIN { cons(h, t) => print_line(h), nil => {} }
  let mine = vec.push(vec.clone(PRIMES, fn(ref x) => x), 6);
  print_line(total(mine) - total(PRIMES));
  vec.drop(mine);
}
"#
        .replace("HOME_COPY()", "Planet.planet(\"Earth\", 1)")
        .as_str(),
        "4096 4113 4095 1048575 7 0.5 vow Earth1\n[a][][def] Earth1 Mars2 0.0 -1.5 -12.0 true false true 10 21 0 3 0\np\n6\n",
    );
}

/// Lists in lists, in records and in arrays. The kernel finds the types of the elements, and a `_` is the length of the first list.
#[test]
fn lists_in_lists() {
    prints(
        r#"import "std/vec.vow";
import "std/u8.vow";
import "std/option.vow";
const F2: i64 = 7;
type R : Own { r(name: Str, xs: vec.Vec(u8)) }
type A : Own { a(n: i64, xs: Array(u8, 3), deep: vec.Vec(vec.Vec(Str))) }
type R2 : Own { r(xs: Array(i64, 2)) }
type P(T: Own) : Own { p(x: T, y: i64) }
const J: vec.Table(vec.Vec(i64), _) = [[1, 2], [3], [], [4, 5, 6]];
const M: vec.Table(vec.Table(i64, _), _) = [[1, 2, 3], [4, 5, 6]];
const N: vec.Table(Array(u8, _), 2) = [[1, 2, 3], [4, 5, 255]];
const F: Array(i64, 4) = [10, 20, 30, 40];
const G: Array(u8, _) = [1, 2, 200];
const RS: vec.Table(R, _) = [R.r("a", [1, 2]), R.r("b", []), R.r("c", [1, 2, 3, 4, 5, 6, 7, 8, 9])];
const AS: vec.Table(A, _) = [A.a(1, [7, 8, 9], [["x", "y"], [], ["zz"]])];
const ONE: R = R.r("one", [9]);
const PS: vec.Table(P(vec.Vec(i64)), _) = [P.p([1, 2], 3)];
const O: option.Owned(vec.Vec(i64)) = option.Owned.some([5, 6]);
const IN: vec.Table(R2, _) = [R2.r(([1, 2])), (R2.r((([3, 4])))), R2.r(xs = ([5, 6]))];
const NONE: vec.Table(vec.Vec(Str), _) = [];
const D: vec.Table(vec.Table(vec.Table(Str, 1), 2), _) = [[["a"], ["b"]], [["c"], ["d"]]];
const NAMED: vec.Table(vec.Vec(i64), _) = [[F2, F2 + 1], [F2]];
fn m(i: i64, j: i64) -> i64 where i in 0..2, j in 0..3 { M[i][j] }
fn n(i: i64, j: i64) -> i64 where i in 0..2, j in 0..3 { N[i][j] }
fn f(i: i64) -> i64 where i in 0..4 { F[i] }
fn sum(ref v: vec.Vec(i64)) -> i64 { vec.fold(v, 0, fn(s, ref x) => s + x) }
fn known() -> Eq(vec.Vec(vec.Vec(i64)), J, J) { ghost let _ = J.unfold(); refl(vec.Vec(vec.Vec(i64)), J) }
proc add(i: i64) -> i64 { F[1] + i }
proc main() {
  print_line($"{m(1, 2)} {n(1, 2)} {f(3)} {G[2]}");
  for r in J { print($" {vec.len(r)}:{sum(r)}"); }
  for r in RS { print($" {r.name}"); for x in r.xs { print($",{x}"); } }
  for r in AS { print($" {r.n} {r.xs[0]}{r.xs[1]}{r.xs[2]}"); for t in r.deep { print("/"); for s in t { print(s); } } }
  print($" {ONE.name}{vec.len(ONE.xs)}");
  for p in PS { print($" {sum(p.x)} {p.y}"); }
  match O { some(v) => print($" {sum(v)}"), none => {} }
  for x in D { for y in x { for z in y { print(z); } } }
  for r in IN { print($" {r.xs[0]}{r.xs[1]}"); }
  let c = vec.clone(J[3], fn(ref x) => x);
  let c = vec.push(c, 1);
  print($" {sum(c)}");
  vec.drop(c);
  par let a = add(1), b = add(2);
  let twice = vec.clone(J, fn(ref r) => vec.clone(r, fn(ref x) => x * 2));
  for r in twice { print($" {sum(r)}"); }
  print_line($" {a + b} {vec.len(NONE)}");
  vec.free_all(twice, fn(r) => vec.drop(r));
}
"#,
        "6 255 40 200\n 2:3 1:3 0:0 3:15 a,1,2 b c,1,2,3,4,5,6,7,8,9 1 789/xy//zz one1 3 3 11abcd 12 34 56 16 6 6 0 30 43 0\n",
    );
}

/// A field of a constructor says what the lists in it are, however deep, also in a list that is made of several parts.
#[test]
fn lists_in_fields() {
    let rows = |n: i64| (0..n).map(|i| format!("[{i}, 255]")).collect::<Vec<_>>().join(", ");
    prints(
        &format!(
            r#"import "std/vec.vow";
import "std/u8.vow";
import "std/f32.vow";
import "std/option.vow";
type S : Own {{ s(xs: vec.Vec(Array(i64, 2))) }}
type D : Own {{ d(n: i64, xs: vec.Vec(vec.Table(Array(u8, 3), 2)), fs: vec.Vec(f32), gs: vec.Vec(Array(f32, 2))) }}
type P(T: Own) : Own {{ p(x: T, ys: vec.Vec(Array(i64, 1)), zs: vec.Vec(T)) }}
const A: S = S.s([[5, 255]]);
const LONG: S = S.s([{}]);
const D1: vec.Table(D, _) = [D.d(1, [[[1, 2, 3], ([4, 5, 6])], [[7, 8, 9], [10, 11, 12]]], [0.5, 1.5], [[0.5, 0.25]]), D.d(2, [], [], [])];
const P1: P(vec.Vec(i64)) = P.p([1], [[2], [3]], [[4, 5], []]);
const P2: P(S) = P.p(S.s([[1, 2]]), [], [S.s([]), S.s([[3, 4]])]);
const O: option.Owned(vec.Vec(f32)) = option.Owned.some([2.5]);
fn Row() -> Own {{ Array(i64, 2) }}
type N : Own {{ n(xs: vec.Vec(Row())) }}
const N1: N = N.n([vec.table_array([1, 2])]);
const P3: P(Array(i64, 2)) = P.p(vec.table_array([1, 2]), [], [vec.table_array([3, 4])]);
proc main() {{
  for x in A.xs {{ print($"{{x[0]}} {{x[1]}}"); }}
  let sum = for x in LONG.xs with sum: i64 = 0 {{ i64.rem(sum * 3, 1000003) + x[0] + x[1] }};
  print_line($" {{vec.len(LONG.xs)}} {{sum}}");
  for d in D1 {{
    for t in d.xs {{ for a in t {{ print($" {{a[0]}},{{a[1]}},{{a[2]}}"); }} }}
    for f in d.fs {{ print($" {{f}}"); }}
    for a in d.gs {{ print($" {{a[0]}} {{a[1]}}"); }}
  }}
  print($" {{vec.len(P1.x)}}");
  for y in P1.ys {{ print($" {{y[0]}}"); }}
  for z in P1.zs {{ print($" {{vec.len(z)}}"); }}
  for s in P2.zs {{ for a in s.xs {{ print($" {{a[1]}}"); }} }}
  for a in N1.xs {{ print($" {{a[1]}}"); }}
  for a in P3.zs {{ print($" {{P3.x[1]}} {{a[1]}}"); }}
  match O {{ some(v) => for f in v {{ print_line($" {{f}}"); }}, none => {{}} }}
}}
"#,
            rows(207)
        ),
        &format!(
            "5 255 207 {}\n 1,2,3 4,5,6 7,8,9 10,11,12 0.5 1.5 0.5 0.25 1 2 3 2 0 4 2 2 4 2.5\n",
            (0..207).fold(0, |sum, i| sum * 3 % 1_000_003 + i + 255)
        ),
    );
}

#[test]
fn wrong_lists_in_lists() {
    wrong(
        "import \"std/vec.vow\";\nimport \"std/u8.vow\";\ntype R : Own { r(name: Str, xs: vec.Vec(i64)) }\n\
         const J: vec.Table(vec.Vec(i64), _) = [[1, 2], [3]];\nconst A: Array(i64, 2) = [1, 2];\nconst M: vec.Table(vec.Table(i64, _), _) = [[1, 2], [3, 4]];\n\
         const S: R = R.r(\"s\", [1]);\n",
        &[
            ("const U: vec.Table(vec.Table(i64, _), _) = [[1, 2], [3]];", "E0127", "expected 2 elements in the list, as its type says, found 1"),
            ("const U: vec.Table(vec.Table(i64, 3), _) = [[1, 2]];", "E0127", "lists of different lengths in a list are of the type `vec.Vec(T)`"),
            ("const U: Array(i64, 3) = [1, 2];", "E0127", "expected 3 elements"),
            ("const U: Array(i64, _) = [];", "E0127", "expected at least one element for an `Array`"),
            ("const U: vec.Table(Array(i64, _), _) = [[1], []];", "E0127", "expected 1 element in the list"),
            ("const U: vec.Table(i64, _) = [[1, 2]];", "E2002", "expected: i64"),
            ("const U: vec.Table(vec.Vec(i64), _) = [1, 2];", "E2002", "expected: vec.Vec(i64)"),
            ("const U: vec.Table(vec.Vec(i64), _) = [[1], [\"a\"]];", "E2002", "actual: Str"),
            ("const U: vec.Table(vec.Vec(u8), _) = [[1], [2, 256]];", "E1104", "256 is no `u8`"),
            ("const U: Array(u8, _) = [1, 256];", "E1104", "256 is no `u8`"),
            ("const U: vec.Table(R, _) = [R.r(\"a\", [1, \"b\"])];", "E2002", "expected: i64"),
            ("type Q : Own { q(xs: vec.Vec(Array(i64, 2))) }\nconst U: Q = Q.q([[5, 255], [5]]);", "E1104", "to be a `vec.Table(i64, 2)`"),
            ("type Q : Own { q(xs: vec.Vec(Array(i64, 2))) }\nconst U: Q = Q.q([5]);", "E2002", "expected: Array(i64, 2)"),
            ("type Q : Own { q(xs: vec.Vec(Array(i64, 2))) }\nconst U: Q = Q.q([vec.table_2(5, 6)]);", "E2002", "expected: Array(i64, 2)"),
            ("fn f() -> i64 { vec.len([1, 2]) }", "E0100", "expected an expression, found `[`"),
            ("fn f() -> i64 { let v = [1, 2]; 1 }", "E0100", "expected an expression, found `[`"),
            // Every index is proved, and nobody owns a part.
            ("fn f() -> i64 { J[1][1] }", "E2035", "1 < vec.len(i64"),
            ("fn f() -> i64 { J[2][0] }", "E2035", "2 < vec.len(vec.Vec(i64), J)"),
            ("fn f() -> i64 { M[1][2] }", "E2035", ""),
            ("fn f() -> i64 { A[2] }", "E2035", "2 < 2"),
            ("fn f() -> 3 == A[0] { ghost let _ = A.unfold(); auto }", "E2035", ""),
            ("proc f() { Array.drop(A); }", "E2050", "the constant `A` belongs"),
            ("fn f() -> Array(i64, 2) { Array.set(A, 0, 1) }", "E2050", "the constant `A` belongs"),
            ("proc f() { vec.drop(J[0]); }", "E2050", ""),
            ("proc f() { let r = J[0]; vec.drop(r); }", "E2505", "borrowed variable `r`"),
            ("proc f() { vec.drop(S.xs); }", "E2050", ""),
            ("proc f() { match S { r(n, xs) => vec.drop(xs) } }", "E2505", "borrowed variable `xs`"),
        ],
    );
}

/// A type of a list, with its length if it is written, and a value for it.
enum Shape {
    Number,
    Vector(Box<Shape>),
    Table(Box<Shape>, Option<usize>),
    Array(Option<usize>),
}

enum Element {
    Number,
    List(Vec<Element>),
    /// A call that makes a table of so many numbers.
    Made(usize),
}

struct Draw(u64);

impl Draw {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_mul(0x5851_F42D_4C95_7F2D).wrapping_add(0x1405_7B7E_F767_814F);
        (self.0 >> 33) as usize % n
    }

    fn length(&mut self) -> Option<usize> {
        (self.below(4) == 0).then(|| 1 + self.below(2))
    }

    fn shape(&mut self, depth: usize) -> Shape {
        match self.below(if depth == 0 { 1 } else { 6 }) {
            0 => Shape::Number,
            1 => Shape::Array(self.length()),
            2 | 3 => Shape::Vector(Box::new(self.shape(depth - 1))),
            _ => Shape::Table(Box::new(self.shape(depth - 1)), self.length()),
        }
    }

    fn element(&mut self, of: &Shape) -> Element {
        let inner = match of {
            Shape::Number => return Element::Number,
            Shape::Table(of, _) if matches!(**of, Shape::Number) && self.below(4) == 0 => return Element::Made(1 + self.below(2)),
            Shape::Vector(of) | Shape::Table(of, _) => of,
            Shape::Array(_) => &Shape::Number,
        };
        // Often two, so that many are right.
        let n = [2, 2, 2, 2, 1, 0][self.below(6)];
        Element::List((0..n).map(|_| self.element(inner)).collect())
    }

    /// The text of the type, at times with the names of its arguments.
    fn ty(&mut self, of: &Shape) -> String {
        let (t, n) = if self.below(4) == 0 { ("T = ", "n = ") } else { ("", "") };
        let length = |l: &Option<usize>| l.map_or("_".to_string(), |l| l.to_string());
        match of {
            Shape::Number => "i64".into(),
            Shape::Vector(of) => format!("vec.Vec({t}{})", self.ty(of)),
            Shape::Table(of, l) => format!("vec.Table({t}{}, {n}{})", self.ty(of), length(l)),
            Shape::Array(l) => format!("Array({t}i64, {n}{})", length(l)),
        }
    }

    fn value(&mut self, e: &Element) -> String {
        let text = match e {
            Element::Number => return self.below(100).to_string(),
            Element::Made(1) => return "vec.table_one(7)".into(),
            Element::Made(_) => return "vec.table_2(7, 8)".into(),
            Element::List(all) => format!("[{}]", all.iter().map(|e| self.value(e)).collect::<Vec<_>>().join(", ")),
        };
        match self.below(5) {
            0 => format!("({text})"),
            1 => format!("(({text}))"),
            _ => text,
        }
    }
}

/// The rule of LANGUAGE.md 3.7: the first list that is written for a type gives the length.
fn fill(ty: &mut Shape, e: &Element) {
    let Element::List(all) = e else { return };
    match ty {
        Shape::Number => {}
        Shape::Array(l) => _ = l.get_or_insert(all.len()),
        Shape::Vector(of) => all.iter().for_each(|e| fill(of, e)),
        Shape::Table(of, l) => {
            l.get_or_insert(all.len());
            all.iter().for_each(|e| fill(of, e));
        }
    }
}

/// Whether all lengths are known.
fn filled(ty: &Shape) -> bool {
    match ty {
        Shape::Number => true,
        Shape::Array(l) => l.is_some(),
        Shape::Vector(of) => filled(of),
        Shape::Table(of, l) => l.is_some() && filled(of),
    }
}

fn fits(ty: &Shape, e: &Element) -> bool {
    match (ty, e) {
        (Shape::Number, Element::Number) => true,
        (Shape::Array(l), Element::List(all)) => *l == Some(all.len()) && !all.is_empty(),
        (Shape::Vector(of), Element::List(all)) => all.iter().all(|e| fits(of, e)),
        (Shape::Table(of, l), Element::List(all)) => *l == Some(all.len()) && all.iter().all(|e| fits(of, e)),
        (Shape::Table(_, l), Element::Made(n)) => *l == Some(*n),
        _ => false,
    }
}

/// Both checkers read the text of a constant for themselves, and count the elements for a `_` by the same rule.
#[test]
fn both_checkers_count_alike() {
    const IMPORT: &str = "import \"std/vec.vow\";\n";
    let fixed = [
        "vec.Table(T = vec.Table(i64, _), n = _) = [[1, 2], [3, 4]]",
        "vec.Table(vec.Table(T = i64, n = _), n = 2) = [[1, 2], [3, 4]]",
        "vec.Table(vec.Table(i64, _), _) = [vec.table_2(1, 2), [3, 4]]",
        "vec.Table(vec.Vec(vec.Table(i64, _)), _) = [[], [[1]], [[2], [3]]]",
        "vec.Table(vec.Vec(T = vec.Vec(vec.Table(i64, _))), _) = [[[]], [], [[], [[1, 2]]]]",
        "vec.Table(i64, _) = ([1, 2])",
        "Array(T = i64, n = _) = (([1, 2]))",
        "vec.Table(vec.Table(i64, _), _) = [(([1, 2])), ([3, 4])]",
    ];
    let mut right: Vec<String> = fixed.iter().map(|t| t.to_string()).collect();
    let (mut wrong, mut draw) = (Vec::new(), Draw(7));
    while right.len() < 150 || wrong.len() < 25 {
        let mut ty = Shape::Table(Box::new(draw.shape(3)), draw.length());
        let e = draw.element(&ty);
        // The value of the constant itself is a list.
        if matches!(e, Element::Made(_)) {
            continue;
        }
        let text = format!("{} = {}", draw.ty(&ty), draw.value(&e));
        fill(&mut ty, &e);
        match filled(&ty) && fits(&ty, &e) {
            true if right.len() < 150 => right.push(text),
            false if wrong.len() < 25 => wrong.push(text),
            _ => {}
        }
    }
    let all: String = right.iter().enumerate().map(|(i, t)| format!("const C{i}: {t};\n")).collect();
    assert_eq!(errors(&format!("{IMPORT}{all}")), []);
    for t in wrong {
        let found = errors(&format!("{IMPORT}const C: {t};\n"));
        assert!(!found.is_empty() && found.iter().all(|(_, code, _)| !code.starts_with("E4")), "{t}: {found:?}");
    }
}

/// The message about an element deep in a long table names its place.
#[test]
fn a_wrong_element_among_thousands() {
    let numbers = |wrong: &str| {
        let rows = (0..500).map(|i| format!("  {},\n", if i == 437 { wrong } else { "1, 2, 3, 4" }));
        format!("import \"std/vec.vow\";\nimport \"std/u8.vow\";\nconst T: vec.Table(u8, _) = [\n{}];\n", rows.collect::<String>())
    };
    assert_eq!(errors(&numbers("1, 2, 3, 4")), []);
    for (wrong, code) in [("1, 256, 3, 4", "E1104"), ("1, 2, -1, 4", "E1104"), ("1, 2, 3, \"a\"", "E2002")] {
        let all = errors(&numbers(wrong));
        assert_eq!(all.iter().map(|(line, code, _)| (*line, &**code)).collect::<Vec<_>>(), [(441, code)], "{all:?}");
    }
}

/// The elements of a table are the ones that its functions make, however many they are. The first 16 KiB of
/// constants are copied when a program starts, and what is behind that is mapped.
#[test]
fn a_table_is_what_its_functions_make() {
    let list = |n: i64| (0..n).map(|i| (i * 7919 % 100_003 - 50_000).to_string()).collect::<Vec<_>>().join(", ");
    for n in [1, 2, 3, 4, 7, 8, 63, 64, 65, 200, 2045, 5000] {
        let sum: i64 = (0..n).map(|i| (i + 1) * (i * 7919 % 100_003 - 50_000)).sum();
        prints(
            &format!(
                "import \"std/vec.vow\";\nconst T: vec.Table(i64, _) = [{}];\nconst U: vec.Table(Str, _) = [\"behind\"];\n\
                 proc main() {{\n  let sum = for i in 0..vec.len(T) with sum: i64 = 0 {{ sum + (i + 1) * T[i] }};\n  \
                 let own = vec.clone(T, fn(ref x) => x);\n  print_line(sum);\n  print_line(vec.eq(T, own, fn(ref a, ref b) => a == b));\n  \
                 print_line(U[0]);\n  vec.drop(own);\n}}\n",
                list(n)
            ),
            &format!("{sum}\ntrue\nbehind\n"),
        );
    }
    prints(
        "import \"std/vec.vow\";\nproc main() {\n  let t = vec.table_join(vec.table_one(4), vec.table_join(vec.table_one(5), vec.table_one(6)));\n  \
         for x in t { print_line(x); }\n  vec.drop(t);\n  let sized(v) = vec.append(vec.push(vec.new(Str), \"a\"), vec.push(vec.new(Str), \"b\"));\n  \
         for x in v { print_line(x); }\n  vec.free_all(v, fn(s) => Str.drop(s));\n}\n",
        "4\n5\n6\na\nb\n",
    );
}

/// The checkers take no more than a few steps for each element, whatever its type. The four lists are declarations of their own.
#[test]
fn long_constants() {
    let list = |n: i64, of: &dyn Fn(i64) -> String| (0..n).map(of).collect::<Vec<_>>().join(", ");
    let text = format!(
        "import \"std/vec.vow\";\nimport \"std/u8.vow\";\ntype Row : Own {{ row(name: Str, n: i64) }}\n\
         const NUMBERS: vec.Table(i64, _) = [{}];\nconst BYTES: vec.Table(u8, _) = [{}];\nconst ROWS: vec.Table(vec.Vec(i64), _) = [{}];\n\
         const NAMES: vec.Table(Row, _) = [{}];\n\
         proc main() {{\n  print_line(NUMBERS[99999] + vec.len(NUMBERS));\n  let b: i64 = BYTES[99999];\n  print_line(b);\n  \
         let sum = for r in ROWS with sum: i64 = 0 {{ sum + vec.len(r) }};\n  print_line(sum);\n  print_line(NAMES[9999].name);\n}}\n",
        list(100_000, &|i| (i * 3).to_string()),
        list(100_000, &|i| (i % 251).to_string()),
        list(10_000, &|i| if i % 2 == 0 { "[1, 2, 3]".into() } else { format!("[{i}]") }),
        list(10_000, &|i| format!("Row.row(\"n{i}\", {i})")),
    );
    prints(&text, "399997\n101\n20000\nn9999\n");
}

#[test]
fn wrong_constants() {
    wrong(
        "import \"std/vec.vow\";\ntype P : Own { p(name: Str, n: i64) }\nconst T: vec.Table(i64, _) = [2, 3];\n\
         const W: vec.Table(Str, _) = [\"a\"];\nconst S: Str = \"s\";\nconst H: P = P.p(\"h\", 1);\nfn g() -> i64 { 3 }\n",
        &[
            ("proc f() { let t = T; vec.drop(t); }", "E2050", "this is only borrowed here"),
            ("proc f() { vec.drop(vec.push(T, 4)); }", "E2050", "to own such a value, make a copy"),
            ("proc f() { Str.drop(S); }", "E2050", "the constant `S` belongs"),
            ("fn f() -> Str { S }", "E2050", "the constant `S` belongs"),
            ("proc f() { Str.drop(H.name); }", "E2050", ""),
            ("proc f() { let s = W[0]; Str.drop(s); }", "E2505", "borrowed variable `s`"),
            ("proc f() { match H { p(name, n) => Str.drop(name) } }", "E2505", "borrowed variable `name`"),
            ("proc f(b: Bool) { let s = if b { S } else { \"\" }; Str.drop(s); }", "E2505", "borrowed variable `s`"),
            ("fn f() -> P { P.p(S, 1) }", "E2050", "the constant `S` belongs"),
            ("const U: vec.Table(Str, _) = [S];", "E2050", "the constant `S` belongs"),
            ("fn f() -> i64 { T[2] }", "E2035", "2 < vec.len(i64, T)"),
            ("fn f(i: i64) -> i64 where 0 <= i { T[i] }", "E2035", "vec.len(i64, T) == 2"),
            ("fn f() -> i64 { T() }", "E1007", "`T` is not a function: expected `T`, found `T()`"),
            ("fn f() -> i64 { H.size }", "E2053", "`P` has no field `size`"),
            ("fn f() -> i64 { T.len() }", "E1007", "there are no methods"),
            ("const U: vec.Table(i64, 3) = [1, 2];", "E0127", "expected 3 elements in the list, as its type says, found 2"),
            ("const U: vec.Vec(i64) = [1, 2];", "E0127", "expected the type `vec.Table(T, 2)` or `Array(T, 2)` for a list of 2 elements"),
            ("const U: vec.Table(i64, _) = [1, g()];", "E0127", "found a call of `g`"),
            ("const U: i64 = if 1 < 2 { 3 } else { 4 };", "E0127", "found a choice"),
            ("const U: i64 = T[0];", "E0127", "found a part of another value"),
            ("const U: i64 = U + 1;", "E0127", "found the constant itself"),
            ("const U: i64 = \"a\";", "E2002", ""),
            ("const U: vec.Table(i64, _) = [1, \"a\"];", "E2002", "actual: Str"),
            ("const T: i64 = 3;", "E1003", "`T` which is already declared"),
            ("const U = 3;", "E0100", "hint: `const LIMIT: i64 = 100;`, with its type"),
            ("const U: i64 = 3", "E0100", "hint: a `;` ends the value of a constant"),
            ("proc f() { const x: i64 = 3; print(x); }", "E0100", "a variable never changes"),
        ],
    );
}

/// A constant never changes what a function with a variable of that name means.
#[test]
fn a_variable_hides_a_constant() {
    prints(
        "type Server { server(host: i64, port: i64) }\nconst server.port: i64 = 8080;\nfn port_of(server: Server) -> i64 { server.port }\n\
         proc main() { print_line(port_of(Server.server(1, 1234))); }\n",
        "1234\n",
    );
    for name in ["hidden_constants", "hidden_constants_in_procs", "hidden_constants_in_rounds"] {
        let read = |end: &str| std::fs::read_to_string(root().join(format!("crates/cli/tests/programs/{name}.{end}"))).expect("read");
        prints(&read("vow"), read("expected").strip_suffix("main: 0\n").expect("the last line"));
    }
    // The constant comes from another file, and a new one there changes nothing.
    let dir = TempDir::new("short");
    let (config, main) = (dir.path("config.vow"), dir.path("main.vow"));
    std::fs::write(
        &main,
        "import \"config.vow\";\ntype S { s(port: i64) }\nproc main() { let server = S.s(config.first); print_line(server.port); }\n",
    )
    .expect("write");
    for more in ["", "const server.port: i64 = 8080;\n", "const server: i64 = 1;\n"] {
        std::fs::write(&config, format!("const config.first: i64 = 7;\n{more}")).expect("write");
        let run = vow(&["run", s(&main), "--no-cache"]);
        assert_eq!((run.status, &*run.stdout), (Some(0), "7\n"), "{more}{}", run.stderr);
    }
    wrong(
        "type S { s(port: i64) }\nconst server.port: i64 = 8080;\nconst server.name: i64 = 1;\nconst port: S = S.s(1);\n",
        &[
            // It is the variable, whatever its type has.
            ("fn f(server: S) -> i64 { server.name }", "E2053", "`S` has no field `name`"),
            ("fn f(server: i64) -> i64 { server.port }", "E2052", ""),
            // Two constants of which one would hide the other.
            ("const server.port.port: i64 = 2;", "E1003", "`server.port.port`"),
        ],
    );
    // The same with a constant in front.
    prints(
        "type S { s(port: i64) }\nconst server: S = S.s(1);\nconst server.port: i64 = 2;\nproc main() { print_line(server.port); }\n",
        "1\n",
    );
    // A call is one of the function.
    prints(
        "import \"std/vec.vow\";\nproc main() { let v = vec.push(vec.new(i64), 5); let n = { let vec = 3; vec.len(v) + vec }; vec.drop(v); print_line(n); }\n",
        "4\n",
    );
}

/// The name of a constant in a pattern was a new variable, which matches everything.
#[test]
fn a_constant_is_no_pattern() {
    let before =
        "const NOT_FOUND: i64 = 404;\nconst red: i64 = 1;\nconst c.LIM: i64 = 3;\nconst WORD: Str = \"w\";\ntype P { p(x: i64, y: i64) }\n\
                  type C { red, green }\ntype T { a(c: C), b }\n";
    let text = |name: &str| format!("found the constant `{name}`\n");
    let (n, r, l, w, later) = (text("NOT_FOUND"), text("red"), text("c.LIM"), text("WORD"), text("LATER"));
    wrong(
        before,
        &[
            ("fn f(c: i64) -> i64 { match c { 200 => 1, NOT_FOUND => 2 } }", "E0128", &n),
            ("fn f(c: i64) -> i64 { match c { 200 => 1, NOT_FOUND => NOT_FOUND } }", "E0128", &n),
            ("fn f(c: i64) -> i64 { match c { 200 => 1, NOT_FOUND => 2, _ => 3 } }", "E0128", &n),
            (
                "fn f(c: i64) -> i64 { match c { NOT_FOUND => 1, _ => 2 } }",
                "E0128",
                "hint: write its value in the pattern, or test `x == NOT_FOUND`",
            ),
            ("fn f(c: i64) -> i64 { match c { 200 => 1, c.LIM => 2, _ => 3 } }", "E0128", &l),
            ("fn f(s: Str) -> i64 { match ref s { \"a\" => 1, WORD => 2 } }", "E0128", &w),
            ("fn f(q: P) -> i64 { match q { p(NOT_FOUND, y) => y } }", "E0128", &n),
            ("fn f(q: P) -> i64 { match q { p(NOT_FOUND, 3) => 1, _ => 2 } }", "E0128", &n),
            ("fn f(q: P) -> i64 { let p(NOT_FOUND, y) = q; y }", "E0128", &n),
            ("fn f(q: P) -> i64 { match q { p(0, y) => y, NOT_FOUND => 2 } }", "E0128", &n),
            ("fn f(c: i64) -> i64 { match c { 200 => 1, red => 2 } }", "E0128", &r),
            ("fn f(c: i64) -> i64 { match c { LATER => 1, _ => 2 } }\nconst LATER: i64 = 3;", "E0128", &later),
        ],
    );
    // A constructor with the name of a constant, and names that say themselves that they are new.
    let names = "fn f(x: C) -> i64 { match x { red => 1, green => 2 } }\nfn g(t: T) -> i64 { match t { a(red()) => 1, a(green()) => 2, b => 3 } }\n\
                 fn h(NOT_FOUND: i64) -> i64 { let red = NOT_FOUND + 1; red }\n";
    assert_eq!(errors(&format!("{before}{names}")), []);
}

/// A match on a constant knew that only for a variable or a field: the last arm had no value.
#[test]
fn a_match_on_a_constant() {
    prints(
        r#"type P { p(x: i64, y: i64) }
type S : Own { s(name: Str, n: i64), none } derive (free, clone)
type C { red, green, blue }
const LIM: i64 = 5;
const NAME: Str = "vow";
const O: P = P.p(1, 2);
const W: S = S.s("w", 3);
const RED: C = C.blue;
const k.LIM: i64 = 7;
fn a() -> i64 { match LIM { 0 => 1, n => n + 1 } }
fn b() -> i64 { match NAME { "a" => 1, s => Str.len(s) } }
fn c() -> i64 { match O { p(0, y) => y, o => o.x + o.y } }
fn d() -> i64 { match W { s(t, 0) => 0, w => match w { s(t, n) => Str.len(t) + n, none => 9 } } }
fn e() -> i64 { match RED { red => 1, other => match other { blue => 7, _ => 8 } } }
fn f() -> i64 { match k.LIM { 0 => 1, n => n + 1 } }
fn g() -> i64 { match W { none => 0, w => match w { s(t, n) => Str.len(t) + n, none => 9 } } }
fn h(LIM: i64) -> i64 { match LIM { 0 => 1, n => n + 1 } }
proc main() { print_line($"{a()} {b()} {c()} {d()} {e()} {f()} {g()} {h(1)}"); }
"#,
        "6 3 3 4 7 8 4 2\n",
    );
}

/// What `vow check` accepts as the value of a constant is one that the program file can hold.
#[test]
fn what_a_table_can_hold() {
    prints(
        r#"import "std/vec.vow";
import "std/float.vow";
type C { red, green } derive (eq, show)
type R { r(ok: Bool, x: f64) }
const LESS: vec.Table(Bool, _) = [0.1 <. 0.2, 0.2 <=. 0.1, 0.5 ==. 0.5, 1.0 >. 2.0, 1 < 2, 3 in 1..5, 2 == 3, "a" == "a", !(1 < 2)];
const REAL: vec.Table(f64, _) = [0.5 *. 3.0, 1.0 +. 0.25, 1.0 /. 4.0, 1.0 -. 3.0, -1.5];
const HALF: f64 = 1.0 /. 2.0;
const RS: vec.Table(R, _) = [R.r(HALF <. 1.0, HALF *. HALF), R.r(true && "a" == "b", 0.0 -. HALF)];
const NS: vec.Table(i64, _) = [i64.div(7, 2), 2 * 3 + 1, i64.shl(1, 3)];
proc main() {
  for b in LESS { print_line(b); }
  for x in REAL { print_line(x); }
  for q in RS { print_line($"{q.ok} {q.x}"); }
  for n in NS { print_line(n); }
}
"#,
        "true\nfalse\ntrue\nfalse\ntrue\ntrue\nfalse\ntrue\nfalse\n1.5\n1.25\n0.25\n-2.0\n-1.5\ntrue 0.25\nfalse -0.5\n3\n7\n8\n",
    );
    wrong(
        "import \"std/vec.vow\";\ntype C { red, green } derive (eq)\n",
        &[("const T: vec.Table(Bool, _) = [C.red == C.green];", "E1105", "`C.eq`"), ("const B: Bool = C.red == C.red;", "E1105", "`C.eq`")],
    );
}

/// The advice was the arm that is there.
#[test]
fn a_last_arm_beside_a_nested_pattern() {
    wrong(
        "type E : Own { a(s: Str), b(n: i64), c(t: Str) } derive (free)\ntype W : Own { w(e: E, n: i64) } derive (free)\n",
        &[
            (
                "fn g(x: W) -> i64 { match x { w(b(n), 0) => n, other => { W.free(other); 2 } } }",
                "E2081",
                "write an arm for `a`, `c`; `other => ..` cannot stand for them beside a nested pattern",
            ),
            ("fn g(e: E) -> i64 { match e { b(n) => n, _ => 2 } }", "E2081", "or `other => ..`"),
        ],
    );
}

/// Two forms with the same text in one statement had one variable, the later one: `2 2` instead of `1 2`.
#[test]
fn equal_forms_in_one_statement() {
    prints(
        r#"type Result: Own { ok(value: i64), error(e: Str) }
type P { p(x: i64, y: i64) } derive (eq)
type Two { two(a: i64, b: i64) }
type Own2: Own { own(s: Str, n: i64) }
fn mk(n: i64) -> P { P.p(n, n) }
fn own(n: i64) -> Own2 { Own2.own(Str.clone("s"), n) }
fn Own2.n(o: Own2) -> i64 { match o { own(s, n) => { Str.drop(s); n } } }
fn sub(a: P, b: P) -> i64 { a.x * 10 + b.x }
fn pure(n: i64) -> i64 where n in 0..9 { sub(mk(n) with { y = 5 }, mk(1) with { y = 6 }) }
proc r(n: i64) -> Result { Result.ok(n) }
proc fails(p: P) -> Result {
  Result.ok(sub(p with { x = r(5)? }, p with { x = r(9)? }))
}
proc main() {
  print_line($"{(mk(1) with { y = 5 }).x} {(mk(2) with { y = 6 }).x}");
  print_line($"{(mk(1) with { y = 5 }) == (mk(2) with { y = 5 })} {(mk(3) with { y = 5 }) == (mk(3) with { y = 5 })}");
  let t = Two.two((mk(3) with { y = 5 }).x, (mk(4) with { y = 6 }).x);
  print_line($"{t.a} {t.b} {pure(7)}");
  print_line($"{Own2.n(own(0) with { n = 1 })} {Own2.n(own(0) with { n = 2 })}");
  match fails(mk(1)) { ok(n) => print_line($"{n}"), error(e) => { print_line(e); Str.drop(e) } }
}
"#,
        "1 2\nfalse true\n3 4 71\n1 2\n59\n",
    );
    // The parameter `x` of the operation and the field `x` of the pattern had one name, too.
    prints(
        r#"service Calc { f(a: i64, x: i64) -> i64 }
type Q { q(l: i64, r: i64) }
proc use_it() -> i64 needs Calc { Calc.f(100, 200) }
proc main() {
  let p = Q.q(7, 0);
  let r = provide Calc { f(a, x) => match p { q(x, 1) => x, q(_, _) => x } } { use_it() };
  let s = provide Calc { f(x, a) => { provide Calc { f(x, a) => x + a } { use_it() } + x } } { use_it() };
  print_line($"{r} {s}");
}
"#,
        "200 400\n",
    );
}

/// Every form in every place where a value can stand, several of equal length in one statement. What each is worth is
/// computed here.
#[test]
fn random_equal_forms_in_one_statement() {
    const FORMS: usize = 9;
    /// A form of the kind `k` with the digits `a` and `b`, and its value.
    fn form(k: usize, a: i64, b: i64) -> (String, i64) {
        match k {
            0 => (format!("(mk({a}) with {{ y = {b} }}).x"), a),
            1 => (format!("(mk({a}) with {{ x = {b} }}).y"), a),
            2 => (format!("(if mk({a}).x in {b}..9 {{ 1 }} else {{ 2 }})"), if (b..9).contains(&a) { 1 } else { 2 }),
            3 => (format!("(match mk({a}) {{ p(1, y) => y + {b}, q => q.x }})"), if a == 1 { a + b } else { a }),
            4 => (format!("(for i in 0..mk({a}).x with s: i64 = {b} {{ inc(s) }})"), a + b),
            5 => (format!("(for i in 1..=mk({a}).x with s: i64 = {b} {{ inc(s) }})"), a + b),
            6 => (format!("T.n(own({a}) with {{ n = {b} }})"), b),
            7 => (format!("(mk({a}) with {{ x = (mk({b}) with {{ y = 1 }}).x }}).x"), b),
            _ => (format!("(mk(tell({a})) with {{ y = tell({b}) }}).y"), b),
        }
    }
    let mut state = 0x5EED_u64;
    let mut below = |n: usize| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state % n as u64) as usize
    };
    let (mut body, mut expected) = (String::new(), String::new());
    for _ in 0..300 {
        // Mostly the same kind, so that the texts have the same length.
        let kind = below(FORMS);
        let n = 2 + below(3);
        let forms: Vec<(String, i64)> =
            (0..n).map(|_| form(if below(4) == 0 { below(FORMS) } else { kind }, below(8) as i64 + 1, below(8) as i64 + 1)).collect();
        let texts: Vec<&str> = forms.iter().map(|f| f.0.as_str()).collect();
        let values: Vec<i64> = forms.iter().map(|f| f.1).collect();
        let all = |by: &str| texts.iter().map(|t| format!("{{{t}}}")).collect::<Vec<_>>().join(by);
        let (line, value) = match below(5) {
            0 => (all(" "), values.iter().map(i64::to_string).collect::<Vec<_>>().join(" ")),
            1 => (format!("{{three({}, {}, 0)}}", texts[0], texts[1]), (values[0] * 100 + values[1] * 10).to_string()),
            2 => (format!("{{shown(P.p({}, {}))}}", texts[0], texts[1]), (values[0] * 100 + values[1]).to_string()),
            3 => (format!("{{{} == {}}}", texts[0], texts[1]), (values[0] == values[1]).to_string()),
            _ => (format!("{{inc({}) + inc({})}}", texts[0], texts[1]), (values[0] + values[1] + 2).to_string()),
        };
        body.push_str(&format!("  print_line($\"{line}\");\n"));
        expected.push_str(&format!("{value}\n"));
    }
    let src = format!(
        r#"type P {{ p(x: i64, y: i64) }}
type T: Own {{ t(s: Str, n: i64) }}
fn mk(n: i64) -> P {{ P.p(n, n) }}
fn own(n: i64) -> T {{ T.t(Str.clone("s"), n) }}
fn T.n(t: T) -> i64 {{ match t {{ t(s, n) => {{ Str.drop(s); n }} }} }}
fn inc(n: i64) -> i64 {{ if n in 0..99 {{ n + 1 }} else {{ 99 }} }}
proc tell(n: i64) -> i64 {{ n }}
fn digits(a: i64, b: i64, c: i64) -> i64 {{
  if a in 0..100 && b in 0..100 && c in 0..100 {{ a * 100 + b * 10 + c }} else {{ 0 }}
}}
proc three(a: i64, b: i64, c: i64) -> i64 {{ digits(a, b, c) }}
fn shown(p: P) -> i64 {{ digits(p.x, 0, p.y) }}
proc main() {{
{body}}}
"#
    );
    prints(&src, &expected);
}

/// The names of the kernel's own variables are no constructors, and the ends of a `for` are computed before it starts.
#[test]
fn words_of_the_compiler_are_free() {
    prints(
        r#"type K { a(n: i64), b(n: i64), rest }
type M { matched(n: i64), part, tested, new_, value }
type B: Own { b(s: Str, n: i64) }
fn see(k: K) -> i64 { match k { a(n) => n, b(n) => n, rest => 99 } }
fn f(k: K) -> i64 { match k { a(1) => 1, k => see(k) } }
fn g(m: M) -> i64 { match m { matched(1) => 1, matched(n) => n, part => 3, other => match other { tested => 4, _ => 5 } } }
proc main() {
  print_line($"{f(K.a(1))} {f(K.b(2))} {f(K.rest)} {g(M.matched(7))} {g(M.part)} {g(M.tested)} {g(M.value)}");
  let b = B.b(Str.clone("x"), 3);
  let c = for i in 0..b.n with b: B = b { b with { n = i } };
  print_line($"{c.n}");
  let d = for i in c.n..=4 with c: B = c { c with { n = i } };
  match d { b(s, n) => { print_line($"{s} {n}"); Str.drop(s) } }
}
"#,
        "1 2 99 7 3 4 5\n2\nx 4\n",
    );
}

/// A function whose name begins with that of a constructor can call itself, and one of its group, in the last arm.
#[test]
fn a_function_can_call_itself_in_a_last_arm_with_the_first_part_of_its_name() {
    prints(
        r#"type Kind { raw, zlib, gzip }
fn gzip.f(k: Kind, n: i64) -> i64 decreases n {
  match k { raw => 0, zlib => 1, gzip => if 0 < n { gzip.f(k, n - 1) } else { 7 } }
}
rec {
  proc gzip.g(k: Kind, n: i64) -> i64 {
    match k { raw => 0, zlib => 1, gzip => if 0 < n { gzip.h(k, n - 1) } else { 8 } }
  }
  proc gzip.h(k: Kind, n: i64) -> i64 {
    match k { raw => 2, zlib => 3, gzip => if 0 < n { gzip.g(k, n - 1) } else { 9 } }
  }
}
proc main() {
  print_line($"{gzip.f(Kind.gzip, 3)} {gzip.f(Kind.zlib, 3)} {gzip.g(Kind.gzip, 3)} {gzip.g(Kind.gzip, 4)} {gzip.h(Kind.raw, 1)}");
}
"#,
        "7 1 9 8 2\n",
    );
}

/// The same where the first part is a variable that a `with` or a `for` renames or reads.
#[test]
fn a_function_can_call_itself_beside_a_variable_with_the_first_part_of_its_name() {
    prints(
        r#"type Two { two(a: i64, b: i64) }
fn gzip.f(n: i64) -> Two decreases n {
  let gzip = Two.two(n, 5);
  if n <= 0 { gzip } else { gzip with { a = 1 + gzip.f(n - 1).b + gzip.a } }
}
proc gzip.sum(n: i64) -> i64 {
  if n <= 0 { 1 } else { for i in 0..2 with gzip: i64 = 0 { gzip + i + gzip.sum(n - 1) } }
}
proc main() {
  let x = gzip.f(3);
  print_line($"{x.a} {x.b} {gzip.sum(3)}");
}
"#,
        "9 5 15\n",
    );
}

/// The type of a result can be a function by another name, and then a function has more parameters than the `proc` shows.
#[test]
fn a_function_is_passed_where_the_result_is_a_function_by_name() {
    let src = "fn Step() -> Type { (x: i64) -> i64 }\nfn f(ghost n: i64, x: i64) -> i64 { x }\n\
               proc take(g: proc(n: i64) -> Step()) -> i64 { let h = g(1); h(2) }\nproc h() -> i64 { take(f) }\n";
    let found = errors(src);
    assert!(found.is_empty(), "{found:?}");
    let any = "proc give(ghost R: Type, g: proc(n: i64) -> R) -> R { g(1) }\nfn f(ghost n: i64, x: i64) -> i64 { x }\n\
               proc h() -> i64 { let k = give((x: i64) -> i64, f); k(2) }\n";
    let found = errors(any);
    assert!(found.is_empty(), "{found:?}");
}

/// The own type of a declared function says what a parameter of a proc type leaves open, as that of a lambda does.
#[test]
fn a_function_by_name_says_the_types() {
    prints(
        r#"import "std/fun.vow";
proc run(x: i64) -> i64 { x + 1 }
proc add(ref env: Str, x: i64) -> i64 { Str.len(env) + x }
proc drop(env: Str) -> Unit { Str.drop(env) }
fn twice(x: i64) -> i64 { x + x }
proc hold(s: Str) -> Str { s }
proc of(ghost A: Type, x: A) -> A { x }
proc ap(ghost A: Own, f: proc(x: A) -> A, a: A) -> A { f(a) }
proc then(ghost A: Own, ghost B: Own, ghost C: Own, f: proc(x: A) -> B, g: proc(x: B) -> C, a: A) -> C { let b = f(a); g(b) }
proc main() {
  let f = fun.new("abc", add, drop);
  let n = fun.call(f, 4);
  fun.drop(f);
  let s = ap(hold, "s");
  let t = then(Str.from_i64, hold, 5);
  print_line($"{n} {ap(run, 4)} {ap(twice, 4)} {s} {t} {ap(of(i64), 6)} {then(run, Str.from_i64, 1)}");
  Str.drop(s);
  Str.drop(t);
}
"#,
        "7 5 8 s 5 6 2\n",
    );
    wrong(
        "proc run(x: i64) -> i64 { x + 1 }\nproc ap(ghost A: Own, f: proc(x: A) -> A, a: A) -> A { f(a) }\nproc len(s: Str) -> i64 { let n = Str.len(s); Str.drop(s); n }\n",
        &[
            ("proc f() -> Str { ap(run, \"a\") }", "E2002", "type mismatch"),
            ("proc f() -> i64 { ap(len, \"a\") }", "E2002", "type mismatch"),
        ],
    );
}

/// A function with fewer parameters than the one that is wanted: the message is about these, and not about a call that nobody wrote.
#[test]
fn a_function_that_takes_too_little() {
    let before = "fn sq(x: i64) -> i64 { x * x }\nproc ask(x: i64) -> i64 { x }\nproc each(n: i64, f: proc(i: i64, ghost l: 0 <= i) -> i64 where i < n) -> i64 { if 0 < n { f(0, auto, auto) } else { 0 } }\n";
    for (f, word) in [("sq", "fn"), ("ask", "proc")] {
        let out = errors(&format!("{before}proc f() -> i64 {{ each(3, {f}) }}\nproc main() {{}}\n"));
        assert_eq!(out.len(), 1, "{out:?}");
        assert!(out[0].1 == "E2007" && out[0].2.contains("takes 1 parameter, and a function of 3 is wanted here"), "{out:?}");
        assert!(out[0].2.contains(&format!("hint: write `{word}(i, ghost _, ghost _) => {f}(i)`")), "{out:?}");
        prints(&format!("{before}proc main() {{ print_line(each(3, {word}(i, ghost _, ghost _) => {f}(i))); }}\n"), "0\n");
    }
}

/// A new name alone as the last arm is the value, and that of a constructor only beside a nested pattern (3.4).
#[test]
fn a_constructor_as_a_name_for_the_rest() {
    let says = "but this arm uses it as the name of the value";
    let up = "fn f(w: W) -> W { match w { down => w, up => up } }";
    wrong("type W { up(n: i64), down, left }\n", &[(up, "E1102", says), (&up.replace("down =>", "left =>"), "E1102", says)]);
    prints(
        "type W { up(n: i64), down, left }\n\
         fn f(w: W) -> W { match w { up(1) => W.left, down => down } }\n\
         fn g(w: W) -> W { match w { up(1) => W.left, up => up } }\n\
         fn h(w: W) -> i64 { match w { up(1) => 10, up(n) => n, down => 2, left => 3 } }\n\
         proc main() { print_line($\"{h(f(W.up(1)))} {h(f(W.up(5)))} {h(f(W.down))} {h(g(W.left))} {h(g(W.up(7)))}\"); }\n",
        "3 5 2 3 7\n",
    );
}
