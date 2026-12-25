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
        .map(|&(line, code, text)| {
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
