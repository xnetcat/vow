//! Whether procs end (docs/LANGUAGE.md 5.12): programs that say so, and attacks on the claim.

mod common;
use common::*;

use vow_lsp::json::parse;

fn check(text: &str, more: &[&str]) -> Out {
    let dir = TempDir::new("ends");
    let file = dir.path("t.vow");
    std::fs::write(&file, text).unwrap();
    let file = file.to_str().unwrap();
    vow(&[&["check", file], more].concat())
}

/// All forms, in a program that prints what they compute.
const ALL: &str = r"
proc count(n: i64) -> i64 ends {
  loop (i: i64 = 0, sum: i64 = 0) -> i64 { if i < n { continue(i + 1, sum + i) } else { break(sum) } }
}
proc down(n: i64) ends {
  loop (i: i64 = n) -> Unit { if 0 < i { io.print_i64(i); continue(i - 1) } else { break(Unit.unit) } }
}
proc root(n: i64) -> i64 where 0 <= n, n < 1000000 ends {
  loop (lo: i64 = 0, hi: i64 = n) -> i64 where 0 <= lo, lo <= hi, hi < 1000000 ends by hi - lo {
    if lo < hi {
      let m = lo + i64.div(hi - lo, 2);
      if m * m < n { continue(m + 1, hi) } else { continue(lo, m) }
    } else {
      break(lo)
    }
  }
}
proc fib(n: i64) -> i64 where n <= 40 ends by n {
  if n < 2 { n } else { let a = fib(n - 1); let b = fib(n - 2); a + b }
}
type Tree : Own { leaf, node(left: Tree, value: i64, right: Tree) }
proc total(t: Tree) -> i64 ends {
  match t { leaf => 0, node(l, v, r) => { let a = total(l); let b = total(r); a + b + v } }
}
proc leftmost(t: Tree) -> i64 ends {
  loop (t: Tree = t, last: i64 = 0) -> i64 {
    match t { leaf => break(last), node(l, v, r) => { total(r); continue(l, v) } }
  }
}
proc last_of(ref t: Tree) -> ref Tree ends {
  loop (ref at: Tree = t) -> Tree {
    match at { leaf => break(at), node(l, v, r) => match r { leaf => break(at), node(a, b, c) => continue(r) } }
  }
}
proc value(ref t: Tree) -> i64 ends { match t { leaf => 0, node(l, v, r) => v } }
rec {
  proc even(n: i64) -> Bool ends by n { if n <= 0 { true } else { odd(n - 1) } }
  proc odd(n: i64) -> Bool ends by n { if n <= 0 { false } else { even(n - 1) } }
}
proc each(n: i64, f: proc(i: i64)) ends { for i in 0..n { f(i) } }
proc tree() -> Tree ends { Tree.node(Tree.node(Tree.leaf, 5, Tree.leaf), 2, Tree.node(Tree.leaf, 4, Tree.leaf)) }
proc serve() -> i64 forever {
  loop (i: i64 = 0) -> i64 forever { io.print_i64(count(i)); if i == 3 { break(0) } else { continue(i + 1) } }
}
proc main() -> i64 {
  io.print_i64(count(10));
  down(3);
  io.print_i64(root(100));
  io.print_i64(fib(10));
  io.print_i64(total(tree()));
  io.print_i64(leftmost(tree()));
  let t = tree();
  io.print_i64(value(last_of(t)));
  io.print_i64(total(t));
  each(2, proc(i) => { io.print_i64(i) });
  if even(10) { serve() } else { 1 }
}
";

#[test]
fn every_reason_for_an_end() {
    let dir = TempDir::new("ends-run");
    let file = dir.path("t.vow");
    std::fs::write(&file, ALL).unwrap();
    for more in [&[][..], &["--no-opt"]] {
        let out = vow(&[&["run", file.to_str().unwrap()], more].concat());
        assert_eq!(out.status, Some(0), "{}", out.stderr);
        let said: Vec<&str> = out.stdout.split_whitespace().collect();
        assert_eq!(said, ["45", "3", "2", "1", "10", "55", "11", "5", "4", "11", "0", "1", "0", "0", "1", "3"]);
    }
}

#[test]
fn what_a_program_uses_of_the_library_ends() {
    let out = check(
        r#"import "std/io.vow"; import "std/vec.vow"; import "std/fs.vow"; import "std/time.vow";
proc main() -> i64 ends {
  io.eprint_line("a");
  print("b");
  let v = vec.push(vec.new(Str), "c");
  vec.drain(v, proc(s) => Str.drop(s));
  let path = "f";
  let done = match fs.open(path) {
    ok(h) => { let line = "d"; io.write_all(h, line); Str.drop(line); io.close(h) },
    error(code) => io.Done.error(code),
  };
  Str.drop(path);
  time.sleep(5);
  match done { ok => 0, error(code) => code }
}"#,
        &[],
    );
    assert_eq!(out.status, Some(0), "{}", out.stderr);
}

/// What is tried, the code that it gets, and the program.
const ATTACKS: &[(&str, &str, &str)] = &[
    (
        "the same view in each round",
        "E2702",
        r"type L : Own { nil, cons(x: i64, rest: L) }
proc f(ref l: L) -> i64 ends { loop (ref at: L = l) -> i64 { match at { nil => break(0), cons(x, rest) => continue(at) } } }",
    ),
    (
        "a view of the start again",
        "E2702",
        r"type L : Own { nil, cons(x: i64, rest: L) }
proc f(ref l: L) -> i64 ends {
  loop (ref at: L = l) -> i64 { match at { nil => break(0), cons(x, rest) => if x == 0 { continue(rest) } else { continue(l) } } }
}",
    ),
    (
        "the same number in each round",
        "E2702",
        r"proc f() -> i64 ends { loop (i: i64 = 0) -> i64 { if i < 5 { continue(i) } else { break(i) } } }
proc main() -> i64 { f() }",
    ),
    (
        "up past the largest number",
        "E2702",
        r"proc f() -> i64 ends { loop (i: i64 = 0) -> i64 { if i == 0 - 1 { break(i) } else { continue(i +% 1) } } }
proc main() -> i64 { f() }",
    ),
    (
        "up and down again",
        "E2702",
        r"proc f() -> i64 ends { loop (i: i64 = 0) -> i64 { if i < 5 { continue(i + 1) } else { if i == 9 { break(i) } else { continue(i - 1) } } } }
proc main() -> i64 { f() }",
    ),
    (
        "a call by itself without a measure",
        "E2702",
        r"proc f(n: i64) -> i64 ends { if n == 0 { 0 } else { f(n - 1) } }
proc main() -> i64 { f(3) }",
    ),
    (
        "the measure stays",
        "E2037",
        r"proc f(n: i64) -> i64 ends by n { if n == 0 { 0 } else { f(n) } }
proc main() -> i64 { f(3) }",
    ),
    (
        "the measure gets below 0",
        "E2037",
        r"proc f(n: i64) -> i64 ends by n { if n == 0 { 0 } else { f(n - 1) } }
proc main() -> i64 { f(3) }",
    ),
    (
        "one of two has a measure",
        "E2702",
        r"rec {
  proc a(n: i64) -> i64 ends by n { b(n) }
  proc b(n: i64) -> i64 { a(n) }
}
proc main() -> i64 { a(3) }",
    ),
    (
        "one gets larger for the other",
        "E2037",
        r"rec {
  proc a(n: i64) -> i64 ends by n { if n <= 0 { 0 } else { b(n - 1) } }
  proc b(n: i64) -> i64 ends by n + 5 { if n <= 0 { 0 } else { a(n + 5) } }
}
proc main() -> i64 { a(3) }",
    ),
    (
        "a call of one that nobody knows it of",
        "E2702",
        r"proc g() -> i64 { loop () -> i64 { continue() } }
proc f() -> i64 ends { g() }
proc main() -> i64 { f() }",
    ),
    (
        "the same, passed as an argument",
        "E2702",
        r"proc g(x: i64) -> i64 { loop (i: i64 = x) -> i64 { continue(i) } }
proc h(f: proc(x: i64) -> i64) -> i64 ends { f(1) }
proc f() -> i64 ends { h(g) }
proc main() -> i64 { f() }",
    ),
    (
        "a loop in a lambda",
        "E2702",
        r"proc h(f: proc(x: i64) -> i64) -> i64 ends { f(1) }
proc f() -> i64 ends { h(proc(x) => loop (i: i64 = x) -> i64 { continue(i) }) }
proc main() -> i64 { f() }",
    ),
    (
        "a call by itself in a lambda, with its argument",
        "E2037",
        r"proc h(f: proc(x: i64) -> i64) -> i64 ends { f(1) }
proc f(n: i64) -> i64 ends by n { if n <= 0 { 0 } else { h(proc(x) => f(x)) } }
proc main() -> i64 { f(3) }",
    ),
    (
        "itself as an argument",
        "E2037",
        r"proc h(f: proc(x: i64) -> i64) -> i64 ends { f(1) }
proc f(n: i64) -> i64 ends by n { if n <= 0 { 0 } else { h(f) } }
proc main() -> i64 { f(3) }",
    ),
    (
        "a call of one that goes on for ever",
        "E2702",
        r"proc g() -> i64 forever { loop (i: i64 = 0) -> i64 forever { continue(i) } }
proc f() -> i64 ends { g() }
proc main() -> i64 { f() }",
    ),
    (
        "a round that does not end",
        "E2702",
        r"proc g() -> i64 forever { loop (i: i64 = 0) -> i64 forever { let x = loop (j: i64 = 0) -> i64 { continue(j) }; continue(x) } }
proc main() -> i64 { g() }",
    ),
    (
        "a recursion is no loop",
        "E2702",
        r"proc g(n: i64) -> i64 forever { g(n) }
proc main() -> i64 { g(1) }",
    ),
    (
        "a function out of a store",
        "E2702",
        r#"import "std/fun.vow";
proc f(k: fun.Once(Unit, Unit)) ends { fun.run(Unit, Unit, k, Unit.unit) }"#,
    ),
    (
        "a measure that wraps",
        "E2703",
        r"proc f(x: i64) -> i64 ends { loop (i: i64 = x) -> i64 ends by i - x { continue(i - 1) } }
proc main() -> i64 { f(1) }",
    ),
    (
        "a measure from outside of the loop",
        "E2703",
        r"proc f(x: i64) -> i64 ends { loop (i: i64 = x) -> i64 ends by x { continue(i - 1) } }
proc main() -> i64 { f(1) }",
    ),
    (
        "a variable with the name of that in the measure",
        "E2703",
        r"proc f(x: i64) -> i64 ends { loop (i: i64 = x) -> i64 ends by i { let i = 0; if x < i { continue(i) } else { break(0) } } }
proc main() -> i64 { f(0 - 1) }",
    ),
    (
        "the `continue` of another loop",
        "E2703",
        r"proc f() -> i64 ends { loop (i: i64 = 5) -> i64 ends by i { let k = loop (i: i64 = 9) -> i64 { if 0 < i { continue(i - 1) } else { break(5) } }; continue(k) } }
proc main() -> i64 { f() }",
    ),
    (
        "a tree put together again",
        "E2702",
        r"type Tree : Own { leaf, node(left: Tree, value: i64) }
proc f(t: Tree) -> i64 ends { match t { leaf => 0, node(l, v) => f(Tree.node(l, v)) } }
proc main() -> i64 { f(Tree.leaf) }",
    ),
    (
        "a `fn` always ends",
        "E2704",
        r"fn f(n: i64) -> i64 ends { n }
proc main() -> i64 { f(0) }",
    ),
    ("a loop has to say why", "E2705", r"proc main() -> i64 { loop (i: i64 = 0) -> i64 ends { break(i) } }"),
    (
        "a type that has a function on itself in a store",
        "E2702",
        r#"import "std/fun.vow";
import "std/chan.vow";
type Knot : Own { knot(next: fun.Once(Unit, Unit)) }
proc f(k: Knot) ends { match k { knot(n) => fun.run(Unit, Unit, n, Unit.unit) } }"#,
    ),
    (
        "a measure is no proc",
        "E1010",
        r"proc g() -> i64 { 1 }
proc f(x: i64) -> i64 ends by g() { x }
proc main() -> i64 { f(1) }",
    ),
    (
        "the conditions around the call allow it for ever",
        "E2037",
        r"proc f(x: i64) -> i64 ends by x { if x < 0 { f(x) } else { 1 } }
proc main() -> i64 { f(1) }",
    ),
    (
        "to free a stored function may run it",
        "E2702",
        r#"import "std/fun.vow";
proc f(k: fun.Proc(Unit, Unit)) ends { fun.drop(Unit, Unit, k) }"#,
    ),
    (
        "a proc that is returned",
        "E1008",
        r"proc g(x: i64) -> i64 { loop (i: i64 = x) -> i64 { continue(i) } }
proc pick() -> (proc(x: i64) -> i64) ends { g }
proc f() -> i64 ends { let k = pick(); k(1) }
proc main() -> i64 { f() }",
    ),
    (
        "a function that takes itself out of a channel",
        "E2509",
        r#"import "std/chan.vow";
type P : Own { p(f: proc(x: i64) -> i64) }
proc once(ref r: chan.Receiver(P)) -> i64 ends {
  match chan.recv(P, r) { closed => 0, got(v) => match v { p(k) => k(1) } }
}
proc tie(ref s: chan.Sender(P), ref r: chan.Receiver(P)) -> i64 ends {
  match chan.send(P, s, P.p(proc(x) => once(r))) { sent => once(r), refused(v) => match v { p(k) => 0 } }
}
proc main() -> i64 {
  match chan.new(P, 1) { ends(s, r) => {
    let x = tie(s, r);
    chan.close(P, s);
    chan.finish(P, r, proc(v) => match v { p(k) => {} });
    x
  } }
}"#,
    ),
    (
        "a list put together again",
        "E2702",
        r"type L : Own { nil, cons(x: i64, rest: L) }
proc f(l: L) -> i64 ends { loop (l: L = l) -> i64 { match l { nil => break(0), cons(x, rest) => continue(L.cons(x, rest)) } } }",
    ),
    (
        "a part of the other list each time",
        "E2702",
        r"type L { nil, cons(x: i64, rest: L) }
proc f(a: L, b: L) -> i64 ends {
  loop (a: L = a, b: L = b) -> i64 { match a { nil => break(0), cons(x, rest) => continue(b, rest) } }
}",
    ),
    (
        "a part in one branch, and the same in the other",
        "E2702",
        r"type L { nil, cons(x: i64, rest: L) }
proc f(l: L) -> i64 ends {
  loop (l: L = l) -> i64 { match l { nil => break(0), cons(x, rest) => if x == 0 { continue(l) } else { continue(rest) } } }
}",
    ),
    (
        "the part belongs to a list outside of the loop",
        "E2702",
        r"type L { nil, cons(x: i64, rest: L) }
proc f(l: L) -> i64 ends { loop (k: L = l) -> i64 { match l { nil => break(0), cons(x, rest) => continue(rest) } } }",
    ),
    (
        "the equation that a match gives is no part",
        "E2702",
        r"type L { nil, cons(x: i64, rest: L) }
proc f(l: L) -> i64 ends {
  loop (l: L = l) -> i64 { match l { nil => break(0), cons(x, rest) => { let k = L.cons(x, rest); match k { nil => break(1), cons(y, more) => continue(k) } } } }
}",
    ),
];

#[test]
fn a_false_claim_is_refused() {
    let mut bad = Vec::new();
    for (what, code, text) in ATTACKS {
        let main = if text.contains("proc main") { "" } else { "\nproc main() -> i64 { 0 }" };
        let out = check(&format!("{text}{main}\n"), &["--no-cache"]);
        if out.status != Some(1) || !out.stderr.contains(&format!("error[{code}]")) {
            bad.push(format!("{what}: {code} expected\n{text}\n{}{}", out.stdout, out.stderr));
        }
    }
    assert!(bad.is_empty(), "{}", bad.join("\n\n"));
}

/// A proc that can be stored could take itself out of the store again. The checkers know no end of a stored function; a proc in a
/// field of a data value they do not look at, and there is no way to build a program that has one.
#[test]
fn a_proc_in_a_data_value_is_never_run() {
    let dir = TempDir::new("ends-data");
    let file = dir.path("t.vow");
    let text = "proc g(x: i64) -> i64 { loop (i: i64 = x) -> i64 { continue(i) } }
type Box : Own { box(f: proc(x: i64) -> i64) }
proc f(b: Box) -> i64 ends { match b { box(k) => k(1) } }
proc main() -> i64 { f(Box.box(g)) }";
    std::fs::write(&file, text).unwrap();
    let out = vow(&["build", file.to_str().unwrap(), "-o", dir.path("t").to_str().unwrap()]);
    assert!(out.status == Some(1) && out.stderr.contains("E3003"), "{}", out.stderr);
    // Who makes the value names the proc.
    let out = check(&text.replace("proc main() -> i64", "proc main() -> i64 ends"), &[]);
    assert!(out.stderr.contains("E2702"), "{}", out.stderr);
}

#[test]
fn the_list_says_what_is_in_the_way() {
    let text = "proc spin(n: i64) -> i64 { loop (i: i64 = n) -> i64 { if i == 7 { break(i) } else { continue(i +% 2) } } }
proc serve() forever { loop () -> Unit forever { continue() } }
proc fine() ends {}
proc main() -> i64 { fine(); spin(1) }
";
    let out = check(text, &["--ends"]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    let lines: Vec<&str> = out.stdout.lines().skip(1).collect();
    assert_eq!(lines[0], "1 of 4 procs end");
    assert!(
        lines[1].starts_with("not known to end: `spin` (") && lines[1].contains("t.vow:1:1): it has a loop without a measure ("),
        "{lines:?}"
    );
    assert!(lines[2].starts_with("goes on `forever`: `serve` (") && lines[2].contains("t.vow:2:24"), "{lines:?}");
    assert!(lines[3].starts_with("not known to end: `main` (") && lines[3].contains("it calls `spin`"), "{lines:?}");
    assert_eq!(lines.len(), 4);

    let out = check(text, &["--ends", "--json"]);
    let doc = parse(&out.stdout).unwrap_or_else(|e| panic!("{e:?}: {}", out.stdout));
    let procs = doc.get("ends").items();
    let said: Vec<_> = procs.iter().map(|p| (p.get("name").as_str(), p.get("ends").as_str())).collect();
    let want = [("spin", "unknown"), ("serve", "forever"), ("fine", "ends"), ("main", "unknown")];
    assert_eq!(said, want.map(|(a, b)| (Some(a), Some(b))));
    assert!(procs.iter().all(|p| p.get("line").as_int().is_some()), "{}", out.stdout);
}

/// Without measures the procs of a circle are not known to end, and the list names the circle, also in a second run, which has them from the
/// cache. A member that is on no circle is as any other proc.
#[test]
fn the_list_names_the_circle() {
    let dir = TempDir::new("ends-group");
    let file = dir.path("t.vow");
    let text = "rec {
  proc start() -> i64 { done() }
  proc a(n: i64) -> i64 { b(n) }
  proc b(n: i64) -> i64 { if n == 7 { done() } else { c(n) } }
  proc c(n: i64) -> i64 { a(n + 1) }
  proc done() -> i64 { 0 }
}
proc main() -> i64 { start() + a(1) }
";
    std::fs::write(&file, text).unwrap();
    for _ in 0..2 {
        let out = vow(&["check", file.to_str().unwrap(), "--ends", "--json"]);
        let doc = parse(&out.stdout).expect("JSON");
        let procs = doc.get("ends").items();
        let what = |name: &str| {
            let p = procs.iter().find(|p| p.get("name").as_str() == Some(name)).expect("it is there");
            let open: Vec<String> = p.get("open").items().iter().map(|o| o.get("what").as_str().expect("a text").to_string()).collect();
            (p.get("ends").as_str().expect("a word").to_string(), open)
        };
        for name in ["start", "done"] {
            assert_eq!(what(name), ("ends".into(), vec![]), "{name}");
        }
        assert_eq!(what("a"), ("unknown".into(), vec!["calls `b`, which calls `c`, which calls it again".into()]));
        assert_eq!(what("c"), ("unknown".into(), vec!["calls `a`, which calls `b`, which calls it again".into()]));
    }
}

/// Only the calls that can come back need measures. A call of a member on no circle with the caller needs what a call of any proc needs.
#[test]
fn a_member_on_no_circle() {
    let group = |top: &str, even: &str| {
        format!(
            "proc call(f: proc(x: i64) -> i64) -> i64 ends {{ f(1) }}
rec {{
  {top}
  proc even(n: i64) -> i64 ends by n {{ if n <= 0 {{ 1 }} else {{ {even} }} }}
  proc odd(n: i64) -> i64 ends by n {{ if n <= 0 {{ 0 }} else {{ even(n - 1) }} }}
}}
proc main() -> i64 {{ top(10) }}
"
        )
    };
    let once = "proc top(n: i64) -> i64 ends { even(n) }";
    let serve = "proc top(n: i64) -> i64 forever { loop () -> i64 forever { if even(n) == 1 { continue() } else { break(3) } } }";
    // The measure of `top` is not that of the call: `even` gets a larger number.
    let measured = "proc top(n: i64) -> i64 ends by n { if n <= 0 { 0 } else { even(n + 5) + top(n - 1) } }";
    for top in [once, serve, measured] {
        let out = check(&group(top, "odd(n - 1)"), &[]);
        assert_eq!(out.status, Some(0), "{top}: {}", out.stderr);
    }
    // The claim of `even` is false: the error is there, and nowhere else.
    let out = check(&group(once, "loop () -> i64 { continue() }"), &[]);
    assert!(out.stderr.contains("error[E2702]: cannot show that `even` ends") && out.stderr.contains("1 error(s)"), "{}", out.stderr);
    // The only way back is in a lambda.
    let out = check(&group(once, "call(proc(x) => top(n - 1))"), &[]);
    assert!(out.stderr.contains("cannot show that `even` ends: it calls `top`, which calls it again"), "{}", out.stderr);
    assert!(out.stderr.contains("cannot show that `top` ends: it calls `even`, which calls it again"), "{}", out.stderr);
}

/// What a page or a Node program calls may call an `export` again.
#[test]
fn a_function_of_the_host_may_call_back() {
    let text = "extern proc host(n: i64) -> Unit = \"env\" \"host\";
export proc tick(n: i64) -> i64 ends { host(n); n }
";
    let out = check(text, &[]);
    assert!(
        out.stderr.contains("E2702") && out.stderr.contains("calls `host`, a function of the host, which may call back"),
        "{}",
        out.stderr
    );
    let out = check(&text.replace("i64 ends", "i64"), &["--ends"]);
    assert!(out.status == Some(0) && out.stdout.contains("0 of 1 procs end"), "{}{}", out.stdout, out.stderr);
}

/// The error of one proc is not repeated in those that call it.
#[test]
fn a_proc_that_failed_ends_as_it_says() {
    let text = "proc bad(n: i64) -> i64 ends { true }
proc x1() -> i64 ends { bad(1) }
proc x2() -> i64 ends { x1() + bad(2) }
proc main() -> i64 { x2() }
";
    let out = check(text, &[]);
    assert!(out.stderr.contains("1 error(s)") && !out.stderr.contains("E2702"), "{}", out.stderr);
}

#[test]
fn a_proc_with_a_measure_has_a_bound_for_its_stack() {
    let text = "proc fib(n: i64) -> i64 where n <= 25 ends by n {
  if n < 2 { n } else { let a = fib(n - 1); let b = fib(n - 2); i64.xor(a, b) + n }
}
proc main() -> i64 { io.print_i64(fib(25)); 0 }";
    let out = check(text, &["--stack", "--most", "1M"]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    assert!(out.stdout.contains("): at most ") && out.stdout.contains(" x 26"), "{}", out.stdout);
}

/// Under `overflow trap` a sum is tested when the program runs. Behind the test it is known that it fitted, so a number that is counted
/// up gets larger, also in a loop whose body says nothing about it.
#[test]
fn a_sum_that_is_tested_gets_larger() {
    let run = |line: &str, text: &str| {
        let dir = TempDir::new("ends-trap");
        std::fs::write(dir.path("vow.pkg"), format!("package t\nversion 0.1.0\n{line}\n")).unwrap();
        let file = dir.path("t.vow");
        std::fs::write(&file, format!("{text}\nproc main() -> i64 {{ 0 }}\n")).unwrap();
        vow(&["check", file.to_str().unwrap(), "--no-cache"])
    };
    // How often it goes round is for `go` to say.
    let counted = "proc f(go: proc(i: i64) -> Bool) -> i64 ends {
  loop (i: i64 = 0) -> i64 { let next = i + 1; if go(i) { continue(next) } else { break(i) } }
}";
    let in_the_round = "proc f(go: proc(i: i64) -> Bool) -> i64 ends {
  loop (i: i64 = 0) -> i64 { if go(i) { continue(i + 1) } else { break(i) } }
}";
    for text in [counted, in_the_round] {
        let out = run("overflow trap", text);
        assert_eq!(out.status, Some(0), "{text}\n{}", out.stderr);
        // Where the sum wraps the number can come back to where it was, and where it has to be proved that it fits it is not known.
        for line in ["overflow wrap", "overflow prove"] {
            let out = run(line, text);
            assert_eq!(out.status, Some(1), "{line}\n{text}\n{}", out.stderr);
        }
        // A program without the line is one with `overflow trap`.
        assert_eq!(run("", text).status, Some(0));
        let out = run("overflow trap", &text.replace("i + 1", "i +% 1"));
        assert!(out.status == Some(1) && out.stderr.contains("E2702"), "{text}\n{}", out.stderr);
    }
    // A test proves only what it tests, and only in the rounds that make it.
    for (what, text) in [
        ("another sum", "let next = i + 1; let far = i + 5; if go(far) { continue(i) } else { break(next) }"),
        ("one of two ways", "if go(i) { let next = i + 1; continue(next) } else { continue(i) }"),
        ("up and down", "let up = i + 1; let down = i - 1; if go(i) { continue(up) } else { continue(down) }"),
        ("nothing is added", "let next = i + 0; if go(i) { continue(next) } else { break(i) }"),
        (
            "a number that may be below 0",
            "let k = if go(i) { 1 } else { -1 }; let next = i + k; if go(i) { continue(next) } else { break(i) }",
        ),
        (
            "tested in a function that is passed",
            "let f: proc(k: i64) -> i64 = proc(k) => i + k; if go(i) { continue(i) } else { break(f(1)) }",
        ),
        ("a sum in a ghost value", "ghost let next = i + 1; if go(i) { continue(i) } else { break(i) }"),
    ] {
        let text = format!("proc f(go: proc(i: i64) -> Bool) -> i64 ends {{\n  loop (i: i64 = 0) -> i64 {{ {text} }}\n}}");
        let out = run("overflow trap", &text);
        assert!(out.status == Some(1) && out.stderr.contains("E2702"), "{what}\n{text}\n{}{}", out.stdout, out.stderr);
    }
}
