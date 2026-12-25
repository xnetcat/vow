//! `vow check --stack`: what it says of programs, and that a program gets as much stack as it says.

mod common;
use common::*;

use vow_lsp::json::{parse, Value};

/// `vow check --stack` of a program of one file, with more options.
fn check(text: &str, more: &[&str]) -> Out {
    let dir = TempDir::new("stack");
    let file = dir.path("t.vow");
    std::fs::write(&file, text).unwrap();
    let file = file.to_str().unwrap();
    vow(&[&["check", file, "--stack"], more].concat())
}

fn said(text: &str) -> String {
    let out = check(text, &[]);
    assert_eq!(out.status, Some(0), "{}\n{text}", out.stderr);
    out.stdout
}

fn json(text: &str, more: &[&str]) -> Value {
    let out = check(text, &[&["--json"], more].concat());
    parse(&out.stdout).unwrap_or_else(|e| panic!("{e:?}: {}", out.stdout))
}

/// The optimiser makes no loop of this one.
const FIB: &str = "fn fib(n: i64) -> i64 where n <= 25 decreases n { if n < 2 { n } else { fib(n - 1) + i64.xor(fib(n - 2), n) } }\n";

#[test]
fn a_program_whose_recursion_has_a_bound() {
    let out = said(&format!("{FIB}proc main() -> i64 {{ io.print_i64(fib(25)); 0 }}"));
    assert!(out.contains("stack of main (") && out.contains(": at most "), "{out}");
    assert!(out.contains("fib ") && out.contains(" x 26"), "{out}");
    assert!(!out.contains("no bound") && !out.contains("other thread"), "{out}");
}

#[test]
fn what_has_no_bound_is_named_with_the_reason() {
    let out = said(
        "type Tree: Own { leaf, node(l: Tree, x: i64, r: Tree) }
fn total(t: Tree) -> i64 { match t { leaf => 0, node(l, x, r) => total(l) + x + total(r) } }
fn free(n: i64) -> i64 decreases n { if n < 2 { n } else { free(n - 1) + i64.xor(free(n - 2), n) } }
proc down(n: i64) -> i64 { if n <= 0 { 0 } else { let r = down(n - 1); i64.xor(r * 3, n) + 1 } }
proc main() -> i64 { let d = down(3); total(Tree.node(Tree.leaf, 1, Tree.leaf)) + free(3) + d }
",
    );
    assert!(out.contains("): no bound"), "{out}");
    let lines: Vec<&str> = out.lines().filter(|l| l.starts_with("no bound: ")).collect();
    assert_eq!(lines.len(), 3, "{out}");
    assert!(lines[0].contains("`total`") && lines[0].contains("t.vow:2:1") && lines[0].contains("the data"), "{out}");
    assert!(lines[1].contains("`free`") && lines[1].contains("t.vow:3:1") && lines[1].contains("`where`"), "{out}");
    assert!(lines[2].contains("`down`") && lines[2].contains("t.vow:4:1") && lines[2].contains("proc"), "{out}");
}

/// Procs that call each other, and one that calls itself through a function that it is passed.
#[test]
fn attack_a_circle_that_is_hidden() {
    let out = said(
        "rec {
proc even(n: i64) -> Bool { if n == 0 { true } else { let r = odd(n - 1); io.print_i64(n); !r } }
proc odd(n: i64) -> Bool { if n == 0 { false } else { let r = even(n - 1); io.print_i64(n); !r } }
}
proc main() -> i64 { if even(4) { 0 } else { 1 } }
",
    );
    let passed = said(
        "proc through(n: i64, f: proc(x: i64) -> i64) -> i64 { let r = f(n); io.print_i64(r); r }
proc again(n: i64) -> i64 { if n <= 0 { 0 } else { let r = through(n - 1, proc(x: i64) => again(x)); r + 1 } }
proc main() -> i64 { again(3) }
",
    );
    assert!(passed.lines().any(|l| l.starts_with("no bound: ") && l.contains("`again")), "{passed}");
    // The optimiser may put one of the two into the other.
    assert!(out.lines().any(|l| l.starts_with("no bound: ") && (l.contains("`even`") || l.contains("`odd`"))), "{out}");
}

#[test]
fn threads_have_an_answer_of_their_own() {
    let text = format!(
        "{FIB}proc main() -> i64 {{
  par let a = fib(25), b = fib(24);
  io.print_i64(a + b);
  0
}}
"
    );
    let out = said(&text);
    assert!(out.contains("stack of every other thread (") && !out.contains("no bound"), "{out}");
    let doc = json(&text, &[]);
    for who in ["main", "threads"] {
        let bytes = doc.get("stack").get(who).get("bytes").as_int().unwrap_or(0);
        assert!((4_000..1_000_000).contains(&bytes), "{who}: {bytes}");
    }
}

#[test]
fn more_than_is_allowed_is_an_error() {
    let small = format!("{FIB}proc main() -> i64 {{ io.print_i64(fib(25)); 0 }}");
    let out = check(&small, &["--most", "8M"]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    let out = check(&small, &["--most", "4096"]);
    assert_eq!(out.status, Some(1));
    assert!(out.stderr.contains("E2701") && out.stderr.contains("4096 are allowed"), "{}", out.stderr);
    let out = check("proc main() -> i64 { let r = main(); let s = main(); i64.xor(r + 1, s) }", &["--most", "1G"]);
    assert_eq!(out.status, Some(1));
    assert!(out.stderr.contains("E2700"), "{}", out.stderr);
    for bad in [&["--most", "x"][..], &["--most", "99999999999999999999"], &["--most", "18446744073709551615K"], &["--most"]] {
        assert_eq!(check(&small, bad).status, Some(2), "{bad:?}");
    }
    let dir = TempDir::new("stack-most");
    std::fs::write(dir.path("t.vow"), &small).unwrap();
    assert_eq!(vow(&["check", dir.path("t.vow").to_str().unwrap(), "--most", "1M"]).status, Some(2));
}

#[test]
fn a_program_with_an_error_or_without_main() {
    let out = check("proc main() -> i64 { true }", &[]);
    assert!(out.status == Some(1) && !out.stdout.contains("stack"), "{}{}", out.stdout, out.stderr);
    let out = check("fn f() -> i64 { 1 }", &[]);
    assert!(out.status == Some(1) && out.stderr.contains("E3001"), "{}", out.stderr);
}

/// Its functions run on the stack of whoever calls them, so each has a number, and there is no `main`.
#[test]
fn a_library_has_a_number_for_each_function() {
    let library = format!(
        "{FIB}export fn small(n: i64) -> i64 {{ i64.xor(n, 5) }}
export fn deep(n: i64) -> i64 where n <= 25 {{ fib(n) }}
export proc words(ref s: Str) -> Str {{ $\"{{s}}{{s}}\" }}
"
    );
    let out = said(&library);
    for name in ["small", "deep", "words"] {
        assert!(out.contains(&format!("stack of {name}, called by C (")), "{out}");
    }
    // `words` gives a copy that `malloc` made.
    assert!(!out.contains("no bound") && !out.contains("stack of main"), "{out}");
    let doc = json(&library, &[]);
    let stack = doc.get("stack");
    assert!(stack.get("main").is_null(), "{out}");
    let bytes = |name: &str| {
        let one = stack.get("exports").items().iter().find(|e| e.get("name").as_str() == Some(name)).expect("the function");
        one.get("bytes").as_int().expect("a number")
    };
    assert!(bytes("deep") > bytes("small") + 20 * 16, "{out}");
    let out = check(&library, &["--most", "1K"]);
    assert!(out.status == Some(1) && out.stderr.contains("E2701") && out.stderr.contains("`small` may need"), "{}", out.stderr);
    let out = check("proc work(n: i64) -> Unit { io.print_i64(n) }\nexport proc f(n: i64) -> i64 { spawn work(n); n }", &[]);
    assert!(out.status == Some(1) && out.stderr.contains("a library for C cannot use threads"), "{}", out.stderr);
    // One without a bound is named, and the others keep their numbers.
    let out = said(
        "export proc down(n: i64) -> i64 { if n <= 0 { 0 } else { let r = down(n - 1); i64.xor(r * 3, n) + 1 } }
export fn small(n: i64) -> i64 { i64.xor(n, 5) }
",
    );
    assert!(out.contains("a proc may call itself") && out.contains("stack of small, called by C ("), "{out}");
    assert_eq!(out.matches("): at most ").count(), 1, "{out}");
}
