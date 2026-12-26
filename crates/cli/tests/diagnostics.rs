//! What a diagnostic tells the reader to do: the text of the ownership errors for values
//! that are never consumed, of `refl` where a fact is needed, and the bound on the size of
//! any diagnostic. Also programs with many `auto` proofs in one function.

mod common;
use common::*;

use std::fmt::Write;

fn check(name: &str, src: &str) -> Out {
    let dir = TempDir::new(name);
    let file = dir.path("p.vow");
    std::fs::write(&file, src).expect("write");
    vow(&["check", s(&file), "--no-cache"])
}

/// The diagnostics of `src` without file names and source excerpts: `LINE:COL: error..`
/// lines and notes.
fn diags(src: &str) -> Vec<String> {
    let out = check("diags", src);
    assert_eq!(out.status, Some(1), "{}{}", out.stdout, out.stderr);
    out.stderr
        .lines()
        .filter_map(|l| match l.split_once("p.vow:") {
            Some((_, rest)) => Some(rest.to_string()),
            None => l.strip_prefix("  = ").map(str::to_string),
        })
        .collect()
}

const TYPES: &str = "type List : Own { nil, cons(head: i64, tail: List) }\ntype Bag : Own { mk(items: Array(i64, 3), n: i64) }\n";

#[test]
fn a_variable_never_consumed_says_where_its_scope_ends_and_how_to_consume_it() {
    let d = diags(&format!(
        "{TYPES}proc f(n: i64, ghost p: Eq(Bool, 0 <= n, true)) -> i64 {{\n  let a = Array.new(i64, n, 7, p);\n  let l = List.nil;\n  let b = {{\n    let s = \"x\";\n    4\n  }};\n  b\n}}\n"
    ));
    assert_eq!(
        d,
        [
            "7:5: error[E2503]: `s` is never consumed",
            "variable: s",
            "its scope, the rest of the block, ends here: 9:3",
            "hint: free it with `Str.drop`, return it or pass it on",
            "5:3: error[E2503]: `l` is never consumed",
            "variable: l",
            "its scope, the rest of the block, ends here: 11:1",
            "hint: take it apart with a `match` that consumes its linear fields, return it or pass it on",
            "4:3: error[E2503]: `a` is never consumed",
            "variable: a",
            "its scope, the rest of the block, ends here: 11:1",
            "hint: free it with `Array.drop(i64, n, ..)`, return it or pass it on",
        ]
    );
}

#[test]
fn a_field_of_a_new_value_says_to_name_the_value() {
    let d = diags("type P : Own { p(name: Str) }\nfn new() -> P { P.p(\"a\") }\nfn f() -> i64 { Str.len(new().name) }\n");
    assert_eq!(
        d,
        [
            "3:25: error[E2503]: nothing would free the value that `name` is a field of",
            "hint: bind the value before the `.` with `let` first, and free it when the part is not needed any more",
        ]
    );
    // In a pattern that is written it is a variable like others.
    let d = diags("type P : Own { p(name: Str) }\nfn f(x: P) -> i64 { match x { p(name) => 0 } }\n");
    assert_eq!(d[0], "2:31: error[E2503]: `name` is never consumed");
}

#[test]
fn a_buffer_never_consumed_says_how_to_free_it() {
    let d = diags("proc f(n: i64, b: Bytes(n)) -> i64 {\n  let s = Str.concat(\"x\", \"y\");\n  let c = Str.to_bytes(s);\n  n\n}\n");
    assert_eq!(
        d,
        [
            "3:3: error[E2503]: `c` is never consumed",
            "variable: c",
            "its scope, the rest of the block, ends here: 5:1",
            "hint: free it with `Bytes.drop`, return it or pass it on",
            "1:16: error[E2503]: `b` is never consumed",
            "variable: b",
            "its scope, the body, ends here: 5:1",
            "hint: free it with `Bytes.drop(n, ..)`, return it or pass it on",
        ]
    );
    // The length of a literal is a number.
    let d = diags("proc f() -> i64 {\n  let c = Str.to_bytes(\"xyz\");\n  0\n}\n");
    assert_eq!(d[3], "hint: free it with `Bytes.drop(3, ..)`, return it or pass it on");
}

#[test]
fn a_discarded_value_is_described_by_its_type() {
    let d = diags(&format!("{TYPES}proc mk() -> List {{ List.nil }}\nproc f() -> i64 {{\n  \"leak\";\n  mk();\n  0\n}}\n"));
    let why = "a linear value must be consumed exactly once; a statement `e;` and `let _ = e;` throw it away";
    assert_eq!(
        d,
        [
            "6:3: error[E2503]: this `List` value is discarded",
            why,
            "hint: bind it with `let x = ..;`, then take it apart with a `match` that consumes its linear fields, return it or pass it on",
            "5:3: error[E2503]: this `Str` value is discarded",
            why,
            "hint: bind it with `let x = ..;`, then free it with `Str.drop`, return it or pass it on",
        ]
    );
}

#[test]
fn a_wildcard_names_the_linear_field_it_discards() {
    let d = diags(&format!(
        "{TYPES}proc f(l: List) -> i64 {{\n  match l {{ nil => 0, cons(h, _) => h }}\n}}\nproc g(b: Bag) -> i64 {{ match b {{ mk(_, n) => n }} }}\n"
    ));
    assert_eq!(
        d,
        [
            "4:23: error[E2503]: the wildcard discards the linear field `tail`; bind it and consume it",
            "its scope, the arm `cons`, ends here: 4:37",
            "hint: write a name instead of `_`, then take it apart with a `match` that consumes its linear fields, return it or pass it on",
            "6:35: error[E2503]: the wildcard discards the linear field `items`; bind it and consume it",
            "its scope, the arm `mk`, ends here: 6:47",
            "hint: write a name instead of `_`, then free it with `Array.drop(i64, 3, ..)`, return it or pass it on",
        ]
    );
}

#[test]
fn a_loop_variable_dropped_by_continue_says_to_pass_it_on() {
    let d = diags(
        "proc f(s: Str) -> i64 {\n  loop (i: i64 = 0, t: Str = s) -> i64 {\n    if i < 3 { continue(i + 1, \"x\") } else { Str.drop(t); break(i) }\n  }\n}\n",
    );
    assert_eq!(
        d,
        [
            "3:16: error[E2503]: `t` is not consumed before `continue`",
            "variable: t",
            "declared here: 2:21",
            "hint: pass it to `continue`, or before that free it with `Str.drop`",
        ]
    );
}

#[test]
fn refl_for_an_unknown_comparison_says_what_to_use_instead() {
    let d = diags(
        "proc get(n: i64, ref a: Array(i64, n), i: i64, ghost lo: Eq(Bool, 0 <= i, true)) -> i64 {\n  Array.get(i64, n, a, i, lo, refl(Bool, true))\n}\nfn div(a: i64, b: i64) -> i64 { i64.div(a, b, refl(Bool, false)) }\n",
    );
    assert_eq!(d[..3], ["2:31: error[E2002]: type mismatch", "expected: i < n", "actual: true"]);
    assert_eq!(
        d[3],
        "hint: `refl` proves only what computes, and `i < n` depends on a value not known here; use a hypothesis from `if i < n with h { .. } else { .. }` (`h` in the first branch), a ghost parameter or a loop invariant, or write `auto` to prove it from the facts in scope"
    );
    assert!(d[4].starts_with("argument 6 is for the parameter `ghost hi: i < n` of `Array.get("), "{d:#?}");
    assert!(d[8].contains("`b == 0`") && d[8].contains("(`h` in the `else` branch)"), "{d:#?}");
}

#[test]
fn refl_for_a_false_comparison_shows_it_as_written() {
    let src = "proc get(ref a: Array(i64, 4)) -> i64 { Array.get(i64, 4, a, 9, refl(Bool, true), refl(Bool, true)) }
fn need(ghost h: Eq(Bool, 9 < 4, true)) -> i64 { 1 }
fn first() -> i64 { need(refl(Bool, true)) }
fn result() -> Eq(Bool, 5 <= 4, true) { refl(Bool, true) }
fn zero(a: i64) -> i64 { i64.div(a, 0, refl(Bool, false)) }
proc bound() -> i64 { ghost let h: Eq(Bool, 9 == 4, true) = refl(Bool, true); 1 }
proc init() -> i64 { loop (i: i64 = -1, ghost p: Eq(Bool, 0 <= i, true) = refl(Bool, true)) -> i64 { break(1) } }
proc next() -> i64 { loop (i: i64 = 1, ghost p: Eq(Bool, 0 <= i, true) = refl(Bool, true)) -> i64 { continue(-2, refl(Bool, true)) } }
fn nested(c: Bool) -> Eq(Bool, 7 < 7, true) { match c { true => refl(Bool, true), false => refl(Bool, true) } }
";
    let d: Vec<String> = diags(src).into_iter().filter(|l| l.starts_with("this fact is false: ")).collect();
    let fact = |c: &str, v: bool| format!("this fact is false: {c} computes to `{v}`; change the values or the statement");
    assert_eq!(
        d,
        [
            fact("`9 < 4`", false),
            fact("`9 < 4`", false),
            fact("`5 <= 4`", false),
            fact("`0 == 0`", true),
            fact("`9 == 4`", false),
            fact("`0 <= -1`", false),
            fact("`0 <= -2`", false),
            // Not directly an argument or a result: the comparison is already computed.
            fact("the left side", false),
            fact("the left side", false),
        ]
    );
    // A true fact stated with the wrong side is a plain mismatch.
    let d = diags("fn f(a: i64) -> i64 { i64.div(a, 2, refl(Bool, true)) }\n");
    assert_eq!(d.len(), 3, "{d:#?}");
}

/// The checkers see `(ref s) => eat(s)` where `eat` is passed for a function that borrows. What is
/// wrong with it is wrong with `eat`, and is reported there, not without a place.
#[test]
fn a_proc_that_does_not_fit_is_reported_where_it_is_passed() {
    let eat = "proc eat(s: Str) -> Unit { Str.drop(s) }\n";
    let cases = [
        // It consumes what it is only lent.
        ("proc use(f: proc(ref s: Str) -> Unit) -> Unit { f(\"a\") }\nproc main() -> i64 { use(eat); 0 }", "3:26: error[E2505]"),
        // Through the field of a constructor, and by way of a type argument.
        ("type H : Own { h(f: proc(ref s: Str) -> Unit) }\nproc main() -> i64 { let x = H.h(eat); match x { h(f) => 0 } }", "3:34: error[E2505]"),
        (
            "proc ap(ghost T: Own, f: proc(ref x: T) -> Unit, x: T, free: proc(x: T) -> Unit) -> Unit { f(x); free(x) }\nproc main() -> i64 { ap(Str, eat, \"a\", eat); 0 }",
            "3:30: error[E2505]",
        ),
        // It uses what does not exist at run time.
        ("proc use(f: proc(ghost n: i64) -> Unit) -> Unit { f(5) }\nproc main() -> i64 { use(io.print_i64); 0 }", "3:26: error[E2012]"),
        // It proves something else.
        (
            "proc p(n: i64) -> Eq(Bool, 0 <= n, true) { p(n) }\nproc use(f: proc(n: i64) -> Eq(Bool, 5 <= n, true)) -> i64 { let h = f(3); 0 }\nproc main() -> i64 { use(p) }",
            "4:26: error[E2002]",
        ),
    ];
    for (src, at) in cases {
        let d = diags(&format!("{eat}{src}\n"));
        assert!(d[0].starts_with(at), "{src}\n{d:#?}");
        // The notes of the ownership checker name places, too, as lines and columns.
        assert!(d.iter().all(|n| !n.starts_with("borrowed") || n.ends_with(at.split(": ").next().expect("place"))), "{d:#?}");
    }
}

#[test]
fn a_huge_literal_does_not_make_a_huge_diagnostic() {
    let big = "a".repeat(3_000_000);
    let src = format!("proc main() -> i64 {{ let s = \"{big}\"; let n = Str.len(s); Str.drop(s); n }}\n");
    let dir = TempDir::new("huge");
    let file = dir.path("p.vow");
    std::fs::write(&file, &src).expect("write");
    let out = dir.path("p.wasm");
    for extra in [&[][..], &["--json"]] {
        let mut args = vec!["build", s(&file), "--target", "wasm", "-o", s(&out)];
        args.extend(extra);
        let r = vow(&args);
        assert_eq!(r.status, Some(1));
        let text = format!("{}{}", r.stdout, r.stderr);
        assert!(text.contains("E3012"), "{}", &text[..text.len().min(500)]);
        assert!(text.len() < 5_000, "{} bytes", text.len());
    }
    // The same for a term printed by the kernel and for a wrong name.
    let small = "b".repeat(30_000);
    for src in [
        format!("fn f(ghost h: Eq(Str, \"{small}\", \"x\")) -> i64 {{ 1 }}\nfn g() -> i64 {{ f(?) }}\n"),
        format!("fn f() -> i64 {{ {small} }}\n"),
    ] {
        let r = check("huge", &src);
        assert_eq!(r.status, Some(1), "{}", r.stdout);
        assert!(r.stderr.len() < 6_000 && r.stderr.contains("characters in all)"), "{} bytes", r.stderr.len());
    }
}

/// 500 `auto` proofs among 119 connected facts, and 300 values each with a fact of its own
/// (more than the solver has variables for). The work per proof is bounded by the unit
/// tests of the hypothesis selection; here both checkers must accept.
#[test]
fn many_autos_in_one_function() {
    let mut src = String::from("proc need(x: i64, y: i64, ghost h: Eq(Bool, x < y, true)) -> i64 { x }\nproc f(v0: i64");
    for i in 1..120 {
        let _ = write!(src, ", v{i}: i64, ghost l{i}: Eq(Bool, v{} < v{i}, true)", i - 1);
    }
    src.push_str(") -> i64 {\n");
    for i in 0..500 {
        let a = i % 115;
        let _ = writeln!(src, "  let c{i} = need(v{a}, v{}, auto);\n  let b{i} = c{i} < {i};", a + 4);
    }
    src.push_str("  0\n}\nproc g(w: i64");
    for i in 0..300 {
        let _ = write!(src, ", w{i}: i64, ghost m{i}: Eq(Bool, w{i} < {i}, true)");
    }
    src.push_str(") -> i64 {\n");
    for i in 0..300 {
        let _ = writeln!(src, "  let c{i} = need(w{i}, {}, auto);", i + 1);
    }
    src.push_str("  0\n}\nproc main() -> i64 { 0 }\n");
    let r = check("autos", &src);
    assert_eq!(r.status, Some(0), "{}{}", r.stdout, r.stderr);
    // A false goal in the same context is still refused.
    let bad = src.replace("need(v3, v7, auto)", "need(v7, v3, auto)");
    assert_ne!(bad, src);
    let r = check("autos", &bad);
    assert_eq!(r.status, Some(1));
    assert!(r.stderr.contains("E2035"), "{}", r.stderr);
}
