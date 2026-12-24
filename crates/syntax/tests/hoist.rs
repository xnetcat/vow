//! Proc call hoisting (section 3.6) and the positions where proc calls are forbidden.

mod common;
use common::*;

const PRELUDE: &str = "type Nat { zero, succ(n: Nat) }
proc p(x: i64) -> i64 { x }
proc q() -> i64 { 1 }
proc r(x: i64) -> i64 -> i64 { i64.add(x) }
fn f(x: i64, y: i64) -> i64 { x }";

fn hb(params: &str, body: &str) -> String {
    proc_body(PRELUDE, params, body)
}

#[test]
fn two_and_three_calls_in_order() {
    assert_eq!(
        hb("", "p(1) + p(2)"),
        "(let t0 = (p 1). (let t1 = (p 2). (i64.add t0@1 t1@0)))"
    );
    assert_eq!(
        hb("", "p(1) + p(2) + p(3)"),
        "(let t0 = (p 1). (let t1 = (p 2). (let t2 = (p 3). (i64.add (i64.add t0@2 t1@1) t2@0))))"
    );
    // `>` swaps the operands of `i64.lt`, but evaluation order stays left to right.
    assert_eq!(
        hb("", "if p(1) > p(2) { 1 } else { 0 }"),
        "(let t0 = (p 1). (let t1 = (p 2). (match (i64.lt t1@0 t0@1) with _ | true => 1 | false => 0)))"
    );
}

#[test]
fn nested_proc_calls() {
    // In tail position the outer call stays; its argument is hoisted.
    assert_eq!(hb("", "p(p(1))"), "(let t0 = (p 1). (p t0@0))");
    assert_eq!(
        hb("", "p(p(p(1)))"),
        "(let t0 = (p 1). (let t1 = (p t0@0). (p t1@0)))"
    );
    assert_eq!(
        hb("", "f(p(p(1)), 2)"),
        "(let t0 = (p 1). (let t1 = (p t0@0). (f t1@0 2)))"
    );
    assert_eq!(
        hb("", "let a = 1; let b = f(p(a), p(2)); b"),
        "(let a = 1. (let t0 = (p a@0). (let t1 = (p 2). (let b = (f t0@1 t1@0). b@0))))"
    );
    // The call `r(1)` returns a function; the second argument list applies its result.
    assert_eq!(hb("", "r(1)(2)"), "(let t0 = (r 1). (t0@0 2))");
    assert_eq!(
        hb("", "r(p(1))(p(2))"),
        "(let t0 = (p 1). (let t1 = (r t0@0). (let t2 = (p 2). (t1@1 t2@0))))"
    );
}

#[test]
fn calls_that_stay() {
    assert_eq!(hb("", "p(1)"), "(p 1)");
    assert_eq!(hb("", "q()"), "q");
    assert_eq!(hb("", "let a = p(1); a"), "(let a = (p 1). a@0)");
    assert_eq!(hb("", "let a: i64 = q(); a"), "(let a: i64 = q. a@0)");
    assert_eq!(hb("", "p(1); 0"), "(let _ = (p 1). 0)");
    assert_eq!(
        hb("", "p(p(1)); 0"),
        "(let t0 = (p 1). (let _ = (p t0@0). 0))"
    );
    assert_eq!(hb("", "q() + 1"), "(let t0 = q. (i64.add t0@0 1))");
    // A block's final expression in tail position is tail.
    assert_eq!(hb("", "{ let a = 1; p(a) }"), "(let a = 1. (p a@0))");
    // A local that shadows a proc is not a proc call.
    assert_eq!(hb("p: i64 -> i64", "p(1) + 1"), "(i64.add (p@0 1) 1)");
}

#[test]
fn hoisting_inside_match_arms() {
    assert_eq!(
        hb("n: Nat", "match n { zero => p(1) + 1, succ(k) => p(2) }"),
        "(match n@0 with _ | zero => (let t0 = (p 1). (i64.add t0@0 1)) | succ(k) => (p 2))"
    );
    // Not in tail position: even a whole-arm call is hoisted, but only within the arm.
    assert_eq!(
        hb(
            "n: Nat",
            "let a = match n { zero => p(1), succ(k) => 0 }; a"
        ),
        "(let a = (match n@0 with _ | zero => (let t0 = (p 1). t0@0) | succ(k) => 0). a@0)"
    );
    // The scrutinee belongs to the enclosing sequence point; arms keep their own calls.
    assert_eq!(
        hb("n: Nat", "match n with h { zero => p(1), succ(k) => p(2) + p(3) }"),
        "(match n@0 with h | zero => (p 1) | succ(k) => (let t0 = (p 2). (let t1 = (p 3). (i64.add t0@1 t1@0))))"
    );
    assert_eq!(
        hb("b: Bool", "f(match b { true => p(1), false => 0 }, p(2))"),
        "(let t1 = (match b@0 with _ | true => (let t0 = (p 1). t0@0) | false => 0). (let t2 = (p 2). (f t1@1 t2@0)))"
    );
}

#[test]
fn hoisting_inside_if_branches() {
    assert_eq!(
        hb("", "if p(1) == 0 { p(2) + 1 } else { p(3) }"),
        "(let t0 = (p 1). (match (i64.eq t0@0 0) with _ | true => (let t1 = (p 2). (i64.add t1@0 1)) | false => (p 3)))"
    );
    // An `else if` condition is evaluated only in the else branch, so it stays there.
    assert_eq!(
        hb("a: i64", "if a == 0 { 1 } else if p(a) == 0 { 2 } else { 3 }"),
        "(match (i64.eq a@0 0) with _ | true => 1 | false => (let t0 = (p a@1). (match (i64.eq t0@0 0) with _ | true => 2 | false => 3)))"
    );
    assert_eq!(
        hb("c: Bool", "let x = if c { p(1) } else { 2 }; x"),
        "(let x = (match c@0 with _ | true => (let t0 = (p 1). t0@0) | false => 2). x@0)"
    );
}

#[test]
fn hoisting_stays_inside_nested_blocks() {
    // The calls stay inside the block, and the block, which performs a proc call, is
    // bound before the enclosing call.
    assert_eq!(
        hb("", "f({ p(1) }, 2)"),
        "(let t1 = (let t0 = (p 1). t0@0). (f t1@0 2))"
    );
    assert_eq!(
        hb("", "f({ let y = 2; p(y) + 1 }, 3)"),
        "(let t1 = (let y = 2. (let t0 = (p y@0). (i64.add t0@0 1))). (f t1@0 3))"
    );
}

#[test]
fn special_form_base_is_hoisted() {
    // Only `d`, the last argument of `Eq.elim`, is runtime; it is hoisted like any other.
    assert_eq!(
        hb("", "Eq.elim(i64, 1, 1, fn(y: i64, e: Eq(i64, 1, y)) => i64, refl(i64, 1), p(1) + 1)"),
        "(let t0 = (p 1). (Eq.elim i64 1 1 (lam y: i64. (lam e: (Eq i64 1 y@0). i64)) (refl i64 1) (i64.add t0@0 1)))"
    );
}

#[test]
fn hoisted_names_cannot_clash() {
    // A user variable named `t0` is never captured by a temporary (which is also called
    // `t0` in core terms), and the fresh binders do not shift user variables incorrectly.
    assert_eq!(
        hb("t0: i64", "let x = t0; p(x) + p(t0)"),
        "(let x = t0@0. (let t0 = (p x@0). (let t1 = (p t0@2). (i64.add t0@1 t1@0))))"
    );
}

fn forbidden(src: &str) {
    let full = format!("{PRELUDE}\n{src}");
    let diags = errs(&full);
    assert!(
        diags.iter().all(|d| d.code == "E1010"),
        "expected only E1010 for {src:?}, got:\n{}",
        render(&diags)
    );
    assert_eq!(diags.len(), 1, "expected one error for {src:?}");
}

#[test]
fn forbidden_positions() {
    forbidden("proc t() -> i64 { ghost let g = p(1); 0 }");
    forbidden("proc t() -> i64 { let a: Eq(i64, p(1), 1) = ?; 0 }");
    forbidden("proc t() -> i64 { let h = fn(x: i64) => p(x); 0 }");
    forbidden("proc t() -> i64 { let h = fn(x: i64) => { let y = p(x); y }; 0 }");
    forbidden("fn t(x: i64) -> i64 { p(x) }");
    forbidden("fn t(x: i64) -> i64 { let y = p(x); y }");
    forbidden("fn t(x: i64) -> i64 { if x == 0 { q() } else { 1 } }");
    forbidden("proc t(x: Eq(i64, p(1), 1)) -> i64 { 0 }");
    forbidden("proc t() -> Eq(i64, q(), 1) { ? }");
    forbidden("proc t() -> i64 { let e = refl(i64, p(1)); 0 }");
    forbidden("proc t() -> i64 { let e = Eq(i64, p(1), 1); 0 }");
    forbidden("proc t() -> i64 { let e = (x: i64) -> Eq(i64, p(x), x); 0 }");
    forbidden(
        "proc t(n: Nat) -> i64 { match n returns Eq(i64, q(), 1) { zero => ?, succ(k) => ? } }",
    );
    forbidden("proc t() -> i64 { Eq.elim(i64, p(1), 1, ?, ?, 0) }");
    forbidden("type T { mk(x: Eq(i64, q(), 1)) }");
    forbidden("axiom a: Eq(i64, q(), 1);");
}

#[test]
fn forbidden_message() {
    let diags = errs(&format!(
        "{PRELUDE}\nproc t() -> i64 {{ ghost let g = p(1); 0 }}"
    ));
    assert_eq!(
        diags[0].message,
        "proc call not allowed in the value of a `ghost let`: expected a pure expression, found a call to proc `p`"
    );
}

#[test]
fn effectful_containers_are_hoisted_whole() {
    // Regression: a proc call's arguments must not contain proc calls (section 6.5).
    assert_eq!(
        hb("", "let y = p({ q() }); y"),
        "(let t1 = (let t0 = q. t0@0). (let y = (p t1@0). y@0))"
    );
    assert_eq!(
        hb("c: Bool", "p(if c { q() } else { 0 })"),
        "(let t1 = (match c@0 with _ | true => (let t0 = q. t0@0) | false => 0). (p t1@0))"
    );
    // Regression: left-to-right order across a block and a later call.
    assert_eq!(
        hb("", "let y = { q(); 0 } + p(2); y"),
        "(let t0 = (let _ = q. 0). (let t1 = (p 2). (let y = (i64.add t0@1 t1@0). y@0)))"
    );
    assert_eq!(
        hb("c: Bool", "(if c { p(1) } else { 0 }) + p(2)"),
        "(let t1 = (match c@0 with _ | true => (let t0 = (p 1). t0@0) | false => 0). (let t2 = (p 2). (i64.add t1@1 t2@0)))"
    );
    // A pure container is left in place, even when its scrutinee was hoisted.
    assert_eq!(
        hb("b: Bool", "f(match b { true => 1, false => 0 }, p(2))"),
        "(let t0 = (p 2). (f (match b@1 with _ | true => 1 | false => 0) t0@0))"
    );
    assert_eq!(
        hb("", "f(if p(1) == 0 { 1 } else { 0 }, 2)"),
        "(let t0 = (p 1). (f (match (i64.eq t0@0 0) with _ | true => 1 | false => 0) 2))"
    );
    // Not nested in anything: the container stays and its arms keep their calls.
    assert_eq!(
        hb("c: Bool", "let x = if c { p(1) } else { 0 }; x"),
        "(let x = (match c@0 with _ | true => (let t0 = (p 1). t0@0) | false => 0). x@0)"
    );
}

#[test]
fn known_ghost_arguments_reject_proc_calls() {
    forbidden("type Box(n: i64) { mk(x: i64) } proc t() -> Box(1) { Box.mk(q(), 1) }");
    forbidden("type Box(n: i64) { mk(x: i64) } proc t() -> i64 { let b: Box(q()) = ?; 0 }");
    forbidden("type Box(n: i64) { mk(x: i64) } proc t() -> i64 { let T = Box(q()); 0 }");
    // The field argument is runtime and is hoisted as usual.
    assert_eq!(
        proc_body(
            &format!("{PRELUDE} type Box(n: i64) {{ mk(x: i64) }}"),
            "",
            "let b = Box.mk(1, q()); 0"
        ),
        "(let t0 = q. (let b = (Box.mk 1 t0@0). 0))"
    );
}

// `e?`: the rest of the function is the first arm of a match on `e` (`vow_core::passing`).

const TRY: &str = "type C { ok(n: i64), error(code: i64) }
type S { s(a: i64, b: i64) }
type D { d(a: C, b: i64) }
proc c(x: i64) -> C { C.ok(x) }
fn d(x: i64) -> C { C.ok(x) }
fn f(x: i64, y: i64) -> i64 { x }
fn pair(x: i64) -> S { S.s(x, x) }
proc p(x: i64) -> i64 { x }
proc ap(g: proc(x: i64) -> i64, x: i64) -> i64 { g(x) }";
/// Calls before a `?` run before it and calls after it only when it is a success. In a loop, the other
/// arm ends the loop.
#[test]
fn passing_on() {
    for (params, body, want) in [
        (
            "",
            "let a = c(1)?; a",
            "(let t0 = (c 1). (match t0@0 with _ | %?(a) => a@1 | %! => ?))",
        ),
        (
            "",
            "c(1)?",
            "(let t0 = (c 1). (match t0@0 with _ | %?(t1) => t1@1 | %! => ?))",
        ),
        (
            "",
            "c(1)?; 2",
            "(let t0 = (c 1). (match t0@0 with _ | %?(t1) => (let _ = t1@1. 2) | %! => ?))",
        ),
        (
            "",
            "f(p(1), c(2)?) + p(3)",
            "(let t0 = (p 1). (let t1 = (c 2). (match t1@0 with _ | %?(t2) => (let t3 = (p 3). (i64.add (f t0@4 t2@2) t3@0)) | %! => ?)))",
        ),
        (
            "",
            "f(c(1)?, c(2)?)",
            "(let t0 = (c 1). (match t0@0 with _ | %?(t1) => (let t2 = (c 2). (match t2@0 with _ | %?(t3) => (f t1@4 t3@1) | %! => ?)) | %! => ?))",
        ),
        (
            "n: C",
            "let a: i64 = n?; let b = p(a); b",
            "(match n@0 with _ | %?(t0) => (let a: i64 = t0@1. (let b = (p a@0). b@0)) | %! => ?)",
        ),
        (
            "n: C",
            "let a = p(1); if n? < a { c(a)? } else { let b = c(1)?; b }",
            "(let a = (p 1). (match n@1 with _ | %?(t0) => (match (i64.lt t0@1 a@2) with _ | true => (let t1 = (c a@3). (match t1@0 with _ | %?(t2) => t2@1 | %! => ?)) | false => (let t3 = (c 1). (match t3@0 with _ | %?(b) => b@1 | %! => ?))) | %! => ?))",
        ),
        (
            "",
            "par let a = c(1)?, b = p(2), d = c(3)?; f(a, b)",
            "(let t0 = (c 1). (let b = (p 2). (let t1 = (c 3). (match t0@2 with _ | %?(a) => (match t1@2 with _ | %?(d) => (f a@3 b@5) | %! => ?) | %! => ?))))",
        ),
        (
            "",
            "loop (i: i64 = c(1)?) -> i64 { let a = c(i)?; if a < 3 { continue(p(a)) } else { break(c(a)?) } }",
            "(let t0 = (c 1). (match t0@0 with _ | %?(t1) => (loop (i: i64 = t1@1) -> i64. (let t2 = (c i@0). (match t2@0 with _ | %?(a) => (match (i64.lt a@1 3) with _ | true => (let t3 = (p a@2). (continue t3@0)) | false => (let t4 = (c a@2). (match t4@0 with _ | %?(t5) => (break t5@1) | %! => (break ?)))) | %! => (break ?)))) | %! => ?))",
        ),
        (
            "",
            "let x = loop (i: i64 = 0) -> C { let a = c(i)?; break(c(a)) }?; x",
            "(let t2 = (loop (i: i64 = 0) -> C. (let t0 = (c i@0). (match t0@0 with _ | %?(a) => (let t1 = (c a@1). (break t1@0)) | %! => (break ?)))). (match t2@0 with _ | %?(x) => x@1 | %! => ?))",
        ),
        (
            "",
            "let g = fn(x: i64) => f(d(x)?, 1); p(g(c(1)?))",
            "(let g = (lam x: i64. (match (d x@0) | %?(t0) => (f t0@0 1) | %! => ?)). (let t1 = (c 1). (match t1@0 with _ | %?(t2) => (p (g@3 t2@1)) | %! => ?)))",
        ),
        (
            "n: C",
            "ap(proc(x: i64) => { let a = p(x); let b = c(a)?; p(b) }, n?)",
            "(match n@0 with _ | %?(t1) => (ap (lam x: i64. (let a = (p x@0). (let t0 = (c a@0). (match t0@0 with _ | %?(b) => (p b@1) | %! => ?)))) t1@1) | %! => ?)",
        ),
        (
            "n: C",
            "let ok(a) = c(n?) else { error(b) => b }; a",
            "(match n@0 with _ | %?(t0) => (let t1 = (c t0@1). (match t1@0 with _ | ok(a) => a@1 | error(b) => b@1)) | %! => ?)",
        ),
        (
            "n: C",
            "let s(a, b) = pair(c(1)?); a",
            "(let t0 = (c 1). (match t0@0 with _ | %?(t1) => (match (pair t1@1) | s(a, b) => a@1) | %! => ?))",
        ),
        (
            "n: D",
            "n.a?.b.c? + p(1)",
            "(match (. n@0 a) | %?(t0) => (match (. (. t0@0 b) c) | %?(t1) => (let t2 = (p 1). (i64.add t1@1 t2@0)) | %! => ?) | %! => ?)",
        ),
        (
            "n: C",
            "match c(1)? { 1 => c(2)?, _ => p(3) }",
            "(let t0 = (c 1). (match t0@0 with _ | %?(matched) => (match (i64.eq matched@1 1) with _ | true => (let t1 = (c 2). (match t1@0 with _ | %?(t2) => t2@1 | %! => ?)) | false => (p 3)) | %! => ?))",
        ),
    ] {
        assert_eq!(proc_body(TRY, params, body), want, "{body}");
    }
}

/// Alone it is a hole, also after a block that ends a statement.
#[test]
fn a_hole_is_no_question() {
    assert_eq!(proc_body(TRY, "", "?"), "?");
    assert_eq!(proc_body(TRY, "", "f(?, 1)"), "(f ? 1)");
    assert_eq!(proc_body(TRY, "n: C", "match n { ok(a) => Unit.unit, error(b) => Unit.unit }\n?"), "(let _ = (match n@0 with _ | ok(a) => Unit.unit | error(b) => Unit.unit). ?)");
}

/// Where no rest of the function follows, a `?` is `E1058`, with what to write.
#[test]
fn passing_on_from_nowhere() {
    for (body, found) in [
        ("let a = if x < 1 { c(1)? } else { 2 }; a", "a branch or block whose value is used"),
        ("let a = match c(1) { ok(n) => c(n)?, error(n) => n }; a", "a branch or block whose value is used"),
        ("let a = { let b = c(1)?; b }; a", "a branch or block whose value is used"),
        ("p({ let b = d(1)?; b })", "a branch or block whose value is used"),
        ("if (if x < 1 { d(1)? } else { 2 }) < 3 { 1 } else { 2 }", "a branch or block whose value is used"),
        ("if x < 1 { c(1)?; } 1", "a branch or block whose value is used"),
        ("if 1 < x && d(1)? < 3 { 1 } else { 2 }", "after `&&` or `||`"),
        ("if 1 < x || c(1)? < 3 { 1 } else { 2 }", "after `&&` or `||`"),
        ("let a = loop (i: i64 = 0) -> i64 { break(c(i)?) }; a", "a loop whose value is used"),
        ("p(loop (i: i64 = 0) -> i64 { let a = c(i)?; break(a) })", "a loop whose value is used"),
        // The outer loop does not end with the inner one.
        ("loop (i: i64 = 0) -> i64 { let a = loop (j: i64 = 0) -> i64 { break(c(i)?) }; break(a) }", "a loop whose value is used"),
        ("let a = if x < 1 { loop (i: i64 = 0) -> C { let b = c(1)?; break(c(b)) }? } else { 2 }; a", "a branch or block whose value is used"),
        ("ghost let a = d(1)?; 1", "the value of a `ghost let`"),
        ("let a: Eq(i64, d(1)?, 1) = ?; 1", "a type"),
        ("spawn u(1)?; 1", "a `spawn`"),
    ] {
        let src = format!("{TRY}\nproc u(n: i64) -> Unit {{ Unit.unit }}\nproc t(x: i64) -> i64 {{ {body} }}");
        let d = errs(&src);
        assert!(!d.is_empty() && d.iter().all(|d| d.code == "E1058"), "{body}: {d:?}");
        assert!(d[0].message.contains(found) && !d[0].notes.is_empty(), "{body}: {d:?}");
    }
    // Written apart it is no part of the expression before it.
    let d = errs(&format!("{TRY}\nproc t(x: i64) -> i64 {{ let a = c(1) ?; a }}"));
    assert!(d.iter().any(|d| d.notes.iter().any(|n| n.contains("`f(x)?`"))), "{d:?}");
}
