//! Field access `x.f` (docs/v2/types.md, section 5): when a path means a field, what may
//! follow what, and how it is printed.

mod common;
use common::*;
use vow_syntax::codes;

/// The body of a one-off `fn` after a prelude that declares some paths.
fn body(params: &str, b: &str) -> String {
    let prelude = "type P { p(x: i64, y: i64) }\nfn b.len(n: i64) -> i64 { n }\nfn mk(n: i64) -> P { P.p(n, n) }";
    fn_body(prelude, params, "i64", b)
}

#[test]
fn a_path_that_starts_with_a_variable_is_a_field() {
    assert_eq!(body("a: P", "a.x"), body("q: P", "q.x").replace('q', "a"));
    let printed = body("a: P", "a.x.y.z");
    assert!(printed.contains('x') && printed.contains('z'), "{printed}");
    // The same as with parentheses, in a call and as its callee.
    assert_eq!(body("a: P", "a.x.y"), body("a: P", "((a).x).y"));
    assert_eq!(body("a: P", "mk(a.x)"), body("a: P", "mk((a).x)"));
    assert_eq!(body("a: P", "a.x(1)"), body("a: P", "((a).x)(1)"));
    // An inner variable hides an outer one.
    assert_ne!(body("a: P, z: P", "a.x"), body("a: P, z: P", "let a = z; a.x"));
}

#[test]
fn a_visible_global_wins_over_a_variable() {
    // `b.len` is declared, so with a variable `b` it is still the function.
    let as_global = body("b: P", "b.len(1)");
    assert_eq!(as_global, body("c: P", "b.len(1)").replace("c: P", "b: P"));
    // Other names under it are fields.
    assert_eq!(body("b: P", "b.x"), body("b: P", "(b).x"));
    // One declared in a file that is not imported does not count.
    let g = "fn len(b: P) -> i64 { b.x }";
    assert!(!ok(&format!("type P {{ p(x: i64) }}\n{g}")).is_empty());
}

#[test]
fn a_field_of_any_expression() {
    for e in ["mk(1).x", "mk(1).x + mk(2).y", "(if 1 < 2 { a } else { mk(3) }).x", "mk(mk(1).x).y"] {
        let printed = body("a: P", e);
        assert!(!printed.is_empty(), "{e}");
    }
    // A proc call under a field is run first.
    let src = "type P { p(x: i64) }\nproc q() -> P { P.p(1) }";
    let hoisted = proc_body(src, "", "q().x");
    assert!(hoisted.contains("let"), "{hoisted}");
}

#[test]
fn errors() {
    // Not a variable and not a global: a name that does not exist, as before.
    assert_eq!(codes("fn f() -> i64 { a.x }"), [codes::UNKNOWN_NAME]);
    assert_eq!(codes("fn f(a: i64) -> i64 { a. }"), [codes::UNEXPECTED_TOKEN]);
    assert_eq!(codes("fn g(n: i64) -> i64 { n }\nfn f() -> i64 { g(1). }"), [codes::UNEXPECTED_TOKEN]);
    assert_eq!(codes("fn g(n: i64) -> i64 { n }\nfn f() -> i64 { g(1).2 }"), [codes::UNEXPECTED_TOKEN]);
    // A proc call where it may not stand is found under a field too.
    let src = "type P { p(x: i64) }\nproc q() -> P { P.p(1) }\nfn f() -> i64 { q().x }";
    assert_eq!(codes(src), ["E1010"]);
}
