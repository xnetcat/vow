//! Values that are lent for one call (LANGUAGE.md 7.3): a `ref` argument of a type that may be
//! copied need not be a place, on every target.

mod common;

use common::*;

const DECLS: &str = r#"
type P { p(x: i64, y: i64) }
type Q : Own { q(s: Str, n: i64) }
type Is(T: Own, x: T) { is(n: i64) }
fn of(ghost T: Own, ref x: T, f: (ref x: T) -> i64) -> i64 { f(x) }
fn both(ghost T: Own, ghost U: Own, ref x: T, a: i64, ref y: U, f: (ref x: T, ref y: U) -> i64) -> i64 { f(x, y) + a }
fn tag(ghost T: Own, ref x: T) -> Is(T, x) { Is.is(T, x, 3) }
fn id(x: i64) -> i64 { x }
fn sum(p: P) -> i64 { p.x + p.y }
fn pair(a: i64, b: i64) -> i64 { a * 10 + b }
fn length(ref s: Str) -> i64 { Str.len(s) }
fn eat(s: Str) -> i64 { let n = Str.len(s); Str.drop(s); n }
"#;

fn prints(main: &str, expected: &[i64]) {
    let (out, _) = run_all(&format!("{DECLS}{main}"));
    let got: Vec<i64> = out.lines().map(|l| l.parse().unwrap()).collect();
    assert_eq!(got, expected);
}

fn refused(src: &str, code: &str) {
    let d = check_files(&[src]).err().unwrap_or_else(|| panic!("accepted: {src}"));
    assert_eq!(d.iter().map(|d| d.code).collect::<Vec<_>>(), [code], "{src}\n{d:#?}");
}

#[test]
fn a_value_that_may_be_copied_is_lent() {
    prints(
        r#"
fn down(ghost T: Own, ref x: T, n: i64, f: (ref x: T) -> i64) -> i64 decreases n {
  if n <= 0 { f(x) } else { down(T, x, n - 1, f) }
}
fn count(ref s: Str, n: i64) -> i64 decreases n { if n <= 0 { Str.len(s) } else { of(i64, n + 1, id) + count(s, n - 1) } }
proc main() -> i64 {
  let p = P.p(4, 5);
  io.print_i64(of(i64, 5, id));
  io.print_i64(of(i64, 2 + 3 * p.y, id));
  io.print_i64(of(P, P.p(1, 2), sum));
  io.print_i64(of(i64, p.x, id));
  io.print_i64(of(i64, if p.x < 5 { 1 } else { 2 }, id));
  io.print_i64(of(i64, match p { p(x, y) => x - y }, id));
  io.print_i64(both(i64, i64, p.x + 1, 100, p.y + 1, pair));
  io.print_i64(of(i64, of(i64, of(i64, 9, id) + 1, id) + 1, id));
  io.print_i64(down(i64, p.x * 2, 5, id));
  io.print_i64(count("ab", 3));
  // The type of the result mentions what was lent.
  let t = tag(i64, 4 + 4);
  io.print_i64(t.n);
  // Next to text and a field of a linear value.
  let q = Q.q("hello", 6);
  io.print_i64(both(Str, i64, "abc", 0, 7, fn(ref s: Str, n: i64) => Str.len(s) * 10 + n));
  io.print_i64(both(Str, i64, q.s, 1000, q.n + 1, fn(ref s: Str, n: i64) => Str.len(s) * 10 + n));
  let q(s, n) = q;
  // A literal has no owner and needs none.
  io.print_i64(of(Q, Q.q("abc", 8), fn(ref q: Q) => q.n + Str.len(q.s)));
  // What the value is made of may be used up.
  io.print_i64(both(i64, i64, eat(s), 1000, n + 1, pair));
  0
}
"#,
        &[5, 17, 3, 4, 1, -1, 156, 11, 8, 11, 3, 37, 1057, 11, 1057],
    );
}

#[test]
fn procs_run_in_the_order_they_are_written() {
    prints(
        r#"
proc next(n: i64) -> i64 { io.print_i64(n); n + 1 }
proc say(ghost T: Own, ref x: T, a: i64, ref y: T, f: (ref x: T) -> i64) -> i64 { io.print_i64(f(x) + f(y) + a); f(y) }
proc main() -> i64 {
  let c = say(i64, next(1), next(2), next(3) + 1, id);
  let i = loop (i: i64 = 0) -> i64 { if i < 2 { say(i64, i, 0, next(i + 10) + i, id); continue(i + 1) } else { break(i) } };
  say(i64, c, i, c + next(20), id)
}
"#,
        &[1, 2, 3, 10, 10, 11, 11, 14, 20, 33],
    );
}

/// What must be freed is still only lent when something owns it, and a variable that the call
/// takes is not there for the value of another argument twice.
#[test]
fn what_must_be_freed_needs_an_owner() {
    for (body, code) in [
        ("of(Str, Str.clone(\"a\"), length)", "E2506"),
        ("Str.len(Str.from_i64(4))", "E2506"),
        ("of(Q, Q.q(Str.clone(\"a\"), 1), fn(ref q: Q) => q.n)", "E2506"),
        ("{ let s = Str.from_i64(5); both(i64, i64, eat(s), 0, eat(s), pair) }", "E2502"),
        ("{ let s = Str.from_i64(5); both(Str, i64, s, 0, eat(s), fn(ref s: Str, n: i64) => n) }", "E2501"),
        ("{ let s = Str.from_i64(5); of(i64, Str.len(s), id) }", "E2503"),
    ] {
        refused(&format!("{DECLS}proc main() -> i64 {{ {body} }}"), code);
    }
    // Of an abstract type it is not known whether it must be freed.
    refused(&format!("{DECLS}fn twice(ghost T: Own, x: T, g: (x: T) -> T, f: (ref x: T) -> i64) -> i64 {{ of(T, g(x), f) }}"), "E2506");
}
