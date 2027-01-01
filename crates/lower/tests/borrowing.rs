//! Functions that borrow what is around them (docs/LANGUAGE.md 7.2, rule 9): run on all three
//! targets with leak checks, and the ways to keep one longer than what it borrows.

mod common;

use common::*;
use vow_kernel::Env;

const FILES: [&str; 2] = ["std/vec.vow", "std/fun.vow"];

const TOOLS: &str = r#"
type P : Own { p(name: Str, age: i64) }
type Rest : Own { rest(s: Str, n: i64) }
proc twice(f: proc(n: i64) -> i64) -> i64 { let a = f(1); a + f(2) }
proc deep(k: i64, f: proc(n: i64) -> i64) -> i64 { if k == 0 { f(0) } else { f(k) + deep(k - 1, f) } }
proc nested(f: proc(n: i64) -> i64) -> i64 { twice(proc(n: i64) => f(n) + twice(f)) }
fn sum(f: (n: i64) -> i64, n: i64) -> i64 { f(n) + f(n + 1) }
proc nothing(u: Unit) -> Unit { Unit.unit }
proc free(s: Str) -> Unit { Str.drop(s) }
"#;

fn run(src: &str) -> String {
    let (out, code) = run_all_files(&[FILES[0], FILES[1], &format!("{TOOLS}{src}")]);
    assert_eq!(code, 0, "{out}");
    out
}

/// Both the checker and lowering refuse the program, each on its own, with `E2521`. The message of lowering.
fn kept(src: &str) -> String {
    let src = format!("{TOOLS}{src}");
    let (_, env) = check_in(Env::new().with_ownership_aside(), &[FILES[0], FILES[1], &src]).unwrap_or_else(|d| panic!("{src}\n{d:#?}"));
    let found = env.take_ownership();
    assert!(!found.is_empty() && found.iter().all(|d| d.code == "E2521" && d.span.end > d.span.start), "{src}\n{found:#?}");
    match vow_lower::lower(&env) {
        Ok(_) => panic!("not refused: {src}"),
        Err(d) => {
            assert!(d.iter().all(|d| d.code == "E2521"), "{src}\n{d:#?}");
            assert!(d[0].span.end > d[0].span.start, "{d:#?}");
            d[0].message.clone()
        }
    }
}

#[test]
fn an_owned_string_a_borrowed_one_and_a_part() {
    let out = run(r#"
proc through(ref s: Str, ref q: P) -> i64 { twice(proc(n: i64) => n + Str.len(s) + Str.len(q.name) * q.age) }
proc part(ref q: P, ref s: Str) -> i64 {
  match q { p(name, age) => deep(3, proc(n: i64) => n * 100 + Str.len(name) + Str.len(s)) + Str.len(q.name) }
}
proc main() -> i64 {
  let s = Str.clone("abc");
  let q = P.p(Str.clone("four"), 10);
  io.print_i64(twice(proc(n: i64) => Str.len(s) * n));
  io.print_i64(through(s, q));
  io.print_i64(part(q, s));
  io.print_i64(sum(fn(n: i64) => Str.len(s) + n, 5));
  io.print_i64(nested(proc(n: i64) => Str.len(s) + n));
  Str.drop(s);
  let p(name, age) = q;
  Str.drop(name);
  0
}"#);
    assert_eq!(out, "9\n89\n632\n17\n27\n");
}

#[test]
fn a_name_and_a_name_for_the_name() {
    let out = run(r#"
proc main() -> i64 {
  let s = Str.clone("abc");
  let f: proc(n: i64) -> i64 = proc(n: i64) => { io.print_str(s); io.print_str("\n"); Str.len(s) + n };
  let g = f;
  let h = fn(n: i64) => Str.len(s) * n;
  let k: proc(n: i64) -> i64 = proc(n: i64) => g(n) + h(n);
  io.print_i64(k(1) + twice(k) + sum(h, 1));
  let t = Str.clone(s);
  Str.drop(s);
  io.print_i64(twice(proc(n: i64) => n + Str.len(t)));
  Str.drop(t);
  0
}"#);
    assert_eq!(out, "abc\nabc\nabc\n34\n9\n");
}

/// The variable is another one in each round, and what the lambda borrows lives in the round.
#[test]
fn in_a_loop() {
    let out = run(r#"
proc main() -> i64 {
  let whole = Str.clone("whole");
  let n = loop (i: i64 = 0, all: i64 = 0, s: Str = "") -> i64 {
    let here = Str.clone("ab");
    let f: proc(n: i64) -> i64 = proc(n: i64) => Str.len(s) + Str.len(here) * n + Str.len(whole);
    let more = twice(f);
    if i < 4 { Str.drop(s); continue(i + 1, all + more, here) }
    else { Str.drop(s); Str.drop(here); break(all + more) }
  };
  io.print_i64(n);
  Str.drop(whole);
  0
}"#);
    // Five rounds of 2 * len(s) + 6 + 10, with len(s) = 0, 2, 2, 2, 2.
    assert_eq!(out, "96\n");
}

/// Both sides of a `par let` wait before the call goes on, so both may borrow.
#[test]
fn in_a_par_let() {
    let out = run(r#"
proc main() -> i64 {
  let s = Str.clone("abc");
  let f: proc(n: i64) -> i64 = proc(n: i64) => Str.len(s) + n;
  par let a = twice(f), b = twice(proc(n: i64) => Str.len(s) * n), c = f(100);
  Str.drop(s);
  io.print_i64(a); io.print_i64(b); io.print_i64(c);
  0
}"#);
    assert_eq!(out, "9\n9\n103\n");
}

/// The same function gets a lambda that borrows and one that does not: two instances where the
/// difference matters, and no error for the one that may be kept.
#[test]
fn one_that_borrows_and_one_that_does_not() {
    let out = run(r#"
proc keep(f: proc(n: i64) -> i64, sure: i64) -> i64 {
  let p = fun.new(Unit, i64, i64, Unit.unit, proc(ref e: Unit, n: i64) => f(n), nothing);
  let r = fun.call(i64, i64, p, sure);
  fun.drop(i64, i64, p);
  r
}
proc main() -> i64 { let k = 5; io.print_i64(keep(proc(n: i64) => n + k, 2)); 0 }"#);
    assert_eq!(out, "7\n");
}

const KEEPS: &str = "
proc keep(f: proc(n: i64) -> i64) -> fun.Proc(i64, i64) { fun.new(Unit, i64, i64, Unit.unit, proc(ref e: Unit, n: i64) => f(n), nothing) }
proc keep_env(f: proc(ref s: Str, n: i64) -> i64) -> fun.Proc(i64, i64) { fun.new(Str, i64, i64, \"\", f, free) }
proc keep_free(f: proc(s: Str) -> Unit) -> fun.Proc(i64, i64) { fun.new(Str, i64, i64, \"\", proc(ref s: Str, n: i64) => n, f) }
proc hand(f: proc(n: i64) -> i64) -> fun.Proc(i64, i64) { keep(f) }
proc wrap(f: proc(n: i64) -> i64) -> fun.Proc(i64, i64) { keep(proc(n: i64) => f(n) + 1) }
proc named(f: proc(n: i64) -> i64) -> fun.Proc(i64, i64) { let g = f; let h: proc(n: i64) -> i64 = proc(n: i64) => g(n); keep(h) }
proc rounds(k: i64, f: proc(n: i64) -> i64) -> fun.Proc(i64, i64) { if k == 0 { keep(f) } else { rounds(k - 1, f) } }
proc grows(ref s: Str, f: proc(n: i64) -> i64) -> fun.Proc(i64, i64) { keep(proc(n: i64) => f(n) + Str.len(s)) }
proc quiet(f: proc(n: i64) -> i64) -> Unit { f(1); Unit.unit }
proc go(f: proc(n: i64) -> i64) -> Unit { spawn quiet(f); Unit.unit }
proc go_on(f: proc(n: i64) -> i64) -> Unit { spawn quiet(proc(n: i64) => f(n)); Unit.unit }
proc go_far(k: i64, f: proc(n: i64) -> i64) -> Unit { if k == 0 { go(f) } else { go_far(k - 1, f) } }
proc of_part(ref q: P) -> fun.Proc(i64, i64) { match q { p(name, age) => keep(proc(n: i64) => Str.len(name)) } }
proc last(p: fun.Proc(i64, i64)) -> i64 { let r = fun.call(i64, i64, p, 1); fun.drop(i64, i64, p); r }
";

/// Everything that lets a function live on, reached in all ways that the ownership checker does not see:
/// `s` is freed while the function is still there.
#[test]
fn a_function_that_is_kept_may_not_borrow() {
    let looks = "proc(n: i64) => Str.len(s) + n";
    for made in [
        format!("keep({looks})"),
        format!("hand({looks})"),
        format!("wrap({looks})"),
        format!("named({looks})"),
        format!("rounds(3, {looks})"),
        "keep_env(proc(ref e: Str, n: i64) => Str.len(s) + n)".to_string(),
        "keep_free(proc(e: Str) => { io.print_str(s); Str.drop(e) })".to_string(),
        "{ let f = fn(n: i64) => Str.len(s) + n; hand(f) }".to_string(),
        "{ let f = fn(n: i64) => Str.len(s) + n; hand(proc(n: i64) => f(n)) }".to_string(),
        "{ let f = fn(n: i64) => Str.len(s) + n; let g = f; rounds(1, g) }".to_string(),
        // The second function borrows, though the first, which it is made of, does not.
        "grows(s, proc(n: i64) => n)".to_string(),
        // Through a part, and only on a way that is never taken.
        "of_part(q)".to_string(),
        "keep(proc(n: i64) => if n == 12345 { Str.len(s) } else { n })".to_string(),
    ] {
        let m = kept(&format!(
            "{KEEPS}proc main() -> i64 {{ let s = Str.clone(\"abc\"); let q = P.p(\"x\", 1); let p = {made}; Str.drop(s); let p(name, age) = q; Str.drop(name); last(p) }}"
        ));
        assert!(m.contains("`fun.new` in `"), "{made}: {m}");
    }
    for made in [
        format!("go({looks})"),
        format!("go_on({looks})"),
        format!("go_far(2, {looks})"),
        format!("{{ let f: proc(n: i64) -> i64 = {looks}; go(f) }}"),
    ] {
        let m = kept(&format!("{KEEPS}proc main() -> i64 {{ let s = Str.clone(\"abc\"); {made}; Str.drop(s); 0 }}"));
        assert!(m.contains("`spawn` in `"), "{made}: {m}");
    }
    // A borrowed parameter is not there for ever either.
    kept(&format!(
        "{KEEPS}proc of(ref s: Str) -> fun.Proc(i64, i64) {{ keep({looks}) }}
proc main() -> i64 {{ let s = Str.clone(\"abc\"); let p = of(s); Str.drop(s); last(p) }}"
    ));
}

/// What the ownership checker sees itself.
#[test]
fn where_a_lambda_may_not_borrow() {
    let body = |b: &str| {
        format!(
            "{TOOLS}type D {{ d(f: (n: i64) -> i64) }} proc eat(s: Str, f: proc(n: i64) -> i64) -> i64 {{ let a = f(1); Str.drop(s); a }}
proc main() -> i64 {{ let s = Str.clone(\"abc\"); {b} }}"
        )
    };
    for (b, code) in [
        // Consumed in the same call, before it, or by the function.
        ("eat(s, proc(n: i64) => Str.len(s))", "E2501"),
        ("let f = fn(n: i64) => Str.len(s); eat(s, f)", "E2520"),
        ("let f = fn(n: i64) => Str.len(s); Str.drop(s); f(1)", "E2520"),
        ("let f = fn(n: i64) => Str.len(s); let g = fn(n: i64) => f(n); Str.drop(s); g(1)", "E2520"),
        ("let a = twice(proc(n: i64) => { Str.drop(s); n }); a", "E2509"),
        ("let a = twice(proc(n: i64) => twice(proc(m: i64) => { Str.drop(s); n })); a", "E2509"),
        // Consumed in a loop in which it is still used.
        ("let f = fn(n: i64) => Str.len(s); loop (i: i64 = 0) -> i64 { if i < 2 { Str.drop(s); continue(i + f(1)) } else { break(i) } }", "E2508"),
        // In data, chosen, returned, or with a part of its arguments.
        ("let d = D.d(fn(n: i64) => Str.len(s)); Str.drop(s); 1", "E2509"),
        ("let f = if Str.len(s) > 1 { fn(n: i64) => Str.len(s) } else { fn(n: i64) => n }; Str.drop(s); f(1)", "E2509"),
        ("let f: (a: i64, b: i64) -> i64 = fn(a: i64, b: i64) => Str.len(s); let g = f(1); Str.drop(s); g(1)", "E2509"),
        ("let p = fun.new(Unit, i64, i64, Unit.unit, proc(ref e: Unit, n: i64) => Str.len(s), nothing); Str.drop(s); fun.drop(i64, i64, p); 1", "E2509"),
        ("par let a = twice(proc(n: i64) => Str.len(s)), b = eat(s, proc(n: i64) => n); a + b", "E2532"),
    ] {
        match check_files(&[FILES[0], FILES[1], &body(b)]) {
            Ok(_) => panic!("accepted: {b}"),
            Err(d) => assert_eq!(d[0].code, code, "{b}\n{d:#?}"),
        }
    }
}
