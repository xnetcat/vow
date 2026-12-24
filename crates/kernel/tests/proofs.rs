//! What `Env::proofs` tells about a declaration, and that it changes nothing.

use vow_core::{Decl, Span};
use vow_kernel::{with_big_stack, Env, Proofs};
use vow_syntax::{parse_file, Globals, ParseOptions};

/// What the last declaration of `src` proves.
fn proofs(src: &str) -> Proofs {
    with_big_stack(|| {
        let decls: Vec<Decl> =
            parse_file(&mut Globals::with_builtins(), 0, src, &ParseOptions::default()).unwrap_or_else(|e| panic!("{e:?}"));
        let (last, before) = decls.split_last().expect("a declaration");
        let mut env = Env::new();
        for d in before {
            env.check_decl(d).unwrap_or_else(|e| panic!("{e:?}"));
        }
        let found = env.proofs(last);
        assert!(last.names().all(|n| !env.is_checked(n) && env.decl(n).is_none()) && !env.has_errors());
        // The check that counts says the same as without anybody who took notes.
        let mut other = env.clone();
        assert_eq!(format!("{:?}", env.check_decl(last)), format!("{:?}", other.check_decl(last)));
        found
    })
}

fn text(src: &str, s: Span) -> &str {
    &src[s.start as usize..s.end as usize]
}

/// Place, goal and purpose of each fact.
fn facts(src: &str) -> Vec<(String, String, String)> {
    let all = proofs(src).facts;
    all.into_iter().map(|p| (text(src, p.span).to_string(), p.goal, p.by.unwrap_or_default())).collect()
}

/// Of each variable: its name, and each place with what is around it and what takes it.
fn consumed(src: &str) -> Vec<(String, Vec<String>)> {
    let place = |(s, by): (Span, Option<String>)| {
        assert!(!text(src, s).is_empty());
        format!("{}..{} {}", s.start, s.end, by.unwrap_or_default())
    };
    proofs(src).consumed.into_iter().map(|c| (c.name, c.places.into_iter().map(place).collect())).collect()
}

fn own(all: &[(&str, &str, &str)]) -> Vec<(String, String, String)> {
    all.iter().map(|(a, b, c)| (a.to_string(), b.to_string(), c.to_string())).collect()
}

const AT: &str = "fn at(n: i64, i: i64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < n, true)) -> i64 { i }\n";

#[test]
fn arguments_that_are_left_out_have_the_place_of_the_call() {
    let src = format!("{AT}fn f(n: i64, i: i64) -> i64 {{ if 0 <= i {{ if i < n {{ at(n, i) }} else {{ 0 }} }} else {{ 0 }} }}");
    assert_eq!(
        facts(&src),
        own(&[("at(n, i)", "Eq(Bool, 0 <= i, true)", "`lo` of `at`"), ("at(n, i)", "Eq(Bool, i < n, true)", "`hi` of `at`")])
    );
}

#[test]
fn an_auto_that_is_written_has_its_own_place() {
    let src =
        format!("{AT}fn f(n: i64, i: i64, ghost h: Eq(Bool, 0 <= i, true)) -> i64 {{ if i < n {{ at(n, i, h, auto) }} else {{ 0 }} }}");
    assert_eq!(facts(&src), own(&[("auto", "Eq(Bool, i < n, true)", "`hi` of `at`")]));
    let src = "fn f(i: i64, ghost h: Eq(Bool, 0 < i, true)) -> i64 { ghost let k: Eq(Bool, 0 <= i, true) = auto; i }";
    assert_eq!(facts(src), own(&[("auto", "Eq(Bool, 0 <= i, true)", "")]));
}

/// A comparison of literals computes to `true`, which would say nothing.
#[test]
fn facts_about_literals_are_shown_as_they_are_written() {
    let src = format!("{AT}fn f() -> i64 {{ at(4, 2) }}");
    assert_eq!(
        facts(&src),
        own(&[("at(4, 2)", "Eq(Bool, 0 <= 2, true)", "`lo` of `at`"), ("at(4, 2)", "Eq(Bool, 2 < 4, true)", "`hi` of `at`")])
    );
    let first = "fn first(ghost h: Eq(Bool, 1 < 2, true)) -> i64 { 1 }\nfn f() -> i64 { first() }";
    assert_eq!(facts(first), own(&[("first()", "Eq(Bool, 1 < 2, true)", "`h` of `first`")]));
    let written = "fn f() -> i64 { ghost let k: Eq(Bool, 1 <= 2, true) = auto; 1 }";
    assert_eq!(facts(written), own(&[("auto", "Eq(Bool, 1 <= 2, true)", "")]));
}

/// Conditions of several parts, with numbers that are known and with some that are not.
#[test]
fn facts_with_and_and_or_are_shown() {
    const BOOK: &str = "fn book(n: i64, at: i64, ghost ok: Eq(Bool, 0 <= at && at < n, true)) -> i64 { at }\n";
    let src = format!("{BOOK}fn f() -> i64 {{ book(40, 12) }}");
    assert_eq!(facts(&src), own(&[("book(40, 12)", "Eq(Bool, 0 <= 12 && 12 < 40, true)", "`ok` of `book`")]));
    let src = format!("{BOOK}fn f(n: i64, ghost h: Eq(Bool, 3 < n, true)) -> i64 {{ book(n, 3) }}");
    assert_eq!(facts(&src), own(&[("book(n, 3)", "Eq(Bool, 3 < n, true)", "`ok` of `book`")]));
    let src = format!("{BOOK}fn f(n: i64, at: i64, ghost h: Eq(Bool, 0 <= at && at < n, true)) -> i64 {{ book(n, at) }}");
    assert_eq!(facts(&src), own(&[("book(n, at)", "Eq(Bool, 0 <= at && at < n, true)", "`ok` of `book`")]));
    let either = "fn far(a: i64, ghost ok: Eq(Bool, (a < 0 || 9 < a) && a == a && 1 <= a, true)) -> i64 { a }\nfn f() -> i64 { far(12) }";
    assert_eq!(facts(either), own(&[("far(12)", "Eq(Bool, (12 < 0 || 9 < 12) && 12 == 12 && 1 <= 12, true)", "`ok` of `far`")]));
}

#[test]
fn loops_say_where_their_invariant_is_proved() {
    let src = "fn need(ghost h: Eq(Bool, 0 <= 1, true)) -> i64 { 1 }\nproc f(n: i64) -> i64 { loop (i: i64 = 0, ghost low: Eq(Bool, 0 <= i, true) = auto) -> i64 { if i < n { continue(i + 1, auto) } else { break(i) } } }";
    assert_eq!(
        facts(src),
        own(&[
            ("auto", "Eq(Bool, 0 <= 0, true)", "`low` when the loop starts"),
            ("auto", "Eq(Bool, 0 <= i + 1, true)", "`low` of `continue`")
        ])
    );
}

const BOX: &str = "type U { u }\ntype Box : Own { box(n: i64) }\nproc Box.drop(b: Box) -> U { match b { box(n) => U.u } }\nproc size(ref b: Box) -> i64 { match b { box(n) => n } }\nproc same(s: Box) -> Box { s }\n";

#[test]
fn a_value_is_consumed_where_it_ends() {
    let place = |at: usize, by: &str| vec![format!("{at}..{} {by}", at + 1)];
    let src = format!("{BOX}proc f(n: i64) -> U {{ let s = Box.box(n); let k = size(s); Box.drop(s) }}");
    let last = src.rfind("s)").expect("the last use");
    assert_eq!(consumed(&src), [("s".to_string(), place(last, "`b` of `Box.drop`"))]);
    // One that goes into the next one of its name goes on.
    let src = format!("{BOX}proc f(n: i64) -> U {{ let s = Box.box(n); let s = same(s); let s = same(s); Box.drop(s) }}");
    let last = src.rfind("s)").expect("the last use");
    assert_eq!(consumed(&src), [("s".to_string(), place(last, "`b` of `Box.drop`"))]);
    // With another name it is another value.
    let src = format!("{BOX}proc f(n: i64) -> U {{ let s = Box.box(n); let t = same(s); Box.drop(t) }}");
    let names: Vec<String> = consumed(&src).into_iter().map(|c| c.0).collect();
    assert_eq!(names, ["s", "t"]);
    // A result is no argument, and a parameter counts as well. What is only borrowed or not linear does not.
    let last = BOX.rfind("s }").expect("the result");
    assert_eq!(consumed(BOX), [("s".to_string(), place(last, ""))]);
    let src = format!("{BOX}proc f(ref b: Box, n: i64) -> i64 {{ let m = n; let k = size(b); m }}");
    assert_eq!(consumed(&src), []);
}

/// Each path has a place, and there is one entry.
#[test]
fn a_value_that_is_consumed_on_two_paths_is_one_value() {
    let src = format!("{BOX}proc f(b: Bool, s: Box) -> U {{ if b {{ Box.drop(s) }} else {{ let k = size(s); Box.drop(s) }} }}");
    let found = consumed(&src);
    assert_eq!((found.len(), found[0].1.len()), (1, 2), "{found:?}");
}

#[test]
fn a_declaration_that_does_not_check_proves_nothing() {
    let src = format!("{AT}fn f(i: i64) -> i64 {{ if 0 <= i {{ at(4, i) }} else {{ 0 }} }}");
    let decls = parse_file(&mut Globals::with_builtins(), 0, &src, &ParseOptions::default()).expect("it parses");
    let mut env = Env::new();
    env.check_decl(&decls[0]).expect("it checks");
    assert_eq!(env.proofs(&decls[1]), Proofs::default());
}

#[test]
fn places_move_with_the_declaration() {
    let src = format!("{AT}fn f() -> i64 {{ at(4, 2) }}");
    let found = proofs(&src);
    let moved = found.moved(7, 5);
    assert_eq!((moved.facts[0].span.file, moved.facts[0].span.start), (7, found.facts[0].span.start + 5));
    assert_eq!(moved.moved(0, -5), found);
}
