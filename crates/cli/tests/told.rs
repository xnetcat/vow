//! `auto(f, !g)` (docs/LANGUAGE.md 8.3): what it proves with a lemma whose name does not say what it is about, what it leaves out, what
//! it refuses, and that the formatter, the cache and the language server know it.

mod common;
use common::*;

const LISTS: &str = "type List { nil, cons(head: i64, tail: List) }\n\
fn len(a: List) -> i64 { match a { nil => 0, cons(_, t) => 1 +% len(t) } }\n\
fn app(a: List, b: List) -> List { match a { nil => b, cons(h, t) => List.cons(h, app(t, b)) } }\n\
fn joined(a: List, b: List) -> len(app(a, b)) == len(a) +% len(b) { auto }\n\
fn app_nil(a: List) -> Eq(List, app(a, List.nil), a) { auto }\n";

/// Writes `text` behind [`LISTS`] and checks it.
fn check(dir: &TempDir, text: &str, more: &[&str]) -> Out {
    let main = dir.path("main.vow");
    std::fs::write(&main, format!("{LISTS}{text}\n")).expect("write");
    vow(&[&["check", s(&main)], more].concat())
}

fn accepted(name: &str, text: &str) {
    let out = check(&TempDir::new(name), text, &["--no-cache"]);
    assert_eq!(out.status, Some(0), "{name}: {}", out.stderr);
}

fn refused(name: &str, text: &str, code: &str, says: &str) {
    let out = check(&TempDir::new(name), text, &["--no-cache"]);
    assert_eq!(out.status, Some(1), "{name} was accepted");
    assert!(out.stderr.contains(&format!("error[{code}]")) && out.stderr.contains(says), "{name}: {}", out.stderr);
}

const THREE: &str = "fn three(a: List, b: List) -> len(app(app(a, b), b)) == len(a) +% len(b) +% len(b)";

#[test]
fn a_lemma_of_another_name() {
    refused("told-alone", &format!("{THREE} {{ auto }}"), "E2035", "could not prove");
    accepted("told-use", &format!("{THREE} {{ auto(joined) }}"));
    // As an argument, in a `ghost let`, and with several names and a comma behind the last.
    accepted(
        "told-places",
        "fn need(a: List, b: List, ghost h: Eq(i64, len(app(app(a, b), b)), len(a) +% len(b) +% len(b))) -> i64 { 0 }\n\
         fn one(a: List, b: List) -> i64 { need(a, b, auto(joined)) }\n\
         fn two(a: List, b: List) -> i64 { ghost let h: Eq(i64, len(app(app(a, b), b)), len(a) +% len(b) +% len(b)) = auto(joined, app_nil,); need(a, b, h) }",
    );
    // A lemma of another file, which no name leads to.
    let dir = TempDir::new("told-import");
    std::fs::write(dir.path("lists.vow"), LISTS).expect("write");
    let main = dir.path("main.vow");
    let text = "import \"lists.vow\";\nfn both(a: List) -> len(app(app(a, a), a)) == len(a) +% len(a) +% len(a) { auto(joined) }\n";
    std::fs::write(&main, text).expect("write");
    let out = vow(&["check", s(&main), "--no-cache"]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
}

/// A name that is told both ways is left out.
#[test]
fn a_lemma_that_is_told_and_left_out() {
    refused("told-both", &format!("{THREE} {{ auto(joined, !joined) }}"), "E2035", "could not prove");
    refused("told-both-ways", &format!("{THREE} {{ auto(!joined, joined) }}"), "E2035", "could not prove");
}

/// A law that is left out is left out also where the proof needs it for a condition in the goal, and where another law is about the same number.
#[test]
fn a_law_that_is_left_out() {
    let laws = "fn size(l: List) -> i64 { match l { nil => 0, cons(_, t) => i64.and(1 +% size(t), 255) } }\n\
                fn size_nonneg(l: List) -> 0 <= size(l) { auto }\n\
                fn size_small(l: List) -> size(l) <= 255 { auto }\n\
                fn f(l: List, n: i64) -> i64 where 0 <= n { match l { nil => 0, cons(_, t) => f(t, n) } }\n\
                fn zero(l: List, m: List) -> f(l, size(m)) == 0";
    accepted("told-law", &format!("{laws} {{ auto }}"));
    accepted("told-law-other", &format!("{laws} {{ auto(!size_small) }}"));
    refused("told-law-out", &format!("{laws} {{ auto(!size_nonneg) }}"), "E2035", "could not prove");
}

/// The lemma that is being checked is a proof only for something smaller. So its own name says no more than the induction, and hides none.
#[test]
fn a_lemma_that_is_told_to_use_itself() {
    accepted("told-own", "fn sizes(a: List, b: List) -> len(app(a, b)) == len(a) +% len(b) { auto(sizes) }");
    accepted("told-own-measure", "fn up(n: i64) -> i64 decreases n { if n <= 0 { 0 } else { up(n - 1) +% 1 } }\nfn up_is(n: i64) -> Eq(i64, up(n), if n <= 0 { 0 } else { n }) decreases n { auto(up_is) }");
    refused("told-own-false", "fn wrong(a: List) -> len(a) == 0 { auto(wrong) }", "E2035", "could not prove");
    refused("told-own-circle", "fn same(a: i64, b: i64) -> Eq(i64, a, b) { auto(same) }", "E2035", "could not prove");
}

#[test]
fn a_lemma_that_is_left_out() {
    let nil = "fn same(a: List, b: List) -> Eq(List, app(app(a, List.nil), b), app(a, b))";
    accepted("told-with-all", &format!("{nil} {{ auto }}"));
    refused(
        "told-without",
        "fn app_same(a: List, b: List) -> Eq(List, app(app(a, List.nil), b), app(a, b)) { auto(!app_nil, !app_same) }",
        "E2034",
        "could not prove",
    );
    // The laws that are for the solver, too.
    let law = "fn zero(a: List) -> i64 { match a { nil => 0, cons(_, t) => zero(t) } }\n\
               fn zero_nonneg(a: List) -> 0 <= zero(a) { auto }\n";
    let above = |proof: &str| format!("{law}fn f(b: List) -> i64 {{ ghost let _: Eq(Bool, 0 - 1 < zero(b), true) = {proof}; 1 }}");
    accepted("told-law", &above("auto"));
    refused("told-no-law", &above("auto(!zero_nonneg)"), "E2035", "could not prove");
}

/// A lemma that is false, or whose condition does not hold here, does not become true by being named.
#[test]
fn what_is_told_is_not_believed() {
    let only = "fn small(a: List, ghost h: Eq(i64, len(a), 0)) -> len(app(a, a)) == 0 { auto(joined) }\n";
    accepted("told-condition-holds", &format!("{only}fn f(a: List, ghost h: Eq(i64, len(a), 0)) -> len(app(a, a)) == 0 {{ auto(small) }}"));
    refused("told-condition", &format!("{only}fn f(a: List) -> len(app(a, a)) == 0 {{ auto(small) }}"), "E2035", "could not prove");
    refused("told-other", "fn f(a: List, b: List) -> len(app(a, b)) == len(a) { auto(joined) }", "E2035", "could not prove");
    // Itself for the same argument.
    refused("told-itself", "fn f(a: List) -> Eq(List, app(a, a), a) { auto(f) }", "E2034", "could not prove");
    refused("told-circle", "fn f(a: List) -> len(a) == 0 { auto(f, joined) }", "E2035", "could not prove");
}

#[test]
fn names_that_are_no_lemma() {
    refused("told-unknown", &format!("{THREE} {{ auto(joint) }}"), "E1001", "joint");
    refused("told-unknown-out", &format!("{THREE} {{ auto(!joint) }}"), "E1001", "joint");
    refused("told-function", &format!("{THREE} {{ auto(len) }}"), "E2034", "`len`");
    refused("told-function-out", &format!("{THREE} {{ auto(!len) }}"), "E2034", "`len`");
    let itself =
        "fn down(n: i64) -> i64 decreases n { if n <= 0 { 0 } else { let _: down(n - 1) == down(n - 1) = auto(down); down(n - 1) } }";
    refused("told-itself", itself, "E2034", "`down`");
    refused("told-type", &format!("{THREE} {{ auto(List) }}"), "E2034", "`List`");
    refused("told-variable", &format!("{THREE} {{ auto(a) }}"), "E2034", "a variable");
    refused("told-nothing", &format!("{THREE} {{ auto() }}"), "E0100", "the name of a lemma");
    refused("told-call", &format!("{THREE} {{ auto(joined(a, b)) }}"), "E0100", "`,` or `)`");
    refused("told-no-goal", "fn f(a: List) -> i64 { let h = auto(joined); 1 }", "E2034", "a known goal");
}

/// Nothing of the names is in the proof that both checkers check, so a program that was accepted before is not found under them:
/// the names are part of what a remembered result is for.
#[test]
fn a_remembered_result_depends_on_the_names() {
    let dir = TempDir::new("told-cache");
    let cache = dir.path("cache");
    let run = |text: &str| {
        let main = dir.path("main.vow");
        std::fs::write(&main, format!("{LISTS}{text}\n")).expect("write");
        let mut c = std::process::Command::new(vow_bin());
        run_cmd(c.args(["check", s(&main)]).env("VOW_CACHE_DIR", &cache), std::time::Duration::from_secs(120))
    };
    let with = |names: &str| format!("fn app_same(a: List, b: List) -> Eq(List, app(app(a, List.nil), b), app(a, b)) {{ auto{names} }}");
    for _ in 0..2 {
        assert_eq!(run(&with("")).status, Some(0));
        assert_eq!(run(&with("(!app_nil, !app_same)")).status, Some(1));
        assert_eq!(run(&with("(app_nil)")).status, Some(0));
        assert_eq!(run(&format!("{THREE} {{ auto(joined) }}")).status, Some(0));
        assert_eq!(run(&format!("{THREE} {{ auto }}")).status, Some(1));
        assert_eq!(run(&format!("{THREE} {{ auto(app_nil) }}")).status, Some(1));
    }
}

#[test]
fn the_formatter_keeps_it() {
    let dir = TempDir::new("told-fmt");
    let main = dir.path("main.vow");
    std::fs::write(&main, format!("{LISTS}{THREE} {{ auto ( joined ,! app_nil, ) }}\n")).expect("write");
    let out = vow(&["fmt", s(&main)]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    let text = std::fs::read_to_string(&main).expect("read");
    assert!(text.contains("auto(joined, !app_nil)"), "{text}");
    assert_eq!(vow(&["check", s(&main), "--no-cache"]).status, Some(0));
}
