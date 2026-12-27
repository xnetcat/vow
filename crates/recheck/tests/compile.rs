//! `compile fn` (docs/LANGUAGE.md 5.15): the second checker looks at the statement itself. The kernel accepts these lemmas as ordinary
//! ones; then they get the mark, as if the kernel had let it pass.

mod common;

use common::std_sources;
use vow_core::Decl;
use vow_kernel::Env;
use vow_recheck::Rechecker;
use vow_syntax::{parse_file, Globals, ParseOptions};

const BEFORE: &str = "
fn f(n: i64) -> i64 { n + 1 }
fn g(n: i64) -> i64 { 1 + n }
fn two(a: i64, b: i64) -> i64 { a + b }
fn owt(a: i64, b: i64) -> i64 { b + a }
fn hidden(ghost n: i64) -> i64 { 7 }
fn seven(n: i64) -> i64 { 7 }
fn lent(ref s: Str) -> i64 { 7 }
fn given(s: Str) -> i64 { Str.drop(s); 7 }
const EIGHT: i64 = 8;
fn eight() -> i64 { 8 }
fn eight.other() -> i64 { 4 + 4 }
";

/// Whether the second checker takes the last declaration of `src` when it says `compile`.
fn takes(lemma: &str) -> Result<(), &'static str> {
    let (mut g, mut env, mut rc) = (Globals::with_builtins(), Env::new(), Rechecker::new());
    let src = format!("{BEFORE}{lemma}");
    let sources = std_sources();
    let files = sources.iter().map(|(s, b)| (&**s, *b)).chain([(&*src, false)]);
    let mut last = None;
    for (i, (s, builtin)) in files.enumerate() {
        for d in parse_file(&mut g, i as u32, s, &ParseOptions { allow_builtin: builtin, visible: None }).expect("parses") {
            let d = env.check_decl(&d).unwrap_or_else(|e| panic!("the kernel: {e:?}\n{lemma}"));
            rc.add(&d).unwrap_or_else(|e| panic!("as an ordinary lemma: {e:?}\n{lemma}"));
            last = Some(d);
        }
    }
    let Some(Decl::Fn(mut f)) = last else { panic!("no function") };
    f.compile = true;
    f.name = "again".into();
    rc.add(&Decl::Fn(f)).map_err(|e| e[0].code)
}

#[test]
fn only_one_function_for_another() {
    assert_eq!(takes("fn t(n: i64) -> Eq(i64, f(n), g(n)) { auto }"), Ok(()));
    assert_eq!(takes("fn t(a: i64, b: i64) -> Eq(i64, two(a, b), owt(a, b)) { auto }"), Ok(()));
    assert_eq!(takes("fn t() -> Eq(i64, eight(), eight.other()) { auto }"), Ok(()));
    for lemma in [
        "fn t(n: i64) -> i64 { n }",
        "fn t(n: i64) -> Eq(i64, n, n) { auto }",
        "fn t(n: i64) -> Eq(i64, f(n), f(n)) { auto }",
        "fn t(n: i64) -> Eq(i64, f(n) + 0, g(n)) { auto }",
        "fn t(n: i64) -> Eq(i64, f(n), 1 + n) { auto }",
        "fn t(n: i64, m: i64) -> Eq(i64, f(n), g(n)) { auto }",
        "fn t(n: i64) -> Eq(i64, f(n), g(n)) where 0 <= n { auto }",
        "fn t() -> Eq(i64, f(3), g(3)) { auto }",
        "fn t(a: i64) -> Eq(i64, two(a, a), owt(a, a)) { auto }",
        "fn t(a: i64, b: i64) -> Eq(i64, two(a, b), owt(b, a)) { auto }",
        "fn t(a: i64, b: i64) -> Eq(i64, two(a, b), i64.add(a, b)) { auto }",
        "fn t(n: i64) -> Eq(i64, seven(n), hidden(n)) { auto }",
        "fn t(ghost s: Str) -> Eq(i64, given(s), lent(s)) { auto }",
        "fn t() -> Eq(i64, EIGHT, eight()) { auto }",
    ] {
        assert_eq!(takes(lemma), Err("E2721"), "{lemma}");
    }
}
