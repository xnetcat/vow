//! The values of functions without parameters, which both checkers keep for the declarations that come later (docs/LANGUAGE.md 3.8).
//! Whether a value is there already must not show: neither in what is accepted nor in the step at which a checker gives up.

mod common;

use std::collections::BTreeMap;
use std::time::{Duration, Instant};

use vow_core::{Decl, Diag};
use vow_kernel::Env;
use vow_recheck::Rechecker;
use vow_syntax::{parse_file, Globals, ParseOptions};

/// What both checkers say of each declaration of `src`, by its name, `ok` or the first message: those of `first`, and then those of
/// `rest` in this order. One that the first checker refuses is not given to the second one.
fn said(first: &str, rest: &[&str]) -> BTreeMap<String, String> {
    let (first, rest) = (first.to_string(), rest.iter().map(|s| s.to_string()).collect::<Vec<_>>());
    vow_kernel::with_big_stack(move || {
        let (mut globals, mut kernel, mut second) = (Globals::with_builtins(), Env::new(), Rechecker::new());
        let mut out = BTreeMap::new();
        let builtins = common::std_sources().swap_remove(0).0;
        for (file, src) in [builtins, first].into_iter().chain(rest).enumerate() {
            let options = ParseOptions { allow_builtin: file == 0, visible: None };
            for d in parse_file(&mut globals, file as u32, &src, &options).unwrap_or_else(|e| panic!("{src}\n{e:?}")) {
                let one = |who: &str, d: &Diag| format!("{who}: {} {}", d.code, d.message);
                let said = match kernel.check_decl(&d) {
                    Err(e) => one("first", &e[0]),
                    Ok(d) => second.add(&d).map_or_else(|e| one("second", &e[0]), |_| "ok".into()),
                };
                if file > 0 && !matches!(d, Decl::Data(_)) {
                    out.insert(d.name().to_string(), said);
                }
            }
        }
        out
    })
}

const TREES: &str = "type N { z, s(n: N) }
type T { leaf, two(a: T, b: T) }
fn twice(t: T) -> T { T.two(t, t) }
fn t4(t: T) -> T { twice(twice(twice(twice(t)))) }
fn many(t: T, n: N) -> N { match t { leaf => N.s(n), two(a, b) => many(b, many(a, n)) } }
fn t12() -> T { t4(t4(t4(T.leaf))) }
fn size(n: N) -> i64 { match n { z => 0, s(m) => size(m) + 1 } }
fn cnt(t: T, n: i64) -> i64 { match t { leaf => n + 1, two(a, b) => cnt(b, cnt(a, n)) } }
";

/// The search for a counterexample computes functions with `decreases`, which the checkers do not unfold. What it finds stays there.
#[test]
fn what_a_search_computes_is_no_value() {
    let start = "fn fact(n: i64) -> i64 decreases n { if 0 < n { n * fact(n - 1) } else { 1 } }
fn k() -> i64 { fact(5) }
fn h(n: i64) -> i64 decreases n { if 0 < n { h(n - 1) } else { k() } }
type N { z, s(n: N) }
fn add(a: N, b: N) -> N { match a { z => b, s(m) => N.s(add(m, b)) } }
fn hh(a: N) -> i64 { match a { z => h(0), s(m) => hh(m) } }
";
    let law = "fn law(a: N, b: N) -> Eq(i64, hh(add(a, b)), hh(b)) { auto }";
    let uses = ["fn computed() -> Eq(i64, k(), 120) { refl(i64, 120) }", "fn same() -> Eq(i64, k(), fact(5)) { refl(i64, fact(5)) }"];
    let without = said(start, &uses);
    assert!(without["computed"].starts_with("first: E2002"), "{without:?}");
    assert_eq!(without["same"], "ok");
    let mut with = said(start, &[law, uses[0], uses[1]]);
    assert_eq!(with.remove("law").as_deref(), Some("ok"));
    assert_eq!(with, without);
    // In types, where a wrong value would let a program use a number as a truth value.
    let types = "fn down(n: i64) -> i64 where 0 <= n decreases n { if n == 0 { 7 } else { down(n - 1) } }
fn k() -> Bool { down(3) == 7 }
fn h(n: i64) -> Bool decreases n { if 0 < n { h(n - 1) } else { k() } }
type N { z, s(n: N) }
fn add(a: N, b: N) -> N { match a { z => b, s(m) => N.s(add(m, b)) } }
fn hh(a: N) -> Bool { match a { z => h(0), s(m) => hh(m) } }
fn law(a: N, b: N) -> Eq(Bool, hh(add(a, b)), hh(b)) { auto }
fn pick(b: Bool) -> Type { match b { true => i64, false => Bool } }";
    assert!(said(types, &["fn v() -> pick(k()) { 5 }"])["v"].starts_with("first: E2002"));
}

/// Each of these constants asks for the one before, and the first one goes too deep. That takes as long as one of them, and not twice as
/// long for each more.
#[test]
fn a_constant_that_goes_too_deep_is_not_computed_again_for_each_that_asks_for_it() {
    let chain = |first: &str, n: usize, claim: &str| {
        let all: String = (1..=n).map(|i| format!("fn c{i}() -> i64 {{ c{}() }}\n", i - 1)).collect();
        format!("{TREES}{first}\n{all}fn claim() -> Eq(i64, c{n}(), {claim}) {{ refl(i64, {claim}) }}")
    };
    let first = "fn c0() -> i64 { size(many(twice(twice(twice(twice(twice(t12()))))), N.z)) }";
    // The second checker puts off the numbers here, and goes through all of them at the end.
    let sums: String = (0..40).map(|i| format!("let a{} = a{i} + 1; ", i + 1)).collect();
    let second = format!(
        "type P {{ p(ctl: i64, acc: i64) }}
fn twist(a: i64) -> i64 {{ if a < 1000000000 {{ 1 }} else {{ -1000 }} }}
fn step(q: P) -> P {{ let p(c, b) = q; let a0 = twist(b) + b - 1; {sums}P.p(c + 1, a40) }}
fn run(t: T, q: P) -> P {{ match t {{ leaf => step(q), two(a, b) => run(b, run(a, q)) }} }}
fn c0() -> i64 {{ run(twice(t12()), P.p(0, 0)).acc }}"
    );
    for (what, start, claim) in [("first: E2038", first, "131072"), ("second: E2690", &*second, "327680")] {
        let begun = Instant::now();
        let one = said(&chain(start, 1, claim), &[]);
        let took = begun.elapsed();
        assert!(one["claim"].starts_with(what), "{}", one["claim"]);
        let begun = Instant::now();
        assert!(said(&chain(start, 16, claim), &[])["claim"].starts_with(what));
        assert!(begun.elapsed() < 8 * took + Duration::from_secs(4), "{:?} for 16, {took:?} for 1", begun.elapsed());
    }
}

/// The same is said of each declaration whichever of the others was checked before it, down to the step at which a checker stops.
#[test]
fn what_is_known_already_does_not_show() {
    let start = format!(
        "{TREES}
fn nn() -> N {{ many(twice(twice(twice(t12()))), N.z) }}
fn long() -> i64 {{ size(nn()) }}
fn deep(n: N) -> i64 {{ match n {{ z => long(), s(m) => deep(m) + 0 }} }}
fn t16() -> T {{ t4(t12()) }}
{}",
        (0..34).map(|i| format!("fn c{i}() -> i64 {{ cnt(t16(), {i}) }}\n")).collect::<String>()
    );
    let sum = |n: usize| (0..n).map(|i| format!("c{i}()")).collect::<Vec<_>>().join(" + ");
    let worth = |n: usize| (0..n).map(|i| 65536 + i).sum::<usize>();
    let some = format!("fn some() -> Eq(i64, {}, {}) {{ refl(i64, {}) }}", sum(20), worth(20), worth(20));
    let all = format!("fn all() -> Eq(i64, {}, {}) {{ refl(i64, {}) }}", sum(34), worth(34), worth(34));
    let uses = [
        "fn flat() -> Eq(i64, long(), 32768) { refl(i64, 32768) }",
        "fn nested() -> Eq(i64, deep(nn()), 32768) { refl(i64, 32768) }",
        "fn one() -> Eq(i64, c33(), 65569) { refl(i64, 65569) }",
        &*some,
        &*all,
    ];
    let expected = said(&start, &uses);
    let starts = |name: &str, with: &str| assert!(expected[name].starts_with(with), "{name}: {}", expected[name]);
    ["flat", "one", "some"].iter().for_each(|n| starts(n, "ok"));
    ["nested", "all"].iter().for_each(|n| starts(n, "first: E2038 gave up after "));
    // Forwards and backwards: each of them comes once before and once after each other one.
    let mut order = uses.to_vec();
    order.reverse();
    assert_eq!(said(&start, &order), expected);
}

/// `src` behind the builtins: the time that each checker takes for all of it. Both accept it.
fn times(src: &str) -> [Duration; 2] {
    let src = src.to_string();
    vow_kernel::with_big_stack(move || {
        let (mut globals, mut kernel, mut second) = (Globals::with_builtins(), Env::new(), Rechecker::new());
        let mut took = [Duration::ZERO; 2];
        for (file, src) in [common::std_sources().swap_remove(0).0, src].into_iter().enumerate() {
            let options = ParseOptions { allow_builtin: file == 0, visible: None };
            for d in parse_file(&mut globals, file as u32, &src, &options).unwrap_or_else(|e| panic!("{e:?}")) {
                let begun = Instant::now();
                let d = kernel.check_decl(&d).unwrap_or_else(|e| panic!("first: {}: {}", d.name(), e[0].message));
                took[0] += begun.elapsed();
                let begun = Instant::now();
                second.add(&d).unwrap_or_else(|e| panic!("second: {}: {}", d.name(), e[0].message));
                took[1] += begun.elapsed();
            }
        }
        took
    })
}

/// To find a variable takes about as long whether it is the innermost one or one of three thousand further out.
#[test]
fn a_function_with_many_variables() {
    let lets: String = (1..3000).map(|i| format!("let a{i} = a0 + {i}; ")).collect();
    let claims: String = (0..3)
        .map(|i| format!("fn claim{i}() -> Eq(i64, run(twice(twice(twice(twice(twice(t4(T.leaf)))))), {i}), 512) {{ refl(i64, 512) }}\n"))
        .collect();
    let [first, second] = times(&format!(
        "{TREES}fn step(a0: i64) -> i64 {{ {lets}1 + a0 - a0 }}
fn run(t: T, x: i64) -> i64 {{ match t {{ leaf => step(x), two(a, b) => run(b, x) + run(a, x) }} }}
{claims}"
    ));
    // The second one took 14 times as long as the first one when it walked from one variable to the next.
    assert!(second < 4 * first + Duration::from_secs(2), "{first:?}, {second:?}");
}

/// The arm for the last of three thousand constructors is found as soon as the one for the first, by both checkers.
#[test]
fn a_match_with_many_arms() {
    let of = |f: &dyn Fn(usize) -> String| (0..3000).map(f).collect::<Vec<_>>().join(", ");
    let (ctors, arms) = (of(&|i| format!("e{i}")), of(&|i| format!("e{i} => {i}")));
    let run = |k: usize| {
        let sum = 65536 * (k + 1);
        times(&format!(
            "{TREES}type E {{ {ctors} }}
fn val(e: E) -> i64 {{ match e {{ {arms} }} }}
fn run(t: T, e: E) -> i64 {{ match t {{ leaf => val(e) + 1, two(a, b) => run(b, e) + run(a, e) }} }}
fn claim() -> Eq(i64, run(t4(t12()), E.e{k}), {sum}) {{ refl(i64, {sum}) }}
fn again() -> Eq(i64, run(t4(t12()), E.e{k}) + 1, {sum} + 1) {{ refl(i64, {sum} + 1) }}"
        ))
    };
    let (near, far) = (run(0), run(2999));
    for (near, far) in near.into_iter().zip(far) {
        assert!(far < 2 * near + Duration::from_millis(700), "{near:?}, {far:?}");
    }
}

/// A partial call has all the arguments that it was given before, and so does each one that is made of it. That is paid.
#[test]
fn partial_calls_with_many_arguments() {
    let src = |k: usize| {
        let (params, given) = ((0..k).map(|i| format!("a{i}: i64")).collect::<Vec<_>>().join(", "), vec!["0"; k - 2].join(", "));
        format!(
            "{TREES}type F {{ one(g: i64 -> i64), two(a: F, b: F) }}
fn f({params}) -> i64 {{ a0 }}
fn all(t: T, g: i64 -> i64 -> i64) -> F {{ match t {{ leaf => F.one(g(0)), two(a, b) => F.two(all(a, g), all(b, g)) }} }}
fn first(f: F) -> i64 {{ match f {{ one(g) => g(1), two(a, b) => first(a) + first(b) }} }}
fn claim() -> Eq(i64, first(all(t4(t12()), f({given}))), 0) {{ refl(i64, 0) }}"
        )
    };
    assert_eq!(said(&src(60), &[])["claim"], "ok");
    // It took 2.9 GB.
    assert!(said(&src(3000), &[])["claim"].starts_with("first: E2038"));
}
