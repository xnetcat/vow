//! The kernel is total: evaluation and conversion have a deterministic step budget and a
//! depth limit per declaration, and running out is a rejection (`E2038`), never an abort
//! or a loop that runs for minutes.

mod common;

use common::*;
use std::time::{Duration, Instant};
use vow_kernel::Env;

/// `Nat`, `twice` and `pow2`, both by structural recursion.
fn numerals() -> Env {
    let mut env = Env::new();
    let nat = data("Nat", vec![], 0, vec![("zero", vec![]), ("succ", vec![p("n", x("Nat"))])]);
    let twice = func(
        "twice",
        vec![p("n", x("Nat"))],
        x("Nat"),
        mat(x("n"), vec![arm("zero", &[], x("Nat.zero")), arm("succ", &["m"], succ(succ(ap(x("twice"), vec![x("m")]))))])
            .ret("_", x("Nat")),
    );
    let pow2 = func(
        "pow2",
        vec![p("n", x("Nat"))],
        x("Nat"),
        mat(x("n"), vec![arm("zero", &[], succ(x("Nat.zero"))), arm("succ", &["m"], ap(x("twice"), vec![ap(x("pow2"), vec![x("m")])]))])
            .ret("_", x("Nat")),
    );
    for d in [nat, twice, pow2] {
        env.check_decl(&d).expect("prelude");
    }
    env
}

fn succ(t: N) -> N {
    ap(x("Nat.succ"), vec![t])
}

fn numeral(n: usize) -> N {
    (0..n).fold(x("Nat.zero"), |t, _| succ(t))
}

/// `fn name() -> Eq(Nat, pow2(k), rhs) { refl(Nat, pow2(k)) }`.
fn claim(name: &str, k: usize, rhs: N) -> vow_core::Decl {
    let big = ap(x("pow2"), vec![numeral(k)]);
    func(name, vec![], eq(x("Nat"), big.clone(), rhs), refl(x("Nat"), big))
}

/// The reproduction of the review finding: this overflowed the kernel's stack and
/// aborted the process. Now it is rejected, quickly, and the environment stays usable.
#[test]
fn comparing_huge_numerals_gives_up_with_a_diagnostic() {
    let mut env = numerals();
    let start = Instant::now();
    let big = ap(x("pow2"), vec![numeral(40)]);
    let e = env.check_decl(&claim("bad", 40, succ(big))).expect_err("must be rejected");
    assert_eq!(e[0].code, "E2038", "{e:?}");
    assert!(e[0].message.contains("gave up after"), "{}", e[0].message);
    assert!(e[0].notes.iter().any(|n| n.contains("`fn` without parameters")), "it says what to do: {:?}", e[0].notes);
    assert!(!env.is_checked("bad"), "a declaration that ran out is not believed");
    // Even the true statement is out of reach: running out is a rejection, not a proof.
    let big = ap(x("pow2"), vec![numeral(40)]);
    let e = env.check_decl(&claim("true_but_too_big", 40, big)).expect_err("out of budget");
    assert_eq!(e[0].code, "E2038");
    // Generous sanity bound only; the bound that matters is the step count.
    assert!(start.elapsed() < Duration::from_secs(300), "took {:?}", start.elapsed());
    // The budget is per declaration: the next one starts afresh.
    env.check_decl(&claim("small", 4, numeral(16))).expect("2^4 = 16 is checked");
}

/// A value deeper than the depth limit (a numeral of size `2^17`) is given up on by depth
/// before the stack runs out, whichever of evaluation and conversion gets there first.
#[test]
fn values_deeper_than_the_limit_are_given_up_on() {
    let mut env = numerals();
    let rhs = ap(x("twice"), vec![ap(x("pow2"), vec![numeral(16)])]);
    let e = env.check_decl(&claim("deep", 17, rhs)).expect_err("too deep");
    assert_eq!(e[0].code, "E2038", "{e:?}");
}

/// Deep but within the limit: `2^12` built two ways and compared constructor by
/// constructor is still checked.
#[test]
fn moderately_deep_conversions_are_still_checked() {
    let mut env = numerals();
    let rhs = ap(x("twice"), vec![ap(x("pow2"), vec![numeral(11)])]);
    env.check_decl(&claim("fine", 12, rhs)).expect("pow2(12) = twice(pow2(11))");
    let e = env.check_decl(&claim("off_by_one", 12, succ(ap(x("pow2"), vec![numeral(12)])))).expect_err("false");
    assert_eq!(e[0].code, "E2002", "a false claim within the budget is a plain mismatch: {e:?}");
}

/// Work that is exponential but shallow (`waste(succ(m)) = first(waste(m), waste(m))`,
/// evaluated without sharing) runs into the step budget rather than the depth limit, and
/// still in bounded time.
#[test]
fn shallow_exponential_work_runs_out_of_steps() {
    let mut env = numerals();
    let first = func("first", vec![p("a", x("Nat")), p("b", x("Nat"))], x("Nat"), x("a"));
    let waste = func(
        "waste",
        vec![p("n", x("Nat"))],
        x("Nat"),
        mat(
            x("n"),
            vec![
                arm("zero", &[], x("Nat.zero")),
                arm("succ", &["m"], ap(x("first"), vec![ap(x("waste"), vec![x("m")]), ap(x("waste"), vec![x("m")])])),
            ],
        )
        .ret("_", x("Nat")),
    );
    env.check_decl(&first).expect("first");
    env.check_decl(&waste).expect("waste");
    let start = Instant::now();
    let call = ap(x("waste"), vec![numeral(60)]);
    let d = func("slow", vec![], eq(x("Nat"), call, x("Nat.zero")), refl(x("Nat"), x("Nat.zero")));
    let e = env.check_decl(&d).expect_err("out of steps");
    assert_eq!(e[0].code, "E2038", "{e:?}");
    println!("ran out of steps after {:?}", start.elapsed());
    assert!(start.elapsed() < Duration::from_secs(300), "took {:?}", start.elapsed());
    let call = ap(x("waste"), vec![numeral(10)]);
    let d = func("fast", vec![], eq(x("Nat"), call, x("Nat.zero")), refl(x("Nat"), x("Nat.zero")));
    env.check_decl(&d).expect("2^10 steps are fine");
}

/// The worst case for the stack: a declaration nested almost as deeply as the kernel
/// allows, whose innermost check runs evaluation and conversion to the depth limit.
#[test]
fn the_depth_limit_fits_on_the_stack_under_deep_terms() {
    // On a big stack, because building and dropping the deep term recurses in the test.
    vow_kernel::with_big_stack(|| {
        let mut env = numerals();
        // `k(n, h)` with `h: pow2(n) == succ(pow2(n))`: cheap to declare (`n` is unknown),
        // expensive to call with a large literal `n`.
        let pn = ap(x("pow2"), vec![x("n")]);
        let ty = eq(x("Nat"), pn.clone(), succ(pn));
        env.check_decl(&func("k", vec![p("n", x("Nat")), gp("h", ty)], x("Nat"), x("n"))).expect("k");
        let big = ap(x("pow2"), vec![numeral(40)]);
        let mut body = ap(x("k"), vec![numeral(40), refl(x("Nat"), big)]);
        for k in 0..19_000 {
            body = let_(&format!("v{k}"), x("Nat.zero"), body);
        }
        let d = func("deep_and_big", vec![], x("Nat"), body);
        let e = env.check_decl(&d).expect_err("out of budget");
        assert_eq!(e[0].code, "E2038", "{e:?}");
    });
}
