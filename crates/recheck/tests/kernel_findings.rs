//! Reproductions of kernel defects found while building and fuzzing the rechecker, kept
//! as regression tests once fixed.

#[path = "../../kernel/tests/common/mod.rs"]
#[allow(unused_imports, clippy::duplicated_attributes)]
mod kc;

use kc::{ap, data, eq, func, p, x};

/// FIXED KERNEL BUG (totality, not soundness): conversion recursed once per constructor
/// with no depth limit, so comparing two large numerals that are built lazily overflowed
/// the kernel's 1 GiB stack and aborted the whole process (SIGABRT) instead of returning
/// a diagnostic. The kernel now has a step budget and a depth limit and answers `E2038`. Input: `twice`/`pow2` by structural recursion on `Nat`, then
/// `fn bad() -> Eq(Nat, pow2(40), Nat.succ(pow2(40))) { refl(Nat, pow2(40)) }`.
/// The rechecker answers `E2691` (gave up) within its fuel (see tests/totality.rs).
/// Expected: a diagnostic (rejection) in bounded time. Observed before the fix: "thread
/// '<unknown>' has overflowed its stack / fatal runtime error: stack overflow, aborting".
#[test]
fn kernel_conversion_stack_overflow_on_large_numerals() {
    let mut env = vow_kernel::Env::new();
    let nat = data("Nat", vec![], 0, vec![("zero", vec![]), ("succ", vec![p("n", x("Nat"))])]);
    let succ = |t| ap(x("Nat.succ"), vec![t]);
    let twice = func(
        "twice",
        vec![p("n", x("Nat"))],
        x("Nat"),
        kc::mat(x("n"), vec![kc::arm("zero", &[], x("Nat.zero")), kc::arm("succ", &["m"], succ(succ(ap(x("twice"), vec![x("m")]))))])
            .ret("_", x("Nat")),
    );
    let pow2 = func(
        "pow2",
        vec![p("n", x("Nat"))],
        x("Nat"),
        kc::mat(
            x("n"),
            vec![kc::arm("zero", &[], succ(x("Nat.zero"))), kc::arm("succ", &["m"], ap(x("twice"), vec![ap(x("pow2"), vec![x("m")])]))],
        )
        .ret("_", x("Nat")),
    );
    for d in [nat, twice, pow2] {
        env.check_decl(&d).expect("prelude");
    }
    let forty = (0..40).fold(x("Nat.zero"), |t, _| succ(t));
    let big = ap(x("pow2"), vec![forty]);
    let d = func("bad", vec![], eq(x("Nat"), big.clone(), succ(big.clone())), kc::refl(x("Nat"), big));
    let e = env.check_decl(&d).expect_err("must be rejected with a diagnostic");
    assert_eq!(e[0].code, "E2038", "{e:?}");
    let mut rc = vow_recheck::Rechecker::new();
    assert!(rc.add(&d).is_err(), "the rechecker gives up too");
}
