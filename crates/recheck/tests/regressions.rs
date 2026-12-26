//! Regression tests for bugs found in the rechecker while building it, and for
//! spec/kernel mismatches it reports.

#[path = "../../kernel/tests/common/mod.rs"]
#[allow(unused_imports, clippy::duplicated_attributes)]
mod kc;

use kc::{data, func, gp, p, typ, x};
use vow_recheck::Rechecker;

/// Bug fixed: weak-head reduction recursed on a global head forever (a match whose
/// motive is a plain variable, `std.absurd`'s shape, hit the recursion limit).
#[test]
fn empty_match_with_variable_motive() {
    let mut env = vow_kernel::Env::new();
    let mut rc = Rechecker::new();
    for d in [data("Empty", vec![], 0, vec![]), func("absurd", vec![gp("A", typ()), p("e", x("Empty"))], x("A"), kc::mat(x("e"), vec![]))] {
        let e = env.check_decl(&d).expect("kernel");
        rc.add(&e).expect("rechecker");
    }
}

/// LANGUAGE.md 3.7: universe levels are at most `u32::MAX - 1`, so `Type(u32::MAX - 1)`
/// has no type and both checkers refuse it (it was a spec/kernel mismatch: the kernel
/// accepted it, giving it the type `Type(u32::MAX)`).
#[test]
fn universe_at_the_maximum_level() {
    let d = kc::axiom("top", kc::ty(u32::MAX - 1));
    let mut rc = Rechecker::new();
    let e = rc.add(&d).expect_err("rejected");
    assert_eq!(e[0].code, "E2609");
    let mut env = vow_kernel::Env::new();
    let e = env.check_decl(&d).expect_err("the kernel rejects it too");
    assert_eq!(e[0].code, "E2009");
}

/// Division by a literal in `auto` (LANGUAGE.md 8.1): the rechecker's own translation
/// of `i64.div` and `i64.rem` re-proves what the kernel proves, and refuses on its own
/// the false facts the kernel refuses (truncation is not floor; `MIN / -1` is `MIN`).
#[test]
fn division_in_auto() {
    use kc::{ap, auto, bin, eq, gp, int, le_t, lt_t, refl};
    let div = |a, d| ap(x("i64.div"), vec![a, d, refl(x("Bool"), x("Bool.false"))]);
    let rem = |a, d| ap(x("i64.rem"), vec![a, d, refl(x("Bool"), x("Bool.false"))]);
    let sub = |a, b| bin("i64.sub", a, b);
    let add = |a, b| bin("i64.add", a, b);
    vow_kernel::with_big_stack(|| {
        let mut env = kc::linear_prelude();
        let mut rc = Rechecker::new();
        for d in env.decls().into_iter().cloned().collect::<Vec<_>>() {
            // The rechecker declares the kernel's built-in types itself (E2605: already declared).
            if let Err(e) = rc.add(&d) {
                assert_eq!(e[0].code, "E2605", "prelude: {e:?}");
            }
        }
        let ps = || vec![p("lo", x("i64")), p("hi", x("i64")), gp("h0", le_t(int(0), x("lo"))), gp("h1", lt_t(x("lo"), x("hi")))];
        let mid = || add(x("lo"), div(sub(x("hi"), x("lo")), int(2)));
        let good = [
            func("mid_lo", ps(), le_t(x("lo"), mid()), auto()),
            func("mid_hi", ps(), lt_t(mid(), x("hi")), auto()),
            func("rem_ge", vec![p("a", x("i64")), gp("h", le_t(int(0), x("a")))], le_t(int(0), rem(x("a"), int(7))), auto()),
        ];
        for d in good {
            let e = env.check_decl(&d).expect("kernel");
            rc.add(&e).expect("rechecker");
        }
        let neg = || vec![p("a", x("i64")), gp("h", lt_t(x("a"), int(0)))];
        let bad = [
            func("floor", neg(), le_t(bin("i64.mul", div(x("a"), int(2)), int(2)), x("a")), auto()),
            func("min", neg(), lt_t(int(0), div(x("a"), int(-1))), auto()),
            func("wraps", vec![p("lo", x("i64")), p("hi", x("i64")), gp("h1", lt_t(x("lo"), x("hi")))], le_t(x("lo"), mid()), auto()),
            func("eq", vec![p("a", x("i64"))], eq(x("i64"), div(x("a"), int(2)), rem(x("a"), int(2))), auto()),
        ];
        for d in bad {
            assert!(env.check_decl(&d).is_err(), "kernel accepts `{}`", d.name());
            let e = rc.add(&d).expect_err("rechecker refuses it on its own");
            assert_eq!(e[0].code, "E2631", "{e:?}");
        }
    });
}

/// The bit operations (LANGUAGE.md 5.2): both checkers compute the same value of each on
/// literals, the one a bit by bit reference gives, and refuse any other; and each
/// translates them for `auto` on its own.
#[test]
fn bit_operations() {
    use kc::{auto, bin, eq, gp, int, le_t, lt_t, refl};
    let bit = |x: i64, i: u32| x >> i & 1;
    let from = |f: &dyn Fn(u32) -> i64| (0..64).fold(0i64, |acc, i| acc.wrapping_add(f(i).wrapping_mul(i64::MIN.rotate_left(1 + i))));
    let places = |k: i64| k.rem_euclid(64) as u32;
    let reference = |op: &str, a: i64, b: i64| match op {
        "and" => from(&|i| bit(a, i) * bit(b, i)),
        "or" => from(&|i| bit(a, i).max(bit(b, i))),
        "xor" => from(&|i| (bit(a, i) + bit(b, i)) % 2),
        "shl" => from(&|i| if i >= places(b) { bit(a, i - places(b)) } else { 0 }),
        "shr_u" => from(&|i| if i + places(b) < 64 { bit(a, i + places(b)) } else { 0 }),
        _ => from(&|i| bit(a, (i + places(b)).min(63))),
    };
    assert_eq!(reference("xor", -10, 12), -10 ^ 12);
    let values =
        [0, 1, -1, 2, 63, 64, 65, -64, 255, 0x1234_5678_9abc_def0, -0x1234_5678_9abc_def0, 1 << 32, i64::MIN, i64::MIN + 1, i64::MAX];
    vow_kernel::with_big_stack(move || {
        let mut env = kc::linear_prelude();
        let mut rc = Rechecker::new();
        for d in env.decls().into_iter().cloned().collect::<Vec<_>>() {
            if let Err(e) = rc.add(&d) {
                assert_eq!(e[0].code, "E2605", "prelude: {e:?}");
            }
        }
        for op in ["and", "or", "xor", "shl", "shr_u", "shr_s"] {
            for (i, a) in values.iter().enumerate() {
                for (j, b) in values.iter().enumerate() {
                    let v = reference(op, *a, *b);
                    let lit = |name: String, v: i64| {
                        func(&name, vec![], eq(x("i64"), bin(&format!("i64.{op}"), int(*a), int(*b)), int(v)), refl(x("i64"), int(v)))
                    };
                    let e = env.check_decl(&lit(format!("{op}_{i}_{j}"), v)).unwrap_or_else(|e| panic!("kernel: {op}({a}, {b}): {e:?}"));
                    rc.add(&e).unwrap_or_else(|e| panic!("rechecker: {op}({a}, {b}): {e:?}"));
                    let wrong = lit(format!("not_{op}_{i}_{j}"), v ^ (1 << (i + j)));
                    assert!(env.check_decl(&wrong).is_err() && rc.add(&wrong).is_err(), "{op}({a}, {b})");
                }
            }
        }
        let ps = || vec![p("a", x("i64")), p("b", x("i64"))];
        let op = |f: &str, a, b| bin(&format!("i64.{f}"), a, b);
        let i64_eq = |a, b| eq(x("i64"), a, b);
        for d in [
            func("mask", ps(), lt_t(op("and", x("a"), int(255)), int(256)), auto()),
            func("top", ps(), lt_t(op("shr_u", x("a"), int(56)), int(256)), auto()),
            func("shl", ps(), i64_eq(op("shl", x("a"), int(4)), bin("i64.mul", x("a"), int(16))), auto()),
            func(
                "split",
                ps(),
                i64_eq(bin("i64.add", op("shl", op("shr_s", x("a"), int(4)), int(4)), op("and", x("a"), int(15))), x("a")),
                auto(),
            ),
            func("or", ps(), i64_eq(op("or", x("a"), x("a")), x("a")), auto()),
            func("xor", ps(), i64_eq(op("xor", x("a"), x("a")), int(0)), auto()),
            func("le", vec![p("a", x("i64")), gp("h", le_t(int(0), x("a")))], le_t(op("shr_u", x("a"), int(3)), x("a")), auto()),
        ] {
            let e = env.check_decl(&d).expect("kernel");
            rc.add(&e).expect("rechecker");
        }
        for d in [
            func("tight", ps(), lt_t(op("and", x("a"), int(255)), int(255)), auto()),
            func("or_low", ps(), le_t(int(0), op("or", x("a"), int(255))), auto()),
            func("sign", ps(), le_t(int(0), op("shr_s", x("a"), int(56))), auto()),
            func("count", ps(), le_t(int(0), op("shr_u", x("a"), int(64))), auto()),
            func("wraps", vec![p("a", x("i64")), gp("h", le_t(int(0), x("a")))], le_t(int(0), op("shl", x("a"), int(1))), auto()),
            func("order", ps(), i64_eq(op("shr_u", x("a"), x("b")), op("shr_u", x("b"), x("a"))), auto()),
            func("kinds", ps(), i64_eq(op("shr_u", x("a"), int(1)), op("shr_s", x("a"), int(1))), auto()),
        ] {
            assert!(env.check_decl(&d).is_err(), "kernel accepts `{}`", d.name());
            let e = rc.add(&d).expect_err("rechecker refuses it on its own");
            assert_eq!(e[0].code, "E2631", "{e:?}");
        }
    });
}

/// `i64.ctz` is computed on literals, in each checker in its own way, and on nothing else. The two laws
/// about it in `std/builtins.vow` hold for these numbers by computation.
#[test]
fn zeros_below_the_lowest_bit_are_what_both_compute() {
    use kc::{ap, auto, bin, eq, func, int, le_t, p, refl, x};
    let ctz = |a| ap(x("i64.ctz"), vec![a]);
    let mut values = vec![0, -1, 12, -12, 0x1234_5678_9abc_def0, i64::MAX, i64::MIN + 1];
    values.extend((0..64).flat_map(|k| [1i64 << k, -1i64 << k, 5i64 << k]));
    vow_kernel::with_big_stack(move || {
        let mut env = kc::linear_prelude();
        let mut rc = Rechecker::new();
        for d in env.decls().into_iter().cloned().collect::<Vec<_>>() {
            if let Err(e) = rc.add(&d) {
                assert_eq!(e[0].code, "E2605", "prelude: {e:?}");
            }
        }
        for (i, &a) in values.iter().enumerate() {
            let mut zeros = 0;
            while zeros < 64 && (a >> zeros) & 1 == 0 {
                zeros += 1;
            }
            let is = |name: &str, of, v: i64| func(&format!("{name}_{i}"), vec![], eq(x("i64"), of, int(v)), refl(x("i64"), int(v)));
            let mut right = vec![is("ctz", ctz(int(a)), zeros)];
            if a != 0 {
                right.push(is("bit", bin("i64.shl", int(1), ctz(int(a))), 1 << zeros));
                right.push(is("lowest", bin("i64.and", int(a), bin("i64.sub", int(0), int(a))), 1 << zeros));
            }
            for d in right {
                let e = env.check_decl(&d).unwrap_or_else(|e| panic!("kernel: {a}: {e:?}"));
                rc.add(&e).unwrap_or_else(|e| panic!("rechecker: {a}: {e:?}"));
            }
            for v in [zeros + 1, zeros - 1, zeros ^ 64, -1] {
                let wrong = is(&format!("not_{}", v + 1), ctz(int(a)), v);
                assert!(env.check_decl(&wrong).is_err() && rc.add(&wrong).is_err(), "{a}: {v}");
            }
        }
        let i64_eq = |a, b| eq(x("i64"), a, b);
        let ps = || vec![p("a", x("i64")), p("b", x("i64"))];
        let same = func("same", ps(), i64_eq(ctz(x("a")), ctz(x("a"))), refl(x("i64"), ctz(x("a"))));
        rc.add(&env.check_decl(&same).expect("kernel")).expect("rechecker");
        for d in [
            func("other", ps(), i64_eq(ctz(x("a")), ctz(x("b"))), auto()),
            func("odd", ps(), i64_eq(ctz(x("a")), int(0)), auto()),
            func("less", ps(), le_t(ctz(x("a")), int(63)), auto()),
            func("unfold", ps(), i64_eq(ctz(x("a")), int(64)), refl(x("i64"), int(64))),
        ] {
            assert!(env.check_decl(&d).is_err() && rc.add(&d).is_err(), "`{}` is accepted", d.name());
        }
    });
}

/// Whether a sum, a difference and a product fit is computed on literals, in each checker in its own way; `*_exact` wants that
/// as a proof and `*_or_stop` does not, and both are the operation that wraps around.
#[test]
fn what_fits_is_what_both_compute() {
    use kc::{ap, auto, bin, eq, func, gp, int, p, refl, x};
    const ENDS: [i64; 11] = [i64::MIN, i64::MIN + 1, -(1 << 32), -3037000500, -1, 0, 1, 3037000499, 1 << 31, i64::MAX - 1, i64::MAX];
    type Exact = fn(i64, i64) -> Option<i64>;
    type Wraps = fn(i64, i64) -> i64;
    let ops: [(&str, Exact, Wraps); 3] = [
        ("add", i64::checked_add, i64::wrapping_add),
        ("sub", i64::checked_sub, i64::wrapping_sub),
        ("mul", i64::checked_mul, i64::wrapping_mul),
    ];
    vow_kernel::with_big_stack(move || {
        let mut env = vow_kernel::Env::new();
        let mut rc = Rechecker::new();
        let truth = |b: bool| x(if b { "Bool.true" } else { "Bool.false" });
        let mut number = 0;
        // The kernel's own result goes to the second checker, and so does what the kernel refuses.
        let mut both = |d: &dyn Fn(&str) -> vow_core::Decl, right: bool, what: &str| {
            number += 1;
            let d = d(&format!("f{number}"));
            match env.check_decl(&d) {
                Ok(e) => {
                    assert!(right, "the kernel accepts {what}");
                    rc.add(&e).unwrap_or_else(|e| panic!("rechecker: {what}: {e:?}"));
                }
                Err(e) => {
                    assert!(!right, "kernel: {what}: {e:?}");
                    assert!(rc.add(&d).is_err(), "the second checker accepts {what}");
                }
            }
        };
        let yes = || refl(x("Bool"), truth(true));
        for (op, checked, wrapping) in ops {
            let name = |k: &str| format!("i64.{op}{k}");
            for a in ENDS {
                for b in ENDS {
                    let fits = checked(a, b).is_some();
                    let what = |k: &str| format!("{op}{k}({a}, {b})");
                    for r in [true, false] {
                        let is = bin(&name("_fits"), int(a), int(b));
                        both(
                            &|n| func(n, vec![], eq(x("Bool"), is.clone(), truth(r)), refl(x("Bool"), truth(r))),
                            r == fits,
                            &what("_fits"),
                        );
                    }
                    let v = wrapping(a, b);
                    let is = |l: &kc::N, v: i64, n: &str| func(n, vec![], eq(x("i64"), l.clone(), int(v)), refl(x("i64"), int(v)));
                    let exact = ap(x(&name("_exact")), vec![int(a), int(b), yes()]);
                    both(&|n| is(&exact, v, n), fits, &what("_exact"));
                    let stops = bin(&name("_or_stop"), int(a), int(b));
                    both(&|n| is(&stops, v, n), true, &what("_or_stop"));
                    both(&|n| is(&stops, v ^ 1, n), false, "another number");
                }
            }
            // Of unknown numbers: only with a proof, and only with one of the same operation on the same numbers in this order.
            let ps = || vec![p("a", x("i64")), p("b", x("i64"))];
            let sum = |proof| ap(x(&name("_exact")), vec![x("a"), x("b"), proof]);
            let fits = |k: &str, a: &str, b: &str| eq(x("Bool"), bin(k, x(a), x(b)), truth(true));
            let given = |h| [ps(), vec![gp("h", h)]].concat();
            both(&|n| func(n, ps(), x("i64"), sum(yes())), false, "a proof by computing");
            both(&|n| func(n, ps(), x("i64"), sum(auto())), false, "`auto` without a bound");
            both(&|n| func(n, given(fits(&name("_fits"), "a", "b")), x("i64"), sum(x("h"))), true, "the proof given");
            both(&|n| func(n, given(fits(&name("_fits"), "a", "a")), x("i64"), sum(x("h"))), false, "the proof of another");
            let next = if op == "add" { "i64.mul_fits" } else { "i64.add_fits" };
            both(&|n| func(n, given(fits(next, "a", "b")), x("i64"), sum(x("h"))), false, "the proof of another operation");
            let refused = eq(x("Bool"), bin(&name("_fits"), x("a"), x("b")), truth(false));
            both(&|n| func(n, given(refused.clone()), x("i64"), sum(auto())), false, "a proof of the opposite");
            // `a - b` does not fit where `b - a` does for one pair of numbers.
            both(&|n| func(n, given(fits(&name("_fits"), "b", "a")), x("i64"), sum(auto())), op != "sub", "the other order");
            // Without its proof it is a function that still wants one.
            both(&|n| func(n, ps(), x("i64"), bin(&name("_exact"), x("a"), x("b"))), false, "no proof");
        }
    });
}
