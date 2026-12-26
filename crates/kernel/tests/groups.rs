//! Groups of procs that call each other (docs/LANGUAGE.md 5.9): what the kernel accepts, and that nothing
//! of a group is there for ghost code, for the signatures, or after a member failed.

mod common;
use common::*;

use vow_core::Decl;
use vow_kernel::{decl_hash, deps, Env};

/// `proc name(n: i64) -> i64 { if n == 0 { 0 } else { callee(n - 1) } }`.
fn step(name: &str, callee: &str) -> Decl {
    proc_(name, vec![p("n", x("i64"))], x("i64"), count(callee))
}

fn count(callee: &str) -> N {
    mat(
        bin("i64.eq", x("n"), int(0)),
        vec![arm("true", &[], int(0)), arm("false", &[], ap(x(callee), vec![bin("i64.sub", x("n"), int(1))]))],
    )
}

fn even_odd() -> Decl {
    rec_(vec![step("even", "odd"), step("odd", "even")])
}

/// No name of `d` is known as something checked.
fn nothing_left(env: &Env, d: &Decl) {
    for n in d.names() {
        assert!(!env.is_checked(n), "`{n}` counts as checked");
        assert!(env.decl(n).is_none(), "`{n}` has a declaration");
    }
}

#[test]
fn members_call_each_other_in_any_order() {
    let mut env = linear_prelude();
    let e = ok(&mut env, even_odd());
    assert_eq!(e.names().map(|n| n.to_string()).collect::<Vec<_>>(), ["even", "odd"]);
    for n in ["even", "odd"] {
        assert!(env.is_checked(n));
        // Each is found as a proc of its own.
        assert!(matches!(env.decl(n), Some(Decl::Fn(f)) if &*f.name == n));
    }
    // Later procs call both, and a group of one is a proc.
    ok(&mut env, proc_("main", vec![], x("i64"), let_("a", ap(x("even"), vec![int(3)]), ap(x("odd"), vec![x("a")]))));
    ok(&mut env, rec_(vec![step("one", "one")]));
    ok(&mut env, rec_(vec![step("a", "c"), step("b", "a"), step("c", "b")]));
    assert!(!env.has_errors());
}

#[test]
fn a_fn_without_a_measure_is_no_member() {
    // Two total functions that call each other without an end would prove anything.
    let mut env = prelude();
    let bad = |n: &str, m: &str| func(n, vec![], x("Empty"), ap(x(m), vec![]));
    let g = rec_(vec![bad("f", "g"), bad("g", "f")]);
    rejects(&mut env, g.clone(), "E2540");
    nothing_left(&env, &g);
    // One among procs, first or last, called or not.
    let g = rec_(vec![step("p1", "p1"), bad("f", "f")]);
    rejects(&mut env, g.clone(), "E2540");
    nothing_left(&env, &g);
    let g = rec_(vec![func("one", vec![], x("i64"), int(1)), step("p1", "p1")]);
    rejects(&mut env, g.clone(), "E2540");
    nothing_left(&env, &g);
}

#[test]
fn a_measure_of_one_member_says_nothing_about_the_others() {
    let mut env = prelude();
    let mut g = even_odd();
    if let Decl::Rec(r) = &mut g {
        r.rest[0].decreases = Some(int(0).closed());
    }
    let checked = ok(&mut env, g.clone());
    assert!(checked.fns().all(|f| f.ends == vow_core::Ends::Unsaid), "{checked:?}");
    // With one in both the calls are looked at.
    let mut env = prelude();
    if let Decl::Rec(r) = &mut g {
        r.first.decreases = Some(int(0).closed());
    }
    rejects(&mut env, g.clone(), "E2037");
    nothing_left(&env, &g);
}

/// `fn name(n: i64) -> i64 decreases measure { callee(n) }`, or `{ 0 }` with no callee. The measures are numbers, because there is no
/// solver without the library; `crates/recheck/tests/groups.rs` has those that need one.
fn down(name: &str, measure: i64, callee: &str) -> Decl {
    let body = if callee.is_empty() { int(0) } else { ap(x(callee), vec![x("n")]) };
    func_dec(name, vec![p("n", x("i64"))], x("i64"), int(measure), body)
}

/// Every member of a group of `fn`s has a lemma, and none is left of a group that fails.
#[test]
fn total_members_have_lemmas() {
    let mut env = linear_prelude();
    let e = ok(&mut env, rec_(vec![down("f", 1, "g"), down("g", 0, "")]));
    for n in ["f", "g"] {
        assert!(env.is_checked(n) && env.is_derived(&format!("{n}.unfold")));
        ok(&mut env, func(&format!("use_{n}"), vec![], x("i64"), ap(x(n), vec![int(3)])));
    }
    let same = eq(x("i64"), ap(x("g"), vec![int(0)]), int(0));
    ok(&mut env, func("zero", vec![], same.clone(), ap(x("g.unfold"), vec![int(0)])));
    // The cached path declares the same.
    let mut warm = linear_prelude();
    warm.assume_decl(&e).expect("assumed");
    // How deep they go together is known of both, and the same.
    for n in ["f", "g"] {
        assert_eq!(env.depth(n), warm.depth(n), "{n}, checked and from the cache");
        assert!(env.depth(n).all.is_some(), "{n}");
    }
    // What calls no member back needs no smaller measure, and says nothing about how deep the others go.
    let mut env2 = linear_prelude();
    ok(&mut env2, rec_(vec![down("f", 0, "g"), down("g", 7, "h"), down("h", 7, "")]));
    assert!(["f", "g", "h"].iter().all(|n| env2.depth(n).all.is_some()));
    assert!(warm.is_checked("g") && warm.is_derived("g.unfold"));
    ok(&mut warm, func("zero", vec![], same, ap(x("g.unfold"), vec![int(0)])));

    let fails = [
        // A member that is wrong, one that does not decrease, and names that lemmas have.
        rec_(vec![down("a", 1, "b"), func_dec("b", vec![p("n", x("i64"))], x("i64"), int(0), x("true"))]),
        rec_(vec![down("a", 1, "b"), down("b", 0, "a")]),
        rec_(vec![down("a", 1, "b"), down("b", 1, "a")]),
        rec_(vec![down("a", 0, "b"), down("b", -1, "a")]),
        rec_(vec![down("a", 2, "b"), down("b", 1, "c"), down("c", 0, "a")]),
        rec_(vec![down("a", 2, "a"), down("b", 1, "a")]),
        rec_(vec![down("a", 1, "b"), down("b", 0, ""), down("a.unfold", 1, "b")]),
        rec_(vec![down("a.unfold", 1, "b"), down("b", 0, ""), down("a", 1, "b")]),
        rec_(vec![
            func_dec("a", vec![], x("Empty"), int(0), ap(x("b"), vec![])),
            func_dec("b", vec![], x("Empty"), int(0), ap(x("a"), vec![])),
        ]),
    ];
    for (i, g) in fails.into_iter().enumerate() {
        let mut env = linear_prelude();
        assert!(env.check_decl(&g).is_err(), "group {i}");
        nothing_left(&env, &g);
        for n in g.names() {
            assert!(!env.is_derived(&format!("{n}.unfold")), "group {i}: {n}");
        }
    }
}

#[test]
fn names_are_new_and_distinct() {
    let mut env = prelude();
    rejects(&mut env, rec_(vec![step("a", "a"), step("a", "a")]), "E2005");
    rejects(&mut env, rec_(vec![step("a", "a"), step("add", "a")]), "E2005");
    rejects(&mut env, rec_(vec![step("i64.add", "a"), step("a", "a")]), "E2005");
    // The declaration in the way is untouched.
    assert!(matches!(env.decl("add"), Some(Decl::Fn(f)) if f.params.len() == 2));
}

/// A signature that could mention a member would let a type depend on a proc.
#[test]
fn signatures_mention_no_member() {
    let t = |n: &str, ret: N| proc_(n, vec![], ret, int(0));
    for (a, b) in [
        // An earlier one, a later one, itself.
        (t("a", x("i64")), t("b", eq(x("i64"), ap(x("a"), vec![]), int(0)))),
        (t("a", eq(x("i64"), ap(x("b"), vec![]), int(0))), t("b", x("i64"))),
        (t("a", eq(x("i64"), ap(x("a"), vec![]), int(0))), t("b", x("i64"))),
        // In a parameter, and in a ghost one.
        (t("a", x("i64")), proc_("b", vec![p("h", eq(x("i64"), ap(x("a"), vec![]), int(0)))], x("i64"), int(0))),
        (t("a", x("i64")), proc_("b", vec![gp("h", eq(x("i64"), ap(x("a"), vec![]), int(0)))], x("i64"), int(0))),
    ] {
        let mut env = prelude();
        let g = rec_(vec![a, b]);
        rejects(&mut env, g.clone(), "E2004");
        nothing_left(&env, &g);
    }
}

/// Ghost code, types and `fn`s cannot call a member, from inside the group or outside.
#[test]
fn members_are_no_proofs() {
    let mut env = prelude();
    let cheat = |n: &str, m: &str| proc_(n, vec![], x("Empty"), ap(x(m), vec![]));
    // Two procs that never return may claim to return a proof of anything ..
    ok(&mut env, rec_(vec![cheat("a", "b"), cheat("b", "a")]));
    // .. which nothing total can use.
    rejects(&mut env, func("f", vec![], x("Empty"), ap(x("a"), vec![])), "E2014");
    rejects(&mut env, proc_("g", vec![], x("i64"), glet("h", ap(x("a"), vec![]), int(0))), "E2013");
    rejects(&mut env, proc_("t", vec![], eq(x("Empty"), ap(x("a"), vec![]), ap(x("a"), vec![])), int(0)), "E2013");
    rejects(&mut env, func("u", vec![], typ(), let_("h", ap(x("b"), vec![]), x("i64"))), "E2014");
    // Inside: of a member before, a member after, itself.
    for m in ["c", "d"] {
        let g = rec_(vec![
            proc_("c", vec![], x("i64"), glet("h", ap(x(m), vec![]), int(0))),
            proc_("d", vec![], x("i64"), glet("h", ap(x(m), vec![]), int(0))),
        ]);
        let mut env = prelude();
        rejects(&mut env, g.clone(), "E2013");
        nothing_left(&env, &g);
    }
    // In a lambda, which is total and may be called by ghost code.
    let g = rec_(vec![
        proc_("e", vec![], x("i64"), let_("k", lam("n", x("i64"), ap(x("f1"), vec![])), int(0))),
        proc_("f1", vec![], x("i64"), ap(x("e"), vec![])),
    ]);
    rejects(&mut env, g, "E2015");
}

/// A call of a member does not compute in a type, so nothing is known about its result.
#[test]
fn calls_of_members_do_not_unfold() {
    let mut env = prelude();
    let g = rec_(vec![
        proc_("seven", vec![], x("i64"), int(7)),
        proc_("user", vec![], eq(x("i64"), int(7), int(7)), let_("n", ap(x("seven"), vec![]), refl(x("i64"), x("n")))),
    ]);
    rejects(&mut env, g, "E2002");
}

#[test]
fn a_failed_member_takes_the_group_with_it() {
    let bad = |n: &str, m: &str| proc_(n, vec![], x("Bool"), ap(x(m), vec![int(3)]));
    for g in [
        rec_(vec![bad("a", "b"), step("b", "b")]),
        rec_(vec![step("b", "b"), bad("a", "b")]),
        rec_(vec![step("b", "c"), bad("a", "b"), step("c", "b")]),
    ] {
        let mut env = prelude();
        rejects(&mut env, g.clone(), "E2002");
        nothing_left(&env, &g);
        assert!(env.has_errors());
        // What uses one afterwards is checked against its signature, and is not believed either.
        let user = proc_("user", vec![], x("i64"), ap(x("b"), vec![int(1)]));
        if env.check_decl(&user).is_ok() {
            assert!(env.has_errors());
        }
    }
    // Each member is reported once, all of them in one run.
    let mut env = prelude();
    let ds = rejects(&mut env, rec_(vec![bad("a", "b"), step("b", "b"), bad("c", "b")]), "E2002");
    assert_eq!(codes(&ds), ["E2002", "E2002"]);
}

/// The ownership checker sees every member, with the signatures of the others.
#[test]
fn ownership_is_checked_in_every_member() {
    let s = || p("s", x("Str"));
    let drop = |n: &str| ap(x("Str.drop"), vec![x(n)]);
    let fine = |n: &str, m: &str| proc_(n, vec![s()], x("Unit"), ap(x(m), vec![x("s")]));
    let twice = |n: &str, m: &str| proc_(n, vec![s()], x("Unit"), let_("u", ap(x(m), vec![x("s")]), drop("s")));
    let leak = |n: &str| proc_(n, vec![s()], x("i64"), int(0));
    let borrow = |n: &str, m: &str| proc_(n, vec![rp("s", x("Str"))], x("Unit"), ap(x(m), vec![x("s")]));
    let mut env = linear_prelude();
    ok(&mut env, rec_(vec![fine("a", "b"), fine("b", "a")]));
    // `s` is used after a member took it, before and after that member in the group.
    rejects(&mut env, rec_(vec![twice("c", "d"), fine("d", "c")]), "E2502");
    rejects(&mut env, rec_(vec![fine("e", "f"), twice("f", "e")]), "E2502");
    // It is never used.
    rejects(&mut env, rec_(vec![fine("g", "g"), leak("h")]), "E2503");
    // A borrowed one is given away to a member.
    let ds = errs(&mut env, rec_(vec![borrow("i", "j"), fine("j", "j")]));
    assert!(ds.iter().all(|d| d.code.starts_with("E25")), "{ds:?}");
    // Lent to a member, it is still there.
    ok(&mut env, rec_(vec![borrow("k", "l"), borrow("l", "k")]));
    ok(
        &mut env,
        rec_(vec![
            proc_("m", vec![rp("s", x("Str"))], x("Unit"), ap(x("n"), vec![ap(x("Str.clone"), vec![x("s")])])),
            proc_("n", vec![s()], x("Unit"), let_("u", ap(x("m"), vec![x("s")]), drop("s"))),
        ]),
    );
}

/// Every member has the steps of a declaration of its own, and one that runs out fails.
#[test]
fn members_have_budgets_of_their_own() {
    let mut env = prelude();
    ok(&mut env, func("twice", vec![p("n", x("Nat"))], x("Nat"), ap(x("add"), vec![x("n"), x("n")])));
    ok(
        &mut env,
        func(
            "pow2",
            vec![p("n", x("Nat"))],
            x("Nat"),
            mat(x("n"), vec![arm("zero", &[], num(1)), arm("succ", &["k"], ap(x("twice"), vec![ap(x("pow2"), vec![x("k")])]))]),
        ),
    );
    // `2^k` computed in two ways, which costs steps.
    let work = |n: &str, k: u32| {
        let big = ap(x("pow2"), vec![num(k)]);
        let same = ap(x("twice"), vec![ap(x("pow2"), vec![num(k - 1)])]);
        proc_(n, vec![], eq(x("Nat"), big.clone(), same), refl(x("Nat"), big))
    };
    let names: Vec<String> = (0..6).map(|i| format!("w{i}")).collect();
    ok(&mut env, rec_(names.iter().map(|n| work(n, 12)).collect()));
    let g = rec_(vec![work("small", 4), work("huge", 40)]);
    rejects(&mut env, g.clone(), "E2038");
    nothing_left(&env, &g);
}

/// The cached path accepts what the full check produced, and refuses what a corrupted cache could hold.
#[test]
fn an_assumed_group_is_the_checked_one() {
    let mut env = linear_prelude();
    let e = ok(&mut env, even_odd());
    let mut warm = linear_prelude();
    warm.assume_decl(&e).expect("assumed");
    for n in ["even", "odd"] {
        assert_eq!(warm.is_checked(n), env.is_checked(n));
        assert_eq!(format!("{:?}", warm.decl(n)), format!("{:?}", env.decl(n)));
    }
    let main = proc_("main", vec![], x("i64"), ap(x("odd"), vec![int(1)]));
    assert_eq!(format!("{:?}", ok(&mut warm, main.clone())), format!("{:?}", ok(&mut env, main)));

    let refused = |g: Decl| {
        let mut env = prelude();
        assert!(env.assume_decl(&g).is_err(), "assumed: {g:?}");
        for n in g.names().filter(|n| &***n != "add") {
            assert!(!env.is_checked(n), "`{n}` counts as checked");
        }
    };
    refused(rec_(vec![func("f", vec![], x("i64"), int(1)), step("g", "g")]));
    refused(rec_(vec![step("g", "g"), func("f", vec![], x("i64"), int(1))]));
    refused(rec_(vec![step("g", "g"), step("g", "g")]));
    refused(rec_(vec![step("g", "g"), down("h", 0, "")]));
    refused(rec_(vec![down("h", 0, ""), func("f", vec![], x("i64"), int(1))]));
    refused(rec_(vec![down("h", 0, ""), down("h.unfold", 0, "")]));
    refused(rec_(vec![down("h.unfold", 0, ""), down("h", 0, "")]));
    refused(rec_(vec![step("g", "g"), step("add", "g")]));
    refused(rec_(vec![step("g", "nowhere"), step("h", "g")]));
    refused(rec_(vec![step("g", "g"), proc_("h", vec![], eq(x("i64"), ap(x("g"), vec![int(1)]), int(0)), int(0))]));
}

/// The hash of a group covers every member, and its dependencies are those outside of it.
#[test]
fn the_hash_covers_every_member() {
    let mut env = linear_prelude();
    let hash = |d: &Decl| decl_hash(d, &|_| Some([0; 32]));
    let h = hash(&ok(&mut env, even_odd()));
    let changed = [
        rec_(vec![step("even", "even"), step("odd", "even")]),
        rec_(vec![step("even", "odd"), step("odd", "odd")]),
        rec_(vec![step("odd", "even"), step("even", "odd")]),
        rec_(vec![step("even", "odd")]),
        rec_(vec![step("even", "odd"), step("odd", "even"), step("more", "odd")]),
        step("even", "even"),
    ];
    for (i, d) in changed.iter().enumerate() {
        assert_ne!(hash(d), h, "change {i}");
    }
    // A group of one is not the proc alone.
    assert_ne!(hash(&rec_(vec![step("a", "a")])), hash(&step("a", "a")));
    let of: Vec<String> = deps(&even_odd()).iter().map(|n| n.to_string()).collect();
    assert!(!of.iter().any(|n| n == "even" || n == "odd"), "{of:?}");
    assert!(of.iter().any(|n| n == "i64.sub"), "{of:?}");
}

/// The measures of a group bound the calls in it, and not the loops of a member: `b` goes round for ever, and says nothing about it.
#[test]
fn a_member_with_a_measure_has_to_say_that_it_ends() {
    use vow_core::Ends;
    let group = |a: Ends, b: Ends| {
        let mut g = rec_(vec![
            proc_("a", vec![], x("i64"), ap(x("b"), vec![])),
            proc_("b", vec![], x("i64"), loop_(vec![], x("i64"), cont(vec![]))),
        ]);
        if let Decl::Rec(r) = &mut g {
            (r.first.ends, r.first.decreases) = (a, Some(int(1).closed()));
            (r.rest[0].ends, r.rest[0].decreases) = (b, Some(int(0).closed()));
        }
        g
    };
    rejects(&mut prelude(), group(Ends::Always, Ends::Unsaid), "E2702");
    rejects(&mut prelude(), group(Ends::Forever, Ends::Unsaid), "E2702");
    rejects(&mut prelude(), group(Ends::Always, Ends::Always), "E2702");
    let mut env = prelude();
    let checked = ok(&mut env, group(Ends::Unsaid, Ends::Unsaid));
    assert!(checked.fns().all(|f| f.ends == Ends::Unsaid), "{checked:?}");
    // The reason is known later, too, when each member is a proc of its own.
    assert!(env.endless("a").iter().any(|e| e.what.contains("calls `b`")), "{:?}", env.endless("a"));
}
