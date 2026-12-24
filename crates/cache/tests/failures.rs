//! Failed declarations are never cached, nor is anything that depends on one; and the
//! refusals of `Env::assume_decl`.

mod common;
use common::*;

use std::rc::Rc;

use vow_cache::CachedEnv;
use vow_core::{Decl, FnDecl, Span, Term};
use vow_kernel::codes::{E_REDECLARED, E_TERMINATION, E_UNKNOWN_GLOBAL};
use vow_kernel::Env;

const NAT: &str = "type Nat {\n  zero,\n  succ(n: Nat),\n}\n\n";
/// `bad`'s body fails but its signature is fine, so `user` (which only needs the
/// signature) checks.
const BAD: &str = "fn bad() -> Nat {\n  5\n}\n\nfn user() -> Nat {\n  Nat.succ(bad())\n}\n";
const FIXED: &str = "fn bad() -> Nat {\n  Nat.zero\n}\n\nfn user() -> Nat {\n  Nat.succ(bad())\n}\n";

#[test]
fn failures_and_their_dependents_are_not_cached_until_fixed() {
    let dir = TempDir::new("fail");
    let decls = parse(&format!("{NAT}{BAD}"));
    let mut cold = cached(dir.path());
    let rs = run(&mut cold, &decls);
    assert!(rs[0].is_ok() && rs[1].is_err() && rs[2].is_ok(), "{:?}", describe_all(&rs));
    assert_eq!(entry_count(&open(dir.path())), 1, "only `Nat` is stored");
    assert!(cold.key_for(&decls[2]).is_none(), "`user` has no key: `bad` has no semantic hash");

    let mut warm = cached(dir.path());
    let ws = run(&mut warm, &decls);
    assert_eq!(describe_all(&ws), describe_all(&rs));
    assert_eq!((warm.reused(), warm.checked()), (1, 2));
    assert!(warm.env().has_errors());

    let fixed = parse(&format!("{NAT}{FIXED}"));
    let mut env = cached(dir.path());
    assert!(run(&mut env, &fixed).iter().all(Result::is_ok));
    assert_eq!((env.reused(), env.checked()), (1, 2));
    assert_eq!(entry_count(&open(dir.path())), 3);
    let mut warm = cached(dir.path());
    assert!(run(&mut warm, &fixed).iter().all(Result::is_ok));
    assert_eq!((warm.reused(), warm.checked()), (3, 0));
    assert!(!warm.env().has_errors());
}

#[test]
fn a_redeclaration_hitting_the_cache_is_still_reported() {
    let dir = TempDir::new("redecl");
    let one = "fn f() -> i64 {\n  1\n}\n";
    let decls = parse(one);
    let mut env = cached(dir.path());
    env.check_decl(&decls[0]).expect("checks");
    // The very same declaration again has the same key and hits, but is refused.
    let r = env.check_decl(&decls[0]);
    assert_eq!(r.expect_err("redeclared")[0].code, E_REDECLARED);
    assert_eq!((env.reused(), env.checked()), (0, 2));
}

/// Elaborated declarations of `src`, checked in order.
fn elaborate(src: &str) -> Vec<Decl> {
    let mut env = Env::new();
    parse(src).iter().map(|d| env.check_decl(d).expect("checks")).collect()
}

const ADD: &str = "fn add(n: Nat, m: Nat) -> Nat {\n  match n {\n    zero => m,\n    succ(k) => Nat.succ(add(k, m)),\n  }\n}\n\nfn two() -> Nat {\n  add(Nat.succ(Nat.zero), Nat.succ(Nat.zero))\n}\n";

#[test]
fn assume_refuses_a_duplicate_name() {
    let e = elaborate(&format!("{NAT}{ADD}"));
    let mut env = Env::new();
    for d in &e {
        env.assume_decl(d).expect("assumed");
    }
    assert_eq!(env.rec_arg("add"), Some(0));
    for d in &e {
        assert_eq!(env.assume_decl(d).expect_err("duplicate").code, E_REDECLARED);
    }
    // A data type whose constructor name is taken.
    let mut env = Env::new();
    let clash = elaborate("fn Nat.zero() -> i64 {\n  0\n}\n");
    env.assume_decl(&clash[0]).expect("assumed");
    assert_eq!(env.assume_decl(&e[0]).expect_err("ctor clash").code, E_REDECLARED);
    assert!(env.global_type("Nat").is_none(), "nothing registered on refusal");
}

#[test]
fn assume_refuses_an_unknown_dependency() {
    let e = elaborate(&format!("{NAT}{ADD}"));
    let mut env = Env::new();
    env.assume_decl(&e[0]).expect("Nat");
    // `two` without `add`.
    assert_eq!(env.assume_decl(&e[2]).expect_err("unknown").code, E_UNKNOWN_GLOBAL);
    assert!(env.global_type("two").is_none());
    // `add` without `Nat`.
    let mut env = Env::new();
    assert_eq!(env.assume_decl(&e[1]).expect_err("unknown").code, E_UNKNOWN_GLOBAL);
    assert!(env.global_type("add").is_none());
}

#[test]
fn assume_refuses_a_dependency_that_failed() {
    let good = elaborate(&format!("{NAT}{FIXED}"));
    let mut env = Env::new();
    let decls = parse(&format!("{NAT}{BAD}"));
    env.check_decl(&decls[0]).expect("Nat");
    assert!(env.check_decl(&decls[1]).is_err(), "`bad` fails, registered by its signature");
    assert!(env.global_type("bad").is_some() && !env.is_checked("bad"));
    assert_eq!(env.assume_decl(&good[2]).expect_err("failed dependency").code, E_UNKNOWN_GLOBAL);
    assert!(env.global_type("user").is_none());
}

#[test]
fn assume_refuses_a_recursive_fn_that_is_not_structural() {
    let e = elaborate(&format!("{NAT}{ADD}"));
    let Decl::Fn(add) = &e[1] else { panic!("fn") };
    let v = |idx| Rc::new(Term::Var { idx, span: Span::NONE });
    let g = Rc::new(Term::Global { name: "add".into(), span: Span::NONE });
    let app = |f, a| Rc::new(Term::App { fun: f, arg: a, span: Span::NONE });
    // `add(n, m) = add(n, m)`: well typed, but not decreasing.
    let looping = Decl::Fn(FnDecl { body: app(app(g, v(1)), v(0)), ..add.clone() });
    let mut env = Env::new();
    env.assume_decl(&e[0]).expect("Nat");
    assert_eq!(env.assume_decl(&looping).expect_err("termination").code, E_TERMINATION);
    assert!(env.global_type("add").is_none(), "nothing registered on refusal");
    assert!(!env.has_errors(), "a refusal does not taint the environment");
    env.assume_decl(&e[1]).expect("the real one is fine");
}

/// After `assume_decl`, a further check sees the same environment as after `check_decl`.
#[test]
fn assumed_and_checked_environments_agree() {
    let src = format!(
        "{NAT}{ADD}fn four() -> Eq(Nat, add(two(), two()), Nat.succ(Nat.succ(two()))) {{\n  refl(Nat, Nat.succ(Nat.succ(two())))\n}}\n"
    );
    let decls = parse(&src);
    let mut checked = CachedEnv::new(None);
    let mut assumed = Env::new();
    for d in &decls {
        let e = checked.check_decl(d).expect("checks");
        assumed.assume_decl(&e).expect("assumed");
    }
    let names: Vec<_> = decls.iter().flat_map(names_of).collect();
    assert_eq!(env_report(checked.env(), &names), env_report(&assumed, &names));
}
