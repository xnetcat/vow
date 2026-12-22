//! The cache with the second checker on: reuse leaves the second checker in the state
//! checking would, entries verified by the kernel alone (or by another version of the
//! second checker) are never reused as verified by both, and a declaration the second
//! checker rejects is an error that nothing is stored for.

mod common;
use common::*;

use vow_cache::{CachedEnv, SecondChecker};
use vow_core::{Decl, Diag};
use vow_recheck::Rechecker;

/// Data, structural recursion, a `decreases` function with its derived lemma, a proof
/// using both, an axiom and a proc.
const PROGRAM: &str = "\
type Nat {
  zero,
  succ(n: Nat),
}

fn add(n: Nat, m: Nat) -> Nat {
  match n {
    zero => m,
    succ(k) => Nat.succ(add(k, m)),
  }
}

fn three() -> Nat {
  Nat.succ(Nat.succ(Nat.succ(Nat.zero)))
}

fn countdown(n: i64) -> i64 decreases n {
  if n <= 0 with h {
    0
  } else {
    countdown(n - 1) + 1
  }
}

fn countdown_zero() -> Eq(i64, countdown(0), 0) {
  countdown.unfold(0)
}

axiom assumed: (n: i64) -> Eq(Bool, n <= (n + 0), true);

proc main() -> i64 {
  io.print_i64(countdown(3));
  0
}
";

/// Declarations that depend on everything above: each needs the constructors, the
/// structural unfolding of `add`, the derived lemma and the axiom to be registered.
const EXTRA: &str = "\
fn everything() -> Eq(Nat, add(Nat.zero, three()), three()) {
  refl(Nat, three())
}

fn lemma_again() -> Eq(i64, countdown(0), 0) {
  countdown.unfold(0)
}

fn uses_axiom() -> Eq(Bool, 5 <= (5 + 0), true) {
  assumed(5)
}

fn all_of_them(x: Nat) -> Eq(i64, countdown(0), 0) {
  match add(Nat.succ(Nat.zero), x) {
    zero => countdown_zero(),
    succ(k) => lemma_again(),
  }
}
";

/// Must be rejected: a `decreases` function never unfolds, whether checked or assumed.
const NEVER_UNFOLDS: &str = "fn bad() -> Eq(i64, countdown(0), 0) {\n  refl(i64, 0)\n}\n";

fn codes(r: &Result<(), Vec<Diag>>) -> Vec<&'static str> {
    match r {
        Ok(()) => Vec::new(),
        Err(ds) => ds.iter().map(|d| d.code).collect(),
    }
}

fn elaborated(outs: Vec<Out>) -> Vec<Decl> {
    outs.into_iter().map(|r| r.unwrap_or_else(|ds| panic!("does not check: {ds:?}"))).collect()
}

#[test]
fn assuming_leaves_the_second_checker_as_checking_would() {
    let base = parse_with_std(&[PROGRAM]);
    let all = parse_with_std(&[PROGRAM, EXTRA, NEVER_UNFOLDS]);
    let (extra, bad) = (&all[base.len()..all.len() - 1], &all[all.len() - 1]);
    let mut kernel = CachedEnv::new(None);
    let base_elab = elaborated(run(&mut kernel, &base));
    let extra_elab = elaborated(run(&mut kernel, extra));
    assert!(kernel.check_decl(bad).is_err(), "the kernel rejects `bad`");

    let mut checked = Rechecker::new();
    let mut assumed = Rechecker::new();
    for d in &base_elab {
        assert_eq!(codes(&checked.add(d)), Vec::<&str>::new(), "{}", d.name());
        assert_eq!(codes(&assumed.assume(d)), Vec::<&str>::new(), "{}", d.name());
    }
    assert_eq!(checked.assumptions(), assumed.assumptions());
    assert!(checked.assumptions().contains(&"assumed".to_string()));
    // Everything declared: a second registration of any name is refused both ways.
    for d in &base_elab {
        assert_eq!(codes(&checked.clone().add(d)), codes(&assumed.clone().add(d)), "{}", d.name());
        assert_eq!(codes(&checked.clone().assume(d)), ["E2605"], "{}", d.name());
        assert_eq!(codes(&assumed.clone().assume(d)), ["E2605"], "{}", d.name());
    }
    for d in extra_elab.iter().chain([bad]) {
        let (a, b) = (checked.add(d), assumed.add(d));
        assert_eq!(codes(&a), codes(&b), "{}", d.name());
    }
    assert_eq!(codes(&checked.clone().add(bad)), codes(&assumed.clone().add(bad)));
    assert!(!codes(&Rechecker::new().add(bad)).is_empty());
    assert_eq!(checked.assumptions(), assumed.assumptions());
}

#[test]
fn assume_refuses_unknown_dependencies_and_changes_nothing() {
    let base = parse_with_std(&[PROGRAM]);
    let mut kernel = CachedEnv::new(None);
    let elab = elaborated(run(&mut kernel, &base));
    let mut rc = Rechecker::new();
    // `add` mentions `Nat`, which is not declared yet.
    let add = elab.iter().find(|d| &**d.name() == "add").expect("add");
    assert_eq!(codes(&rc.assume(add)), ["E2604"]);
    // Nothing was registered: everything still checks in order.
    for d in &elab {
        assert_eq!(codes(&rc.add(d)), Vec::<&str>::new(), "{}", d.name());
    }
}

#[test]
fn a_warm_run_matches_a_cold_one_with_the_second_checker() {
    let dir = TempDir::new("recheck-warm");
    let base = parse_with_std(&[PROGRAM]);
    let all = parse_with_std(&[PROGRAM, EXTRA, NEVER_UNFOLDS]);
    let extra = &all[base.len()..];

    let mut cold = CachedEnv::with_recheck(Some(open(dir.path())));
    let cold_out = run(&mut cold, &base);
    assert!(cold_out.iter().all(Result::is_ok));
    assert_eq!((cold.reused(), cold.rechecked()), (0, base.len()));

    let mut warm = CachedEnv::with_recheck(Some(open(dir.path())));
    let warm_out = run(&mut warm, &base);
    assert_eq!(describe_all(&warm_out), describe_all(&cold_out));
    assert_eq!((warm.reused(), warm.rechecked()), (base.len(), 0));

    // The warm environment goes first, so its second checker really checks the extras
    // against the declarations it only assumed.
    let b = run(&mut warm, extra);
    let a = run(&mut cold, extra);
    assert_eq!(describe_all(&a), describe_all(&b));
    assert!(b[..b.len() - 1].iter().all(Result::is_ok), "{:?}", describe_all(&b));
    assert!(b[b.len() - 1].is_err());
    assert_eq!(warm.rechecked(), extra.len() - 1);
}

/// A second checker that delegates to the real one under another fingerprint, and
/// rejects one named declaration.
struct Fake {
    inner: Rechecker,
    fingerprint: String,
    reject: Option<String>,
}

impl Fake {
    fn new(fingerprint: &str, reject: Option<&str>) -> Box<Fake> {
        Box::new(Fake { inner: Rechecker::new(), fingerprint: fingerprint.into(), reject: reject.map(String::from) })
    }
}

impl SecondChecker for Fake {
    fn fingerprint(&self) -> &str {
        &self.fingerprint
    }

    fn check(&mut self, d: &Decl) -> Result<(), Vec<Diag>> {
        if self.reject.as_deref() == Some(&**d.name()) {
            return Err(vec![Diag::new(vow_recheck::codes::E_MISMATCH, d.span(), "rejected by the test")]);
        }
        self.inner.add(d)
    }

    fn assume(&mut self, d: &Decl) -> Result<(), Vec<Diag>> {
        self.inner.assume(d)
    }
}

fn run_with(dir: &TempDir, second: Option<Box<dyn SecondChecker>>, decls: &[Decl]) -> (CachedEnv, Vec<Out>) {
    let mut env = CachedEnv::with_second_checker(Some(open(dir.path())), second);
    let out = run(&mut env, decls);
    (env, out)
}

#[test]
fn kernel_only_entries_are_never_reused_with_the_second_checker() {
    let dir = TempDir::new("recheck-mode");
    let decls = parse_with_std(&[PROGRAM]);
    let (env, _) = run_with(&dir, None, &decls);
    assert_eq!(env.reused(), 0);
    let (env, out) = run_with(&dir, Some(Box::new(Rechecker::new())), &decls);
    assert!(out.iter().all(Result::is_ok));
    assert_eq!((env.reused(), env.rechecked()), (0, decls.len()), "kernel-only entries are not reused");
    let (env, _) = run_with(&dir, Some(Box::new(Rechecker::new())), &decls);
    assert_eq!(env.reused(), decls.len());
    let (env, _) = run_with(&dir, None, &decls);
    assert_eq!(env.reused(), decls.len(), "kernel-only entries are still there");
    // The keys differ by mode.
    let mut k = CachedEnv::new(Some(open(dir.path())));
    let mut r = CachedEnv::with_recheck(Some(open(dir.path())));
    assert_ne!(k.key_for(&decls[0]), r.key_for(&decls[0]));
}

#[test]
fn entries_of_another_second_checker_version_are_never_reused() {
    let dir = TempDir::new("recheck-fingerprint");
    let decls = parse_with_std(&[PROGRAM]);
    let (env, _) = run_with(&dir, Some(Fake::new("one", None)), &decls);
    assert_eq!(env.rechecked(), decls.len());
    let (env, _) = run_with(&dir, Some(Fake::new("two", None)), &decls);
    assert_eq!((env.reused(), env.rechecked()), (0, decls.len()));
    let (env, _) = run_with(&dir, Some(Fake::new("one", None)), &decls);
    assert_eq!((env.reused(), env.rechecked()), (decls.len(), 0));
}

#[test]
fn a_disagreement_is_an_error_and_nothing_depending_on_it_is_stored() {
    let dir = TempDir::new("recheck-disagree");
    let decls = parse_with_std(&[PROGRAM, EXTRA]);
    let idx = |n: &str| decls.iter().position(|d| &**d.name() == n).expect("declared");
    let (env, out) = run_with(&dir, Some(Fake::new("f", Some("add"))), &decls);
    let errors: Vec<usize> = (0..out.len()).filter(|&i| out[i].is_err()).collect();
    assert_eq!(errors, [idx("add")], "only `add` is an error");
    let diag = &out[idx("add")].as_ref().expect_err("rejected")[0];
    assert_eq!(diag.code, "E2602");
    assert!(diag.notes.iter().any(|n| n.contains("kernel accepted `add`") && n.contains("compiler bug")), "{:?}", diag.notes);
    // `everything` and `all_of_them` depend on `add`: accepted by the kernel against it,
    // but not re-checked.
    assert_eq!(env.rechecked(), decls.len() - 3);
    let stored = entry_count(&open(dir.path()));
    assert_eq!(stored, decls.len() - 3, "nothing stored for `add` or what depends on it");
    // A warm run reuses everything else and rejects `add` again.
    let (env, out) = run_with(&dir, Some(Fake::new("f", Some("add"))), &decls);
    assert_eq!((0..out.len()).filter(|&i| out[i].is_err()).collect::<Vec<_>>(), [idx("add")]);
    assert_eq!((env.reused(), env.rechecked()), (decls.len() - 3, 0));
}

#[test]
fn giving_up_is_not_reported_as_a_compiler_bug() {
    struct GivesUp;
    impl SecondChecker for GivesUp {
        fn fingerprint(&self) -> &str {
            "gives-up"
        }
        fn check(&mut self, d: &Decl) -> Result<(), Vec<Diag>> {
            Err(vec![Diag::new(vow_recheck::codes::E_GAVE_UP, d.span(), "out of fuel")])
        }
        fn assume(&mut self, _: &Decl) -> Result<(), Vec<Diag>> {
            Ok(())
        }
    }
    let decls = parse_with_std(&[]);
    let mut env = CachedEnv::with_second_checker(None, Some(Box::new(GivesUp)));
    let ds = env.check_decl(&decls[0]).expect_err("gave up");
    assert_eq!(ds[0].code, "E2691");
    assert!(ds[0].notes.iter().any(|n| n.contains("gave up")), "{:?}", ds[0].notes);
    assert!(!ds[0].notes.iter().any(|n| n.contains("compiler bug")), "{:?}", ds[0].notes);
}

#[test]
fn dependents_of_a_kernel_failure_get_no_second_checker_error() {
    let decls = parse_with_std(&["fn broken() -> i64 {\n  true\n}\n\nfn user() -> i64 {\n  broken() + 1\n}\n"]);
    let mut env = CachedEnv::with_recheck(None);
    let out = run(&mut env, &decls);
    let errs: Vec<String> = out.iter().filter_map(|r| r.as_ref().err()).flatten().map(|d| d.code.to_string()).collect();
    assert_eq!(errs, ["E2002"], "only the kernel's error: {:?}", describe_all(&out));
    assert!(out.last().is_some_and(Result::is_ok), "the kernel accepts `user` against `broken`'s signature");
    assert_eq!(env.rechecked(), decls.len() - 2);
}
