use vow_syntax::{parse_file, Globals, ParseOptions};

use super::*;

/// What goes wrong at a declaration in a worker.
#[derive(Clone, Copy, Debug)]
pub enum Fault {
    Panics,
    /// It says that it goes on, and has given nothing.
    LeavesOut,
    /// Only the kernel looked at it.
    NoSecond,
    /// The system gives no thread, whichever declaration it is.
    NoThread,
}

impl Fault {
    pub(super) fn happens(self, i: usize, results: &Results<Outcome>) {
        match self {
            Fault::Panics => panic!("a test"),
            Fault::LeavesOut | Fault::NoThread => {}
            Fault::NoSecond => results.give(i, Outcome::Checked { elab: Written::of(&nothing()), asked: vec![0; 4] }),
        }
    }
}

fn nothing() -> Decl {
    let ty = Rc::new(vow_core::Term::Type { level: 0, span: Span::NONE });
    Decl::Axiom(vow_core::AxiomDecl { name: "nothing".into(), ty, span: Span::NONE })
}

const STD: [&str; 2] = [include_str!("../../../../std/builtins.vow"), include_str!("../../../../std/std.vow")];

/// The library and `text`.
fn parse(text: &str) -> Vec<Decl> {
    let mut g = Globals::with_builtins();
    let file = |(i, src): (usize, &str)| {
        parse_file(&mut g, i as u32, src, &ParseOptions { allow_builtin: i < 2, visible: None }).unwrap_or_else(|e| panic!("{i}: {e:?}"))
    };
    STD.into_iter().chain([text]).enumerate().flat_map(file).collect()
}

type Said = Vec<Result<Decl, Vec<Diag>>>;

/// What the checkers say of each of `decls`, how many of them each accepted, and whether workers were there.
fn check(decls: &[Decl], threads: usize, fault: Option<(usize, Fault)>) -> (Said, (usize, Option<usize>), bool) {
    let mut env = CachedEnv::with_recheck(None);
    env.work_with(Workers(threads));
    if let Some(ahead) = &mut env.ahead {
        (ahead.enough, ahead.fault) = (1, fault);
    }
    env.expect(decls.iter().map(|d| Coming { decl: d.clone(), at: None, units: 0 }).collect());
    let mut there = false;
    let all = decls.iter().map(|d| {
        let result = env.check_decl(d);
        there |= env.ahead.as_ref().is_some_and(|a| a.pool.is_some());
        result
    });
    let all = all.collect();
    (all, env.accepted(), there)
}

fn on_big_stack(f: impl FnOnce() + Send) {
    vow_core::stack::run_program(f);
}

/// As in `tests/recheck.rs`.
const PROGRAM: &str = "\
type Nat { zero, succ(n: Nat) }
fn add(n: Nat, m: Nat) -> Nat { match n { zero => m, succ(k) => Nat.succ(add(k, m)) } }
fn three() -> Nat { Nat.succ(Nat.succ(Nat.succ(Nat.zero))) }
fn countdown(n: i64) -> i64 decreases n { if n <= 0 with h { 0 } else { countdown(n - 1) + 1 } }
fn countdown_zero() -> Eq(i64, countdown(0), 0) { countdown.unfold(0) }
axiom assumed: (n: i64) -> Eq(Bool, n <= (n + 0), true);
fn everything() -> Eq(Nat, add(Nat.zero, three()), three()) { refl(Nat, three()) }
proc main() -> i64 { io.print_i64(countdown(3)); 0 }
";

const WRONG: &str = "
fn one_is_two() -> Eq(i64, 1, 2) { refl(i64, 1) }
fn so_it_is() -> Eq(i64, 1, 2) { one_is_two() }
fn right() -> Eq(i64, 2, 2) { refl(i64, 2) }
fn three_is_four() -> Eq(i64, 3, 4) { refl(i64, 3) }
";

/// The same as one thread, whatever is in the program.
fn same(decls: &[Decl]) -> usize {
    let (one, accepted, there) = check(decls, 1, None);
    assert!(!there);
    for threads in [2, 4, 16] {
        for _ in 0..2 {
            let (all, those, there) = check(decls, threads, None);
            assert!(there, "no workers");
            assert_eq!(those, accepted);
            for (d, (a, b)) in decls.iter().zip(all.iter().zip(&one)) {
                match (a, b) {
                    (Ok(a), Ok(b)) => assert!(ser::encode_decl(a, None) == ser::encode_decl(b, None), "{}", d.name()),
                    (a, b) => assert_eq!(a.as_ref().err(), b.as_ref().err(), "{}", d.name()),
                }
            }
        }
    }
    one.iter().filter(|r| r.is_err()).count()
}

#[test]
fn as_on_one_thread() {
    on_big_stack(|| {
        assert_eq!(same(&parse(PROGRAM)), 0);
        assert_eq!(same(&parse(&format!("{PROGRAM}{WRONG}"))), 2);
        assert_eq!(same(&parse(&format!("{WRONG}{PROGRAM}"))), 2);
    });
}

/// The parser would not let these through.
#[test]
fn what_comes_later_or_twice_is_not_there() {
    on_big_stack(|| {
        let mut decls = parse(PROGRAM);
        let at = |name: &str, all: &[Decl]| all.iter().position(|d| **d.name() == *name).unwrap();
        // `three` behind `everything`, which asks for it.
        let (from, to) = (at("three", &decls), at("everything", &decls));
        let three = decls.remove(from);
        decls.insert(to, three.clone());
        assert_eq!(same(&decls), 1);
        decls.push(three);
        assert_eq!(same(&decls), 2);
    });
}

/// `auto` finds a lemma `f_..` by its name: whether it is there depends on the order, and not on who was ready first.
#[test]
fn a_lemma_counts_only_behind_it() {
    let lemma = "fn half_small(n: i64) -> Eq(Bool, half(n) <= 100, true) { auto }\n";
    let half = "fn half(n: i64) -> i64 { if n <= 0 { 0 } else { if 100 < n { 100 } else { n } } }\n";
    let uses = "fn used(n: i64) -> Eq(Bool, half(n) < 101, true) { auto }\n";
    on_big_stack(move || {
        same(&parse(&format!("{half}{lemma}{uses}")));
        same(&parse(&format!("{half}{uses}{lemma}")));
    });
}

/// Then this thread does all, and asks for others only once.
#[test]
fn without_threads() {
    on_big_stack(|| {
        let decls = parse(PROGRAM);
        let (one, accepted, _) = check(&decls, 1, None);
        let mut env = CachedEnv::with_recheck(None);
        env.work_with(Workers(4));
        let ahead = env.ahead.as_mut().unwrap();
        (ahead.enough, ahead.fault) = (1, Some((0, Fault::NoThread)));
        env.expect(decls.iter().map(|d| Coming { decl: d.clone(), at: None, units: 0 }).collect());
        for (d, one) in decls.iter().zip(&one) {
            assert_eq!(env.check_decl(d).is_ok(), one.is_ok());
            let ahead = env.ahead.as_ref().unwrap();
            assert!(ahead.pool.is_none() && ahead.workers == Workers(1), "{}", d.name());
        }
        assert_eq!(env.accepted(), accepted);
    });
}

/// A worker that is lost does not make a program right: the declaration is refused, wherever it is, and nothing else is said.
#[test]
fn what_a_worker_leaves_out_is_refused() {
    on_big_stack(|| {
        let decls = parse(PROGRAM);
        for fault in [Fault::Panics, Fault::LeavesOut, Fault::NoSecond] {
            let mut refused = 0;
            for at in 0..decls.len() {
                let (all, (kernel, second), there) = check(&decls, 4, Some((at, fault)));
                let wrong: Vec<&Diag> = all.iter().filter_map(|r| r.as_ref().err()).flatten().collect();
                // When the first one is lost, the workers are gone before anybody sees them.
                assert!((there || !wrong.is_empty()) && wrong.len() <= 1, "{fault:?} at {at}: {wrong:?}");
                let Some(d) = wrong.first() else {
                    // This thread took that one itself.
                    assert_eq!((kernel, second), (decls.len(), Some(decls.len())));
                    continue;
                };
                refused += 1;
                assert!(d.code == vow_kernel::codes::E_INTERNAL && d.message.contains("not verified"), "{d:?}");
            }
            assert!(refused > 0, "{fault:?}");
        }
    });
}
