//! What the second checker does in the check of a program when what the solver hands it as a certificate is wrong, or nothing.

mod common;

use common::std_sources;
use vow_arith::{certificate, Expr, Fact, Rel};
use vow_kernel::Env;
use vow_recheck::{certificates_from, Rechecker};
use vow_syntax::{parse_file, Globals, ParseOptions};

/// In the last declaration of each is one goal for the solver, or two of the same kind.
const PROGRAMS: [(&str, &str); 5] = [
    ("fn sum(x: i64, y: i64) -> x < y + 1 where 0 <= y, y < 9, x <= y { auto }", "E2631"),
    ("fn low(x: i64) -> i64.shl(x, -1) < 64 where x <= x -% 1 { auto }", "E2631"),
    ("fn down(n: i64) -> i64 decreases n { if n <= 0 { 0 } else { down(n - 1) } }", "E2633"),
    ("proc down(n: i64) -> i64 { loop (k: i64 = n) -> i64 { if k <= 0 { break(0) } else { continue(k - 1) } } }", "E2707"),
    // The call leaves out the function of the instance, and the fact behind it.
    (
        "interface Rank(T: Own) { fn le(ref a: T, ref b: T) -> Bool; }
instance Rank(i64) { fn le(a, b) { a <= b } }
fn pick(ghost T: Own, a: T, n: i64, le: (ref a: T, ref b: T) -> Bool by Rank.le, ghost h: 0 < n) -> T { a }
fn of(x: i64, n: i64) -> i64 where 4 < n { pick(x, n) }",
        "E2631",
    ),
];

type Source = fn(&[Fact], &Fact) -> Option<Vec<u8>>;

/// The codes of what the second checker says about the last declaration of `text`, which the kernel accepts, with certificates from `source`.
fn with(source: Source, text: &str) -> Vec<&'static str> {
    let text = text.to_string();
    vow_kernel::with_big_stack(move || {
        let (mut globals, mut env, mut second) = (Globals::with_builtins(), Env::new(), Rechecker::new());
        let mut said = Vec::new();
        for (i, (s, builtin)) in std_sources().into_iter().chain([(text, false)]).enumerate() {
            let opts = ParseOptions { allow_builtin: builtin, visible: None };
            for d in parse_file(&mut globals, i as u32, &s, &opts).unwrap_or_else(|e| panic!("{e:?}\n{s}")) {
                let d = env.check_decl(&d).unwrap_or_else(|e| panic!("{e:?}"));
                // The library is not what is looked at.
                certificates_from(if builtin { certificate } else { source });
                said = second.add(&d).err().unwrap_or_default().iter().map(|e| e.code).collect();
                assert!(!builtin || said.is_empty(), "{said:?}");
            }
        }
        said
    })
}

/// `0 <= 0`, from the same facts.
fn of_something_else(hyps: &[Fact], _: &Fact) -> Option<Vec<u8>> {
    certificate(hyps, &Fact { rel: Rel::Le, lhs: Expr::Const(0), rhs: Expr::Const(0), holds: true })
}

fn cut_short(hyps: &[Fact], goal: &Fact) -> Option<Vec<u8>> {
    let mut bytes = certificate(hyps, goal)?;
    bytes.pop();
    Some(bytes)
}

fn and_more(hyps: &[Fact], goal: &Fact) -> Option<Vec<u8>> {
    let mut bytes = certificate(hyps, goal)?;
    bytes.push(0);
    Some(bytes)
}

#[test]
fn a_program_is_accepted_only_with_a_certificate_that_is_right() {
    for (text, code) in PROGRAMS {
        assert!(with(certificate, text).is_empty(), "{text}");
        let wrong: [Source; 4] = [|_, _| Some(Vec::new()), of_something_else, cut_short, and_more];
        for (n, source) in wrong.into_iter().enumerate() {
            assert_eq!(with(source, text), [code], "{n}: {text}");
        }
    }
}

/// The program may be right: that is no fault of the compiler that the message should speak of.
#[test]
fn a_proof_that_is_not_told_is_given_up() {
    for (text, _) in PROGRAMS {
        assert_eq!(with(|_, _| None, text), ["E2691"], "{text}");
    }
}
