//! What the second checker says about a declaration does not depend on whether somebody wants the reasons of each `auto`.

mod common;

use common::std_sources;
use vow_core::written::Reason;
use vow_kernel::Env;
use vow_recheck::Rechecker;
use vow_syntax::{parse_file, Globals, ParseOptions};

/// The sum of the numbers from `from` to `to`, without the last, as a tree that is as flat as can be.
fn sum(from: u32, to: u32) -> String {
    if to - from < 2 {
        return from.to_string();
    }
    let middle = from + (to - from) / 2;
    format!("i64.add({}, {})", sum(from, middle), sum(middle, to))
}

/// The codes of what the second checker says about `text`, one declaration that the kernel accepts, and how many reasons it has for it.
fn said(text: &str, wanted: bool) -> (Vec<&'static str>, usize) {
    let text = text.to_string();
    vow_kernel::with_big_stack(move || {
        let (mut globals, mut env, mut second) = (Globals::with_builtins(), Env::new(), Rechecker::new());
        let mut out = (Vec::new(), 0);
        for (i, (s, builtin)) in std_sources().into_iter().chain([(text, false)]).enumerate() {
            if !builtin && wanted {
                second.note_reasons();
            }
            let opts = ParseOptions { allow_builtin: builtin, visible: None };
            for d in parse_file(&mut globals, i as u32, &s, &opts).unwrap_or_else(|e| panic!("{e:?}")) {
                let d = env.check_decl(&d).unwrap_or_else(|e| panic!("{e:?}"));
                let codes: Vec<_> = second.add(&d).err().unwrap_or_default().iter().map(|e| e.code).collect();
                assert!(!builtin || codes.is_empty(), "{codes:?}");
                // A term that is written for an `auto` has one in it with its own reason. They count as one.
                let reasons = second.reasons();
                out = (codes, reasons.values().filter(|r| !matches!(r, Reason::Term(_))).count());
            }
        }
        out
    })
}

#[test]
fn a_reason_that_is_too_much_work_refuses_nothing() {
    // With fewer numbers there is one.
    for (numbers, reasons) in [(20, 1), (2_500, 1), (5_000, 1)] {
        let s = sum(0, numbers);
        let text = format!("fn thm(x: i64) -> Eq(i64, i64.add(x, {s}), i64.add({s}, x)) {{ auto }}");
        assert_eq!(said(&text, false), (vec![], 0), "{numbers}");
        assert_eq!(said(&text, true), (vec![], reasons), "{numbers}");
    }
}
