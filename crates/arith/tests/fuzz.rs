//! Soundness fuzzing: every `true` answer is checked against brute force at small widths.
//!
//! `VOW_ARITH_FUZZ` overrides the number of problems per width (default 60,000). Problems
//! use division and remainder (by literals and by other terms) and bit operations in
//! hypotheses and goals; their shares are reported separately.

mod common;

use common::{counterexample, Gen};
use std::time::Instant;
use vow_arith::{prove_width, prove_width_opaque};

#[derive(Default, Debug)]
struct Stats {
    problems: u64,
    valid: u64,
    proved: u64,
    /// Proved by the weaker fallback on its own.
    proved_opaque: u64,
    /// Problems that mention division or remainder, how many are valid, and proved.
    div: u64,
    div_valid: u64,
    div_proved: u64,
    /// The same for bit operations.
    bits: u64,
    bits_valid: u64,
    bits_proved: u64,
    /// The first problem index the solver proved although it is invalid, with details.
    unsound: Option<(u64, String)>,
}

fn run_width(w: u32, count: u64) -> Stats {
    let threads = std::thread::available_parallelism().map_or(4, |n| n.get()) as u64;
    let parts: Vec<Stats> = std::thread::scope(|s| {
        let handles: Vec<_> = (0..threads)
            .map(|t| {
                s.spawn(move || {
                    let mut st = Stats::default();
                    let mut i = t;
                    while i < count {
                        let seed = (u64::from(w) << 40) ^ i.wrapping_mul(0x2545_F491_4F6C_DD1D);
                        let (hyps, goal) = Gen::new(w, seed).problem();
                        let proved = prove_width(w, &hyps, &goal);
                        let opaque = prove_width_opaque(w, &hyps, &goal);
                        let cex = counterexample(w, &hyps, &goal);
                        st.problems += 1;
                        st.valid += u64::from(cex.is_none());
                        st.proved += u64::from(proved);
                        st.proved_opaque += u64::from(opaque);
                        if hyps.iter().chain([&goal]).any(has_div) {
                            st.div += 1;
                            st.div_valid += u64::from(cex.is_none());
                            st.div_proved += u64::from(proved);
                        }
                        if hyps.iter().chain([&goal]).any(has_bits) {
                            st.bits += 1;
                            st.bits_valid += u64::from(cex.is_none());
                            st.bits_proved += u64::from(proved);
                        }
                        if proved || opaque {
                            if let Some(env) = cex {
                                st.unsound = Some((
                                    i,
                                    format!(
                                        "width {w}, problem {i} (fallback alone: {opaque})\nhyps: {hyps:#?}\ngoal: {goal:#?}\n\
                                         counterexample (atoms 0,1,5): {:?}",
                                        [env[0], env[1], env[5]]
                                    ),
                                ));
                                break;
                            }
                        }
                        i += threads;
                    }
                    st
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().expect("fuzz thread panicked"))
            .collect()
    });
    let mut total = Stats::default();
    for p in parts {
        total.problems += p.problems;
        total.valid += p.valid;
        total.proved += p.proved;
        total.proved_opaque += p.proved_opaque;
        total.div += p.div;
        total.div_valid += p.div_valid;
        total.div_proved += p.div_proved;
        total.bits += p.bits;
        total.bits_valid += p.bits_valid;
        total.bits_proved += p.bits_proved;
        if let Some(u) = p.unsound {
            if total.unsound.as_ref().is_none_or(|t| u.0 < t.0) {
                total.unsound = Some(u);
            }
        }
    }
    total
}

fn has(f: &common::Fact, p: &dyn Fn(&common::Expr) -> bool) -> bool {
    common::mentions(&f.lhs, p) || common::mentions(&f.rhs, p)
}

fn has_div(f: &common::Fact) -> bool {
    use common::Expr::*;
    has(f, &|e| matches!(e, Div(..) | Rem(..)))
}

fn has_bits(f: &common::Fact) -> bool {
    use common::Expr::*;
    has(f, &|e| matches!(e, And(..) | Or(..) | Xor(..) | Shl(..) | ShrU(..) | ShrS(..)))
}

#[test]
fn proofs_agree_with_brute_force() {
    let count: u64 = std::env::var("VOW_ARITH_FUZZ")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(60_000);
    let mut failures = Vec::new();
    for w in [2, 3, 4, 5] {
        let start = Instant::now();
        let st = run_width(w, count);
        println!(
            "width {w}: {} problems, {} valid, {} proved ({:.1}% of valid; fallback alone \
             {:.1}%; with division: {} problems, {} valid, {:.1}% of them proved; without: \
             {:.1}% proved; with bit operations: {} problems, {} valid, {:.1}% of them proved), \
             unsound: {}, {:.1?}",
            st.problems,
            st.valid,
            st.proved,
            100.0 * st.proved as f64 / st.valid.max(1) as f64,
            100.0 * st.proved_opaque as f64 / st.valid.max(1) as f64,
            st.div,
            st.div_valid,
            100.0 * st.div_proved as f64 / st.div_valid.max(1) as f64,
            100.0 * (st.proved - st.div_proved) as f64 / (st.valid - st.div_valid).max(1) as f64,
            st.bits,
            st.bits_valid,
            100.0 * st.bits_proved as f64 / st.bits_valid.max(1) as f64,
            if st.unsound.is_some() { "YES" } else { "0" },
            start.elapsed()
        );
        if let Some((_, msg)) = st.unsound {
            failures.push(msg);
        }
    }
    assert!(
        failures.is_empty(),
        "unsound answers:\n{}",
        failures.join("\n\n")
    );
}

/// Diagnostic: prints valid problems the solver does not prove.
#[test]
#[ignore]
fn show_unproved() {
    use common::{show, valid, Fact, Rel};
    let w = 4;
    let mut shown = 0;
    for i in 0..5000u64 {
        let seed = (u64::from(w) << 40) ^ i.wrapping_mul(0x2545_F491_4F6C_DD1D);
        let (hyps, goal) = Gen::new(w, seed).problem();
        let never = Fact {
            rel: Rel::Lt,
            lhs: common::c(0),
            rhs: common::c(0),
            holds: true,
        };
        let only_div = std::env::var("VOW_SHOW_DIV").is_ok();
        if only_div && !hyps.iter().chain([&goal]).any(has_div) {
            continue;
        }
        if std::env::var("VOW_SHOW_BITS").is_ok() && !hyps.iter().chain([&goal]).any(has_bits) {
            continue;
        }
        if valid(w, &hyps, &goal) && !prove_width(w, &hyps, &goal) {
            let vacuous = valid(w, &hyps, &never);
            let hs: Vec<_> = hyps.iter().map(show).collect();
            println!(
                "{}{} |- {}",
                if vacuous { "[vacuous] " } else { "" },
                hs.join(", "),
                show(&goal)
            );
            shown += 1;
            if shown == 40 {
                break;
            }
        }
    }
}
