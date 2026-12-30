//! Whether a fact follows from others. The solver finds out, and what it says counts only when the reader of certificates follows it.

use std::cell::RefCell;
use std::collections::HashMap;
use std::hash::BuildHasher;

use crate::certificate::{proves, proves_from};
use crate::env::Fast;
use crate::numbers::Fact;

/// Facts in all questions that are remembered. When there would be more, all are forgotten.
const MOST: usize = 1 << 16;

/// The questions that this thread decided, by a number made from them, and what came out. The same one comes back many times: one proof
/// after the other in a function has the same facts. Each is compared in full.
#[derive(Default)]
struct Decided {
    answers: HashMap<u64, Vec<Answer>, Fast>,
    facts: usize,
}

struct Answer {
    hyps: Box<[Fact]>,
    goal: Fact,
    follows: bool,
}

thread_local! {
    static DECIDED: RefCell<Decided> = RefCell::default();
}

/// Whether `goal` holds whenever `hyps` do.
pub(crate) fn follows(hyps: &[Fact], goal: &Fact) -> bool {
    let key = Fast.hash_one((hyps, goal));
    let known = DECIDED.with(|d| {
        let d = d.borrow();
        d.answers.get(&key)?.iter().find(|a| a.goal == *goal && *a.hyps == *hyps).map(|a| a.follows)
    });
    if let Some(known) = known {
        return known;
    }
    let asked: Vec<vow_arith::Fact> = hyps.iter().map(Fact::asked).collect();
    let follows = vow_arith::certificate(&asked, &goal.asked()).is_some_and(|c| proves(64, hyps, goal, &c));
    DECIDED.with(|d| {
        let mut d = d.borrow_mut();
        d.facts += hyps.len() + 1;
        if d.facts > MOST {
            d.answers.clear();
            d.facts = hyps.len() + 1;
        }
        d.answers.entry(key).or_default().push(Answer { hyps: hyps.into(), goal: goal.clone(), follows });
    });
    follows
}

/// A certificate for `goal`, and the places of the facts in `hyps` that it names.
pub(crate) fn certificate(hyps: &[Fact], goal: &Fact) -> Option<(Vec<u8>, Vec<usize>)> {
    let asked: Vec<vow_arith::Fact> = hyps.iter().map(Fact::asked).collect();
    let certificate = vow_arith::certificate(&asked, &goal.asked())?;
    let used = proves_from(64, hyps, goal, &certificate)?;
    Some((certificate, used))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::numbers::{Number, Rel};

    #[test]
    fn an_answer_is_given_for_its_own_question_only() {
        let less = |a: u32, c: i64| Fact { rel: Rel::Lt, lhs: Number::Unknown(a), rhs: Number::Const(c), holds: true };
        for _ in 0..2 {
            assert!(follows(&[less(0, 5)], &less(0, 6)));
            assert!(!follows(&[less(0, 5)], &less(0, 4)));
            assert!(!follows(&[less(1, 5)], &less(0, 6)));
            assert!(!follows(&[Fact { holds: false, ..less(0, 5) }], &less(0, 6)));
            assert!(!follows(&[], &less(0, 6)));
        }
        // A number for the table that several questions have.
        let (old, new) = ((vec![less(0, 5)], less(0, 6)), (vec![less(0, 7)], less(0, 6)));
        DECIDED.with(|d| {
            let answer = Answer { hyps: old.0.clone().into(), goal: old.1.clone(), follows: true };
            d.borrow_mut().answers.entry(Fast.hash_one((&new.0[..], &new.1))).or_default().push(answer);
        });
        assert!(!follows(&new.0, &new.1));
    }

    #[test]
    fn what_is_remembered_stays_small() {
        let less = |c: i64| Fact { rel: Rel::Lt, lhs: Number::Unknown(0), rhs: Number::Const(c), holds: true };
        for i in 0..300 {
            let hyps: Vec<Fact> = (0..500).map(|n| less(1000 * i + n)).collect();
            follows(&hyps, &hyps[3]);
        }
        DECIDED.with(|d| {
            let d = d.borrow();
            assert_eq!(d.facts, d.answers.values().flatten().map(|a| a.hyps.len() + 1).sum::<usize>());
            assert!(d.facts <= MOST && !d.answers.is_empty());
        });
    }
}
