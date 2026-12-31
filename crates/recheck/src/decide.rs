//! Whether a fact follows from others. The solver finds out, and what it says counts only when the reader of certificates follows it.

use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::hash::BuildHasher;

use crate::certificate::{proves, proves_from};
use crate::env::Fast;
use crate::numbers::{Fact, Number};

/// Facts in all questions that are remembered. When there would be more, all are forgotten.
const MOST: usize = 1 << 16;

/// The questions that this thread decided, by a number made from them, and what came out. The same one comes back many times: one proof
/// after the other in a function has the same facts. Each is compared in full.
#[derive(Default)]
struct Decided {
    answers: HashMap<u64, Vec<Answer>, Fast>,
    facts: usize,
    /// Whether one of the questions since the last [`untold`] has a proof that the solver could not write down.
    untold: bool,
}

struct Answer {
    hyps: Box<[Fact]>,
    goal: Fact,
    said: Said,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Said {
    Yes,
    No,
    /// The solver says yes and has no certificate.
    Untold,
}

/// Where certificates come from.
pub type Source = fn(&[vow_arith::Fact], &vow_arith::Fact) -> Option<Vec<u8>>;

thread_local! {
    static DECIDED: RefCell<Decided> = RefCell::default();
    static SOURCE: Cell<Source> = const { Cell::new(vow_arith::certificate) };
}

/// From now on this thread takes its certificates from `source`, for tests of what a wrong one does. It cannot make anything false hold:
/// the solver is not believed either.
#[doc(hidden)]
pub fn certificates_from(source: Source) {
    SOURCE.set(source);
    DECIDED.take();
}

/// Whether one of the questions since the last call has a proof that the solver could not write down, so that it does not count.
pub(crate) fn untold() -> bool {
    DECIDED.with(|d| std::mem::take(&mut d.borrow_mut().untold))
}

/// Whether `goal` holds whenever `hyps` do. What the unknowns are called does not matter, so they are numbered in the order in which they
/// come, first in the goal: then more questions are the same.
pub(crate) fn follows<'a>(hyps: impl IntoIterator<Item = &'a Fact>, goal: &Fact) -> bool {
    let (hyps, goal) = numbered(hyps, goal);
    let key = Fast.hash_one((&hyps, &goal));
    let known = DECIDED.with(|d| {
        let mut d = d.borrow_mut();
        let said = d.answers.get(&key)?.iter().find(|a| a.goal == goal && a.hyps == hyps)?.said;
        d.untold |= said == Said::Untold;
        Some(said)
    });
    if let Some(known) = known {
        return known == Said::Yes;
    }
    let asked: Vec<vow_arith::Fact> = hyps.iter().map(Fact::asked).collect();
    let said = match SOURCE.get()(&asked, &goal.asked()) {
        Some(c) if proves(64, &hyps, &goal, &c) => Said::Yes,
        Some(_) => Said::No,
        None if vow_arith::prove(&asked, &goal.asked()) => Said::Untold,
        None => Said::No,
    };
    DECIDED.with(|d| {
        let mut d = d.borrow_mut();
        d.untold |= said == Said::Untold;
        d.facts += hyps.len() + 1;
        if d.facts > MOST {
            d.answers.clear();
            d.facts = hyps.len() + 1;
        }
        d.answers.entry(key).or_default().push(Answer { hyps, goal, said });
    });
    said == Said::Yes
}

/// The question with its unknowns, and its truth values, numbered in the order in which they come.
pub(crate) fn numbered<'a>(hyps: impl IntoIterator<Item = &'a Fact>, goal: &Fact) -> (Box<[Fact]>, Fact) {
    let mut names = Names::default();
    let goal = names.fact(goal);
    (hyps.into_iter().map(|h| names.fact(h)).collect(), goal)
}

/// New numbers for unknowns and, apart from them, for truth values. Two of them never get the same.
#[derive(Default)]
struct Names {
    unknowns: HashMap<u32, u32, Fast>,
    flags: HashMap<u32, u32, Fast>,
}

impl Names {
    fn fact(&mut self, f: &Fact) -> Fact {
        Fact { rel: f.rel, lhs: self.number(&f.lhs), rhs: self.number(&f.rhs), holds: f.holds }
    }

    fn number(&mut self, n: &Number) -> Number {
        let new = |names: &mut HashMap<u32, u32, Fast>, a: u32| {
            let next = names.len() as u32;
            *names.entry(a).or_insert(next)
        };
        match n {
            Number::Const(c) => Number::Const(*c),
            Number::Unknown(a) => Number::Unknown(new(&mut self.unknowns, *a)),
            Number::Flag(a) => Number::Flag(new(&mut self.flags, *a)),
            Number::Op(op, a, b) => {
                let a = self.number(a);
                Number::Op(*op, Box::new(a), Box::new(self.number(b)))
            }
            Number::If(c, a, b) => {
                let (c, a) = (self.fact(c), self.number(a));
                Number::If(Box::new(c), Box::new(a), Box::new(self.number(b)))
            }
        }
    }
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
    use crate::numbers::Rel;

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
            let answer = Answer { hyps: old.0.clone().into(), goal: old.1.clone(), said: Said::Yes };
            d.borrow_mut().answers.entry(Fast.hash_one((&new.0[..], &new.1))).or_default().push(answer);
        });
        assert!(!follows(&new.0, &new.1));
    }

    /// Other names make another question or the same one, but never one that says more.
    #[test]
    fn new_names_keep_unknowns_apart() {
        let (n, f) = (Number::Unknown, Number::Flag);
        let less = |lhs: Number, rhs: Number| Fact { rel: Rel::Lt, lhs, rhs, holds: true };
        assert!(follows(&[less(n(7), n(3)), less(n(3), n(9))], &less(n(7), n(9))));
        assert!(!follows(&[less(n(7), n(3)), less(n(4), n(9))], &less(n(7), n(9))));
        assert!(!follows(&[less(n(7), n(3))], &less(n(3), n(7))));
        // The truth value 0 is not the unknown 0, and comes first or second.
        for (a, b) in [(n(0), f(0)), (f(0), n(0))] {
            assert!(!follows(&[less(a.clone(), Number::Const(1))], &less(b.clone(), Number::Const(1))));
            assert!(!follows(&[], &Fact { rel: Rel::Le, lhs: a.clone(), rhs: b, holds: true }));
            assert!(follows(&[less(a.clone(), Number::Const(1))], &less(a, Number::Const(2))));
        }
        let same = |a: u32| {
            let c = less(n(a), n(a + 1));
            let arms = Number::If(Box::new(c), Box::new(n(a)), Box::new(n(a + 1)));
            Fact { rel: Rel::Le, lhs: arms, rhs: n(a), holds: true }
        };
        assert!(follows(&[], &same(5)) && follows(&[], &same(50)));
        let all = DECIDED.with(|d| d.borrow().answers.values().flatten().filter(|a| matches!(a.goal.lhs, Number::If(..))).count());
        assert_eq!(all, 1);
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
