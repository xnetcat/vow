//! The questions that this thread asked before, with their answers. The checkers ask the same one several times: the kernel while
//! it looks for the laws that a proof needs and while it searches, and the second checker about each proof again.
//!
//! The solver is a function of the hypotheses in their order, the goal and the steps it may take, and has no state. The key is
//! all three, written out so that no two questions have the same bytes ([`write`]), and it is compared in full: an answer
//! is only given for the question that it was found for. What was forgotten is worked out again.
//!
//! A proof is written down when it is found, so that the second checker, which reads it, does not make the solver find it again.

use std::cell::RefCell;

use crate::num::Map;
use crate::{worked_out, Exact, Expr, Fact, Rel, Told, MAX_STEPS};

/// The bytes of all keys and certificates together. When they would be more, everything is forgotten.
const MOST: usize = 4 << 20;
/// The bytes of a question that is remembered.
const LONGEST: usize = 1 << 13;

/// Whether it was proved, the steps that took, and the certificate, if the proof has one.
type Answer = (bool, u64, Option<Box<[u8]>>);

#[derive(Default)]
struct Known {
    answers: Map<Box<[u8]>, Answer>,
    bytes: usize,
    /// The questions that were asked, and how many of them were worked out.
    count: (u64, u64),
}

thread_local! {
    static KNOWN: RefCell<Known> = RefCell::default();
}

/// How many questions this thread asked since the last call of this, and how many of them the solver worked out, for tests
/// that count work.
#[doc(hidden)]
pub fn questions() -> (u64, u64) {
    KNOWN.with(|k| std::mem::take(&mut k.borrow_mut().count))
}

/// Whether the solver proves `goal` in this many steps, and those it took. This depends on nothing else, whatever was asked before.
pub(crate) fn answer(hyps: &[Fact], goal: &Fact, steps: u64) -> (bool, u64) {
    let key = write(hyps, goal, steps);
    let known = KNOWN.with(|k| {
        let mut k = k.borrow_mut();
        k.count.0 = k.count.0.saturating_add(1);
        k.answers.get(key.as_deref()?).map(|a| (a.0, a.1))
    });
    if let Some(found) = known {
        return found;
    }
    // If this panics, nothing is kept.
    let mut told = Told::default();
    let (proved, steps) = worked_out(64, hyps, goal, steps, key.is_some().then_some(&mut told));
    KNOWN.with(|k| {
        let mut k = k.borrow_mut();
        k.count.1 = k.count.1.saturating_add(1);
    });
    if let Some(key) = key {
        let certificate = (proved && !told.missing).then(|| told.bytes.into());
        keep(key, (proved, steps, certificate));
    }
    (proved, steps)
}

fn keep(key: Vec<u8>, answer: Answer) {
    KNOWN.with(|k| {
        let mut k = k.borrow_mut();
        let size = key.len().saturating_add(answer.2.as_ref().map_or(0, |c| c.len()));
        k.bytes = k.bytes.saturating_add(size);
        if k.bytes > MOST {
            k.answers.clear();
            k.bytes = size;
        }
        k.answers.insert(key.into(), answer);
    });
}

/// Whether the solver proves `goal`, with a certificate. What was asked before and not proved is known.
pub(crate) fn certificate(hyps: &[Fact], goal: &Fact) -> Option<Vec<u8>> {
    let key = write(hyps, goal, MAX_STEPS);
    match KNOWN.with(|k| k.borrow().answers.get(key.as_deref()?).cloned()) {
        Some((false, ..)) => None,
        Some((true, _, Some(told))) => Some(told.into()),
        // Forgotten, or a proof that cannot be told: there may be another one that can.
        _ => crate::certificate_width(64, hyps, goal),
    }
}

/// The question as bytes: a tag for each node in front of its parts, whose number the tag says, and numbers of a fixed length.
/// So they can be read back in one way only, and two questions with the same bytes are the same. `None` if they are too many.
fn write(hyps: &[Fact], goal: &Fact, steps: u64) -> Option<Vec<u8>> {
    enum Part<'a> {
        Fact(&'a Fact),
        Expr(&'a Expr),
    }
    let mut out = Vec::with_capacity(256);
    out.extend_from_slice(&steps.to_le_bytes());
    // The goal is last, and what follows a fact in the list is another one, so the number of hypotheses is known from the end.
    let mut todo: Vec<Part> = Vec::with_capacity(16);
    for fact in hyps.iter().chain([goal]) {
        todo.push(Part::Fact(fact));
        while let Some(part) = todo.pop() {
            let e = match part {
                Part::Fact(f) => {
                    let rel = match f.rel {
                        Rel::Eq => 0,
                        Rel::Lt => 1,
                        Rel::Le => 2,
                        Rel::Fits(Exact::Add) => 3,
                        Rel::Fits(Exact::Sub) => 4,
                        Rel::Fits(Exact::Mul) => 5,
                    };
                    out.push(rel << 1 | u8::from(f.holds));
                    todo.extend([Part::Expr(&f.rhs), Part::Expr(&f.lhs)]);
                    continue;
                }
                Part::Expr(e) => e,
            };
            let (tag, parts) = match e {
                Expr::Const(c) => {
                    out.push(16);
                    out.extend_from_slice(&c.to_le_bytes());
                    continue;
                }
                Expr::Atom(a) => {
                    out.push(17);
                    out.extend_from_slice(&a.to_le_bytes());
                    continue;
                }
                Expr::Flag(a) => {
                    out.push(18);
                    out.extend_from_slice(&a.to_le_bytes());
                    continue;
                }
                Expr::If(c, a, b) => {
                    out.push(19);
                    todo.extend([Part::Expr(b), Part::Expr(a), Part::Fact(c)]);
                    continue;
                }
                Expr::Add(a, b) => (20, [b, a]),
                Expr::Sub(a, b) => (21, [b, a]),
                Expr::Mul(a, b) => (22, [b, a]),
                Expr::Div(a, b) => (23, [b, a]),
                Expr::Rem(a, b) => (24, [b, a]),
                Expr::And(a, b) => (25, [b, a]),
                Expr::Or(a, b) => (26, [b, a]),
                Expr::Xor(a, b) => (27, [b, a]),
                Expr::Shl(a, b) => (28, [b, a]),
                Expr::ShrU(a, b) => (29, [b, a]),
                Expr::ShrS(a, b) => (30, [b, a]),
            };
            out.push(tag);
            todo.extend(parts.map(|e| Part::Expr(e)));
        }
        if out.len() > LONGEST {
            return None;
        }
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    use super::*;

    fn b(e: Expr) -> Box<Expr> {
        Box::new(e)
    }

    fn fact(rel: Rel, lhs: Expr, rhs: Expr) -> Fact {
        Fact { rel, lhs, rhs, holds: true }
    }

    const RELS: [Rel; 6] = [Rel::Eq, Rel::Lt, Rel::Le, Rel::Fits(Exact::Add), Rel::Fits(Exact::Sub), Rel::Fits(Exact::Mul)];

    /// Terms with every kind of node, small enough that many of them differ in one place only.
    fn exprs() -> Vec<Expr> {
        let leaves =
            [Expr::Const(0), Expr::Const(1), Expr::Const(17), Expr::Atom(0), Expr::Atom(1), Expr::Atom(17), Expr::Flag(0), Expr::Flag(1)];
        let two =
            [Expr::Add, Expr::Sub, Expr::Mul, Expr::Div, Expr::Rem, Expr::And, Expr::Or, Expr::Xor, Expr::Shl, Expr::ShrU, Expr::ShrS];
        let mut out = leaves.to_vec();
        for x in &leaves[2..5] {
            for y in &leaves[2..5] {
                out.extend(two.iter().map(|op| op(b(x.clone()), b(y.clone()))));
                for rel in RELS {
                    out.push(Expr::If(Box::new(fact(rel, x.clone(), y.clone())), b(y.clone()), b(x.clone())));
                }
            }
        }
        // The same leaves in another shape.
        let [x, y, z] = [Expr::Atom(0), Expr::Atom(1), Expr::Atom(2)].map(b);
        out.push(Expr::Add(b(Expr::Add(x.clone(), y.clone())), z.clone()));
        out.push(Expr::Add(x, b(Expr::Add(y, z))));
        out
    }

    #[test]
    fn two_questions_are_never_written_the_same() {
        let mut seen: HashMap<Vec<u8>, (Vec<Fact>, Fact, u64)> = HashMap::new();
        let mut count = 0;
        let mut ask = |hyps: Vec<Fact>, goal: Fact, steps: u64| {
            count += 1;
            let old = seen.insert(write(&hyps, &goal, steps).expect("short"), (hyps.clone(), goal.clone(), steps));
            assert!(old.is_none(), "{old:?} is written like {:?}", (hyps, goal, steps));
        };
        let all = exprs();
        for (i, e) in all.iter().enumerate() {
            for rel in RELS {
                for holds in [true, false] {
                    ask(vec![], Fact { rel, lhs: e.clone(), rhs: Expr::Atom(9), holds }, 5);
                    ask(vec![Fact { rel, lhs: Expr::Atom(9), rhs: e.clone(), holds }], fact(Rel::Eq, e.clone(), Expr::Atom(9)), 5);
                }
            }
            for f in &all[i + 1..] {
                let (one, other) = (fact(Rel::Lt, e.clone(), Expr::Atom(8)), fact(Rel::Lt, f.clone(), Expr::Atom(8)));
                // The order counts, and which of them is the goal.
                ask(vec![one.clone(), other.clone()], one.clone(), 5);
                ask(vec![other.clone(), one.clone()], one.clone(), 5);
                ask(vec![one.clone()], other.clone(), 5);
                ask(vec![one], other, 6);
            }
        }
        assert!(count > 10_000);
    }

    #[test]
    fn a_question_is_worked_out_once_and_every_change_of_it_again() {
        let less = |a: u32, c: i64| fact(Rel::Lt, Expr::Atom(a), Expr::Const(c));
        questions();
        let ask = |hyps: &[Fact], goal: &Fact, steps: u64| (crate::prove_within(hyps, goal, steps), questions());
        let ((proved, steps), asked) = ask(&[less(0, 5)], &less(0, 6), 10_000);
        assert!(proved && steps > 0 && asked == (1, 1));
        assert_eq!(ask(&[less(0, 5)], &less(0, 6), 10_000), ((true, steps), (1, 0)));
        // The opposite answer is one bit away.
        assert!(!ask(&[less(0, 5)], &less(0, 4), 10_000).0 .0);
        assert!(!ask(&[less(1, 5)], &less(0, 6), 10_000).0 .0);
        assert!(!ask(&[Fact { holds: false, ..less(0, 5) }], &less(0, 6), 10_000).0 .0);
        assert_eq!(ask(&[less(0, 5)], &less(0, 6), 1), ((false, 1), (1, 1)));
        assert_eq!(ask(&[less(0, 5)], &less(0, 6), 10_000), ((true, steps), (1, 0)));
        // Another thread knows nothing of it.
        let there = std::thread::spawn(move || {
            let r = crate::prove_within(&[less(0, 5)], &less(0, 6), 10_000);
            (r, questions())
        });
        assert_eq!(there.join().expect("thread"), ((true, steps), (1, 1)));
    }

    #[test]
    fn what_is_kept_stays_small() {
        let long = |n: u32| (0..n).fold(Expr::Atom(n), |e, i| Expr::Add(b(e), b(Expr::Atom(i))));
        for i in 0..2_000 {
            let goal = fact(Rel::Lt, long(300), Expr::Const(i));
            answer(&[], &goal, 1);
        }
        KNOWN.with(|k| {
            let k = k.borrow();
            assert!(k.bytes <= MOST && k.bytes == k.answers.keys().map(|key| key.len()).sum::<usize>());
            assert!(k.answers.len() > 100);
        });
        assert!(write(&[], &fact(Rel::Lt, long(5_000), Expr::Const(0)), 1).is_none());
    }
}
