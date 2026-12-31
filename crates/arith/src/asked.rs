//! The questions that this thread asked before, with their answers. The checkers ask the same one several times: the kernel while
//! it looks for the laws that a proof needs and while it searches, and the second checker about each proof again.
//!
//! The solver is a function of the hypotheses in their order, the goal and the steps it may take, and has no state. The key is
//! all three, written out so that no two questions have the same bytes ([`write`]), and it is compared in full: an answer
//! is only given for the question that it was found for. What was forgotten is worked out again.
//!
//! What the solver wrote down about a proof is kept with the answer, so that the second checker, which reads the certificate, does not make
//! the solver find it again. The certificate is made when somebody asks for it, and until the first time that somebody does, as without
//! a second checker, nothing is kept for it.

use std::cell::RefCell;

use crate::num::Map;
use crate::trace::FEW_NODES;
use crate::{worked_out, Exact, Expr, Fact, Rel, Told, MAX_STEPS};

/// The bytes of all keys and certificates together. When they would be more, everything is forgotten.
const MOST: usize = 4 << 20;
/// The bytes of a question that is remembered.
const LONGEST: usize = 1 << 15;

/// The bytes of all proofs that are not written yet. When they would be more, these are forgotten.
const MOST_LATER: usize = 16 << 20;

/// Whether it was proved, and the steps that took, and the proof.
struct Answer {
    proved: bool,
    steps: u64,
    proof: Proof,
}

enum Proof {
    /// There is none, or it was not asked for or is forgotten.
    None,
    Later(Box<Told>),
    Written(Box<[u8]>),
}

#[derive(Default)]
struct Known {
    answers: Map<Box<[u8]>, Answer>,
    bytes: usize,
    /// The bytes of the proofs that are not written yet.
    later: usize,
    /// Whether somebody asked for a certificate.
    wanted: bool,
    /// The questions that were asked, and how many of them were worked out.
    count: (u64, u64),
    /// How often somebody asked for a certificate.
    certificates: u64,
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

/// How often this thread asked for a certificate since the last call of this. The second checker reads each that it gets.
#[doc(hidden)]
pub fn certificates() -> u64 {
    KNOWN.with(|k| std::mem::take(&mut k.borrow_mut().certificates))
}

/// Whether the solver proves `goal` in this many steps, and those it took. This depends on nothing else, whatever was asked before.
pub(crate) fn answer(hyps: &[Fact], goal: &Fact, steps: u64) -> (bool, u64) {
    let key = write(hyps, goal, steps, |_, a| a);
    known(key.as_deref()).unwrap_or_else(|| found(key.as_deref(), hyps, goal, steps))
}

/// [`answer`] to the same question with new numbers for its unknowns. The facts are copied only if it was not asked before.
pub(crate) fn answer_from(hyps: &[&Fact], goal: &Fact, steps: u64) -> (bool, u64) {
    let mut names = [Names::default(), Names::default()];
    let key = write(hyps.iter().copied(), goal, steps, |flag, a| if flag { names[1].of(a) } else { names[0].of(a) });
    known(key.as_deref()).unwrap_or_else(|| {
        let (hyps, goal) = numbered(hyps, goal);
        found(key.as_deref(), &hyps, &goal, steps)
    })
}

/// The answer to the question with this key, if it was asked before. Every question of this thread comes through here and is counted.
fn known(key: Option<&[u8]>) -> Option<(bool, u64)> {
    KNOWN.with(|k| {
        let mut k = k.borrow_mut();
        k.count.0 = k.count.0.saturating_add(1);
        k.answers.get(key?).map(|a| (a.proved, a.steps))
    })
}

/// The answer from the solver.
fn found(key: Option<&[u8]>, hyps: &[Fact], goal: &Fact, steps: u64) -> (bool, u64) {
    let wanted = KNOWN.with(|k| k.borrow().wanted);
    // If this panics, nothing is kept. A certificate is for a question with all steps only ([`certificate`]).
    let tell = wanted && key.is_some() && steps == MAX_STEPS;
    let mut told = Told::new(false, FEW_NODES);
    let (proved, taken) = worked_out(64, hyps, goal, steps, tell.then_some(&mut told));
    let proof = if tell && proved && !told.lost { Proof::Later(Box::new(told)) } else { Proof::None };
    KNOWN.with(|k| k.borrow_mut().keep(key, Answer { proved, steps: taken, proof }));
    (proved, taken)
}

impl Known {
    /// Keeps what was just worked out.
    fn keep(&mut self, key: Option<&[u8]>, answer: Answer) {
        self.count.1 = self.count.1.saturating_add(1);
        let Some(key) = key else { return };
        if self.bytes.saturating_add(key.len()) > MOST {
            self.answers.clear();
            (self.bytes, self.later) = (0, 0);
        }
        self.bytes = self.bytes.saturating_add(key.len());
        if let Proof::Later(told) = &answer.proof {
            let size = told.size();
            if self.later.saturating_add(size) > MOST_LATER {
                self.answers.values_mut().filter(|a| matches!(a.proof, Proof::Later(_))).for_each(|a| a.proof = Proof::None);
                self.later = 0;
            }
            self.later = self.later.saturating_add(size);
        }
        self.answers.insert(key.into(), answer);
    }

    /// The certificate for the question with this key, if its proof is still here and can be told.
    /// It is kept if there is room.
    fn certificate(&mut self, key: &[u8]) -> Option<Vec<u8>> {
        let proof = &mut self.answers.get_mut(key)?.proof;
        match std::mem::replace(proof, Proof::None) {
            Proof::None => None,
            Proof::Written(bytes) => {
                let out = bytes.to_vec();
                *proof = Proof::Written(bytes);
                Some(out)
            }
            Proof::Later(told) => {
                self.later = self.later.saturating_sub(told.size());
                let out = told.written()?;
                let bytes = self.bytes.saturating_add(out.len());
                if bytes <= MOST {
                    self.bytes = bytes;
                    *proof = Proof::Written(out.as_slice().into());
                }
                Some(out)
            }
        }
    }
}

/// A certificate for `goal`, if the solver proves it. The solver does not work again on what it was asked before.
pub(crate) fn certificate(hyps: &[Fact], goal: &Fact) -> Option<Vec<u8>> {
    KNOWN.with(|k| {
        let mut k = k.borrow_mut();
        (k.wanted, k.certificates) = (true, k.certificates.saturating_add(1));
    });
    if let Some(key) = write(hyps, goal, MAX_STEPS, |_, a| a) {
        if !known(Some(&key)).unwrap_or_else(|| found(Some(&key), hyps, goal, MAX_STEPS)).0 {
            return None;
        }
        if let Some(told) = KNOWN.with(|k| k.borrow_mut().certificate(&key)) {
            return Some(told);
        }
    }
    // A question that is too long to be remembered, a proof that was forgotten or has many steps, or one that cannot be told: there may be
    // another one that can.
    KNOWN.with(|k| {
        let mut k = k.borrow_mut();
        k.count = (k.count.0.saturating_add(1), k.count.1.saturating_add(1));
    });
    crate::certificate_width(64, hyps, goal)
}

/// The question as bytes: a tag for each node in front of its parts, whose number the tag says, and numbers that say where they end.
/// So they can be read back in one way only, and two questions with the same bytes are the same. `None` if they are too many.
/// `name` says which number an unknown has, or a truth value if its first argument is `true`: another number for each.
fn write<'f>(
    hyps: impl IntoIterator<Item = &'f Fact>,
    goal: &'f Fact,
    steps: u64,
    mut name: impl FnMut(bool, u32) -> u32,
) -> Option<Vec<u8>> {
    enum Part<'a> {
        Fact(&'a Fact),
        Expr(&'a Expr),
    }
    let mut out = Vec::with_capacity(256);
    short(steps, &mut out);
    // The goal is first, and what follows a fact is another one, so the number of hypotheses is known from the end.
    let mut todo: Vec<Part> = Vec::with_capacity(16);
    for fact in [goal].into_iter().chain(hyps) {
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
                    // The sign is the last bit, so that a small number is a short one.
                    short((*c << 1 ^ *c >> 63) as u64, &mut out);
                    continue;
                }
                Expr::Atom(a) => {
                    out.push(17);
                    short(name(false, *a).into(), &mut out);
                    continue;
                }
                Expr::Flag(a) => {
                    out.push(18);
                    short(name(true, *a).into(), &mut out);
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

/// Seven bits in each byte, the lowest first. All but the last byte have the highest bit set.
fn short(mut n: u64, out: &mut Vec<u8>) {
    while n >= 0x80 {
        out.push(n as u8 | 0x80);
        n >>= 7;
    }
    out.push(n as u8);
}

/// New numbers in the order in which the old ones come. Two of them never get the same.
#[derive(Default)]
struct Names {
    first: Vec<u32>,
    /// All of them, when they are many.
    all: Map<u32, u32>,
}

impl Names {
    /// How many are looked through one by one.
    const FEW: usize = 24;

    fn of(&mut self, a: u32) -> u32 {
        let next = u32::try_from(self.first.len()).unwrap_or(u32::MAX);
        if self.first.len() < Self::FEW {
            if let Some(n) = self.first.iter().position(|b| *b == a) {
                return u32::try_from(n).unwrap_or(u32::MAX);
            }
        } else {
            if self.all.is_empty() {
                self.all.extend(self.first.iter().copied().zip(0..));
            }
            if let Some(n) = self.all.get(&a) {
                return *n;
            }
            self.all.insert(a, next);
        }
        self.first.push(a);
        next
    }
}

/// An expression of two parts.
type Pair = fn(Box<Expr>, Box<Expr>) -> Expr;

/// The question that [`answer_from`] has the key of.
fn numbered(hyps: &[&Fact], goal: &Fact) -> (Vec<Fact>, Fact) {
    fn fact(f: &Fact, names: &mut [Names; 2]) -> Fact {
        Fact { rel: f.rel, lhs: expr(&f.lhs, names), rhs: expr(&f.rhs, names), holds: f.holds }
    }
    fn expr(e: &Expr, names: &mut [Names; 2]) -> Expr {
        let [atoms, flags] = &mut *names;
        let (mk, a, b): (Pair, _, _) = match e {
            Expr::Const(c) => return Expr::Const(*c),
            Expr::Atom(a) => return Expr::Atom(atoms.of(*a)),
            Expr::Flag(a) => return Expr::Flag(flags.of(*a)),
            Expr::If(c, a, b) => {
                let c = fact(c, names);
                let a = expr(a, names);
                return Expr::If(Box::new(c), Box::new(a), Box::new(expr(b, names)));
            }
            Expr::Add(a, b) => (Expr::Add, a, b),
            Expr::Sub(a, b) => (Expr::Sub, a, b),
            Expr::Mul(a, b) => (Expr::Mul, a, b),
            Expr::Div(a, b) => (Expr::Div, a, b),
            Expr::Rem(a, b) => (Expr::Rem, a, b),
            Expr::And(a, b) => (Expr::And, a, b),
            Expr::Or(a, b) => (Expr::Or, a, b),
            Expr::Xor(a, b) => (Expr::Xor, a, b),
            Expr::Shl(a, b) => (Expr::Shl, a, b),
            Expr::ShrU(a, b) => (Expr::ShrU, a, b),
            Expr::ShrS(a, b) => (Expr::ShrS, a, b),
        };
        let a = expr(a, names);
        mk(Box::new(a), Box::new(expr(b, names)))
    }
    let mut names = [Names::default(), Names::default()];
    let goal = fact(goal, &mut names);
    (hyps.iter().map(|h| fact(h, &mut names)).collect(), goal)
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

    /// A certificate that would be more than [`MOST`] with all others is given back, and not kept.
    #[test]
    fn a_certificate_is_kept_only_if_there_is_room() {
        let less = |a: u32, b: u32| fact(Rel::Lt, Expr::Atom(a), Expr::Atom(b));
        let (hyps, goal) = ([less(0, 1), less(1, 2)], less(0, 2));
        let key = write(&hyps, &goal, MAX_STEPS, |_, a| a).expect("short");
        let all = certificate(&hyps, &goal).expect("proved");
        for (room, kept) in [(all.len(), true), (all.len() - 1, false), (0, false)] {
            let mut k = KNOWN.with(|k| k.replace(Known { wanted: true, ..Known::default() }));
            assert!(answer(&hyps, &goal, MAX_STEPS).0);
            k = KNOWN.with(|now| now.replace(k));
            assert!(matches!(k.answers[&key[..]].proof, Proof::Later(_)));
            k.bytes = MOST - room;
            assert_eq!(k.certificate(&key).as_ref(), Some(&all), "{room}");
            assert_eq!((matches!(k.answers[&key[..]].proof, Proof::Written(_)), k.bytes), (kept, if kept { MOST } else { MOST - room }));
            assert_eq!(k.later, 0);
        }
    }

    /// With new numbers the key is the one of the question that the solver gets, and that is the same question: two unknowns stay two, also when
    /// there are many, and a truth value stays apart from an unknown.
    #[test]
    fn new_numbers_make_the_same_question() {
        let less = |a: Expr, b: Expr| fact(Rel::Lt, a, b);
        let (n, f) = (Expr::Atom, Expr::Flag);
        for many in [2u32, 23, 24, 25, 26, 90] {
            // The unknowns 1000, 999, .. and the truth values with the same numbers.
            let chain: Vec<Fact> =
                (0..many).flat_map(|i| [less(n(1000 - i), n(999 - i)), less(f(1000 - i), n(1000 - i)), less(n(999 - i), f(5))]).collect();
            let goal = less(n(1000), n(1000 - many));
            let hyps: Vec<&Fact> = chain.iter().collect();
            let mut names = [Names::default(), Names::default()];
            let key = write(hyps.iter().copied(), &goal, 9, |flag, a| names[usize::from(flag)].of(a)).expect("short");
            let (new, new_goal) = numbered(&hyps, &goal);
            assert_eq!(key, write(&new, &new_goal, 9, |_, a| a).expect("short"));
            // One to one, and from 0.
            let [mut atoms, mut flags] = names.map(|n| n.first);
            assert_eq!((atoms[..2].to_vec(), flags[0], new_goal), (vec![1000, 1000 - many], 1000, less(n(0), n(1))));
            assert_eq!(new[1], less(f(0), n(0)));
            let count = |all: &mut Vec<u32>| {
                all.sort_unstable();
                all.dedup();
                all.len()
            };
            let many = many as usize;
            assert_eq!((count(&mut atoms), count(&mut flags)), (many + 1, many + 1));
            // Again with other numbers it is one that was asked.
            crate::questions();
            let (proved, steps) = answer_from(&hyps, &goal, MAX_STEPS);
            assert_eq!(proved, answer(&chain, &goal, MAX_STEPS).0);
            let copy: Vec<&Fact> = new.iter().collect();
            assert_eq!(answer_from(&copy, &less(n(0), n(1)), MAX_STEPS), (proved, steps));
            assert_eq!(crate::questions(), (3, 2));
        }
        // What does not follow does not follow after numbering either.
        let known = less(n(7), n(3));
        assert!(!answer_from(&[&known], &less(n(3), n(7)), MAX_STEPS).0);
        assert!(!answer_from(&[&known], &less(f(7), n(3)), MAX_STEPS).0);
        assert!(!answer_from(&[&known], &less(n(7), n(4)), MAX_STEPS).0);
        assert!(answer_from(&[&known], &known, MAX_STEPS).0);
    }

    #[test]
    fn two_questions_are_never_written_the_same() {
        let mut seen: HashMap<Vec<u8>, (Vec<Fact>, Fact, u64)> = HashMap::new();
        let mut count = 0;
        let mut ask = |hyps: Vec<Fact>, goal: Fact, steps: u64| {
            count += 1;
            let old = seen.insert(write(&hyps, &goal, steps, |_, a| a).expect("short"), (hyps.clone(), goal.clone(), steps));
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
    fn a_certificate_is_made_from_the_proof_that_was_found() {
        let less = |a: u32, c: i64| fact(Rel::Lt, Expr::Atom(a), Expr::Const(c));
        let ask = |c: i64| crate::prove(&[less(0, c)], &less(0, c + 1));
        questions();
        // Nobody asked for one yet: nothing is kept, and the first one is found again.
        assert!(ask(0));
        assert!(KNOWN.with(|k| k.borrow().later) == 0 && questions() == (1, 1));
        let first = certificate(&[less(0, 0)], &less(0, 1));
        assert!(first.is_some() && questions() == (2, 1));
        assert!(ask(1) && KNOWN.with(|k| k.borrow().later) > 0);
        let made = certificate(&[less(0, 1)], &less(0, 2));
        assert_eq!(questions(), (2, 1));
        assert!(made.is_some() && made == crate::certificate_width(64, &[less(0, 1)], &less(0, 2)));
        assert_eq!((certificate(&[less(0, 1)], &less(0, 2)), KNOWN.with(|k| k.borrow().later)), (made, 0));
        // One that is not proved has none, and that is remembered too.
        assert_eq!((certificate(&[less(0, 5)], &less(0, 4)), certificate(&[less(0, 5)], &less(0, 4))), (None, None));
        assert_eq!(questions(), (3, 1));
    }

    #[test]
    fn what_is_kept_stays_small() {
        // Proofs that nobody reads.
        certificate(&[], &fact(Rel::Lt, Expr::Const(0), Expr::Const(1)));
        for i in 0..3_000 {
            let mut hyps: Vec<Fact> = (0..20).map(|n| fact(Rel::Le, Expr::Atom(n), Expr::Atom(n + 1))).collect();
            hyps.push(fact(Rel::Lt, Expr::Atom(21), Expr::Const(i)));
            assert!(crate::prove(&hyps, &fact(Rel::Le, Expr::Atom(0), Expr::Atom(20))));
        }
        KNOWN.with(|k| {
            let k = k.borrow();
            let sizes = k.answers.values().map(|a| if let Proof::Later(told) = &a.proof { told.size() } else { 0 });
            assert!(k.later > 0 && k.later <= MOST_LATER && k.later == sizes.sum::<usize>());
        });

        let long = |n: u32| (0..n).fold(Expr::Atom(n), |e, i| Expr::Add(b(e), b(Expr::Atom(i))));
        for i in 0..2_000 {
            let goal = fact(Rel::Lt, long(300), Expr::Const(i));
            answer(&[], &goal, 1);
        }
        KNOWN.with(|k| {
            let k = k.borrow();
            let written = |a: &Answer| if let Proof::Written(bytes) = &a.proof { bytes.len() } else { 0 };
            assert!(k.bytes <= MOST && k.bytes == k.answers.iter().map(|(key, a)| key.len() + written(a)).sum::<usize>());
            assert!(k.answers.len() > 100);
        });
        assert!(write(&[], &fact(Rel::Lt, long(10_000), Expr::Const(0)), 1, |_, a| a).is_none());
    }
}
