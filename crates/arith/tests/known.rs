//! Problems that were once not proved although they are easy, each with the reason why. And
//! the goals of the library and the examples that take the most work (`common/goals.txt`),
//! which have to be proved in any order of their facts and with others in scope.

mod common;
mod history;

use common::shapes::*;
use common::*;
use history::old_proves;
use vow_arith::{prove_width, prove_width_counted, Fact};

/// Proved within this many steps of the 400,000 that there are.
const STEPS: u64 = 60_000;

fn proved(hyps: &[Fact], goal: &Fact) -> bool {
    let (proved, steps) = prove_width_counted(64, hyps, goal);
    assert!(steps <= STEPS, "{steps} steps for {}", text::write(hyps, goal));
    proved
}

const FOUND: [(&str, &str); 12] = [
    // `par.merge` of std/par.vow, the last `continue`: the numbers of times that sums wrap
    // around, of which each has 2^64 as its coefficient, were eliminated before the lengths.
    ("the rest fits", "(le x0 (- x1 x2)) (eq (+ (+ x3 x0) x4) x1) (le 0 x3) (le x3 x1) (le x0 (- x1 x3)) (le 0 x0) (le 0 x4) (le 0 (- x4 1)) (eq x2 (+ x3 1))"),
    // An equation that made a residue simpler was not stated any more.
    ("a definition is kept", "(lt (+ x2 x2) (+ (+ x5 x5) 1)) (eq (- (+ x5 x1) 2) x6) (eq x2 x5) (lt (+ x6 x3) x2) (le (+ (+ x1 2) 1) (- x3 x5)) (lt x0 x6) (le x3 (+ x6 3))"),
    // Bounds that were taken back left a value outside of those that remained.
    ("facts in another order", "(le (- (+ x1 x1) x2) (+ x4 2)) (lt (- x1 x5) x1) (le (+ (- x3 x3) x4) x1) (eq (- (- x3 x4) x0) x5) (!eq (/ x1 2) x5) (lt x1 x3) (!eq x3 x0) (lt x4 (+ x1 x0)) (eq (- (+ x1 x1) x2) x4) (lt x1 x3)"),
    // Both sides are one number modulo 2^64 by the two equations. The second round had nothing
    // new to say, and that was the end before the equations were read as rules.
    ("equal modulo 2^64", "(!lt (+ x0 3) (- (- (+ (+ (+ (+ x1 x1) x1) x2) x2) x0) x0)) (lt (- x0 x1) 0) (eq (- (+ x1 x2) x0) x3) (eq (+ (+ x3 x3) x1) (+ x0 3))"),
    // Operations on values that are equal by a fact are equal.
    ("equal dividends", "(le (+ (% x2 3) 1) x1) (eq x0 x2) (lt (% x0 3) x1)"),
    ("equal dividends, no order", "(le (% x2 2) (% x1 2)) (eq x0 x2) (le (% x0 2) (% x1 2))"),
    ("equal sums below a remainder", "(le (+ (% (+ (- (- x0 1) x2) x0) 2) 1) x3) (le x3 x2) (eq x3 (- x0 1)) (le (+ (% (+ (- x3 x2) x0) 2) 1) x3)"),
    ("equal choices", "(eq (/ (if (lt x0 0) x1 x2) 3) (/ (if (lt x0 0) x3 x2) 3)) (eq x1 x3)"),
    // Neither unknown is a whole number, and the difference of the two has to be split.
    ("a multiple of a difference", "(lt (- 3 x0) (+ (* 5 (- x0 x1)) 1)) (!le (* 5 (- x0 x1)) 2) (le 0 x0) (le 5 x1) (lt (- x1 (- x0 3)) 0)"),
    // A bound that two constraints give only together.
    ("the greatest number", "(eq x0 9223372036854775807) (!lt x0 (+ x0 1))"),
    ("the greatest number, used", "(le x0 (* x0 (and x0 1))) (!lt x0 (+ x0 1)) (eq -1 (- (/ 2 x0) 2))"),
    // Facts that do not matter, each of them a disjunction.
    ("many disequations", "(lt x0 x3) (lt x0 x1) (le x1 x2) (lt x2 x3) (!eq x4 x5) (!eq x5 x6) (!eq x6 x7) (!eq x7 x8) (!eq x8 x9) (!eq x9 x10) (!eq x10 x11) (!eq x11 x12) (!eq x12 x13) (!eq x13 x14) (!eq x14 x15) (!eq x15 x16)"),
];

#[test]
fn problems_that_were_not_proved() {
    for (name, line) in FOUND {
        let (hyps, goal) = text::read(line);
        assert!(proved(&hyps, &goal), "{name}: {line}");
        let mut rng = Rng::new(7);
        let mut hyps = hyps.clone();
        for _ in 0..20 {
            shuffle(&mut rng, &mut hyps);
            assert!(proved(&hyps, &goal), "{name}, in another order: {}", text::write(&hyps, &goal));
        }
    }
}

/// `f` with 100 added to the number of every unknown.
fn about_others(f: &Fact) -> Fact {
    fn go(e: &Expr) -> Expr {
        match e {
            Expr::Atom(v) => a(v + 100),
            Expr::Flag(v) => flag(v + 100),
            _ => map(e, &mut |x| go(x)),
        }
    }
    map_fact(f, &mut |e| go(e))
}

/// The goals of real programs, in the order of the program and in others, with the facts of
/// another goal in scope, and what the solver before this one proved with a fact less.
#[test]
fn goals_of_real_programs() {
    let goals: Vec<_> = include_str!("common/goals.txt").lines().map(text::read).collect();
    assert!(goals.len() > 200);
    let mut rng = Rng::new(3);
    for (k, (hyps, goal)) in goals.iter().enumerate() {
        assert!(proved(hyps, goal), "{}", text::write(hyps, goal));
        let mut more = hyps.clone();
        more.extend(goals[(k + 37) % goals.len()].0.iter().map(about_others));
        shuffle(&mut rng, &mut more);
        assert!(proved(&more, goal), "with others: {}", text::write(&more, goal));
        for i in 0..hyps.len() {
            let mut fewer = hyps.clone();
            fewer.remove(i);
            if old_proves(64, &fewer, goal) {
                assert!(proved(&fewer, goal), "with a fact less: {}", text::write(&fewer, goal));
            }
        }
    }
}

/// `x != 0 && x != 1 && ..` with `n` parts, as a fact.
fn long(n: i64) -> Fact {
    let part = |i| Fact { rel: Rel::Eq, lhs: a(0), rhs: Expr::Const(i), holds: false };
    let first = Expr::If(Box::new(part(n)), Box::new(Expr::Const(1)), Box::new(Expr::Const(0)));
    let all = (0..n).rev().fold(first, |rest, i| Expr::If(Box::new(part(i)), Box::new(rest), Box::new(Expr::Const(0))));
    Fact { rel: Rel::Eq, lhs: all, rhs: Expr::Const(1), holds: true }
}

/// A goal that is a hypothesis is proved, also when it is larger than what the solver takes apart; one that is only like it is not.
#[test]
fn a_hypothesis_of_any_length() {
    for n in [3, 150, 1500] {
        let fact = long(n);
        assert!(proved(&[lt(a(1), a(2)), fact.clone()], &fact), "{n}");
        assert!(!proved(std::slice::from_ref(&fact), &long(n + 1)), "{n}");
        assert!(!proved(std::slice::from_ref(&fact), &Fact { holds: false, ..fact.clone() }), "{n}");
        assert!(!proved(&[], &fact), "{n}");
    }
    let fact = long(3);
    assert!(!prove_width(65, std::slice::from_ref(&fact), &fact));
}
