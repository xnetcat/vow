//! Equations of polynomials (step 0 of the procedure in `lib.rs`): a goal `a == b` with products that is the sum of the hypotheses
//! that are equations, each times a number.
//!
//! A term made of literals, `+`, `-` and `*` is congruent modulo `2^bits` to a polynomial over its other parts, and two values of the
//! width are equal exactly when they are congruent. So every hypothesis `x == y` says that the polynomial `x - y` is 0 modulo
//! `2^bits` for the assignment `s` of `lib.rs`. One with an odd coefficient `c` at a product `m` of variables is `m = -c^-1 rest`, as
//! an odd number has an inverse, and `m` is replaced by that wherever it is a term of its own. What the steps keep true: a
//! polynomial that was congruent to 0 still is one, and the polynomial of the goal has the value it had. When that polynomial is
//! nothing in the end, the value of `a - b` is congruent to 0.

use std::collections::HashMap;

use crate::form::shallow;
use crate::form::Form;
use crate::num::Poly;
use crate::trace::{Factor, Id, Node, Op, TermNode, Tid, Trace, What, PLAIN};
use crate::{Budget, Expr, Fact, Out, Rel, MAX_NODES};

/// Whether `goal` follows from the equations in `hyps` in this way. `None` when something is too large.
pub(crate) fn follows(bits: u32, hyps: &[Fact], goal: &Fact, budget: &mut Budget, out: Out) -> Option<bool> {
    let mask = u64::MAX.checked_shr(64u32.checked_sub(bits)?)?;
    let small = |f: &Fact| {
        let mut left = MAX_NODES;
        shallow(&f.lhs, &mut left, 0) && shallow(&f.rhs, &mut left, 0)
    };
    if !(goal.holds && goal.rel == Rel::Eq && small(goal) && (multiplies(&goal.lhs) || multiplies(&goal.rhs))) {
        return Some(false);
    }
    let mut r = Ring { bits, mask, parts: HashMap::new(), trace: Trace::new(out.is_some()) };
    let sides = goal;
    let (mut goal, ends, mut why) = r.difference(goal, budget)?;
    // Each with the place of its odd coefficient, which is 1. No other one has a term with the same product.
    // The fact with each says that `2^bits` divides it.
    let mut known: Vec<(Vec<usize>, Poly, Id)> = Vec::new();
    for (n, h) in (1..).zip(hyps).filter(|(_, h)| h.holds && h.rel == Rel::Eq && small(h)) {
        let Some((p, _, own)) = r.difference(h, budget) else { continue };
        let given = r.trace.given(n);
        let given = r.trace.piece(given, 0);
        let mut p = (p, r.trace.divides(bits, || [(given, 1), (own, -1)]));
        for (m, q, of) in &known {
            p = r.without(p, m, (q, *of), budget)?;
        }
        let (p, own) = p;
        let Some((m, c)) = p.terms.iter().rev().find(|(m, c)| !m.is_empty() && c % 2 == 1).cloned() else { continue };
        let p = Poly { terms: Vec::new() }.add_scaled(&p, inverse(c), r.mask)?;
        let own = r.trace.divides(bits, || [(own, i128::from(inverse(c)))]);
        for (_, q, of) in &mut known {
            (*q, *of) = r.without((std::mem::take(q), *of), &m, (&p, own), budget)?;
        }
        // The two sides less the polynomial: what is taken from the one is added to the other.
        let before = goal.terms.iter().find(|t| t.0 == m).map_or(0, |t| t.1);
        goal = r.without((goal, PLAIN), &m, (&p, PLAIN), budget)?.0;
        why = r.trace.divides(bits, || [(why, 1), (own, i128::from(before))]);
        known.push((m, p, own));
    }
    let Some(out) = out.filter(|_| goal.terms.is_empty()) else { return Some(goal.terms.is_empty()) };
    // The two sides are congruent and of the width.
    let end = r.apart(ends, why);
    let mut given: Vec<(usize, Form)> = Vec::new();
    for (n, f, holds) in (1..).zip(hyps).map(|(n, h)| (n, h, true)).chain([(0, sides, false)]) {
        given.extend(crate::form::when(bits, f, holds).map(|f| (n, f)));
    }
    Some(out.steps(|bytes| crate::write::steps(bits, &r.trace, &given, end, bytes)))
}

/// Whether there is a product of two terms that are no literals.
fn multiplies(e: &Expr) -> bool {
    match e {
        Expr::Mul(a, b) => (!matches!(**a, Expr::Const(_)) && !matches!(**b, Expr::Const(_))) || multiplies(a) || multiplies(b),
        Expr::Add(a, b) | Expr::Sub(a, b) => multiplies(a) || multiplies(b),
        _ => false,
    }
}

/// The number `x` with `c * x = 1` modulo `2^64`, for an odd `c`: each round doubles the number of low bits that are right.
fn inverse(c: u64) -> u64 {
    (0..6).fold(c, |x, _| x.wrapping_mul(2u64.wrapping_sub(c.wrapping_mul(x))))
}

struct Ring<'e> {
    bits: u32,
    mask: u64,
    /// The variables for the terms that are no sums or products. Equal terms have the same value.
    parts: HashMap<&'e Expr, usize>,
    trace: Trace,
}

/// A term as a polynomial, its number in the trace, and that `2^bits` divides the term less the polynomial.
type Read = (Poly, Tid, Id);

impl<'e> Ring<'e> {
    /// One side less the other, the two, and that `2^bits` divides what they are less the polynomial.
    #[allow(clippy::type_complexity)]
    fn difference(&mut self, f: &'e Fact, budget: &mut Budget) -> Option<(Poly, (Tid, Tid), Id)> {
        let (a, b) = (self.poly(&f.lhs, budget)?, self.poly(&f.rhs, budget)?);
        let why = self.trace.divides(self.bits, || [(a.2, 1), (b.2, -1)]);
        Some((a.0.add_scaled(&b.0, u64::MAX, self.mask)?, (a.1, b.1), why))
    }

    fn poly(&mut self, e: &'e Expr, budget: &mut Budget) -> Option<Read> {
        let mut ring_op = |s: &mut Self, op: Op, a: &'e Expr, b: &'e Expr| {
            let (a, b) = (s.poly(a, budget)?, s.poly(b, budget)?);
            let of = s.trace.term(|| TermNode::Op(op, a.1, b.1));
            let whole = s.trace.wrap(of);
            let sign: i128 = if op == Op::Sub { -1 } else { 1 };
            let (x, y) = match op {
                Op::Mul => {
                    let x = if a.2 == PLAIN { PLAIN } else { s.trace.add(|| Node::Times(a.2, Factor::Value(b.1))) };
                    (x, if b.2 == PLAIN { PLAIN } else { s.trace.add(|| Node::Times(b.2, Factor::Poly(a.0.clone()))) })
                }
                _ => (a.2, b.2),
            };
            let why = s.trace.divides(s.bits, || [(whole, 1), (x, 1), (y, sign)]);
            let p =
                if op == Op::Mul { a.0.mul(&b.0, s.mask)? } else { a.0.add_scaled(&b.0, u64::from(sign < 0).wrapping_neg() | 1, s.mask)? };
            Some((p, of, why))
        };
        let p = match e {
            Expr::Const(k) => (Poly::constant(k.cast_unsigned(), self.mask), self.trace.term(|| TermNode::Const(*k)), PLAIN),
            Expr::Add(a, b) => ring_op(self, Op::Add, a, b)?,
            Expr::Sub(a, b) => ring_op(self, Op::Sub, a, b)?,
            Expr::Mul(a, b) => ring_op(self, Op::Mul, a, b)?,
            _ => {
                let next = self.parts.len();
                let v = *self.parts.entry(e).or_insert(next);
                let of = if self.trace.on { self.trace.expr(e) } else { 0 };
                if v == next {
                    self.trace.var(|| What::Value(of));
                }
                (Poly::var(v), of, PLAIN)
            }
        };
        budget.charge(p.0.terms.len())?;
        Some(p)
    }

    /// `p` minus the multiple of `q`, which has the term `1 * m`, that takes the term with `m` out of it. With facts that say that both are
    /// divided by `2^bits`.
    fn without(&mut self, p: (Poly, Id), m: &[usize], q: (&Poly, Id), budget: &mut Budget) -> Option<(Poly, Id)> {
        budget.charge(p.0.terms.len())?;
        match p.0.terms.iter().find(|t| t.0 == m) {
            Some((_, c)) => {
                let why = self.trace.divides(self.bits, || [(p.1, 1), (q.1, i128::from(c.wrapping_neg()))]);
                Some((p.0.add_scaled(q.0, c.wrapping_neg(), self.mask)?, why))
            }
            None => Some(p),
        }
    }

    /// The contradiction that two values of the width are not equal, whose difference `2^bits` divides.
    fn apart(&mut self, (a, b): (Tid, Tid), by: Id) -> Id {
        let mut range = |t: Tid| [false, true].map(|greatest| self.trace.range(t, greatest));
        let ([a_low, a_high], [b_low, b_high]) = (range(a), range(b));
        let x = || What::Sum(vec![(What::Value(a), 1), (What::Value(b), -1)]);
        let zero = self.trace.close(self.bits, [(by, 1)], [(a_high, 1), (b_low, 1)], [(b_high, 1), (a_low, 1)], x);
        let given = self.trace.given(0);
        let of = self.trace.piece(given, 0);
        self.trace.not_zero(of, &Vec::new(), zero)
    }
}
