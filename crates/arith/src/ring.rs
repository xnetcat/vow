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
use crate::num::Poly;
use crate::{Budget, Expr, Fact, Rel, MAX_NODES};

/// Whether `goal` follows from the equations in `hyps` in this way. `None` when something is too large.
pub(crate) fn follows(bits: u32, hyps: &[Fact], goal: &Fact, budget: &mut Budget) -> Option<bool> {
    let mut r = Ring { mask: u64::MAX.checked_shr(64u32.checked_sub(bits)?)?, parts: HashMap::new() };
    let small = |f: &Fact| {
        let mut left = MAX_NODES;
        shallow(&f.lhs, &mut left, 0) && shallow(&f.rhs, &mut left, 0)
    };
    if !(goal.holds && goal.rel == Rel::Eq && small(goal) && (multiplies(&goal.lhs) || multiplies(&goal.rhs))) {
        return Some(false);
    }
    let mut goal = r.difference(goal, budget)?;
    // Each with the place of its odd coefficient, which is 1. No other one has a term with the same product.
    let mut known: Vec<(Vec<usize>, Poly)> = Vec::new();
    for h in hyps.iter().filter(|h| h.holds && h.rel == Rel::Eq && small(h)) {
        let Some(mut p) = r.difference(h, budget) else { continue };
        for (m, q) in &known {
            p = r.without(&p, m, q, budget)?;
        }
        let Some((m, c)) = p.terms.iter().rev().find(|(m, c)| !m.is_empty() && c % 2 == 1).cloned() else { continue };
        let p = Poly { terms: Vec::new() }.add_scaled(&p, inverse(c), r.mask)?;
        for (_, q) in &mut known {
            *q = r.without(q, &m, &p, budget)?;
        }
        goal = r.without(&goal, &m, &p, budget)?;
        known.push((m, p));
    }
    Some(goal.terms.is_empty())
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
    mask: u64,
    /// The variables for the terms that are no sums or products. Equal terms have the same value.
    parts: HashMap<&'e Expr, usize>,
}

impl<'e> Ring<'e> {
    fn difference(&mut self, f: &'e Fact, budget: &mut Budget) -> Option<Poly> {
        let (a, b) = (self.poly(&f.lhs, budget)?, self.poly(&f.rhs, budget)?);
        a.add_scaled(&b, u64::MAX, self.mask)
    }

    fn poly(&mut self, e: &'e Expr, budget: &mut Budget) -> Option<Poly> {
        let p = match e {
            Expr::Const(k) => Poly::constant(k.cast_unsigned(), self.mask),
            Expr::Add(a, b) => self.poly(a, budget)?.add_scaled(&self.poly(b, budget)?, 1, self.mask)?,
            Expr::Sub(a, b) => self.poly(a, budget)?.add_scaled(&self.poly(b, budget)?, u64::MAX, self.mask)?,
            Expr::Mul(a, b) => self.poly(a, budget)?.mul(&self.poly(b, budget)?, self.mask)?,
            _ => {
                let next = self.parts.len();
                Poly::var(*self.parts.entry(e).or_insert(next))
            }
        };
        budget.charge(p.terms.len())?;
        Some(p)
    }

    /// `p` minus the multiple of `q`, which has the term `1 * m`, that takes the term with `m` out of it.
    fn without(&self, p: &Poly, m: &[usize], q: &Poly, budget: &mut Budget) -> Option<Poly> {
        budget.charge(p.terms.len())?;
        match p.terms.iter().find(|t| t.0 == m) {
            Some((_, c)) => p.add_scaled(q, c.wrapping_neg(), self.mask),
            None => Some(p.clone()),
        }
    }
}
