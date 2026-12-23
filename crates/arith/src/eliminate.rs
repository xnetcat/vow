//! Refuting systems of linear constraints over the integers: substitution through
//! equalities, then Fourier-Motzkin elimination with integer tightening. See step 5 of the
//! crate documentation.

use crate::num::{div_ceil, gcd, Lin};
use crate::Budget;
use std::collections::btree_map::{BTreeMap, Entry};

/// Constraints alive at once during elimination.
const MAX_CONSTRAINTS: usize = 400;

/// `form <= 0` divided by the greatest common divisor of its coefficients, the constant
/// rounded up: every integer solution of the one is a solution of the other.
fn tighten(c: Lin) -> Option<Lin> {
    let g = i128::try_from(c.gcd()).ok()?;
    if g <= 1 {
        return Some(c);
    }
    let terms = c.terms.iter().map(|&(v, a)| Some((v, a.checked_div(g)?))).collect::<Option<_>>()?;
    Some(Lin { terms, k: div_ceil(c.k, g)? })
}

/// `c` with its variable `v` removed by means of `eq = 0`, in which `v` has the coefficient
/// 1 or -1. `None` when the numbers become too large.
fn substitute(c: &Lin, eq: &Lin, v: usize) -> Option<Lin> {
    let a = c.coef(v);
    if a == 0 {
        return Some(c.clone());
    }
    // `c - (a / e) eq`, where 1 / e = e.
    c.add_scaled(eq, a.checked_mul(eq.coef(v))?.checked_neg()?)
}

/// Whether `eqs = 0` and `les <= 0` have no integer solution. `Some(false)` when no
/// contradiction was found, `None` when the budget ran out or the system grew too large.
///
/// A constraint whose numbers become too large is left out, which weakens the system.
pub(crate) fn refute(mut eqs: Vec<Lin>, mut les: Vec<Lin>, limit: usize, budget: &mut Budget) -> Option<bool> {
    let size = |cs: &[Lin]| cs.iter().map(|c| c.terms.len()).fold(1usize, usize::saturating_add);
    while let Some(i) = (0..eqs.len()).min_by_key(|&i| {
        let unit = eqs[i].terms.is_empty() || eqs[i].terms.iter().any(|t| t.1 == 1 || t.1 == -1);
        (!unit, eqs[i].terms.len())
    }) {
        let eq = eqs.swap_remove(i);
        let g = i128::try_from(eq.gcd()).ok()?;
        if g == 0 {
            if eq.k != 0 {
                return Some(true);
            }
            continue;
        }
        if eq.k.checked_rem(g)? != 0 {
            return Some(true);
        }
        let eq = eq.divided(g)?;
        // The latest variable: those of definitions rather than those of the problem.
        let Some(&(v, _)) = eq.terms.iter().rev().find(|t| t.1 == 1 || t.1 == -1) else {
            les.extend(eq.scale(-1));
            les.push(eq);
            continue;
        };
        budget.charge(size(&eqs).saturating_add(size(&les)))?;
        eqs = eqs.iter().filter_map(|c| substitute(c, &eq, v)).collect();
        les = les.iter().filter_map(|c| substitute(c, &eq, v)).collect();
    }
    let mut work = 0usize;
    let mut eliminated = 0u32;
    let mut rows: Vec<(Lin, Origins)> = Vec::with_capacity(les.len());
    for (i, c) in les.into_iter().enumerate() {
        rows.push((c, Origins::one(i)?));
    }
    loop {
        // Tighten each constraint and keep the strongest per left-hand side.
        let mut tight: BTreeMap<Vec<(usize, i128)>, (i128, Origins)> = BTreeMap::new();
        for (c, from) in rows {
            budget.charge(c.terms.len())?;
            let Some(c) = tighten(c) else { continue };
            if c.terms.is_empty() {
                if c.k > 0 {
                    return Some(true);
                }
                continue;
            }
            match tight.entry(c.terms) {
                Entry::Vacant(e) => {
                    e.insert((c.k, from));
                }
                Entry::Occupied(mut e) => {
                    let (k, old) = e.get();
                    if c.k > *k || c.k == *k && from.count() < old.count() {
                        e.insert((c.k, from));
                    }
                }
            }
        }
        if tight.len() > MAX_CONSTRAINTS {
            return None;
        }
        // Choosing the variable reads every coefficient.
        budget.charge(tight.keys().map(Vec::len).fold(1usize, usize::saturating_add))?;
        // Eliminate the variable that adds the fewest constraints.
        let mut signs: BTreeMap<usize, (usize, usize)> = BTreeMap::new();
        for t in tight.keys().flatten() {
            let e = signs.entry(t.0).or_default();
            let side = if t.1 > 0 { &mut e.0 } else { &mut e.1 };
            *side = side.saturating_add(1);
        }
        let added = |(p, n): (usize, usize)| p.saturating_mul(n).saturating_add(1024).saturating_sub(p).saturating_sub(n);
        let Some((&x, _)) = signs.iter().min_by_key(|(_, &s)| added(s)) else {
            return Some(false);
        };
        eliminated = eliminated.saturating_add(1);
        let (mut pos, mut neg, mut rest) = (Vec::new(), Vec::new(), Vec::new());
        for (terms, (k, from)) in tight {
            let c = Lin { terms, k };
            let a = c.coef(x);
            match a.signum() {
                1 => pos.push((a, c, from)),
                -1 => neg.push((a, c, from)),
                _ => rest.push((c, from)),
            }
        }
        work = work.saturating_add(pos.len().saturating_mul(neg.len()));
        if work > limit {
            return None;
        }
        for (a, p, pf) in &pos {
            for (b, q, qf) in &neg {
                let from = pf.with(qf);
                if from.count() > eliminated.saturating_add(1) {
                    continue;
                }
                budget.charge(p.terms.len().saturating_add(q.terms.len()))?;
                // (-b) p + a q, divided by gcd(a, b), has no x and positive multipliers.
                let g = i128::try_from(gcd(a.unsigned_abs(), b.unsigned_abs())).ok()?;
                let (up, down) = (b.checked_neg()?.checked_div(g)?, a.checked_div(g)?);
                rest.extend(p.scale(up).and_then(|p| p.add_scaled(q, down)).map(|c| (c, from)));
            }
        }
        rows = rest;
    }
}

/// The constraints of the first system that a combination is made of.
///
/// After eliminating `n` variables, a combination of more than `n + 1` of them follows from
/// the others (Kohler's rule), so it is left out: that keeps the number of constraints from
/// exploding. Leaving one out is never wrong, only weaker.
#[derive(Clone, Copy)]
struct Origins([u64; 8]);

impl Origins {
    fn one(i: usize) -> Option<Origins> {
        let mut set = [0u64; 8];
        let word = set.get_mut(i.checked_div(64)?)?;
        *word = 1u64.checked_shl(u32::try_from(i.checked_rem(64)?).ok()?)?;
        Some(Origins(set))
    }

    fn with(&self, other: &Origins) -> Origins {
        let mut set = self.0;
        set.iter_mut().zip(other.0).for_each(|(a, b)| *a |= b);
        Origins(set)
    }

    fn count(&self) -> u32 {
        self.0.iter().map(|w| w.count_ones()).fold(0, u32::saturating_add)
    }
}
