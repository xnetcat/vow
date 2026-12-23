//! Systems of linear constraints over the integers: what equations determine is replaced, and
//! the rest is for the simplex method. See step 9 of the crate documentation.

use crate::num::{div_ceil, gcd, Lin};
use crate::simplex::{self, Fraction, Table};
use crate::Budget;
use std::collections::BTreeMap;

/// A set of decisions: bit `n` for the alternative that was chosen at the `n`-th of the
/// disjunctions that are being split one inside the other. See step 10 of the crate
/// documentation.
pub(crate) type Deps = u64;

/// The decisions of what holds in every case.
pub(crate) const ALWAYS: Deps = 0;

/// `lin <= 0` or `lin = 0`, which holds in every case that has made the decisions `deps`.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) struct Row {
    pub lin: Lin,
    pub deps: Deps,
}

impl Row {
    pub fn always(lin: Lin) -> Row {
        Row { lin, deps: ALWAYS }
    }
}

/// What a search for a contradiction found.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Answer {
    /// One that needs only these decisions: every case that makes them is impossible.
    Absurd(Deps),
    /// None.
    Open,
}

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
fn substitute(c: &Row, eq: &Row, v: usize) -> Option<Row> {
    let a = c.lin.coef(v);
    // `c - (a / e) eq`, where 1 / e = e.
    let lin = c.lin.add_scaled(&eq.lin, a.checked_mul(eq.lin.coef(v))?.checked_neg()?)?;
    Some(Row { lin, deps: c.deps | eq.deps })
}

/// Constraints that all hold, without the unknowns that equations determine.
#[derive(Default)]
pub(crate) struct Linear {
    /// `= 0`: each says what the unknown that it is under is, in terms of the others, which are
    /// under none.
    solved: BTreeMap<usize, Row>,
    table: Table,
    /// A contradiction was added.
    absurd: Option<Deps>,
}

/// A state to come back to.
pub(crate) struct Mark(simplex::Mark, Option<Deps>);

impl Linear {
    /// The equations `eqs = 0` and the inequalities `les <= 0`. An equation `e v + rest = 0` with
    /// `e` 1 or -1 is used to replace `v`; the others are two inequalities. A constraint whose
    /// numbers become too large is left out, which weakens the system. `None` when the budget
    /// runs out.
    pub fn new(mut eqs: Vec<Row>, mut les: Vec<Row>, budget: &mut Budget) -> Option<Linear> {
        let mut new = Linear::default();
        while let Some(i) = (0..eqs.len()).min_by_key(|&i| {
            let terms = &eqs[i].lin.terms;
            let unit = terms.is_empty() || terms.iter().any(|t| t.1 == 1 || t.1 == -1);
            (!unit, terms.len())
        }) {
            let Row { lin: eq, deps } = eqs.swap_remove(i);
            let g = i128::try_from(eq.gcd()).ok()?;
            if g == 0 && eq.k == 0 {
                continue;
            }
            // Without unknowns, or with a constant that is not a multiple of all else.
            if g == 0 || eq.k.checked_rem(g)? != 0 {
                new.absurd = Some(deps);
                break;
            }
            let eq = eq.divided(g)?;
            // The latest variable: those of definitions rather than those of the problem.
            let Some(&(v, _)) = eq.terms.iter().rev().find(|t| t.1 == 1 || t.1 == -1) else {
                les.extend(eq.scale(-1).map(|lin| Row { lin, deps }));
                les.push(Row { lin: eq, deps });
                continue;
            };
            let eq = Row { lin: eq, deps };
            budget.charge(eqs.len())?;
            let mut replace = |c: Row| {
                if c.lin.coef(v) == 0 {
                    return Some(c);
                }
                // Out of steps: the next charge says so.
                let _ = budget.charge(c.lin.terms.len().saturating_add(eq.lin.terms.len()));
                substitute(&c, &eq, v)
            };
            eqs = eqs.into_iter().filter_map(&mut replace).collect();
            let solved = std::mem::take(&mut new.solved);
            new.solved = solved.into_iter().filter_map(|(u, c)| Some((u, replace(c)?))).collect();
            new.solved.insert(v, eq);
        }
        for row in les {
            new.add(row, budget)?;
        }
        Some(new)
    }

    /// `row` without the unknowns that equations determine. `None` when numbers become too large.
    pub fn reduced(&self, row: &Row) -> Option<Row> {
        let mut row = row.clone();
        for (v, _) in row.lin.terms.clone() {
            if let Some(eq) = self.solved.get(&v) {
                row = substitute(&row, eq, v)?;
            }
        }
        Some(row)
    }

    /// Adds `row <= 0`. `None` when the budget runs out.
    pub fn add(&mut self, row: Row, budget: &mut Budget) -> Option<()> {
        budget.charge(row.lin.terms.len())?;
        let Some(row) = self.reduced(&row) else { return Some(()) };
        let Some(lin) = tighten(row.lin) else { return Some(()) };
        if lin.terms.is_empty() {
            if lin.k > 0 {
                self.absurd = self.absurd.or(Some(row.deps));
            }
        } else {
            let _ = self.table.add(Row { lin, deps: row.deps });
        }
        Some(())
    }

    pub fn mark(&self) -> Mark {
        Mark(self.table.mark(), self.absurd)
    }

    /// Forgets what was added since `mark`.
    pub fn undo(&mut self, mark: &Mark) {
        self.table.undo(&mark.0);
        self.absurd = mark.1;
    }

    /// Whether the constraints have no solution, by a combination of them that shows it. `None`
    /// when the search gives up.
    pub fn solve(&mut self, budget: &mut Budget) -> Option<Answer> {
        match self.absurd {
            Some(deps) => Some(Answer::Absurd(deps)),
            None => self.table.solve(budget),
        }
    }

    /// The decisions with which `l <= 0` cannot hold (`Err`) or has to (`Ok`), as far as one
    /// constraint says so.
    pub fn says(&self, l: &Lin) -> Option<Result<(), Deps>> {
        let row = self.reduced(&Row::always(l.clone()))?;
        let (lin, deps) = (tighten(row.lin)?, row.deps);
        let Some(first) = lin.terms.first() else {
            return Some(if lin.k > 0 { Err(deps) } else { Ok(()) });
        };
        let minus = lin.scale(-1)?;
        // terms + k <= 0, or k <= sum
        let positive = first.1 > 0;
        let [low, high] = self.table.bounds(if positive { &lin.terms } else { &minus.terms });
        let (yes, no) = if positive {
            (high.filter(|b| b.0 <= minus.k), low.filter(|b| b.0 > minus.k))
        } else {
            (low.filter(|b| b.0 >= lin.k), high.filter(|b| b.0 < lin.k))
        };
        match (yes, no) {
            (_, Some(b)) => Some(Err(deps | b.1)),
            (Some(_), _) => Some(Ok(())),
            _ => None,
        }
    }

    /// The constraints with one unknown: the bounds that equations and constraints together
    /// give.
    pub fn bounds(&self) -> Vec<Row> {
        self.table.rows().iter().filter(|r| r.lin.terms.len() == 1).cloned().collect()
    }

    /// A sum of unknowns that is not a whole number in the solution that [`Linear::solve`]
    /// found.
    pub fn fractional(&self) -> Option<Fraction> {
        self.table.fractional()
    }

    /// The value of `l` in the solution that [`Linear::solve`] found, as a reduced fraction.
    pub fn value(&self, l: &Lin) -> Option<(i128, i128)> {
        let row = self.reduced(&Row::always(l.clone()))?;
        let (mut n, mut d) = (row.lin.k, 1i128);
        for (v, a) in row.lin.terms {
            let (x, y) = self.table.value(v)?;
            // n / d + a x / y
            let g = i128::try_from(gcd(d.unsigned_abs(), y.unsigned_abs())).ok()?;
            let up = y.checked_div(g)?;
            n = n.checked_mul(up)?.checked_add(a.checked_mul(x)?.checked_mul(d.checked_div(g)?)?)?;
            d = d.checked_mul(up)?;
        }
        let g = i128::try_from(gcd(n.unsigned_abs(), d.unsigned_abs())).ok()?;
        Some((n.checked_div(g)?, d.checked_div(g)?))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn row(terms: &[(usize, i128)], k: i128, deps: Deps) -> Row {
        Row { lin: Lin { terms: terms.to_vec(), k }, deps }
    }

    /// What follows from several constraints needs the decisions of all of them.
    #[test]
    fn decisions_are_kept() {
        let budget = &mut Budget { left: 1 << 40 };
        // y = x + 1 and x <= 3
        let new = |les, budget: &mut _| Linear::new(vec![row(&[(0, 1), (1, -1)], 1, 1)], les, budget).expect("steps");
        let mut l = new(vec![row(&[(0, 1)], -3, 2)], budget);
        assert_eq!(l.solve(budget), Some(Answer::Open));
        // y <= 4, not y >= 5; y <= 3 is open.
        let y = |a: i128, k: i128| Lin { terms: vec![(1, a)], k };
        assert_eq!(l.says(&y(1, -4)), Some(Ok(())));
        assert_eq!(l.says(&y(-1, 5)), Some(Err(3)));
        assert_eq!(l.says(&y(1, -3)), None);
        // y - x is 1.
        let step = |k: i128| Lin { terms: vec![(0, -1), (1, 1)], k };
        assert_eq!(l.says(&step(-1)), Some(Ok(())));
        assert_eq!(l.says(&step(0)), Some(Err(1)));
        // y >= 5, and forgotten again.
        let mark = l.mark();
        l.add(row(&[(1, -1)], 5, 4), budget).expect("steps");
        assert_eq!(l.solve(budget), Some(Answer::Absurd(7)));
        l.undo(&mark);
        assert_eq!(l.solve(budget), Some(Answer::Open));
        // y <= x, a contradiction with the equation alone.
        l.add(row(&[(0, -1), (1, 1)], 0, 8), budget).expect("steps");
        assert_eq!(l.solve(budget), Some(Answer::Absurd(9)));
        l.undo(&mark);
        assert_eq!(l.solve(budget), Some(Answer::Open));
        // 2 x = 2 z + 1 has no whole solution.
        let odd = Linear::new(vec![row(&[(0, 2), (2, -2)], -1, 16)], vec![], budget).expect("steps").solve(budget);
        assert_eq!(odd, Some(Answer::Absurd(16)));
    }

    /// Dividing by the common divisor rounds towards what whole numbers satisfy.
    #[test]
    fn constraints_are_tightened_for_whole_numbers() {
        // 3 x <= 7: x <= 2; -3 x <= -7: x >= 3.
        assert_eq!(tighten(Lin { terms: vec![(0, 3)], k: -7 }), Some(Lin { terms: vec![(0, 1)], k: -2 }));
        assert_eq!(tighten(Lin { terms: vec![(0, -3)], k: 7 }), Some(Lin { terms: vec![(0, -1)], k: 3 }));
        assert_eq!(tighten(Lin { terms: vec![(0, 3)], k: -6 }), Some(Lin { terms: vec![(0, 1)], k: -2 }));
    }
}
