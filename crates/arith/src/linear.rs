//! Systems of linear constraints over the integers: what equations determine is replaced, and
//! the rest is for the simplex method. See step 9 of the crate documentation.

use crate::num::{div_ceil, gcd, Lin};
use crate::simplex::{self, Fraction, Table};
use crate::trace::{Beside, Id, Node, Tight, Trace, Why, PLAIN};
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
    /// The fact that says it, in the trace.
    pub why: Why,
}

impl Row {
    pub fn always(lin: Lin, why: Id) -> Row {
        Row { lin, deps: ALWAYS, why: Beside(why) }
    }
}

/// What a search for a contradiction found.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Answer {
    /// One that needs only these decisions: every case that makes them is impossible. And the fact in the trace that is false.
    Absurd(Deps, Why),
    /// None.
    Open,
}

/// `form <= 0` divided by `g`, the greatest common divisor of its coefficients ([`divisor`]), the constant
/// rounded up: every integer solution of the one is a solution of the other.
fn tighten(c: Lin, g: i128) -> Option<Lin> {
    if g <= 1 {
        return Some(c);
    }
    let terms = c.terms.iter().map(|&(v, a)| Some((v, a.checked_div(g)?))).collect::<Option<_>>()?;
    Some(Lin { terms, k: div_ceil(c.k, g)? })
}

/// `c` with its variable `v` removed by means of `eq = 0`, in which `v` has the coefficient
/// 1 or -1. `None` when the numbers become too large.
fn substitute(c: &Row, eq: &Row, v: usize, tr: &mut Trace) -> Option<Row> {
    let a = c.lin.coef(v);
    // `c - (a / e) eq`, where 1 / e = e.
    let times = a.checked_mul(eq.lin.coef(v))?.checked_neg()?;
    let lin = c.lin.add_scaled(&eq.lin, times)?;
    Some(Row { lin, deps: c.deps | eq.deps, why: Beside(tr.sum(|| [(c.why.0, 1), (eq.why.0, times)])) })
}

/// The number that `tighten` divides by, 1 for a constant. `None` when it is too large.
fn divisor(l: &Lin) -> Option<i128> {
    Some(i128::try_from(l.gcd()).ok()?.max(1))
}

/// Constraints that all hold, without the unknowns that equations determine.
#[derive(Default)]
pub(crate) struct Linear {
    /// `= 0`: each says what the unknown that it is under is, in terms of the others, which are
    /// under none.
    solved: BTreeMap<usize, Row>,
    table: Table,
    /// A contradiction was added.
    absurd: Option<(Deps, Why)>,
}

/// A state to come back to.
pub(crate) struct Mark(simplex::Mark, Option<(Deps, Why)>);

impl Linear {
    /// The equations `eqs = 0` and the inequalities `les <= 0`. An equation `e v + rest = 0` with
    /// `e` 1 or -1 is used to replace `v`; the others are two inequalities. A constraint whose
    /// numbers become too large is left out, which weakens the system. `None` when the budget
    /// runs out.
    pub fn new(mut eqs: Vec<Row>, mut les: Vec<Row>, budget: &mut Budget, tr: &mut Trace) -> Option<Linear> {
        let mut new = Linear::default();
        while let Some(i) = (0..eqs.len()).min_by_key(|&i| {
            let terms = &eqs[i].lin.terms;
            let unit = terms.is_empty() || terms.iter().any(|t| t.1 == 1 || t.1 == -1);
            (!unit, terms.len())
        }) {
            let Row { lin: eq, deps, why } = eqs.swap_remove(i);
            let g = i128::try_from(eq.gcd()).ok()?;
            if g == 0 && eq.k == 0 {
                continue;
            }
            // Without unknowns, or with a constant that is not a multiple of all else.
            if g == 0 || eq.k.checked_rem(g)? != 0 {
                // Rounded in either direction it says that something is above and below itself.
                let why = tr.add(|| Node::Odd(why.0));
                new.absurd = Some((deps, Beside(why)));
                break;
            }
            let eq = eq.divided(g)?;
            let why = if g == 1 { why } else { Beside(tr.tight(Tight::Exactly(g), || [(why.0, 1)])) };
            // The latest variable: those of definitions rather than those of the problem.
            let Some(&(v, _)) = eq.terms.iter().rev().find(|t| t.1 == 1 || t.1 == -1) else {
                les.extend(eq.scale(-1).map(|lin| Row { lin, deps, why: Beside(tr.tight(Tight::No, || [(why.0, -1)])) }));
                les.push(Row { lin: eq, deps, why });
                continue;
            };
            let eq = Row { lin: eq, deps, why };
            budget.charge(eqs.len())?;
            // Most rows do not have `v`, and stay where they are. False for one whose numbers become too large.
            let mut replace = |c: &mut Row| {
                if c.lin.coef(v) == 0 {
                    return true;
                }
                // Out of steps: the next charge says so.
                let _ = budget.charge(c.lin.terms.len().saturating_add(eq.lin.terms.len()));
                substitute(c, &eq, v, tr).map(|new| *c = new).is_some()
            };
            eqs.retain_mut(&mut replace);
            new.solved.retain(|_, c| replace(c));
            new.solved.insert(v, eq);
        }
        for row in les {
            new.add(row, budget, tr)?;
        }
        Some(new)
    }

    /// `row` without the unknowns that equations determine. `None` when numbers become too large.
    pub fn reduced(&self, mut row: Row, tr: &mut Trace) -> Option<Row> {
        if self.solved.is_empty() {
            return Some(row);
        }
        // What stands for one of them has none of them.
        let determined: Vec<(usize, &Row)> = row.lin.terms.iter().filter_map(|(v, _)| Some((*v, self.solved.get(v)?))).collect();
        for (v, eq) in determined {
            row = substitute(&row, eq, v, tr)?;
        }
        Some(row)
    }

    /// Adds `row <= 0`. `None` when the budget runs out.
    pub fn add(&mut self, row: Row, budget: &mut Budget, tr: &mut Trace) -> Option<()> {
        budget.charge(row.lin.terms.len())?;
        let Some(row) = self.reduced(row, tr) else { return Some(()) };
        let Some(by) = divisor(&row.lin) else { return Some(()) };
        let Some(lin) = tighten(row.lin, by) else { return Some(()) };
        let why = Beside(tr.tight(Tight::By(by), || [(row.why.0, 1)]));
        if lin.terms.is_empty() {
            if lin.k > 0 {
                self.absurd = self.absurd.or(Some((row.deps, why)));
            }
        } else {
            let _ = self.table.add(Row { lin, deps: row.deps, why });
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
    pub fn solve(&mut self, budget: &mut Budget, tr: &mut Trace) -> Option<Answer> {
        match self.absurd {
            Some((deps, why)) => Some(Answer::Absurd(deps, why)),
            None => self.table.solve(budget, tr),
        }
    }

    /// The decisions with which `l <= 0` cannot hold (`Err`) or has to (`Ok`), as far as one
    /// constraint says so. `why` says `l <= 0`; with `Err` comes the fact that is false then.
    pub fn says(&self, l: &Lin, why: Id, tr: &mut Trace) -> Option<Result<(), (Deps, Why)>> {
        let row = self.reduced(Row::always(l.clone(), why), tr)?;
        let by = divisor(&row.lin)?;
        let (lin, deps) = (tighten(row.lin, by)?, row.deps);
        let why = tr.tight(Tight::By(by), || [(row.why.0, 1)]);
        let Some(first) = lin.terms.first() else {
            return Some(if lin.k > 0 { Err((deps, Beside(why))) } else { Ok(()) });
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
            (_, Some(b)) => Some(Err((deps | b.1, Beside(tr.sum(|| [(why, 1), (b.2 .0, 1)]))))),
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
        let row = self.reduced(Row::always(l.clone(), PLAIN), &mut Trace::default())?;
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
        Row { lin: Lin { terms: terms.to_vec(), k }, deps, why: Beside(PLAIN) }
    }

    fn says(l: &Linear, of: &Lin) -> Option<Result<(), Deps>> {
        l.says(of, PLAIN, &mut Trace::default()).map(|r| r.map_err(|e| e.0))
    }

    /// What follows from several constraints needs the decisions of all of them.
    #[test]
    fn decisions_are_kept() {
        let (budget, tr) = (&mut Budget { left: 1 << 40 }, &mut Trace::default());
        // y = x + 1 and x <= 3
        let new =
            |les, budget: &mut _| Linear::new(vec![row(&[(0, 1), (1, -1)], 1, 1)], les, budget, &mut Trace::default()).expect("steps");
        let mut l = new(vec![row(&[(0, 1)], -3, 2)], budget);
        assert_eq!(l.solve(budget, tr), Some(Answer::Open));
        // y <= 4, not y >= 5; y <= 3 is open.
        let y = |a: i128, k: i128| Lin { terms: [(1, a)].into(), k };
        assert_eq!(says(&l, &y(1, -4)), Some(Ok(())));
        assert_eq!(says(&l, &y(-1, 5)), Some(Err(3)));
        assert_eq!(says(&l, &y(1, -3)), None);
        // y - x is 1.
        let step = |k: i128| Lin { terms: [(0, -1), (1, 1)].into(), k };
        assert_eq!(says(&l, &step(-1)), Some(Ok(())));
        assert_eq!(says(&l, &step(0)), Some(Err(1)));
        // y >= 5, and forgotten again.
        let mark = l.mark();
        l.add(row(&[(1, -1)], 5, 4), budget, tr).expect("steps");
        assert_eq!(l.solve(budget, tr), Some(Answer::Absurd(7, Beside(PLAIN))));
        l.undo(&mark);
        assert_eq!(l.solve(budget, tr), Some(Answer::Open));
        // y <= x, a contradiction with the equation alone.
        l.add(row(&[(0, -1), (1, 1)], 0, 8), budget, tr).expect("steps");
        assert_eq!(l.solve(budget, tr), Some(Answer::Absurd(9, Beside(PLAIN))));
        l.undo(&mark);
        assert_eq!(l.solve(budget, tr), Some(Answer::Open));
        // 2 x = 2 z + 1 has no whole solution.
        let odd = Linear::new(vec![row(&[(0, 2), (2, -2)], -1, 16)], vec![], budget, tr).expect("steps").solve(budget, tr);
        assert_eq!(odd, Some(Answer::Absurd(16, Beside(PLAIN))));
    }

    /// Dividing by the common divisor rounds towards what whole numbers satisfy.
    #[test]
    fn constraints_are_tightened_for_whole_numbers() {
        let tighten = |l: Lin| tighten(l.clone(), divisor(&l).expect("a small number"));
        // 3 x <= 7: x <= 2; -3 x <= -7: x >= 3.
        assert_eq!(tighten(Lin { terms: [(0, 3)].into(), k: -7 }), Some(Lin { terms: [(0, 1)].into(), k: -2 }));
        assert_eq!(tighten(Lin { terms: [(0, -3)].into(), k: 7 }), Some(Lin { terms: [(0, -1)].into(), k: 3 }));
        assert_eq!(tighten(Lin { terms: [(0, 3)].into(), k: -6 }), Some(Lin { terms: [(0, 1)].into(), k: -2 }));
    }
}
