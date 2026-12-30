//! Linear inequalities over the rational numbers: the simplex method in the form that Dutertre
//! and de Moura gave it for SMT. Constraints come and go one at a time, and each question starts
//! from the answer to the one before, so many cases of one problem cost little more than one.
//!
//! Nothing that the method does has to be trusted. A refutation is a list of the constraints
//! with positive multipliers, and [`adds_up`] computes their sum again: when all unknowns
//! cancel and a number above 0 is left that would have to be at most 0, there is no solution.
//! A bound that the search asks for ([`Table::bounds`]) is read off a constraint too.

use crate::few::Few;
use crate::linear::{Answer, Deps, Row, ALWAYS};
use crate::num::{gcd, Lin, Map};
use crate::trace::{Beside, Trace, Why};
use crate::Budget;

/// Exchanges for one question at most: the rule for choosing them ends, but not always soon.
const MAX_EXCHANGES: usize = 200;

/// A constraint with a greater constant is left out: only the bounds of products that may
/// wrap have such, and their multiples would be too large for the numbers here.
const MAX_BOUND: i128 = 1 << 70;

/// The contradiction that the sum of `rows` with these multipliers is; `None` when it is none.
fn adds_up(rows: &[Row], sum: &[(usize, i128)], tr: &mut Trace) -> Option<Answer> {
    let (mut total, mut deps): (Lin, Deps) = (Lin::constant(0), ALWAYS);
    for &(i, m) in sum {
        let row = rows.get(i).filter(|_| m > 0)?;
        total = total.add_scaled(&row.lin, m)?;
        deps |= row.deps;
    }
    (total.as_const()? > 0).then(|| Answer::Absurd(deps, Beside(tr.sum(|| sum.iter().filter_map(|&(i, m)| Some((rows.get(i)?.why.0, m)))))))
}

/// A bound of a quantity, and the constraint that says it.
type Bound = Option<(i128, usize)>;

/// `scale of = sum of parts[j] columns[j]`, with `scale > 0`.
struct Line {
    of: usize,
    scale: i128,
    parts: Vec<i128>,
}

/// A quantity is an unknown or a sum of unknowns that has a bound. All are written in terms of
/// some of them, the columns.
#[derive(Default)]
pub(crate) struct Table {
    /// The constraints, each `<= 0` and divided by the greatest common divisor of its
    /// coefficients.
    rows: Vec<Row>,
    /// The quantities by number: the terms of a sum, the first with a positive coefficient.
    numbers: Map<Vec<(usize, i128)>, usize>,
    /// The terms of each.
    terms: Vec<Few<(usize, i128), 3>>,
    lower: Vec<Bound>,
    upper: Vec<Bound>,
    /// Where a quantity is: a column or, counted down from the greatest number, a line.
    place: Vec<usize>,
    /// The columns, each with its value: a whole number within its bounds.
    columns: Vec<(usize, i128)>,
    lines: Vec<Line>,
    /// The bounds that were replaced, the last one last, and whether it is the upper one.
    replaced: Vec<(usize, bool, Bound)>,
}

/// A sum of unknowns that is not a whole number in a solution.
pub(crate) struct Fraction {
    pub sum: Lin,
    /// The next smaller whole number.
    pub below: i128,
    /// Whether it is a whole number in no solution, as nothing that it depends on may change.
    pub never: bool,
}

/// A state to come back to.
pub(crate) struct Mark {
    rows: usize,
    replaced: usize,
}

enum Step {
    Exchanged,
    Solved,
    /// These constraints with these multipliers contradict each other.
    Stuck(Vec<(usize, i128)>),
}

impl Table {
    pub fn mark(&self) -> Mark {
        Mark { rows: self.rows.len(), replaced: self.replaced.len() }
    }

    /// Forgets the constraints since `mark`. The values stay within the bounds that are left.
    pub fn undo(&mut self, mark: &Mark) {
        while self.replaced.len() > mark.replaced {
            let Some((of, upper, old)) = self.replaced.pop() else { break };
            let side = if upper { &mut self.upper } else { &mut self.lower };
            if let Some(b) = side.get_mut(of) {
                *b = old;
            }
        }
        self.rows.truncate(mark.rows);
    }

    /// Adds a constraint that is divided by the greatest common divisor of its coefficients
    /// and has an unknown. `None` when numbers become too large; then it is left out.
    pub fn add(&mut self, row: Row) -> Option<()> {
        let positive = row.lin.terms.first()?.1 > 0;
        let minus = row.lin.scale(-1)?;
        let of = self.quantity(if positive { &row.lin.terms } else { &minus.terms })?;
        // sum + k <= 0, or k - sum <= 0
        let at = if positive { minus.k } else { row.lin.k };
        if at.checked_abs()? > MAX_BOUND {
            return None;
        }
        let side = if positive { &mut self.upper } else { &mut self.lower };
        let bound = side.get_mut(of)?;
        if bound.is_some_and(|b| if positive { b.0 <= at } else { at <= b.0 }) {
            return Some(());
        }
        self.replaced.push((of, positive, *bound));
        *bound = Some((at, self.rows.len()));
        self.rows.push(row);
        // With bounds that contradict each other the value stays: they may be forgotten again.
        let (low, high) = (*self.lower.get(of)?, *self.upper.get(of)?);
        let within = |v: i128| low.is_none_or(|b| b.0 <= v) && high.is_none_or(|b| v <= b.0);
        if let Some((_, value)) = self.columns.get_mut(*self.place.get(of)?).filter(|_| within(at)) {
            if !within(*value) {
                *value = at;
            }
        }
        Some(())
    }

    /// The constraints that were not said by others before them.
    pub fn rows(&self) -> &[Row] {
        &self.rows
    }

    /// The bounds of a sum whose first coefficient is positive, each with the decisions of the
    /// constraint that says it. They are read off the constraints: the table only says which.
    pub fn bounds(&self, terms: &[(usize, i128)]) -> [Option<(i128, Deps, Why)>; 2] {
        let Some(&of) = self.numbers.get(terms) else { return [None, None] };
        let row = |side: &[Bound]| self.rows.get(side.get(of).copied()??.1);
        // k - sum <= 0, and sum + k <= 0
        let low = row(&self.lower).filter(|r| {
            r.lin.terms.len() == terms.len() && r.lin.terms.iter().zip(terms).all(|(m, t)| m.0 == t.0 && Some(m.1) == t.1.checked_neg())
        });
        let high = row(&self.upper).filter(|r| *r.lin.terms == *terms);
        [low.map(|r| (r.lin.k, r.deps, r.why)), high.and_then(|r| Some((r.lin.k.checked_neg()?, r.deps, r.why)))]
    }

    /// The number of the sum `terms`.
    fn quantity(&mut self, terms: &[(usize, i128)]) -> Option<usize> {
        if let Some(n) = self.numbers.get(terms) {
            return Some(*n);
        }
        let n = self.lower.len();
        if let [(_, 1)] = terms {
            self.place.push(self.columns.len());
            self.columns.push((n, 0));
            self.lines.iter_mut().for_each(|l| l.parts.push(0));
        } else {
            for t in terms {
                self.quantity(&[(t.0, 1)])?;
            }
            let n = self.lower.len();
            let mut sum = Line { of: n, scale: 1, parts: vec![0; self.columns.len()] };
            for (v, a) in terms {
                let at = *self.place.get(*self.numbers.get(&[(*v, 1)][..])?)?;
                match self.lines.get(usize::MAX.checked_sub(at)?) {
                    Some(line) => {
                        let times = a.checked_mul(sum.scale)?;
                        sum.add(&line.parts, line.scale, times)?;
                    }
                    None => {
                        let p = sum.parts.get_mut(at)?;
                        *p = p.checked_add(a.checked_mul(sum.scale)?)?;
                    }
                }
            }
            self.place.push(usize::MAX.checked_sub(self.lines.len())?);
            self.lines.push(sum);
        }
        self.numbers.insert(terms.to_vec(), self.lower.len());
        self.terms.push(terms.iter().copied().collect());
        self.lower.push(None);
        self.upper.push(None);
        Some(self.lower.len().saturating_sub(1))
    }

    /// Looks for values within all bounds. `None` when that takes too long or numbers become
    /// too large.
    pub fn solve(&mut self, budget: &mut Budget, tr: &mut Trace) -> Option<Answer> {
        // A quantity whose bounds contradict each other.
        for (l, u) in self.lower.iter().zip(&self.upper) {
            if let (Some((l, i)), Some((u, j))) = (l, u) {
                if l > u {
                    return adds_up(&self.rows, &[(*i, 1), (*j, 1)], tr);
                }
            }
        }
        for _ in 0..MAX_EXCHANGES {
            budget.charge(self.lines.len().saturating_mul(self.columns.len()).checked_div(16)?)?;
            match self.step(budget)? {
                Step::Exchanged => {}
                Step::Solved => return Some(Answer::Open),
                Step::Stuck(sum) => return adds_up(&self.rows, &sum, tr),
            }
        }
        None
    }

    /// The value of an unknown as a fraction: any, when nothing is said about it.
    pub fn value(&self, v: usize) -> Option<(i128, i128)> {
        let Some(n) = self.numbers.get(&[(v, 1)][..]) else { return Some((0, 1)) };
        let at = *self.place.get(*n)?;
        match self.lines.get(usize::MAX.checked_sub(at)?) {
            Some(line) => Some((self.sum(line)?, line.scale)),
            None => Some((self.columns.get(at)?.1, 1)),
        }
    }

    /// A quantity that is not a whole number in the solution that `solve` found: the one that
    /// depends on the fewest values that may still change.
    pub fn fractional(&self) -> Option<Fraction> {
        let fixed = |of: usize| match (self.lower.get(of), self.upper.get(of)) {
            (Some(Some(l)), Some(Some(u))) => l.0 == u.0,
            _ => false,
        };
        let free: Vec<bool> = self.columns.iter().map(|c| !fixed(c.0)).collect();
        let mut best: Option<((usize, usize, usize), i128)> = None;
        for line in &self.lines {
            let sum = self.sum(line)?;
            if sum.checked_rem(line.scale)? == 0 {
                continue;
            }
            let parts = || line.parts.iter().zip(&free).filter(|(p, free)| **free && **p != 0);
            // A multiple of the scale changes the quantity by a whole number.
            let matter = parts().filter(|(p, _)| p.checked_rem(line.scale) != Some(0)).count();
            let key = (matter, parts().count(), line.of);
            if best.is_none_or(|b| key < b.0) {
                best = Some((key, sum.checked_div_euclid(line.scale)?));
            }
        }
        let ((matter, _, of), below) = best?;
        let sum = Lin { terms: self.terms.get(of)?.clone(), k: 0 };
        Some(Fraction { sum, below, never: matter == 0 })
    }

    /// The value of a line times its scale.
    fn sum(&self, line: &Line) -> Option<i128> {
        let parts = line.parts.iter().zip(&self.columns).filter(|(a, _)| **a != 0);
        parts.map(|(a, (_, at))| a.checked_mul(*at)).try_fold(0i128, |sum, x| sum.checked_add(x?))
    }

    /// Finds a quantity whose value is outside of its bounds and moves it to the bound, by
    /// exchanging it with a column that can make up for it: of both the first by number
    /// (Bland's rule), so that this comes to an end.
    fn step(&mut self, budget: &mut Budget) -> Option<Step> {
        let mut found: Option<(usize, usize, i128, usize, bool)> = None;
        for (r, line) in self.lines.iter().enumerate() {
            if found.is_some_and(|f| f.0 < line.of) {
                continue;
            }
            let (low, high) = (*self.lower.get(line.of)?, *self.upper.get(line.of)?);
            if low.is_none() && high.is_none() {
                continue;
            }
            let value = self.sum(line)?;
            for (bound, raise) in [(low, true), (high, false)] {
                let Some((b, i)) = bound else { continue };
                let at = b.checked_mul(line.scale)?;
                if if raise { value < at } else { value > at } {
                    found = Some((line.of, r, b, i, raise));
                }
            }
        }
        let Some((_, r, bound, from, raise)) = found else { return Some(Step::Solved) };
        let line = self.lines.get(r)?;
        let mut enters: Option<(usize, usize)> = None;
        let mut sum = vec![(from, line.scale)];
        for (c, (a, (v, at))) in line.parts.iter().zip(&self.columns).enumerate() {
            if *a == 0 {
                continue;
            }
            // Whether the column has to grow for the line to move to its bound.
            let limit = if (*a > 0) == raise { self.upper.get(*v)? } else { self.lower.get(*v)? };
            match limit {
                Some((b, i)) if b == at => sum.push((*i, a.checked_abs()?)),
                _ if enters.is_none_or(|e| *v < e.0) => enters = Some((*v, c)),
                _ => {}
            }
        }
        let Some((_, c)) = enters else { return Some(Step::Stuck(sum)) };
        self.exchange(r, c, bound, budget)?;
        Some(Step::Exchanged)
    }

    /// Writes column `c` in terms of the quantity of line `r`, which becomes a column with the
    /// value `bound`. Nothing changes when numbers become too large.
    fn exchange(&mut self, r: usize, c: usize, bound: i128, budget: &mut Budget) -> Option<()> {
        // scale of = .. + a v, so a v = scale of - ..
        let line = self.lines.get(r)?;
        let a = *line.parts.get(c)?;
        let sign = a.signum();
        let (v, _) = *self.columns.get(c)?;
        let minus = |p: &i128| p.checked_mul(sign)?.checked_neg();
        let mut new = Line { of: v, scale: a.checked_abs()?, parts: line.parts.iter().map(minus).collect::<Option<_>>()? };
        *new.parts.get_mut(c)? = line.scale.checked_mul(sign)?;
        new.reduce()?;
        let of = line.of;
        let mut others: Vec<(usize, Line)> = Vec::new();
        for (i, other) in self.lines.iter().enumerate() {
            let e = *other.parts.get(c)?;
            if i == r || e == 0 {
                continue;
            }
            let mut other = Line { of: other.of, scale: other.scale, parts: other.parts.clone() };
            *other.parts.get_mut(c)? = 0;
            // The other line has e v, which is e / new.scale times the new line.
            other.add(&new.parts, new.scale, e)?;
            others.push((i, other));
        }
        budget.charge(others.len().saturating_mul(self.columns.len()).checked_div(8)?)?;
        *self.place.get_mut(of)? = c;
        *self.place.get_mut(v)? = usize::MAX.checked_sub(r)?;
        *self.columns.get_mut(c)? = (of, bound);
        *self.lines.get_mut(r)? = new;
        for (i, other) in others {
            *self.lines.get_mut(i)? = other;
        }
        Some(())
    }
}

impl Line {
    /// Adds `times parts / scale` to `self.scale` times the quantity.
    fn add(&mut self, parts: &[i128], scale: i128, times: i128) -> Option<()> {
        let g = i128::try_from(gcd(scale.unsigned_abs(), times.unsigned_abs())).ok()?;
        let (up, times) = (scale.checked_div(g)?, times.checked_div(g)?);
        for (p, q) in self.parts.iter_mut().zip(parts) {
            if *p != 0 || *q != 0 {
                *p = p.checked_mul(up)?.checked_add(q.checked_mul(times)?)?;
            }
        }
        self.scale = self.scale.checked_mul(up)?;
        self.reduce()
    }

    fn reduce(&mut self) -> Option<()> {
        let mut g = self.scale.unsigned_abs();
        for p in &self.parts {
            if g == 1 {
                return Some(());
            }
            g = gcd(g, p.unsigned_abs());
        }
        if g > 1 {
            let g = i128::try_from(g).ok()?;
            for p in &mut self.parts {
                *p = p.checked_div(g)?;
            }
            self.scale = self.scale.checked_div(g)?;
        }
        Some(())
    }
}

#[cfg(test)]
#[allow(clippy::arithmetic_side_effects)]
mod tests {
    use super::*;

    /// Numbers below `n`.
    fn random(seed: &mut u64, n: i128) -> i128 {
        *seed = seed.wrapping_mul(0x5851_F42D_4C95_7F2D).wrapping_add(0x1405_7B7E_F767_814F);
        i128::from(*seed >> 33).rem_euclid(n)
    }

    fn row(seed: &mut u64) -> Row {
        let mut terms = Few::new();
        for v in 0..4 {
            let a = random(seed, 7) - 3;
            if a != 0 && (random(seed, 2) == 0 || terms.is_empty()) {
                terms.push((v, a));
            }
        }
        if terms.is_empty() {
            terms.push((0, 1));
        }
        let lin = Lin { terms, k: random(seed, 21) - 10 };
        let g = i128::try_from(lin.gcd()).expect("a small number");
        let lin = if lin.k.rem_euclid(g) == 0 { lin.divided(g).expect("divisible") } else { lin };
        Row { lin, deps: 1 << random(seed, 60), why: Beside(0) }
    }

    /// The bounds that the table knows are the best that single constraints say.
    fn bounds_are_said(t: &Table, rows: &[Row]) {
        for r in rows {
            let up = r.lin.terms[0].1 > 0;
            let sum = if up { r.lin.clone() } else { r.lin.scale(-1).expect("small numbers") };
            let bound = |r: &Row| if up { -r.lin.k } else { r.lin.k };
            let (b, deps, _) = t.bounds(&sum.terms)[usize::from(up)].expect("a constraint says one");
            let same: Vec<&Row> = rows.iter().filter(|s| s.lin.terms == r.lin.terms).collect();
            assert!(same.iter().any(|s| bound(s) == b && s.deps == deps), "{b} {deps} {rows:?}");
            assert!(same.iter().all(|s| if up { b <= bound(s) } else { b >= bound(s) }), "{b} {rows:?}");
        }
    }

    fn solved(t: &mut Table) -> bool {
        let answer = t.solve(&mut Budget { left: 1 << 40 }, &mut Trace::default()).expect("an answer for small numbers");
        let below = |l: &Lin| {
            let value = |v: usize| t.value(v).expect("a value");
            let scale: i128 = l.terms.iter().map(|x| value(x.0).1).product();
            let terms = l.terms.iter().map(|x| x.1 * value(x.0).0 * (scale / value(x.0).1));
            terms.sum::<i128>() + l.k * scale <= 0
        };
        let open = answer == Answer::Open;
        assert!(!open || t.rows.iter().all(|r| below(&r.lin)), "a solution that is none for {:?}", t.rows);
        open
    }

    /// Whatever was added and taken back before, a solution satisfies the constraints that are
    /// left, and there is one exactly when a table that has only these finds one.
    #[test]
    fn constraints_come_and_go() {
        let mut seed = 5;
        let (mut open, mut absurd) = (0u32, 0u32);
        for _ in 0..400 {
            let mut table = Table::default();
            let mut kept: Vec<(Mark, usize)> = Vec::new();
            let mut rows: Vec<Row> = Vec::new();
            for _ in 0..30 {
                if random(&mut seed, 3) == 0 {
                    if let Some((mark, n)) = kept.pop() {
                        table.undo(&mark);
                        rows.truncate(n);
                    }
                } else {
                    kept.push((table.mark(), rows.len()));
                    let r = row(&mut seed);
                    table.add(r.clone()).expect("small numbers");
                    rows.push(r);
                }
                bounds_are_said(&table, &rows);
                // Not after every change: a contradiction may be taken back unseen.
                if random(&mut seed, 2) == 0 {
                    let mut fresh = Table::default();
                    rows.iter().for_each(|r| fresh.add(r.clone()).expect("small numbers"));
                    let found = solved(&mut table);
                    assert_eq!(found, solved(&mut fresh), "{rows:?}");
                    open += u32::from(found);
                    absurd += u32::from(!found);
                }
            }
        }
        assert!(open > 500 && absurd > 500, "{open} {absurd}");
    }

    /// What does not add up is not a contradiction.
    #[test]
    fn a_wrong_certificate_is_refused() {
        // x <= 3 and x >= 5
        let rows = [
            Row { lin: Lin { terms: [(0, 1)].into(), k: -3 }, deps: 1, why: Beside(0) },
            Row { lin: Lin { terms: [(0, -1)].into(), k: 5 }, deps: 4, why: Beside(0) },
            Row { lin: Lin { terms: [(0, -1)].into(), k: 3 }, deps: 2, why: Beside(0) },
        ];
        assert_eq!(adds_up(&rows, &[(0, 1), (1, 1)], &mut Trace::default()), Some(Answer::Absurd(5, Beside(0))));
        assert_eq!(adds_up(&rows, &[(0, 2), (1, 2)], &mut Trace::default()), Some(Answer::Absurd(5, Beside(0))));
        // 3 <= 3; an unknown is left; no constraint; a multiplier that turns it around.
        assert_eq!(adds_up(&rows, &[(0, 1), (2, 1)], &mut Trace::default()), None);
        assert_eq!(adds_up(&rows, &[(0, 1), (1, 2)], &mut Trace::default()), None);
        assert_eq!(adds_up(&rows, &[(0, 1), (3, 1)], &mut Trace::default()), None);
        assert_eq!(adds_up(&rows, &[(0, 1), (1, 1), (2, 0)], &mut Trace::default()), None);
        assert_eq!(adds_up(&rows, &[(1, -1), (2, 1)], &mut Trace::default()), None);
        assert_eq!(adds_up(&rows, &[], &mut Trace::default()), None);
    }
}
