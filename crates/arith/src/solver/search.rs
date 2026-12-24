//! Bounds, and the search through the cases of what the constraints leave open.
//!
//! A case is a list of decisions, each for one alternative of a disjunction. Every
//! constraint and every bound carries the decisions that it was derived from ([`Deps`]), and
//! so does a contradiction: it rules out every case that makes these decisions, whatever
//! else it decides. When it does not need the last decision, the other alternatives of that
//! one are ruled out with it, and are not looked at.
//!
//! What to decide next is read off a solution of the constraints over the rational numbers: a
//! disjunction of which it satisfies no alternative, or an unknown that is not a whole number
//! in it. When there is neither, the constraints have a solution, and the search ends.

use super::{Con, Key, Solver, Split, System};
use crate::linear::{Answer, Deps, Linear, Row, ALWAYS};
use crate::num::{clip, div_ceil, div_floor, is_infinite, scale_bound, Lin, INF};
use std::collections::VecDeque;

/// Decisions made one inside the other. At most 64, the bits of `Deps`.
const MAX_SPLITS: usize = 32;
/// Passes over the constraints in one propagation.
const PASSES: usize = 12;

/// The constraints of a case, and those of the cases that it is one of.
struct Case {
    /// `= 0` (`true`) and `<= 0`.
    rows: Vec<(Row, bool)>,
    /// The rows that mention an unknown.
    uses: Vec<Vec<usize>>,
    linear: Linear,
}

impl Solver<'_> {
    /// Whether every case of `sys` is contradictory. `linear` has its constraints and what
    /// follows for bounds and products, if that is known already.
    pub(super) fn search(&mut self, sys: System, linear: Option<Linear>) -> Option<Answer> {
        if let Some(deps) = sys.absurd {
            return Some(Answer::Absurd(deps));
        }
        let linear = match linear {
            Some(linear) => linear,
            None => {
                let (mut eqs, mut les) = (sys.eqs.clone(), sys.les.clone());
                self.multiply(&mut eqs, &mut les)?;
                self.add_bounds(&mut eqs, &mut les);
                Linear::new(eqs, les, self.budget)?
            }
        };
        let mut case = Case { rows: Vec::new(), uses: vec![Vec::new(); self.info.len()], linear };
        for (row, eq) in sys.eqs.into_iter().map(|r| (r, true)).chain(sys.les.into_iter().map(|r| (r, false))) {
            case.push(row, eq);
        }
        self.cases(&mut case, sys.splits, 0)
    }

    /// Whether `case` is contradictory whichever alternatives of `splits` hold. `depth`
    /// decisions have been made.
    fn cases(&mut self, case: &mut Case, mut splits: Vec<Split>, depth: usize) -> Option<Answer> {
        while !splits.is_empty() {
            let mut new = System::default();
            if !self.settle(case, &mut splits, &mut new)? {
                break;
            }
            if let Answer::Absurd(deps) = self.enter(case, new, &mut splits)? {
                return Some(Answer::Absurd(deps));
            }
        }
        let found = case.linear.solve(self.budget);
        if let Some(Answer::Absurd(deps)) = found {
            return Some(Answer::Absurd(deps));
        }
        if self.budget.spent() {
            return None;
        }
        let split = if depth < MAX_SPLITS { self.open(case, &mut splits, found.is_some()) } else { None };
        let Some(split) = split else {
            return Some(Answer::Open);
        };
        let own: Deps = 1u64.checked_shl(u32::try_from(depth).ok()?)?;
        let deeper = depth.checked_add(1)?;
        let mut deps = split.deps;
        for c in split.alts {
            let bounds: Vec<_> = self.info.iter().map(|i| (i.lo, i.hi, i.lo_deps, i.hi_deps)).collect();
            let (mark, rows) = (case.linear.mark(), case.rows.len());
            let mut new = System::default();
            new.assume(c, own);
            let mut splits = splits.clone();
            let answer = match self.enter(case, new, &mut splits)? {
                Answer::Open => self.cases(case, splits, deeper)?,
                absurd => absurd,
            };
            case.linear.undo(&mark);
            case.truncate(rows);
            for (i, b) in self.info.iter_mut().zip(bounds) {
                (i.lo, i.hi, i.lo_deps, i.hi_deps) = b;
            }
            match answer {
                Answer::Open => return Some(Answer::Open),
                // The contradiction is there without this decision.
                Answer::Absurd(d) if d & own == 0 => return Some(Answer::Absurd(d)),
                Answer::Absurd(d) => deps |= d & !own,
            }
        }
        Some(Answer::Absurd(deps))
    }

    /// Adds `new` to a case, with what follows for the bounds and for products.
    fn enter(&mut self, case: &mut Case, new: System, splits: &mut Vec<Split>) -> Option<Answer> {
        if let Some(deps) = new.absurd {
            return Some(Answer::Absurd(deps));
        }
        splits.extend(new.splits);
        let from = case.rows.len();
        for row in new.eqs {
            let minus = row.lin.scale(-1).map(|lin| Row { lin, deps: row.deps });
            for row in minus.into_iter().chain([row.clone()]) {
                case.linear.add(row, self.budget)?;
            }
            case.push(row, true);
        }
        for row in new.les {
            case.linear.add(row.clone(), self.budget)?;
            case.push(row, false);
        }
        let mut changed = Vec::new();
        if let Answer::Absurd(deps) = self.spread(case, from, &mut changed)? {
            return Some(Answer::Absurd(deps));
        }
        changed.sort_unstable();
        changed.dedup();
        for v in changed {
            for row in self.bounds_of(v).into_iter().flatten() {
                case.linear.add(row, self.budget)?;
            }
        }
        if !self.products.is_empty() {
            let part = |of: bool| case.rows.iter().filter(|r| r.1 == of).map(|r| r.0.clone()).collect::<Vec<_>>();
            let (mut eqs, mut les) = (part(true), part(false));
            let known = (eqs.len(), les.len());
            self.multiply(&mut eqs, &mut les)?;
            for row in les.into_iter().skip(known.1) {
                case.linear.add(row, self.budget)?;
            }
        }
        Some(Answer::Open)
    }

    /// Drops the disjunctions of which an alternative holds, and the alternatives that
    /// cannot hold. Whether one was left with a single alternative, which goes to `new`.
    fn settle(&mut self, case: &Case, splits: &mut Vec<Split>, new: &mut System) -> Option<bool> {
        self.budget.charge(splits.len())?;
        let mut settled = false;
        for mut s in std::mem::take(splits) {
            let says: Vec<_> = s.alts.iter().map(|c| self.says(case, c)).collect();
            if says.contains(&Some(Ok(()))) {
                continue;
            }
            let mut says = says.into_iter();
            s.alts.retain(|_| match says.next() {
                Some(Some(Err(deps))) => {
                    s.deps |= deps;
                    false
                }
                _ => true,
            });
            if s.alts.len() < 2 {
                settled = true;
                new.split(s);
            } else {
                splits.push(s);
            }
        }
        Some(settled)
    }

    /// Whether `c` holds, or the decisions with which it does not, as far as the bounds or one
    /// constraint of the case say so.
    fn says(&self, case: &Case, c: &Con) -> Option<Result<(), Deps>> {
        match c {
            Con::Le(l) => {
                let (lo, hi) = self.range(l);
                if hi <= 0 {
                    Some(Ok(()))
                } else if lo > 0 {
                    Some(Err(self.range_deps(l, false)))
                } else {
                    case.linear.says(l)
                }
            }
            Con::Eq(l) => {
                let (lo, hi) = self.range(l);
                if lo > 0 {
                    Some(Err(self.range_deps(l, false)))
                } else if hi < 0 {
                    Some(Err(self.range_deps(l, true)))
                } else {
                    (lo == 0 && hi == 0).then_some(Ok(()))
                }
            }
            Con::All(cs) => {
                let mut all = Some(Ok(()));
                for c in cs {
                    match self.says(case, c) {
                        Some(Err(deps)) => return Some(Err(deps)),
                        Some(Ok(())) => {}
                        None => all = None,
                    }
                }
                all
            }
            Con::Any(cs) => {
                let mut none = Some(ALWAYS);
                for c in cs {
                    match self.says(case, c) {
                        Some(Ok(())) => return Some(Ok(())),
                        Some(Err(deps)) => none = none.map(|d| d | deps),
                        None => none = None,
                    }
                }
                none.map(Err)
            }
        }
    }

    /// What to decide next. With a solution (`solved`), what that solution leaves open.
    fn open(&self, case: &Case, splits: &mut Vec<Split>, solved: bool) -> Option<Split> {
        let value = |l: &Lin| if solved { case.linear.value(l) } else { None };
        let mut used: Vec<usize> = (0..case.uses.len()).filter(|v| case.uses.get(*v).is_some_and(|u| !u.is_empty())).collect();
        used.retain(|v| self.info[*v].lo < self.info[*v].hi);
        // A number of times that a sum wraps around, or a bit.
        let mut small: Vec<usize> =
            self.vars.iter().filter(|(k, _)| matches!(k, Key::Quot(_) | Key::Sign(_) | Key::Flag(_))).map(|(_, v)| *v).collect();
        small.retain(|v| used.binary_search(v).is_ok());
        small.sort_unstable();
        // l <= at or l >= at + 1; first the one with 0: no wrapping.
        let around = |l: &Lin, at: i128| {
            let below = Con::Le(l.plus(at.checked_neg()?)?);
            let above = Con::Le(l.scale(-1)?.plus(at.checked_add(1)?)?);
            Some(Split { alts: if at >= 0 { vec![below, above] } else { vec![above, below] }, deps: ALWAYS })
        };
        let fraction = if solved { case.linear.fractional() } else { None };
        if let Some(f) = fraction.as_ref().filter(|f| f.never) {
            return around(&f.sum, f.below);
        }
        let between = |v: usize| {
            let i = &self.info[v];
            let at = match value(&Lin::var(v)) {
                Some((_, 1)) => return None,
                Some((n, d)) => div_floor(n, d)?,
                None if is_infinite(i.lo) || is_infinite(i.hi) => return None,
                None => 0i128.clamp(i.lo, i.hi.checked_sub(1)?),
            };
            around(&Lin::var(v), at)
        };
        if let Some(s) = small.into_iter().find_map(between) {
            return Some(s);
        }
        let violated = |c: &Con| {
            fn holds(c: &Con, value: &dyn Fn(&Lin) -> Option<(i128, i128)>) -> bool {
                match c {
                    Con::Le(l) => value(l).is_some_and(|(n, _)| n <= 0),
                    Con::Eq(l) => value(l).is_some_and(|(n, _)| n == 0),
                    Con::All(cs) => cs.iter().all(|c| holds(c, value)),
                    Con::Any(cs) => cs.iter().any(|c| holds(c, value)),
                }
            }
            !holds(c, &value)
        };
        if let Some(i) = splits.iter().position(|s| s.alts.iter().all(violated)) {
            return Some(splits.remove(i));
        }
        fraction.and_then(|f| around(&f.sum, f.below)).or_else(|| used.into_iter().filter(|_| solved).find_map(between))
    }

    /// The finite bounds of `v` as constraints `<= 0`.
    fn bounds_of(&self, v: usize) -> [Option<Row>; 2] {
        let i = &self.info[v];
        let low = Row { lin: Lin { terms: vec![(v, -1)], k: i.lo }, deps: i.lo_deps };
        let high = Row { lin: Lin { terms: vec![(v, 1)], k: i.hi.saturating_neg() }, deps: i.hi_deps };
        [(!is_infinite(i.lo)).then_some(low), (!is_infinite(i.hi)).then_some(high)]
    }

    /// Adds the finite bounds of every variable of a system to it, as constraints.
    pub(super) fn add_bounds(&self, eqs: &mut Vec<Row>, les: &mut Vec<Row>) {
        let mut used: Vec<usize> = eqs.iter().chain(&*les).flat_map(|c| c.lin.terms.iter().map(|t| t.0)).collect();
        used.sort_unstable();
        used.dedup();
        for v in used {
            let i = &self.info[v];
            if i.lo == i.hi {
                eqs.push(Row { lin: Lin { terms: vec![(v, 1)], k: i.lo.saturating_neg() }, deps: i.lo_deps | i.hi_deps });
            } else {
                les.extend(self.bounds_of(v).into_iter().flatten());
            }
        }
    }

    /// Tightens the bounds with consequences of the constraints of a case from number `from`
    /// on, and of others where a bound changed; `changed` has the unknowns with a new bound.
    fn spread(&mut self, case: &Case, from: usize, changed: &mut Vec<usize>) -> Option<Answer> {
        let mut waiting: VecDeque<usize> = (from..case.rows.len()).collect();
        let mut waits: Vec<bool> = (0..case.rows.len()).map(|i| i >= from).collect();
        // Bounds can go on creeping towards each other for very long.
        let mut left = case.rows.len().saturating_mul(PASSES);
        while let Some(i) = waiting.pop_front() {
            waits[i] = false;
            let (row, eq) = &case.rows[i];
            left = left.saturating_sub(1);
            if left == 0 {
                break;
            }
            self.budget.charge(row.lin.terms.len())?;
            let mut new = Vec::new();
            for sign in if *eq { &[1i128, -1][..] } else { &[1i128][..] } {
                if let Err(deps) = self.tighten(row, *sign, &mut new) {
                    return Some(Answer::Absurd(deps));
                }
            }
            if !new.is_empty() && !self.products.is_empty() {
                if let Answer::Absurd(deps) = self.spread_products(&mut new) {
                    return Some(Answer::Absurd(deps));
                }
            }
            for v in &new {
                for j in case.uses.get(*v).into_iter().flatten() {
                    if !waits[*j] {
                        waits[*j] = true;
                        waiting.push_back(*j);
                    }
                }
            }
            changed.extend(new);
        }
        Some(Answer::Open)
    }

    /// The decisions that the bounds of `l` depend on: the greatest value, or the least.
    fn range_deps(&self, l: &Lin, greatest: bool) -> Deps {
        l.terms.iter().fold(ALWAYS, |deps, &(v, a)| {
            let i = &self.info[v];
            deps | if (a > 0) == greatest { i.hi_deps } else { i.lo_deps }
        })
    }

    /// Tightens the bounds with consequences of `eqs = 0` and `les <= 0`.
    pub(super) fn propagate(&mut self, eqs: &[Row], les: &[Row]) -> Option<Answer> {
        if let Some(i) = self.info.iter().find(|i| i.lo > i.hi) {
            return Some(Answer::Absurd(i.lo_deps | i.hi_deps));
        }
        let mut new = Vec::new();
        for _ in 0..PASSES {
            new.clear();
            for (c, eq) in eqs.iter().map(|c| (c, true)).chain(les.iter().map(|c| (c, false))) {
                self.budget.charge(c.lin.terms.len())?;
                for sign in if eq { &[1i128, -1][..] } else { &[1i128][..] } {
                    if let Err(deps) = self.tighten(c, *sign, &mut new) {
                        return Some(Answer::Absurd(deps));
                    }
                }
            }
            if let Answer::Absurd(deps) = self.spread_products(&mut new) {
                return Some(Answer::Absurd(deps));
            }
            if new.is_empty() {
                break;
            }
        }
        Some(Answer::Open)
    }

    /// Tightens the bounds of products with those of their factors.
    fn spread_products(&mut self, changed: &mut Vec<usize>) -> Answer {
        for (p, vs) in &self.products {
            let (lo, hi) = self.product_bounds(vs);
            let i = &self.info[*p];
            if lo > i.lo || hi < i.hi {
                let deps = vs.iter().fold(ALWAYS, |d, v| d | self.info[*v].lo_deps | self.info[*v].hi_deps);
                let i = &mut self.info[*p];
                if lo > i.lo {
                    (i.lo, i.lo_deps) = (lo, deps);
                }
                if hi < i.hi {
                    (i.hi, i.hi_deps) = (hi, deps);
                }
                changed.push(*p);
                if i.lo > i.hi {
                    return Answer::Absurd(i.lo_deps | i.hi_deps);
                }
            }
        }
        Answer::Open
    }

    /// Tightens the bounds of the variables of `sign * c <= 0`, and adds those that changed to
    /// `changed`; or the decisions with which it cannot hold.
    fn tighten(&mut self, c: &Row, sign: i128, changed: &mut Vec<usize>) -> Result<(), Deps> {
        // The least value of the finite terms, and the term without one, if only one.
        let mut low = c.lin.k.checked_mul(sign).map_or(INF.saturating_neg(), clip);
        if is_infinite(low) {
            return Ok(());
        }
        let mut unbounded: Option<usize> = None;
        for &(v, a) in &c.lin.terms {
            let a = a.saturating_mul(sign);
            let i = &self.info[v];
            let least = scale_bound(a, if a > 0 { i.lo } else { i.hi });
            if is_infinite(least) {
                if unbounded.is_some() {
                    return Ok(());
                }
                unbounded = Some(v);
            } else {
                low = clip(low.saturating_add(least));
                if is_infinite(low) {
                    return Ok(());
                }
            }
        }
        if unbounded.is_none() && low > 0 {
            return Err(c.deps | self.range_deps(&c.lin, sign < 0));
        }
        for &(v, a) in &c.lin.terms {
            if unbounded.is_some_and(|u| u != v) {
                continue;
            }
            let a = a.saturating_mul(sign);
            let i = &self.info[v];
            // `a v <= -(the least value of the other terms)`.
            let least = if unbounded.is_some() { 0 } else { scale_bound(a, if a > 0 { i.lo } else { i.hi }) };
            let rhs = least.saturating_sub(low);
            // The bound follows from `c` and the bounds of the others that were used.
            let others = || {
                let others = Lin { terms: c.lin.terms.iter().copied().filter(|t| t.0 != v).collect(), k: 0 };
                c.deps | self.range_deps(&others, sign < 0)
            };
            if a > 0 {
                let hi = div_floor(rhs, a).map_or(INF, clip);
                if hi < i.hi {
                    let deps = others();
                    let i = &mut self.info[v];
                    (i.hi, i.hi_deps) = (hi, deps);
                    changed.push(v);
                }
            } else {
                let lo = div_ceil(rhs, a).map_or(INF.saturating_neg(), clip);
                if lo > i.lo {
                    let deps = others();
                    let i = &mut self.info[v];
                    (i.lo, i.lo_deps) = (lo, deps);
                    changed.push(v);
                }
            }
            let i = &self.info[v];
            if i.lo > i.hi {
                return Err(i.lo_deps | i.hi_deps);
            }
        }
        Ok(())
    }
}

impl Case {
    fn push(&mut self, row: Row, eq: bool) {
        for (v, _) in &row.lin.terms {
            if let Some(uses) = self.uses.get_mut(*v) {
                uses.push(self.rows.len());
            }
        }
        self.rows.push((row, eq));
    }

    /// Forgets the rows from number `n` on.
    fn truncate(&mut self, n: usize) {
        while self.rows.len() > n {
            let Some((row, _)) = self.rows.pop() else { break };
            for (v, _) in &row.lin.terms {
                self.uses.get_mut(*v).and_then(Vec::pop);
            }
        }
    }
}
