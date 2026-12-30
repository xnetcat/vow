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

use super::{corners, product_bounds, Con, How, Info, Key, Solver, Split, System};
use crate::linear::{Answer, Deps, Linear, Row, ALWAYS};
use crate::num::{clip, div_ceil, div_floor, is_infinite, scale_bound, Lin, INF};
use crate::trace::{Beside, Id, Node, Parts, Tight, Trace, What, Why, PLAIN};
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
        if let Some((deps, why)) = sys.absurd {
            return Some(Answer::Absurd(deps, why));
        }
        let linear = match linear {
            Some(linear) => linear,
            None => {
                let (mut eqs, mut les) = (sys.eqs.clone(), sys.les.clone());
                self.multiply(&mut eqs, &mut les)?;
                self.add_bounds(&mut eqs, &mut les);
                Linear::new(eqs, les, self.budget, &mut self.trace)?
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
            if let absurd @ Answer::Absurd(..) = self.enter(case, new, &mut splits)? {
                return Some(absurd);
            }
        }
        let found = case.linear.solve(self.budget, &mut self.trace);
        if let Some(absurd @ Answer::Absurd(..)) = found {
            return Some(absurd);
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
        let mut out = split.out.0;
        for (c, at) in split.alts.into_iter().zip(split.at.0) {
            let bounds: Vec<_> = self.info.iter().map(|i| (i.lo, i.hi, i.lo_deps, i.hi_deps, i.lo_why, i.hi_why)).collect();
            let (mark, rows) = (case.linear.mark(), case.rows.len());
            let mut new = System::default();
            let assumed = self.trace.add(|| Node::Assume);
            new.assume(c, own, assumed, &mut self.trace);
            let mut splits = splits.clone();
            let answer = match self.enter(case, new, &mut splits)? {
                Answer::Open => self.cases(case, splits, deeper)?,
                absurd => absurd,
            };
            case.linear.undo(&mark);
            case.truncate(rows);
            for (i, b) in self.info.iter_mut().zip(bounds) {
                (i.lo, i.hi, i.lo_deps, i.hi_deps, i.lo_why, i.hi_why) = b;
            }
            match answer {
                Answer::Open => return Some(Answer::Open),
                // The contradiction is there without this decision.
                Answer::Absurd(d, why) if d & own == 0 => return Some(Answer::Absurd(d, why)),
                Answer::Absurd(d, why) => {
                    deps |= d & !own;
                    out.push((at, assumed, why.0));
                }
            }
        }
        Some(Answer::Absurd(deps, Beside(self.trace.add(|| Node::Cases(split.of.0, out)))))
    }

    /// Adds `new` to a case, with what follows for the bounds and for products.
    fn enter(&mut self, case: &mut Case, new: System, splits: &mut Vec<Split>) -> Option<Answer> {
        if let Some((deps, why)) = new.absurd {
            return Some(Answer::Absurd(deps, why));
        }
        splits.extend(new.splits);
        let from = case.rows.len();
        for row in new.eqs {
            let minus = row.lin.scale(-1);
            let minus = minus.map(|lin| Row { lin, deps: row.deps, why: Beside(self.trace.sum(|| [(row.why.0, -1)])) });
            for row in minus.into_iter().chain([row.clone()]) {
                case.linear.add(row, self.budget, &mut self.trace)?;
            }
            case.push(row, true);
        }
        for row in new.les {
            case.linear.add(row.clone(), self.budget, &mut self.trace)?;
            case.push(row, false);
        }
        let mut changed = Vec::new();
        if let absurd @ Answer::Absurd(..) = self.spread(case, from, &mut changed)? {
            return Some(absurd);
        }
        changed.sort_unstable();
        changed.dedup();
        for v in changed {
            for row in self.bounds_of(v).into_iter().flatten() {
                case.linear.add(row, self.budget, &mut self.trace)?;
            }
        }
        if !self.products.is_empty() {
            let part = |of: bool| case.rows.iter().filter(|r| r.1 == of).map(|r| r.0.clone()).collect::<Vec<_>>();
            let (mut eqs, mut les) = (part(true), part(false));
            let known = (eqs.len(), les.len());
            self.multiply(&mut eqs, &mut les)?;
            for row in les.into_iter().skip(known.1) {
                case.linear.add(row, self.budget, &mut self.trace)?;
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
            let mut left = Vec::new();
            for (c, at) in std::mem::take(&mut s.alts).into_iter().zip(std::mem::take(&mut s.at.0)) {
                match says.next() {
                    Some(Some(Err(deps))) => {
                        s.deps |= deps;
                        if self.trace.on {
                            let assumed = self.trace.add(|| Node::Assume);
                            let why = self.why_not(case, &c, assumed);
                            s.out.0.push((at, assumed, why));
                        }
                    }
                    _ => {
                        left.push(c);
                        s.at.0.push(at);
                    }
                }
            }
            s.alts = left;
            if s.alts.len() < 2 {
                settled = true;
                new.split(s, &mut self.trace);
            } else {
                splits.push(s);
            }
        }
        Some(settled)
    }

    /// The false fact behind an `Err` of [`Solver::says`], when `c` is assumed as the block `assumed`.
    fn why_not(&mut self, case: &Case, c: &Con, assumed: Id) -> Id {
        match c {
            Con::Le(l, how) => {
                let why = how.why(assumed, &mut self.trace);
                if self.range(l).0 > 0 {
                    let mut parts = self.range_parts(l, false);
                    parts.push((why, 1));
                    return self.trace.sum(|| parts);
                }
                match case.linear.says(l, why, &mut self.trace) {
                    Some(Err((_, why))) => why.0,
                    _ => PLAIN,
                }
            }
            Con::Eq(l, how) => {
                let why = how.why(assumed, &mut self.trace);
                let above = self.range(l).0 > 0;
                let mut parts = self.range_parts(l, !above);
                parts.push((why, if above { 1 } else { -1 }));
                self.trace.sum(|| parts)
            }
            Con::All(cs) => match cs.iter().find(|c| matches!(self.says(case, c), Some(Err(_)))) {
                Some(c) => self.why_not(case, c, assumed),
                None => PLAIN,
            },
            Con::Any(cs, how) => {
                let of = how.why(assumed, &mut self.trace);
                if cs.is_empty() {
                    return of;
                }
                let mut out = Vec::new();
                for (i, c) in cs.iter().enumerate() {
                    let assumed = self.trace.add(|| Node::Assume);
                    out.push((i, assumed, self.why_not(case, c, assumed)));
                }
                self.trace.add(|| Node::Cases(of, out))
            }
        }
    }

    /// Whether `c` holds, or the decisions with which it does not, as far as the bounds or one
    /// constraint of the case say so.
    fn says(&self, case: &Case, c: &Con) -> Option<Result<(), Deps>> {
        match c {
            Con::Le(l, _) => {
                let (lo, hi) = self.range(l);
                if hi <= 0 {
                    Some(Ok(()))
                } else if lo > 0 {
                    Some(Err(self.range_deps(l, false)))
                } else {
                    case.linear.says(l, PLAIN, &mut Trace::default()).map(|r| r.map_err(|e| e.0))
                }
            }
            Con::Eq(l, _) => {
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
            Con::Any(cs, _) => {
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
    fn open(&mut self, case: &Case, splits: &mut Vec<Split>, solved: bool) -> Option<Split> {
        let mut used: Vec<usize> = (0..case.uses.len()).filter(|v| case.uses.get(*v).is_some_and(|u| !u.is_empty())).collect();
        used.retain(|v| self.info[*v].lo < self.info[*v].hi);
        // A number of times that a sum wraps around, or a bit.
        let mut small: Vec<usize> =
            self.vars.iter().filter(|(k, _)| matches!(k, Key::Quot(_) | Key::Sign(_) | Key::Flag(_))).map(|(_, v)| *v).collect();
        small.retain(|v| used.binary_search(v).is_ok());
        small.sort_unstable();
        let mut trace = std::mem::take(&mut self.trace);
        let found = self.open_with(case, splits, solved, small, used, &mut trace);
        self.trace = trace;
        found
    }

    fn open_with(
        &self,
        case: &Case,
        splits: &mut Vec<Split>,
        solved: bool,
        small: Vec<usize>,
        used: Vec<usize>,
        trace: &mut Trace,
    ) -> Option<Split> {
        let value = |l: &Lin| if solved { case.linear.value(l) } else { None };
        // l <= at or l >= at + 1; first the one with 0: no wrapping.
        let mut around = |l: &Lin, at: i128| {
            let less = l.plus(at.checked_neg()?)?;
            let below = Con::Le(less.clone(), How::first());
            let above = Con::Le(l.scale(-1)?.plus(at.checked_add(1)?)?, How::first());
            let (alts, order) = if at >= 0 { (vec![below, above], vec![0, 1]) } else { (vec![above, below], vec![1, 0]) };
            Some(Split { alts, deps: ALWAYS, at: Beside(order), of: Beside(trace.add(|| Node::Cut(less))), out: Beside(Vec::new()) })
        };
        let fraction = if solved { case.linear.fractional() } else { None };
        if let Some(f) = fraction.as_ref().filter(|f| f.never) {
            return around(&f.sum, f.below);
        }
        let between = |v: usize| {
            let i = &self.info[v];
            match value(&Lin::var(v)) {
                Some((_, 1)) => None,
                Some((n, d)) => Some((v, div_floor(n, d)?)),
                None if is_infinite(i.lo) || is_infinite(i.hi) => None,
                None => Some((v, 0i128.clamp(i.lo, i.hi.checked_sub(1)?))),
            }
        };
        if let Some(s) = small.into_iter().filter_map(between).find_map(|(v, at)| around(&Lin::var(v), at)) {
            return Some(s);
        }
        let violated = |c: &Con| {
            fn holds(c: &Con, value: &dyn Fn(&Lin) -> Option<(i128, i128)>) -> bool {
                match c {
                    Con::Le(l, _) => value(l).is_some_and(|(n, _)| n <= 0),
                    Con::Eq(l, _) => value(l).is_some_and(|(n, _)| n == 0),
                    Con::All(cs) => cs.iter().all(|c| holds(c, value)),
                    Con::Any(cs, _) => cs.iter().any(|c| holds(c, value)),
                }
            }
            !holds(c, &value)
        };
        if let Some(i) = splits.iter().position(|s| s.alts.iter().all(violated)) {
            return Some(splits.remove(i));
        }
        if let Some(s) = fraction.and_then(|f| around(&f.sum, f.below)) {
            return Some(s);
        }
        used.into_iter().filter(|_| solved).filter_map(between).find_map(|(v, at)| around(&Lin::var(v), at))
    }

    /// The finite bounds of `v` as constraints `<= 0`.
    fn bounds_of(&self, v: usize) -> [Option<Row>; 2] {
        let i = &self.info[v];
        let low = Row { lin: Lin { terms: [(v, -1)].into(), k: i.lo }, deps: i.lo_deps, why: Beside(i.lo_why) };
        let high = Row { lin: Lin { terms: [(v, 1)].into(), k: i.hi.saturating_neg() }, deps: i.hi_deps, why: Beside(i.hi_why) };
        [(!is_infinite(i.lo)).then_some(low), (!is_infinite(i.hi)).then_some(high)]
    }

    /// Adds the finite bounds of every variable of a system to it, as constraints.
    pub(super) fn add_bounds(&mut self, eqs: &mut Vec<Row>, les: &mut Vec<Row>) {
        let mut used: Vec<usize> = eqs.iter().chain(&*les).flat_map(|c| c.lin.terms.iter().map(|t| t.0)).collect();
        used.sort_unstable();
        used.dedup();
        for v in used {
            let i = &self.info[v];
            if i.lo == i.hi {
                let (lin, deps, high, low) =
                    (Lin { terms: [(v, 1)].into(), k: i.lo.saturating_neg() }, i.lo_deps | i.hi_deps, i.hi_why, i.lo_why);
                let why = self.trace.between([(high, 1)], [(low, 1)], || What::Lin(lin.clone()));
                eqs.push(Row { lin, deps, why: Beside(why) });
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
                if let Err((deps, why)) = self.tighten(row, *sign, &mut new) {
                    return Some(Answer::Absurd(deps, why));
                }
            }
            if !new.is_empty() && !self.products.is_empty() {
                if let absurd @ Answer::Absurd(..) = self.spread_products(&mut new) {
                    return Some(absurd);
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

    /// What the bound of `v` that `sign * c <= 0` gives with those of the other variables depends on, and the fact, divided by `d`.
    fn others(&mut self, c: &Row, v: usize, sign: i128, d: i128) -> (Deps, Id) {
        let mut deps = c.deps;
        for (w, a) in c.lin.terms.iter().filter(|t| t.0 != v) {
            let i = &self.info[*w];
            deps |= if (*a > 0) == (sign < 0) { i.hi_deps } else { i.lo_deps };
        }
        let info = &self.info;
        let parts = || ends(info, &c.lin, sign < 0).filter(|e| e.0 != v).map(|e| (e.1, e.2)).chain([(c.why.0, sign)]);
        (deps, self.trace.tight(Tight::By(d), parts))
    }

    /// The decisions that the bounds of `l` depend on: the greatest value, or the least.
    fn range_deps(&self, l: &Lin, greatest: bool) -> Deps {
        l.terms.iter().fold(ALWAYS, |deps, &(v, a)| {
            let i = &self.info[v];
            deps | if (a > 0) == greatest { i.hi_deps } else { i.lo_deps }
        })
    }

    /// The facts whose sum says what the greatest (or the least) value of `l` within the bounds is.
    pub(super) fn range_parts(&self, l: &Lin, greatest: bool) -> Parts {
        if self.trace.on {
            ends(&self.info, l, greatest).map(|e| (e.1, e.2)).collect()
        } else {
            Vec::new()
        }
    }

    /// Tightens the bounds with consequences of `eqs = 0` and `les <= 0`.
    pub(super) fn propagate(&mut self, eqs: &[Row], les: &[Row]) -> Option<Answer> {
        if let Some(v) = self.info.iter().position(|i| i.lo > i.hi) {
            let (deps, why) = self.crossed(v);
            return Some(Answer::Absurd(deps, why));
        }
        let mut new = Vec::new();
        for _ in 0..PASSES {
            new.clear();
            for (c, eq) in eqs.iter().map(|c| (c, true)).chain(les.iter().map(|c| (c, false))) {
                self.budget.charge(c.lin.terms.len())?;
                for sign in if eq { &[1i128, -1][..] } else { &[1i128][..] } {
                    if let Err((deps, why)) = self.tighten(c, *sign, &mut new) {
                        return Some(Answer::Absurd(deps, why));
                    }
                }
            }
            if let absurd @ Answer::Absurd(..) = self.spread_products(&mut new) {
                return Some(absurd);
            }
            if new.is_empty() {
                break;
            }
        }
        Some(Answer::Open)
    }

    /// The contradiction that the least value of `v` is above its greatest one.
    fn crossed(&mut self, v: usize) -> (Deps, Why) {
        let i = &self.info[v];
        let (deps, low, high) = (i.lo_deps | i.hi_deps, i.lo_why, i.hi_why);
        (deps, Beside(self.trace.sum(|| [(low, 1), (high, 1)])))
    }

    /// Tightens the bounds of products with those of their factors.
    fn spread_products(&mut self, changed: &mut Vec<usize>) -> Answer {
        for (p, vs) in &self.products {
            let (lo, hi) = product_bounds(&self.info, vs);
            let i = &self.info[*p];
            if lo > i.lo || hi < i.hi {
                let deps = vs.iter().fold(ALWAYS, |d, v| d | self.info[*v].lo_deps | self.info[*v].hi_deps);
                let (low, high) = corners(&mut self.trace, &self.info, vs);
                let i = &mut self.info[*p];
                if lo > i.lo {
                    (i.lo, i.lo_deps, i.lo_why) = (lo, deps, low);
                }
                if hi < i.hi {
                    (i.hi, i.hi_deps, i.hi_why) = (hi, deps, high);
                }
                changed.push(*p);
                if i.lo > i.hi {
                    let (deps, why) = self.crossed(*p);
                    return Answer::Absurd(deps, why);
                }
            }
        }
        Answer::Open
    }

    /// Tightens the bounds of the variables of `sign * c <= 0`, and adds those that changed to
    /// `changed`; or the decisions with which it cannot hold.
    fn tighten(&mut self, c: &Row, sign: i128, changed: &mut Vec<usize>) -> Result<(), (Deps, Why)> {
        let signed = |x: i128| if sign < 0 { x.checked_neg() } else { Some(x) };
        // The least value of the finite terms, and the term without one, if only one.
        let mut low = signed(c.lin.k).map_or(INF.saturating_neg(), clip);
        if is_infinite(low) {
            return Ok(());
        }
        let mut unbounded: Option<usize> = None;
        for &(v, a) in &c.lin.terms {
            let a = signed(a).unwrap_or(i128::MAX);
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
            let deps = c.deps | self.range_deps(&c.lin, sign < 0);
            let info = &self.info;
            let why = self.trace.sum(|| ends(info, &c.lin, sign < 0).map(|e| (e.1, e.2)).chain([(c.why.0, sign)]));
            return Err((deps, Beside(why)));
        }
        for &(v, a) in &c.lin.terms {
            if unbounded.is_some_and(|u| u != v) {
                continue;
            }
            let a = signed(a).unwrap_or(i128::MAX);
            let i = &self.info[v];
            // `a v <= -(the least value of the other terms)`.
            let least = if unbounded.is_some() { 0 } else { scale_bound(a, if a > 0 { i.lo } else { i.hi }) };
            let rhs = least.saturating_sub(low);
            // The bound follows from `c` and the bounds of the others that were used.
            if a > 0 {
                let hi = div_floor(rhs, a).map_or(INF, clip);
                if hi < i.hi {
                    let (deps, why) = self.others(c, v, sign, a);
                    let i = &mut self.info[v];
                    (i.hi, i.hi_deps, i.hi_why) = (hi, deps, why);
                    changed.push(v);
                }
            } else {
                let lo = div_ceil(rhs, a).map_or(INF.saturating_neg(), clip);
                if lo > i.lo {
                    let (deps, why) = self.others(c, v, sign, a.saturating_neg());
                    let i = &mut self.info[v];
                    (i.lo, i.lo_deps, i.lo_why) = (lo, deps, why);
                    changed.push(v);
                }
            }
            let i = &self.info[v];
            if i.lo > i.hi {
                return Err(self.crossed(v));
            }
        }
        Ok(())
    }
}

/// The variables of `l`, each with the fact for the greatest (or the least) value of its term, and what that is multiplied with.
fn ends<'a>(info: &'a [Info], l: &'a Lin, greatest: bool) -> impl Iterator<Item = (usize, Id, i128)> + 'a {
    l.terms.iter().map(move |&(v, a)| {
        let i = &info[v];
        (v, if (a > 0) == greatest { i.hi_why } else { i.lo_why }, a.saturating_abs())
    })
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
