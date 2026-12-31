//! What to say about a goal that was not proved: values for which it is false, or a fact
//! with which it would follow. Nothing here is trusted. Values are found by a search and
//! checked by evaluation; a fact is one that [`prove_within`] uses.

use crate::{prove_within, Expr, Fact, Rel};

/// An unknown of a problem.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Unknown {
    Atom(u32),
    Flag(u32),
}

/// What [`explain`] found.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Explanation {
    /// Values of all unknowns, for which every hypothesis holds and the goal does not.
    pub counterexample: Option<Vec<(Unknown, i64)>>,
    /// A sum, difference or product in the goal or a hypothesis whose value is not the one of the same
    /// operation on the integers, for these values: it wraps around to the number given.
    pub wraps: Option<(Expr, i64)>,
    /// Facts, one or two, that the hypotheses neither contradict nor prove, and with which they prove the
    /// goal; empty when none were found.
    pub missing: Vec<Fact>,
}

/// Expression nodes that the search for values may evaluate.
const MAX_EVALUATED: usize = 3_000_000;
/// Starting points of the search.
const MAX_TRIES: usize = 200;
/// Values that falsify the goal, used to rule out facts that would not help.
const SAMPLES: usize = 4;
/// Steps of the solver per fact that is tried, and for all of them.
const STEPS_PER_FACT: u64 = 20_000;
const STEPS_FOR_FACTS: u64 = 200_000;
/// Unknowns and literals that facts are made of.
const MAX_UNKNOWNS: usize = 8;
const MAX_LITERALS: usize = 6;

/// Looks for the reason why `hyps` do not prove `goal`.
pub fn explain(hyps: &[Fact], goal: &Fact) -> Explanation {
    let mut search = Search::new(hyps, goal);
    let mut samples: Vec<Values> = Vec::new();
    while samples.len() < SAMPLES {
        match search.next() {
            Some(v) => samples.push(v),
            None => break,
        }
    }
    let missing = missing(hyps, goal, &samples);
    let wraps = samples.first().and_then(|v| std::iter::once(goal).chain(hyps).find_map(|f| v.wraps(f)));
    let counterexample = samples.into_iter().next().map(|v| search.unknowns.iter().map(|u| (*u, v.get(*u))).collect());
    Explanation { counterexample, wraps, missing }
}

/// The value of every unknown, by number.
#[derive(Clone, PartialEq)]
struct Values {
    atoms: Vec<i64>,
    flags: Vec<i64>,
}

impl Values {
    fn slot(&mut self, u: Unknown) -> Option<&mut i64> {
        match u {
            Unknown::Atom(a) => self.atoms.get_mut(a as usize),
            Unknown::Flag(a) => self.flags.get_mut(a as usize),
        }
    }

    fn get(&self, u: Unknown) -> i64 {
        let x = match u {
            Unknown::Atom(a) => self.atoms.get(a as usize),
            Unknown::Flag(a) => self.flags.get(a as usize),
        };
        x.copied().unwrap_or(0)
    }

    /// The value of `e` as the language computes it; `None` for a division by zero.
    fn eval(&self, e: &Expr) -> Option<i64> {
        let two = |a: &Expr, b: &Expr| Some((self.eval(a)?, self.eval(b)?));
        Some(match e {
            Expr::Const(c) => *c,
            Expr::Atom(a) => self.get(Unknown::Atom(*a)),
            Expr::Flag(a) => self.get(Unknown::Flag(*a)),
            Expr::Add(a, b) => two(a, b).map(|(a, b)| a.wrapping_add(b))?,
            Expr::Sub(a, b) => two(a, b).map(|(a, b)| a.wrapping_sub(b))?,
            Expr::Mul(a, b) => two(a, b).map(|(a, b)| a.wrapping_mul(b))?,
            // Of the divisions by another number than 0, only `MIN / -1` overflows: it is `MIN`.
            Expr::Div(a, b) => two(a, b).filter(|p| p.1 != 0).map(|(a, b)| a.checked_div(b).unwrap_or(a))?,
            Expr::Rem(a, b) => two(a, b).filter(|p| p.1 != 0).map(|(a, b)| a.checked_rem(b).unwrap_or(0))?,
            Expr::And(a, b) => two(a, b).map(|(a, b)| a & b)?,
            Expr::Or(a, b) => two(a, b).map(|(a, b)| a | b)?,
            Expr::Xor(a, b) => two(a, b).map(|(a, b)| a ^ b)?,
            // The count modulo 64, as the language does.
            Expr::Shl(a, b) => two(a, b).map(|(a, b)| a.wrapping_shl(b as u32))?,
            Expr::ShrU(a, b) => two(a, b).map(|(a, b)| (a as u64).wrapping_shr(b as u32) as i64)?,
            Expr::ShrS(a, b) => two(a, b).map(|(a, b)| a.wrapping_shr(b as u32))?,
            Expr::If(c, a, b) => self.eval(if self.holds(c)? { a } else { b })?,
        })
    }

    /// The first operation in `f` that wraps around, and to what: one whose operands do not.
    fn wraps(&self, f: &Fact) -> Option<(Expr, i64)> {
        let mut todo = vec![&f.lhs, &f.rhs];
        let mut found = None;
        while let Some(e) = todo.pop() {
            let exact = match e {
                Expr::Add(a, b) => i128::from(self.eval(a)?).checked_add(i128::from(self.eval(b)?)),
                Expr::Sub(a, b) => i128::from(self.eval(a)?).checked_sub(i128::from(self.eval(b)?)),
                Expr::Mul(a, b) => i128::from(self.eval(a)?).checked_mul(i128::from(self.eval(b)?)),
                _ => None,
            };
            let value = self.eval(e)?;
            if exact.is_some_and(|x| x != i128::from(value)) {
                found = Some((e.clone(), value));
                todo.clear();
            }
            match e {
                Expr::Const(_) | Expr::Atom(_) | Expr::Flag(_) => {}
                // Only the branch that is taken.
                Expr::If(c, a, b) => todo.extend([if self.holds(c)? { &**a } else { &**b }, &c.lhs, &c.rhs]),
                Expr::Add(a, b)
                | Expr::Sub(a, b)
                | Expr::Mul(a, b)
                | Expr::Div(a, b)
                | Expr::Rem(a, b)
                | Expr::And(a, b)
                | Expr::Or(a, b)
                | Expr::Xor(a, b)
                | Expr::Shl(a, b)
                | Expr::ShrU(a, b)
                | Expr::ShrS(a, b) => todo.extend([&**b, &**a]),
            }
        }
        found
    }

    fn holds(&self, f: &Fact) -> Option<bool> {
        let (a, b) = (self.eval(&f.lhs)?, self.eval(&f.rhs)?);
        Some(
            f.holds
                == match f.rel {
                    Rel::Eq => a == b,
                    Rel::Lt => a < b,
                    Rel::Le => a <= b,
                    Rel::Fits(op) => op.fits(a, b, 64),
                },
        )
    }
}

/// The unknowns of `e` and its literals, with repetitions, and its number of nodes.
fn read(e: &Expr, unknowns: &mut Vec<Unknown>, literals: &mut Vec<i64>) -> usize {
    let mut nodes = 0usize;
    let mut todo = vec![e];
    while let Some(e) = todo.pop() {
        nodes = nodes.saturating_add(1);
        match e {
            Expr::Const(c) => literals.push(*c),
            Expr::Atom(a) => unknowns.push(Unknown::Atom(*a)),
            Expr::Flag(a) => unknowns.push(Unknown::Flag(*a)),
            Expr::Add(a, b)
            | Expr::Sub(a, b)
            | Expr::Mul(a, b)
            | Expr::Div(a, b)
            | Expr::Rem(a, b)
            | Expr::And(a, b)
            | Expr::Or(a, b)
            | Expr::Xor(a, b)
            | Expr::Shl(a, b)
            | Expr::ShrU(a, b)
            | Expr::ShrS(a, b) => todo.extend([&**b, &**a]),
            Expr::If(c, a, b) => todo.extend([&**b, &**a, &c.rhs, &c.lhs]),
        }
    }
    nodes
}

/// The products of two terms with unknowns in `e`, as pairs of factors.
fn products(e: &Expr) -> Vec<(&Expr, &Expr)> {
    let mut out = Vec::new();
    let mut todo = vec![e];
    while let Some(e) = todo.pop() {
        match e {
            Expr::Const(_) | Expr::Atom(_) | Expr::Flag(_) => {}
            Expr::Add(a, b)
            | Expr::Sub(a, b)
            | Expr::Mul(a, b)
            | Expr::Div(a, b)
            | Expr::Rem(a, b)
            | Expr::And(a, b)
            | Expr::Or(a, b)
            | Expr::Xor(a, b)
            | Expr::Shl(a, b)
            | Expr::ShrU(a, b)
            | Expr::ShrS(a, b) => {
                if matches!(e, Expr::Mul(..)) && !matches!((&**a, &**b), (Expr::Const(_), _) | (_, Expr::Const(_))) {
                    out.push((&**a, &**b));
                }
                todo.extend([&**b, &**a]);
            }
            Expr::If(c, a, b) => todo.extend([&**b, &**a, &c.rhs, &c.lhs]),
        }
    }
    out
}

/// `fact` as facts that hold together exactly when it does: the parts of a condition that is
/// known to be true, or false, as far as every one of them is needed.
fn parts(fact: &Fact) -> Vec<Fact> {
    let mut out = Vec::new();
    let mut todo = vec![(fact.rel, &fact.lhs, &fact.rhs, fact.holds)];
    while let Some((rel, lhs, rhs, holds)) = todo.pop() {
        if let (Rel::Eq, Expr::If(c, a, b), Expr::Const(k)) = (rel, lhs, rhs) {
            // Whether a branch has the value `k`, where that can be read off.
            let is = |e: &Expr| if let Expr::Const(x) = e { Some((x == k) == holds) } else { None };
            let when = |value: bool| (c.rel, &c.lhs, &c.rhs, c.holds == value);
            match (is(a), is(b)) {
                (Some(true), Some(false)) => todo.push(when(true)),
                (Some(false), Some(true)) => todo.push(when(false)),
                (None, Some(false)) => todo.extend([(rel, &**a, rhs, holds), when(true)]),
                (Some(false), None) => todo.extend([(rel, &**b, rhs, holds), when(false)]),
                _ => out.push(Fact { rel, lhs: lhs.clone(), rhs: rhs.clone(), holds }),
            }
        } else {
            out.push(Fact { rel, lhs: lhs.clone(), rhs: rhs.clone(), holds });
        }
    }
    out
}

/// One thing the values have to satisfy.
struct Constraint {
    fact: Fact,
    unknowns: Vec<Unknown>,
    nodes: usize,
}

/// A search for values that starts from simple ones and repairs one constraint at a time.
struct Search {
    constraints: Vec<Constraint>,
    unknowns: Vec<Unknown>,
    literals: Vec<i64>,
    /// Pseudo-random, always the same.
    seed: u64,
    left: usize,
    tries: usize,
}

impl Search {
    fn new(hyps: &[Fact], goal: &Fact) -> Search {
        let mut literals = vec![0, 1, 2, -1, i64::MAX, i64::MIN];
        let mut all = Vec::new();
        let negated = Fact { holds: !goal.holds, ..goal.clone() };
        let mut constraints = Vec::new();
        for fact in [&negated].into_iter().chain(hyps).flat_map(parts) {
            let mut unknowns = Vec::new();
            let nodes = read(&fact.lhs, &mut unknowns, &mut literals);
            let nodes = nodes.saturating_add(read(&fact.rhs, &mut unknowns, &mut literals));
            unknowns.sort_unstable();
            unknowns.dedup();
            all.extend(&unknowns);
            constraints.push(Constraint { fact, unknowns, nodes });
        }
        all.sort_unstable();
        all.dedup();
        for c in literals.clone() {
            literals.extend([c.wrapping_add(1), c.wrapping_sub(1)]);
        }
        literals.sort_unstable_by_key(|c| c.unsigned_abs());
        literals.dedup();
        literals.truncate(24);
        if [&negated].into_iter().chain(hyps).any(|f| !products(&f.lhs).is_empty() || !products(&f.rhs).is_empty()) {
            // Two of these have a product that wraps.
            literals.extend([1 << 31, 1 << 32, 1 << 33]);
        }
        Search { constraints, unknowns: all, literals, seed: 0x9e37_79b9_7f4a_7c15, left: MAX_EVALUATED, tries: 0 }
    }

    fn random(&mut self, n: usize) -> usize {
        self.seed ^= self.seed << 13;
        self.seed ^= self.seed >> 7;
        self.seed ^= self.seed << 17;
        usize::try_from(self.seed.checked_rem(n as u64).unwrap_or(0)).unwrap_or(0)
    }

    fn satisfied(&mut self, i: usize, v: &Values) -> bool {
        let Some(c) = self.constraints.get(i) else { return true };
        self.left = self.left.saturating_sub(c.nodes);
        v.holds(&c.fact) == Some(true)
    }

    /// Other values than those found before, mostly.
    fn next(&mut self) -> Option<Values> {
        while self.left > 0 && self.tries < MAX_TRIES {
            let mut v = self.start();
            self.tries = self.tries.saturating_add(1);
            if self.repair(&mut v) {
                self.simplify(&mut v);
                return Some(v);
            }
        }
        None
    }

    fn start(&mut self) -> Values {
        let size =
            |f: &dyn Fn(&Unknown) -> Option<u32>| self.unknowns.iter().filter_map(f).max().map_or(0, |n| (n as usize).saturating_add(1));
        let atoms = size(&|u| if let Unknown::Atom(a) = u { Some(*a) } else { None });
        let flags = size(&|u| if let Unknown::Flag(a) = u { Some(*a) } else { None });
        let mut v = Values { atoms: vec![0; atoms], flags: vec![0; flags] };
        match self.tries {
            0 => {}
            1 => v.atoms.iter_mut().for_each(|x| *x = 1),
            _ => {
                // Every other time the values are at the edges, where sums wrap around.
                let edges = [2, 8, 1000, i64::MAX, i64::MAX, -1];
                let edge = self.tries & 1 == 0;
                for u in self.unknowns.clone() {
                    let value = match u {
                        Unknown::Flag(_) => i64::from(self.random(2) == 0),
                        Unknown::Atom(_) if edge => edges.get(self.random(edges.len())).copied().unwrap_or(0),
                        Unknown::Atom(_) => {
                            let k = self.random(self.literals.len());
                            self.literals.get(k).copied().unwrap_or(0)
                        }
                    };
                    if let Some(x) = v.slot(u) {
                        *x = value;
                    }
                }
            }
        }
        v
    }

    /// Changes `v` one unknown at a time until every constraint holds.
    fn repair(&mut self, v: &mut Values) -> bool {
        for _ in 0..60 {
            let broken: Vec<usize> = (0..self.constraints.len()).filter(|&i| !self.satisfied(i, v)).collect();
            if broken.is_empty() {
                return true;
            }
            if self.left == 0 {
                return false;
            }
            let k = self.random(broken.len());
            let Some(&i) = broken.get(k) else { return false };
            let mut best: Option<(usize, u64, Unknown, i64)> = None;
            // Sometimes any step, to leave a corner.
            let any = self.random(8) == 0;
            for u in self.constraints.get(i).map(|c| c.unknowns.clone()).unwrap_or_default() {
                let old = v.get(u);
                for x in self.values(i, u, v) {
                    if x == old {
                        continue;
                    }
                    if let Some(slot) = v.slot(u) {
                        *slot = x;
                    }
                    let broken = (0..self.constraints.len())
                        .filter(|&j| self.constraints.get(j).is_some_and(|c| c.unknowns.contains(&u)) && !self.satisfied(j, v))
                        .count();
                    let score = (if any { self.random(64) } else { broken }, x.unsigned_abs(), u, x);
                    if best.is_none_or(|b| score < b) {
                        best = Some(score);
                    }
                }
                if let Some(slot) = v.slot(u) {
                    *slot = old;
                }
            }
            let Some((.., u, x)) = best else { return false };
            if let Some(slot) = v.slot(u) {
                *slot = x;
            }
        }
        false
    }

    /// Values of `u` that may repair the constraint `i`: those that make its sides equal or
    /// differ by one, if they depend on `u` linearly, and simple ones.
    fn values(&mut self, i: usize, u: Unknown, v: &mut Values) -> Vec<i64> {
        if let Unknown::Flag(_) = u {
            return vec![0, 1];
        }
        let mut out = self.literals.clone();
        for w in &self.unknowns {
            if *w != u && matches!(w, Unknown::Atom(_)) {
                let x = v.get(*w);
                out.extend([x, x.wrapping_add(1), x.wrapping_sub(1)]);
            }
        }
        out.truncate(48);
        let Some(c) = self.constraints.get(i) else { return out };
        self.left = self.left.saturating_sub(c.nodes.saturating_mul(2));
        let old = v.get(u);
        let sides = |v: &Values| (v.eval(&c.fact.lhs), v.eval(&c.fact.rhs));
        let here = sides(v);
        if let Some(slot) = v.slot(u) {
            *slot = old.wrapping_add(1);
        }
        let there = sides(v);
        if let Some(slot) = v.slot(u) {
            *slot = old;
        }
        if let ((Some(a), Some(b)), (Some(c), Some(d))) = (here, there) {
            // The difference of the sides, and where one of them is about to wrap around.
            let gap = (a.wrapping_sub(b), c.wrapping_sub(d));
            for ((from, to), want) in [(gap, 0i64), (gap, 1), (gap, -1), ((a, c), i64::MIN), ((b, d), i64::MIN)] {
                if let Some(q) = want.wrapping_sub(from).checked_div(to.wrapping_sub(from)) {
                    let x = old.wrapping_add(q);
                    out.extend([x, x.wrapping_add(1), x.wrapping_sub(1)]);
                }
            }
        }
        out
    }

    /// Brings the values nearer to zero where the constraints allow it.
    fn simplify(&mut self, v: &mut Values) {
        for u in self.unknowns.clone() {
            let old = v.get(u);
            for x in [0i64, 1, 2, 3, 4, 5, -1, 8, 10, 100, 1000] {
                if x.unsigned_abs() >= old.unsigned_abs() {
                    continue;
                }
                if let Some(slot) = v.slot(u) {
                    *slot = x;
                }
                if (0..self.constraints.len()).all(|i| self.satisfied(i, v)) {
                    break;
                }
                if let Some(slot) = v.slot(u) {
                    *slot = old;
                }
            }
        }
    }
}

/// The literals of `e` that are not factors: bounds, and what is added to them.
fn bounds(e: &Expr, literals: &mut Vec<i64>) {
    let mut todo = vec![e];
    while let Some(e) = todo.pop() {
        match e {
            Expr::Const(c) => literals.push(*c),
            Expr::Add(a, b) | Expr::Sub(a, b) => todo.extend([&**b, &**a]),
            Expr::If(c, a, b) => todo.extend([&**b, &**a, &c.rhs, &c.lhs]),
            _ => {}
        }
    }
}

/// Bounds small enough that a product of two numbers within them does not wrap.
const SMALL: i64 = 1_000_000_000;

/// The first of some simple facts about the unknowns near `goal` with which `hyps` prove it.
/// Not those that are as simple as `goal`, when that is simple itself.
fn missing(hyps: &[Fact], goal: &Fact, samples: &[Values]) -> Vec<Fact> {
    let simple = |e: &Expr| matches!(e, Expr::Const(_) | Expr::Atom(_) | Expr::Flag(_));
    let (mut unknowns, mut literals) = (Vec::new(), Vec::new());
    for e in [&goal.lhs, &goal.rhs] {
        read(e, &mut unknowns, &mut Vec::new());
        bounds(e, &mut literals);
    }
    let goals = unknowns.clone();
    for f in hyps {
        let mut own = Vec::new();
        let mut numbers = Vec::new();
        for e in [&f.lhs, &f.rhs] {
            read(e, &mut own, &mut numbers);
        }
        if own.iter().any(|u| goals.contains(u)) {
            unknowns.extend(own);
        }
    }
    let mut seen = Vec::new();
    for u in unknowns {
        if !seen.contains(&u) && seen.len() < MAX_UNKNOWNS {
            seen.push(u);
        }
    }
    literals.retain(|c| c.unsigned_abs() > 1);
    literals.sort_unstable();
    literals.dedup();
    literals.truncate(MAX_LITERALS);
    let atoms: Vec<Expr> = seen.iter().filter_map(|u| if let Unknown::Atom(a) = u { Some(Expr::Atom(*a)) } else { None }).collect();
    let fact = |rel: Rel, lhs: &Expr, rhs: &Expr, holds: bool| Fact { rel, lhs: lhs.clone(), rhs: rhs.clone(), holds };
    let zero = Expr::Const(0);
    let small = |x: &Expr| fact(Rel::Le, x, &Expr::Const(SMALL), true);
    let mut sums = Vec::new();
    // A test of a sum that may wrap says less than one of a difference that does not.
    for f in hyps.iter().filter(|f| matches!(f.rel, Rel::Lt | Rel::Le)) {
        let less = |a: &Expr, b: &Expr| Expr::Sub(Box::new(a.clone()), Box::new(b.clone()));
        let (sum, other, left) = match (&f.lhs, &f.rhs) {
            (Expr::Add(a, b), c) => ((a, b), c, true),
            (c, Expr::Add(a, b)) => ((a, b), c, false),
            _ => continue,
        };
        if samples.iter().any(|v| v.wraps(f).is_some()) && simple(other) && simple(sum.0) && simple(sum.1) {
            for (x, y) in [sum, (sum.1, sum.0)].into_iter().filter(|(x, _)| matches!(***x, Expr::Atom(_))) {
                let d = less(other, y);
                sums.push(if left { fact(f.rel, x, &d, f.holds) } else { fact(f.rel, &d, x, f.holds) });
            }
        }
    }
    // An index `x` below `n` that moves on by `y`: both ends of what `y` may be, in one test.
    let mut steps_on: Vec<Vec<Fact>> = Vec::new();
    for (x, y) in [&goal.lhs, &goal.rhs].into_iter().filter_map(|e| if let Expr::Add(a, b) = e { Some((&**a, &**b)) } else { None }) {
        for (x, y) in [(x, y), (y, x)].into_iter().filter(|(x, y)| matches!((x, y), (Expr::Atom(_), Expr::Atom(_)))) {
            for n in hyps.iter().filter(|f| f.holds && matches!(f.rel, Rel::Lt | Rel::Le) && f.lhs == *x && simple(&f.rhs)).map(|f| &f.rhs)
            {
                let room = fact(Rel::Le, y, &Expr::Sub(Box::new(n.clone()), Box::new(x.clone())), true);
                steps_on.extend([vec![room.clone()], vec![fact(Rel::Le, &zero, y, true), room]]);
            }
        }
    }
    let mut facts: Vec<Fact> = Vec::new();
    facts.extend(atoms.iter().map(|x| fact(Rel::Le, &zero, x, true)));
    let signs = facts.len();
    // What fits is asked for the sake of a sum that would wrap.
    let fits = matches!(goal.rel, Rel::Fits(_));
    if fits || samples.iter().any(|v| v.wraps(goal).is_some()) {
        facts.extend(atoms.iter().map(small));
    }
    // The one that asks for less comes first.
    for rel in [Rel::Le, Rel::Lt] {
        for x in &atoms {
            facts.extend(atoms.iter().filter(|y| *y != x).map(|y| fact(rel, x, y, true)));
        }
    }
    facts.extend(atoms.iter().map(|x| fact(Rel::Eq, x, &zero, false)));
    facts.extend(atoms.iter().map(|x| fact(Rel::Lt, &zero, x, true)));
    facts.extend(atoms.iter().map(|x| fact(Rel::Lt, x, &Expr::Const(i64::MAX), true)));
    for x in &atoms {
        for c in &literals {
            facts.push(fact(Rel::Le, x, &Expr::Const(*c), true));
            facts.push(fact(Rel::Lt, x, &Expr::Const(*c), true));
            facts.push(fact(Rel::Le, &Expr::Const(*c), x, true));
        }
    }
    facts.extend(
        seen.iter()
            .filter_map(|u| match u {
                Unknown::Flag(a) => Some([1, 0].map(|b| fact(Rel::Eq, &Expr::Flag(*a), &Expr::Const(b), true))),
                Unknown::Atom(_) => None,
            })
            .flatten(),
    );
    let mut facts: Vec<Vec<Fact>> = facts.into_iter().map(|f| vec![f]).collect();
    let factors = [&goal.lhs, &goal.rhs].into_iter().flat_map(products).filter(|(x, y)| simple(x) && simple(y));
    let mut pairs: Vec<Vec<Fact>> = factors.map(|(x, y)| vec![small(x), small(y)]).collect();
    if let (true, Expr::Atom(_), Expr::Atom(_)) = (fits, &goal.lhs, &goal.rhs) {
        let (x, y) = (&goal.lhs, &goal.rhs);
        pairs.push(vec![small(x), small(y)]);
        pairs.push(vec![fact(Rel::Le, &zero, x, true), small(x), fact(Rel::Le, &zero, y, true), small(y)]);
    }
    facts.splice(signs..signs, sums.into_iter().map(|f| vec![f]).chain(steps_on).chain(pairs));
    if !fits && simple(&goal.lhs) && simple(&goal.rhs) {
        facts.retain(|f| f.iter().any(|f| !simple(&f.lhs) || !simple(&f.rhs)));
    }
    let mut left = STEPS_FOR_FACTS;
    let mut with = hyps.to_vec();
    for new in facts {
        // Where the goal is false and the hypotheses hold, facts that help are false.
        if new.contains(goal) || samples.iter().any(|v| new.iter().all(|f| v.holds(f) == Some(true))) {
            continue;
        }
        if left == 0 {
            break;
        }
        with.truncate(hyps.len());
        with.extend(new.iter().cloned());
        let (proved, steps) = prove_within(&with, goal, left.min(STEPS_PER_FACT));
        left = left.saturating_sub(steps);
        if proved {
            // Not a contradiction, from which everything follows, and not one that leaves only
            // the case that two values are equal.
            let absurd = Fact { rel: Rel::Eq, lhs: Expr::Const(0), rhs: Expr::Const(1), holds: true };
            let equal = |f: &Fact| Fact { rel: Rel::Eq, holds: true, ..f.clone() };
            let narrow = std::iter::once(absurd).chain(new.iter().filter(|f| f.rel == Rel::Le).map(equal));
            let mut proves = |f: Fact| {
                let (proved, steps) = prove_within(&with, &f, left.min(STEPS_PER_FACT));
                left = left.saturating_sub(steps);
                proved
            };
            if narrow.into_iter().any(&mut proves) {
                continue;
            }
            // What the hypotheses say already is not missing. Where they prove the goal, nothing is.
            let mut known = |f: &Fact| {
                let (proved, steps) = prove_within(hyps, f, left.min(STEPS_PER_FACT));
                left = left.saturating_sub(steps);
                proved
            };
            if known(goal) {
                break;
            }
            let new: Vec<Fact> = new.into_iter().filter(|f| !known(f)).collect();
            // Without steps left nobody knows whether these are known.
            if left == 0 {
                break;
            }
            if !new.is_empty() {
                return new;
            }
        }
    }
    Vec::new()
}
