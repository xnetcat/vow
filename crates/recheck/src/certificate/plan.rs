//! Plans: a certificate in smaller steps, for a checker that knows only sums (`docs/internals/self.md`, "Plans").
//!
//! Nothing here is trusted. A plan that is wrong proves nothing to the one that follows it, and where this file does not know how to say
//! a step in the smaller ones there is no plan.

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};

use super::form::Said;
use super::poly::Poly;
use super::rules::{AT_MOST, CLOSE, CUT, DIVIDES, EQUAL, FLOOR, GIVEN, RANGE, REFUTE, SAME, TIMES, WRAP};
use super::{Form, Reader, Var, STEPS};
use crate::numbers::{Fact, Number, Op, Rel};

/// A term that is a number. Equal terms have the same place in [`Question::nums`].
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Num {
    Const(i64),
    Unknown(u32),
    /// `+`, `-` or `*`.
    Op(Op, usize, usize),
    /// An `if`: its condition and its arms. It has a number like an `Unknown`, and is one of its arms where a plan says so.
    If(u32, Box<Cond>, usize, usize),
    /// `&`, a shift, a quotient or a remainder. It has a number like an `Unknown`, and something is known of it if the second one is a constant.
    Bits(u32, Bits, usize, usize),
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum Bits {
    And,
    Shl,
    ShrU,
    ShrS,
    Div,
    Rem,
}

impl Bits {
    /// The least and the largest number that it can be, with the constant `k` on the right.
    fn span(self, k: i64) -> Option<(i64, i64)> {
        let shift = u32::try_from(k).ok().filter(|k| (1..=63).contains(k));
        match self {
            Bits::And => (k >= 0).then_some((0, k)),
            Bits::Shl => None,
            Bits::ShrU => i64::try_from(u64::MAX >> shift?).ok().map(|high| (0, high)),
            Bits::ShrS => Some((i64::MIN >> shift?, i64::MAX >> shift?)),
            Bits::Div => (k > 0).then(|| (i64::MIN / k, i64::MAX / k)),
            Bits::Rem => (k > 0).then(|| (1 - k, k - 1)),
        }
    }

    /// What a number that is not below 0 is divided by, with the constant `k` on the right (`tt.width_of` in `apps/vcheck/share.vow`).
    fn width(self, k: i64) -> Option<i64> {
        match self {
            Bits::Div => (1..=1 << 60).contains(&k).then_some(k),
            Bits::ShrU | Bits::ShrS => (1..=60).contains(&k).then(|| 1 << k),
            _ => None,
        }
    }
}

/// A term that is a truth value.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Cond {
    Is(bool),
    /// `==`, `<`, `<=`, or that arithmetic fits.
    Test(Rel, usize, usize),
    /// The condition, and the arms for true and for false.
    If(Box<[Cond; 3]>),
    Flag(u32),
}

/// That a truth value is this one, that two numbers are equal or not, or that two truth values are.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Lit {
    Test(Cond, bool),
    Same(usize, usize, bool),
    Both(Cond, Cond, bool),
}

/// What is known, the first one that the goal does not hold.
#[derive(Clone, Debug, Default)]
pub(crate) struct Question {
    pub nums: Vec<Num>,
    pub lits: Vec<Lit>,
    /// Numbers that stand in no literal of the program: see [`Exact`].
    exact: BTreeMap<usize, Exact>,
}

impl Question {
    /// The same numbers and other literals.
    fn about(&self, lits: Vec<Lit>) -> Self {
        Question { nums: self.nums.clone(), lits, exact: self.exact.clone() }
    }
}

/// `k q`, where `q` is `x` divided by `k`, or what `x` is more than that (`rest`). Neither has a place of its own in a row, and both fit, since
/// `x` is not below 0. They are written with the places of `q` and `x`.
#[derive(Clone, Copy, Debug)]
struct Exact {
    q: usize,
    k: i64,
    x: usize,
    rest: bool,
    /// The row that says `0 <= x`.
    ground: usize,
}

/// Places for terms in a row. Place 0 counts 2^62, and a term counts 2^63 more than its value.
const PLACES: usize = 12;
const UNIT: i128 = 1 << 62;
const WHOLE: i128 = 1 << 64;
/// Steps of one plan.
const MOST_STEPS: u32 = 1500;

impl Question {
    fn number(&self, n: usize) -> Option<Number> {
        Some(match self.nums.get(n)? {
            Num::Const(k) => Number::Const(*k),
            Num::Unknown(u) | Num::If(u, ..) | Num::Bits(u, ..) => Number::Unknown(*u),
            Num::Op(op, a, b) => Number::Op(*op, Box::new(self.number(*a)?), Box::new(self.number(*b)?)),
        })
    }

    fn truth(&self, c: &Cond) -> Option<Number> {
        Some(match c {
            Cond::Is(b) => Number::Const(i64::from(*b)),
            Cond::Flag(f) => Number::Flag(*f),
            Cond::Test(..) => Number::If(Box::new(self.cond(c, true)?), Box::new(Number::Const(1)), Box::new(Number::Const(0))),
            Cond::If(all) => {
                let [s, yes, no] = &**all;
                Number::If(Box::new(self.cond(s, true)?), Box::new(self.truth(yes)?), Box::new(self.truth(no)?))
            }
        })
    }

    fn cond(&self, c: &Cond, holds: bool) -> Option<Fact> {
        Some(match c {
            Cond::Test(rel, a, b) => Fact { rel: *rel, lhs: self.number(*a)?, rhs: self.number(*b)?, holds },
            c => Fact { rel: Rel::Eq, lhs: self.truth(c)?, rhs: Number::Const(1), holds },
        })
    }

    pub fn fact(&self, l: &Lit) -> Option<Fact> {
        match l {
            Lit::Test(c, b) => self.cond(c, *b),
            Lit::Same(a, b, holds) => Some(Fact { rel: Rel::Eq, lhs: self.number(*a)?, rhs: self.number(*b)?, holds: *holds }),
            // It says something only once it is split.
            Lit::Both(..) => Some(Fact { rel: Rel::Eq, lhs: Number::Const(0), rhs: Number::Const(0), holds: true }),
        }
    }

    /// How a comparison of constants that is not so ends: `wrong` for the fact that it gives, or for both of them.
    fn never(&self, l: &Lit) -> Option<Vec<u8>> {
        let (rel, a, b, holds) = match l {
            Lit::Test(Cond::Test(rel, a, b), holds) => (*rel, *a, *b, *holds),
            Lit::Same(a, b, holds) => (Rel::Eq, *a, *b, *holds),
            Lit::Test(..) | Lit::Both(..) => return None,
        };
        let (Num::Const(x), Num::Const(y)) = (&self.nums[a], &self.nums[b]) else { return None };
        let is = match rel {
            Rel::Eq => x == y,
            Rel::Lt => x < y,
            Rel::Le => x <= y,
            Rel::Fits(_) => return None,
        };
        // Numbers that are far from each other, and `=` of two, take more than this.
        let near = x.unsigned_abs() < 1 << 60 && y.unsigned_abs() < 1 << 60;
        if is == holds || !near || (rel == Rel::Eq && holds) {
            return None;
        }
        let end = [9, 0, 0, 0, 0];
        Some(if rel == Rel::Eq { [end, end].concat() } else { end.to_vec() })
    }

    /// A certificate that the literals contradict each other, and which of them it names behind the first.
    fn refuted(&self) -> Option<(Vec<u8>, Vec<usize>)> {
        let facts = self.lits.iter().map(|l| self.fact(l)).collect::<Option<Vec<_>>>()?;
        let goal = Fact { holds: !facts[0].holds, ..facts[0].clone() };
        crate::decide::certificate(&facts[1..], &goal)
    }

    /// The numbers in the order in which the follower counts them, without constants.
    fn listed(&self) -> Vec<usize> {
        fn num(q: &Question, n: usize, out: &mut Vec<usize>) {
            match &q.nums[n] {
                Num::Const(_) => {}
                Num::Unknown(_) => out.push(n),
                Num::Op(_, a, b) | Num::Bits(_, _, a, b) => {
                    out.push(n);
                    num(q, *a, out);
                    num(q, *b, out);
                }
                Num::If(_, c, a, b) => {
                    out.push(n);
                    cond(q, c, out);
                    num(q, *a, out);
                    num(q, *b, out);
                }
            }
        }
        fn cond(q: &Question, c: &Cond, out: &mut Vec<usize>) {
            match c {
                Cond::Test(_, a, b) => [*a, *b].into_iter().for_each(|n| num(q, n, out)),
                Cond::If(all) => all.iter().for_each(|c| cond(q, c, out)),
                Cond::Is(_) | Cond::Flag(_) => {}
            }
        }
        let mut out = Vec::new();
        for l in &self.lits {
            match l {
                Lit::Test(c, _) => cond(self, c, &mut out),
                Lit::Same(a, b, _) => [*a, *b].into_iter().for_each(|n| num(self, n, &mut out)),
                Lit::Both(c, d, _) => [c, d].into_iter().for_each(|c| cond(self, c, &mut out)),
            }
        }
        out
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Sort {
    AtMost,
    Equal,
    /// Differ by a multiple of 2^64.
    Near,
}

/// The left side less the right one is at most 0, 0 or near 0. A number above 0 stands on the left in the plan, and one below 0 on the right.
#[derive(Clone, Debug, PartialEq)]
struct Row {
    sort: Sort,
    c: [i64; PLACES],
    k: i64,
}

impl Row {
    fn zero(sort: Sort) -> Row {
        Row { sort, c: [0; PLACES], k: 0 }
    }

    /// The numbers of it together.
    /// Both sides changed for each other.
    fn negative(&self) -> Option<Row> {
        let mut r = self.clone();
        for c in &mut r.c {
            *c = c.checked_neg()?;
        }
        r.k = r.k.checked_neg()?;
        Some(r)
    }

    fn written(&self, out: &mut Vec<u8>) {
        let all: Vec<(usize, i64)> = self.c.iter().chain([&self.k]).copied().enumerate().filter(|(_, v)| *v != 0).collect();
        out.push(u8::try_from(all.len()).unwrap_or(u8::MAX));
        for (i, v) in all {
            out.extend([u8::try_from(i).unwrap_or(u8::MAX), u8::from(v < 0)]);
            out.extend(v.unsigned_abs().to_le_bytes());
        }
    }

    fn total(&self) -> i128 {
        i128::from(self.c[0]) * UNIT + i128::from(self.k)
    }

    /// The same with a number that is this much more.
    fn more(mut self, units: i64, k: i64) -> Option<Row> {
        self.c[0] = self.c[0].checked_add(units)?;
        self.k = self.k.checked_add(k)?;
        Some(self)
    }

    /// `f self + g other`, if no number on the way is too large.
    fn sum(&self, f: i64, other: &Row, g: i64) -> Option<Row> {
        let sort = match (self.sort, other.sort) {
            (Sort::Equal, s) | (s, Sort::Equal) => s,
            (a, b) if a == b => a,
            _ => return None,
        };
        let turns = |r: &Row, m: i64| m >= 0 || r.sort != Sort::AtMost;
        if !turns(self, f) || !turns(other, g) {
            return None;
        }
        let slot = |a: i64, b: i64| {
            let (a, b) = (a.checked_mul(f)?, b.checked_mul(g)?);
            a.max(0).checked_add(b.max(0))?;
            a.min(0).checked_neg()?.checked_add(b.min(0).checked_neg()?)?;
            a.checked_add(b).filter(|s| *s != i64::MIN)
        };
        let mut out = Row::zero(sort);
        for i in 0..PLACES {
            out.c[i] = slot(self.c[i], other.c[i])?;
        }
        out.k = slot(self.k, other.k)?;
        Some(out)
    }
}

/// Where a fact of the reader is found.
#[derive(Clone)]
enum Known {
    Lit(usize),
    Row(usize),
    /// The row divided by this, which leaves a number that has no place in a row.
    Part(usize, i64),
    /// `0 = 0`: a carry is a number here, and the fact says which.
    Zero,
    /// `p = 0`, as `p <= 0` and `0 <= p`.
    Pair(usize, usize),
    /// This row, near 0, and to it such numbers that are 0, each so often.
    Beside(usize, Vec<(usize, usize, i64)>),
    /// A literal says that arithmetic fits: at least the smallest number, or at most the largest (`true`).
    Bound(usize, bool),
    /// A literal says `x != y`: `x < y`, or `y < x`.
    Apart(usize),
    /// A literal says that arithmetic does not fit.
    Misfit(usize),
    /// The row holds, or its opposite.
    Cut(Row),
    Any(Vec<Said>),
    /// Not in a row. It fails if it is needed.
    Nowhere,
}

#[derive(Clone, Copy)]
struct Carry {
    var: usize,
    is: i128,
    /// The rows that say that it is at least this and at most this.
    from: usize,
    to: usize,
}

#[derive(Clone)]
struct Planner<'q, 'a> {
    q: &'q Question,
    places: &'q RefCell<Vec<usize>>,
    steps: &'q Cell<u32>,
    r: Reader<'a>,
    /// For each fact of the reader.
    known: Vec<Known>,
    /// The newest last, with its row, and whether it was split.
    lits: Vec<(Lit, Option<usize>, bool)>,
    /// What the oldest of them are: no literals of the program, but facts that follow from some.
    learned: Vec<Learned>,
    /// How many literals the question has.
    first: usize,
    /// How many of them were looked at.
    seen: usize,
    rows: Vec<Row>,
    /// How often 2^64 goes into something, for each variable that says so: decided on this side of a split.
    carries: Vec<Carry>,
    /// Variables that say how often 2^64 goes into numbers that are equal: each, the other one, and the row that says that the numbers are.
    alike: Vec<(usize, usize, usize)>,
    out: Vec<u8>,
    /// What stands behind it: the other sides of splits.
    tail: Vec<u8>,
}

/// The facts of a question that its answer names, each by its place, and the plan if there is one.
pub(crate) struct Planned {
    pub used: BTreeSet<usize>,
    /// The bytes behind the facts and the terms: see `docs/internals/self.md`.
    pub plan: Option<Vec<u8>>,
}

/// `None` if nobody knows that the goal holds.
pub(crate) fn plan(q: &Question) -> Option<Planned> {
    let c = Cases { q, places: RefCell::default(), steps: Cell::new(0), left: Cell::new(MOST_CASES), used: RefCell::default() };
    let lits: Vec<Split> = q.lits.iter().enumerate().rev().map(|(i, l)| Split { lit: l.clone(), from: Some(i), done: false }).collect();
    let body = c.go(&lits, 0, &[])?;
    let (places, used) = (c.places.into_inner(), c.used.into_inner());
    let plan = body.and_then(|body| {
        let listed = q.listed();
        let mut out = vec![u8::try_from(places.len()).ok()?];
        for n in &places {
            out.extend(u32::try_from(listed.iter().position(|m| m == n)?).ok()?.to_le_bytes());
        }
        out.extend(body);
        Some(out)
    });
    Some(Planned { used, plan })
}

/// Questions that one is split into, because of a number that is an `if` or of conditions that are equal.
const MOST_CASES: u32 = 64;

/// The place of a number in the rows of a plan. A plan has room for eleven.
fn place(places: &RefCell<Vec<usize>>, n: usize) -> Option<usize> {
    let mut places = places.borrow_mut();
    if let Some(i) = places.iter().position(|m| *m == n) {
        return Some(i + 1);
    }
    if places.len() + 1 >= PLACES {
        return None;
    }
    places.push(n);
    Some(places.len())
}

/// The number at a place.
fn place_of(places: &RefCell<Vec<usize>>, i: usize) -> Option<usize> {
    places.borrow().get(i.checked_sub(1)?).copied()
}

/// A literal, the fact of the question that says it, and whether it was split.
#[derive(Clone)]
struct Split {
    lit: Lit,
    from: Option<usize>,
    done: bool,
}

/// A fact about `&`, a shift, a quotient or a remainder, which is the number `of`.
#[derive(Clone)]
struct Learned {
    lit: Lit,
    of: usize,
    why: Why,
}

#[derive(Clone, Copy, PartialEq)]
enum Why {
    /// `tt.known_of` in `apps/vcheck/bits.vow`, from two literals, 0 for the newest.
    Known(u8, [usize; 2]),
    /// The row is there: a side of a cut.
    Row(usize),
    /// `tt.share_of` in `apps/vcheck/share.vow`, from the row that says that a number is not below 0.
    Share(u8, usize),
    /// That a quotient is not below 0, or how large it is at most (`true`): the sum of a `Share` and a bound of what is divided, divided again.
    Quotient(bool, usize),
}

/// `0 <= z`, which the plan cuts on before it goes on: the row, and the plan for the other side, which is refuted.
struct Ground {
    z: usize,
    row: Row,
    other: Vec<u8>,
    /// The ones before it that this takes.
    needs: BTreeSet<usize>,
}

/// What is known of the numbers in `q`, whose first literal is the newest. New constants go behind its numbers.
fn learned(q: &mut Question) -> Vec<Learned> {
    let mut listed = q.listed();
    let mut seen = BTreeSet::new();
    listed.retain(|n| seen.insert(*n));
    let mut out = Vec::new();
    for n in listed {
        let Num::Bits(_, op, x, y) = q.nums[n] else { continue };
        let Num::Const(k) = q.nums[y] else { continue };
        // The constant that a literal says is at least, or at most, the number `x`.
        let bound = |q: &Question, x: usize, low: bool, is: &dyn Fn(i64) -> bool| {
            q.lits.iter().position(|l| {
                let (a, b, less) = match *l {
                    Lit::Test(Cond::Test(Rel::Lt, a, b), true) => (a, b, 1),
                    Lit::Test(Cond::Test(Rel::Le, a, b), true) => (a, b, 0),
                    Lit::Test(Cond::Test(Rel::Lt, a, b), false) => (b, a, 0),
                    Lit::Test(Cond::Test(Rel::Le, a, b), false) => (b, a, 1),
                    _ => return false,
                };
                let (number, other) = if low { (a, b) } else { (b, a) };
                other == x && matches!(q.nums[number], Num::Const(c) if is(if low { c } else { c.wrapping_sub(less) }))
            })
        };
        let mut say = |q: &mut Question, how: u8, from: [usize; 2], fact: &dyn Fn(&mut Question) -> Lit| {
            let lit = fact(q);
            out.push(Learned { lit, of: n, why: Why::Known(how, from) });
        };
        let number = |q: &mut Question, k: i64| {
            q.nums.push(Num::Const(k));
            q.nums.len() - 1
        };
        let most = |a: usize, b: usize| Lit::Test(Cond::Test(Rel::Le, a, b), true);
        if let Some((low, high)) = op.span(k) {
            say(q, 0, [0; 2], &|q| most(number(q, low), n));
            say(q, 1, [0; 2], &|q| most(n, number(q, high)));
            if let Some(i) = bound(q, x, true, &|c| c >= 0).filter(|_| matches!(op, Bits::ShrS | Bits::Div | Bits::Rem)) {
                say(q, 2, [i, 0], &|q| most(number(q, 0), n));
            }
        }
        if op == Bits::Div && k > 1 {
            if let Some(i) = bound(q, x, true, &|c| c >= 1) {
                say(q, 4, [i, 0], &|_| Lit::Test(Cond::Test(Rel::Lt, n, x), true));
            }
        }
        let whole = match (op, &q.nums[x]) {
            (Bits::And, _) if [255, 65535, 4_294_967_295, i64::MAX].contains(&k) => Some((x, (0, k))),
            (Bits::ShrS, Num::Bits(_, Bits::Shl, z, u)) if [32, 48, 56].contains(&k) && matches!(q.nums[*u], Num::Const(u) if u == k) => {
                op.span(k).map(|s| (*z, s))
            }
            _ => None,
        };
        if let Some((z, (low, high))) = whole {
            if let (Some(i), Some(j)) = (bound(q, z, true, &|c| c >= low), bound(q, z, false, &|c| c <= high)) {
                say(q, 3, [i, j], &|_| Lit::Same(n, z, true));
            }
        }
    }
    out
}

struct Cases<'q> {
    q: &'q Question,
    places: RefCell<Vec<usize>>,
    steps: Cell<u32>,
    left: Cell<u32>,
    used: RefCell<BTreeSet<usize>>,
}

impl Cases<'_> {
    /// `lits`: the newest last, and `new` of them were not looked at. `chosen`: numbers of which it is known which arm they are.
    /// `Some(None)` if the solver knows that it holds, and there is no plan.
    fn go(&self, lits: &[Split], new: usize, chosen: &[usize]) -> Option<Option<Vec<u8>>> {
        let n = lits.len();
        let uses = |i: usize| self.used.borrow_mut().extend(lits[i].from);
        let mut plain: Vec<Lit> = lits.iter().map(|l| l.lit.clone()).collect();
        if let Some(end) = Planner::refuted(self.q, &mut plain, new, 0) {
            let index = |at: usize| Some(n - 1 - usize::try_from(u32::from_le_bytes(end.get(at..at + 4)?.try_into().ok()?)).ok()?);
            uses(index(1)?);
            if end[0] == 11 {
                uses(index(5)?);
            }
            return Some(Some(end));
        }
        plain.reverse();
        let mut part = self.q.about(plain);
        let mut known = false;
        let learned = learned(&mut part);
        // First without what is known of `&` and its like: the solver can lose a proof when it gets more facts.
        for with in [0, learned.len()].into_iter().take(if learned.is_empty() { 1 } else { 2 }) {
            part.lits.extend(learned[..with].iter().map(|l| l.lit.clone()));
            if let Some((certificate, named)) = part.refuted() {
                known = true;
                self.note(lits, &learned, &named);
                if let Some(plan) = self.leaf(&part, &learned[..with], &[], &certificate) {
                    return Some(Some(plan));
                }
            }
        }
        if !known {
            part.lits.truncate(n);
            if let Some(plan) = self.grounded(lits, &part, learned, None) {
                return Some(Some(plan));
            }
        }
        let no_plan = known.then_some(None);
        // The first one that is not split.
        for i in (0..n).rev().filter(|i| !lits[*i].done) {
            let (what, sides, number) = if let Lit::Both(c, d, b) = &lits[i].lit {
                uses(i);
                let side = |on: bool| [Lit::Test(c.clone(), on), Lit::Test(d.clone(), *b == on)];
                (12, [side(true), side(false)], None)
            } else {
                let Some(t) = self.open(&lits[i].lit, chosen) else { continue };
                let Num::If(_, c, yes, no) = &self.q.nums[t] else { continue };
                let side = |on: bool| [Lit::Test((**c).clone(), on), Lit::Same(t, if on { *yes } else { *no }, true)];
                (17, [side(true), side(false)], Some(t))
            };
            let Some(left) = self.left.get().checked_sub(1) else { return no_plan };
            self.left.set(left);
            let mut out = vec![what];
            let at = match number {
                None => n - 1 - i,
                Some(t) => {
                    let Some(at) = place(&self.places, t) else { return no_plan };
                    at
                }
            };
            out.extend(u32::try_from(at).ok()?.to_le_bytes());
            let chosen: Vec<usize> = chosen.iter().copied().chain(number).collect();
            let from = lits[i].from.filter(|_| number.is_none());
            let mut all = true;
            for side in sides {
                let mut lits = lits.to_vec();
                lits[i].done = number.is_none();
                lits.extend(side.map(|lit| Split { lit, from, done: false }));
                let Some(plan) = self.go(&lits, 2, &chosen) else { return no_plan };
                match plan {
                    Some(plan) => out.extend(plan),
                    None => all = false,
                }
            }
            return Some(all.then_some(out));
        }
        no_plan
    }

    /// Notes which facts of the question a certificate names: `named` counts them behind the newest literal, and then what was learned.
    fn note(&self, lits: &[Split], learned: &[Learned], named: &[usize]) {
        let n = lits.len();
        let uses = |i: usize| self.used.borrow_mut().extend(lits[i].from);
        uses(n - 1);
        for i in named {
            match i.checked_sub(n - 1).map(|i| learned[i].why) {
                None => uses(n - 2 - i),
                Some(Why::Known(_, from)) => from.iter().for_each(|i| uses(n - 1 - i)),
                Some(Why::Row(_) | Why::Share(..) | Why::Quotient(..)) => {}
            }
        }
    }

    /// A plan that first shows of some numbers that they are not below 0, for what follows then for quotients and `&`. `only`: no other ones than
    /// these. The plan is not as long then, and says the same.
    fn grounded(&self, lits: &[Split], q: &Question, mut learned: Vec<Learned>, only: Option<&BTreeSet<usize>>) -> Option<Vec<u8>> {
        let mut seen = BTreeSet::new();
        let asked: Vec<(usize, Bits, usize, usize)> = q
            .listed()
            .into_iter()
            .filter(|n| seen.insert(*n))
            .filter_map(|n| if let Num::Bits(_, op, x, y) = q.nums[n] { Some((n, op, x, y)) } else { None })
            .collect();
        let mut part = q.clone();
        // `learned` has constants behind the numbers of `q`, which are in `q` too.
        part.lits.extend(learned.iter().map(|l| l.lit.clone()));
        let zero = part.nums.len();
        part.nums.push(Num::Const(0));
        let mut grounds: Vec<Ground> = Vec::new();
        let places = self.places.borrow().len();
        let give_up = || {
            self.places.borrow_mut().truncate(places);
            None
        };
        // What one of them says can be needed for the next one, and the inner ones come last.
        for (n, op, x, y) in asked.iter().rev().chain(asked.iter().rev()).copied() {
            let width = if let Num::Const(k) = part.nums[y] { op.width(k) } else { None };
            let of: &[(usize, u8)] = match (op, width) {
                (Bits::And, _) => &[(x, 2), (y, 4)],
                (_, Some(_)) => &[(x, 0)],
                _ => continue,
            };
            for (z, how) in of.iter().copied() {
                let told = |g: usize| learned.iter().any(|l| l.of == n && l.why == Why::Share(how, g));
                if matches!(part.nums[z], Num::Const(_)) || only.is_some_and(|o| !o.contains(&z)) {
                    continue;
                }
                let g = match grounds.iter().position(|g| g.z == z) {
                    Some(g) if told(g) => continue,
                    Some(g) => g,
                    None => {
                        let Some(ground) = self.ground(lits, &part, &learned, &grounds, z, zero) else { continue };
                        grounds.push(ground);
                        let lit = Lit::Test(Cond::Test(Rel::Le, zero, z), true);
                        part.lits.push(lit.clone());
                        learned.push(Learned { lit, of: z, why: Why::Row(grounds.len() - 1) });
                        grounds.len() - 1
                    }
                };
                let most = |a: usize, b: usize| Lit::Test(Cond::Test(Rel::Le, a, b), true);
                let new = match width {
                    None => vec![(most(zero, n), Why::Share(how, g)), (most(n, z), Why::Share(how + 1, g))],
                    Some(k) => {
                        let c = part.nums.len();
                        let (times, less) = (Num::Op(Op::Mul, c, n), Num::Op(Op::Sub, z, c + 2));
                        part.nums.extend([Num::Const(k), Num::Const(k - 1), times, less, Num::Const(i64::MAX / k)]);
                        let exact = Exact { q: n, k, x: z, rest: false, ground: g };
                        part.exact.extend([(c + 2, exact), (c + 3, Exact { rest: true, ..exact })]);
                        vec![
                            (most(c + 2, z), Why::Share(0, g)),
                            (most(c + 3, c + 1), Why::Share(1, g)),
                            (most(zero, n), Why::Quotient(false, g)),
                            (most(n, c + 4), Why::Quotient(true, g)),
                        ]
                    }
                };
                for (lit, why) in new {
                    part.lits.push(lit.clone());
                    learned.push(Learned { lit, of: n, why });
                }
            }
        }
        if grounds.is_empty() {
            return give_up();
        }
        let Some((certificate, named)) = part.refuted() else { return give_up() };
        let needs = Self::needs(lits.len(), &learned, &named, &grounds);
        if needs.len() < grounds.len() {
            self.places.borrow_mut().truncate(places);
            let only: BTreeSet<usize> = needs.iter().map(|g| grounds[*g].z).collect();
            learned.retain(|l| matches!(l.why, Why::Known(..)));
            return self.grounded(lits, q, learned, Some(&only));
        }
        let rows: Vec<Row> = grounds.iter().map(|g| g.row.clone()).collect();
        let Some(body) = self.leaf(&part, &learned, &rows, &certificate) else { return give_up() };
        self.note(lits, &learned, &named);
        let mut out = Vec::new();
        for g in &grounds {
            out.push(14);
            g.row.written(&mut out);
        }
        out.extend(body);
        grounds.into_iter().rev().for_each(|g| out.extend(g.other));
        Some(out)
    }

    /// The grounds that what was named takes, and those that they take.
    fn needs(n: usize, learned: &[Learned], named: &[usize], grounds: &[Ground]) -> BTreeSet<usize> {
        let mut needs = BTreeSet::new();
        for i in named {
            if let Some(Why::Row(g) | Why::Share(_, g) | Why::Quotient(_, g)) =
                i.checked_sub(n - 1).and_then(|i| learned.get(i)).map(|l| l.why)
            {
                needs.extend(grounds[g].needs.iter().copied().chain([g]));
            }
        }
        needs
    }

    /// Shows `0 <= z` from the literals of `part`: what is left if it is not so is refuted.
    fn ground(&self, lits: &[Split], part: &Question, learned: &[Learned], grounds: &[Ground], z: usize, zero: usize) -> Option<Ground> {
        let mut part = part.clone();
        let below = Lit::Test(Cond::Test(Rel::Lt, z, zero), true);
        part.lits.push(below.clone());
        let (certificate, named) = part.refuted()?;
        let mut row = Row::zero(Sort::AtMost).more(2, 0)?;
        row.c[place(&self.places, z)?] = -1;
        let mut rows: Vec<Row> = grounds.iter().map(|g| g.row.clone()).collect();
        rows.push(row.negative()?.more(0, 1)?);
        let learned = [learned, &[Learned { lit: below, of: z, why: Why::Row(grounds.len()) }]].concat();
        let other = self.leaf(&part, &learned, &rows, &certificate)?;
        self.note(lits, &learned, &named);
        let mut needs = Self::needs(lits.len(), &learned[..learned.len() - 1], &named, grounds);
        needs.remove(&grounds.len());
        Some(Ground { z, row, other, needs })
    }

    /// The first number in the literal that is an `if` and not known to be one of its arms.
    fn open(&self, l: &Lit, chosen: &[usize]) -> Option<usize> {
        let part = self.q.about(vec![l.clone()]);
        // The arm that a number is: nothing asked for it yet.
        if let Lit::Same(_, arm, true) = l {
            if matches!(self.q.nums[*arm], Num::If(..)) && !chosen.contains(arm) {
                return Some(*arm);
            }
        }
        let mut inside = BTreeSet::new();
        for n in part.listed() {
            if let Num::If(_, c, a, b) = &self.q.nums[n] {
                if !inside.contains(&n) && !chosen.contains(&n) {
                    return Some(n);
                }
                // What stands in it is asked where it is that arm.
                let within = self.q.about(vec![Lit::Test((**c).clone(), true), Lit::Same(*a, *b, true)]);
                inside.extend(within.listed());
            }
        }
        None
    }

    /// A plan that needs no more of these splits. `rows`: what is there when it starts.
    fn leaf(&self, q: &Question, learned: &[Learned], rows: &[Row], certificate: &[u8]) -> Option<Vec<u8>> {
        let facts = q.lits.iter().map(|l| q.fact(l)).collect::<Option<Vec<_>>>()?;
        let (goal, given) = facts.split_first()?;
        let goal = Fact { holds: !goal.holds, ..goal.clone() };
        let r = Reader {
            bits: 64,
            bytes: certificate,
            given: [&goal].into_iter().chain(given).collect(),
            decided: Vec::new(),
            vars: Vec::new(),
            facts: Vec::new(),
            used: Vec::new(),
        };
        let before = self.places.borrow().len();
        let plan = Planner {
            q,
            places: &self.places,
            steps: &self.steps,
            r,
            known: Vec::new(),
            lits: q.lits.iter().rev().map(|l| (l.clone(), None, false)).collect(),
            learned: learned.iter().rev().cloned().collect(),
            first: q.lits.len() - learned.len(),
            seen: learned.len(),
            rows: rows.to_vec(),
            carries: Vec::new(),
            alike: Vec::new(),
            out: Vec::new(),
            tail: Vec::new(),
        }
        .start();
        if plan.is_none() {
            self.places.borrow_mut().truncate(before);
        }
        plan
    }
}

impl Planner<'_, '_> {
    fn start(mut self) -> Option<Vec<u8>> {
        if self.settle()? {
            return Some(self.done());
        }
        match self.r.byte()? {
            super::GOAL => {
                // One literal says what the other one says is not so.
                let i = self.r.size()?;
                // So that equal numbers have the same variable.
                for n in 0..self.q.nums.len() {
                    let n = self.q.number(n)?;
                    self.r.value(&n)?;
                }
                // Among the literals of the question: `settle` put others behind them.
                let g = self.learned.len() + self.first - 1;
                let l = g.checked_sub(i)?;
                self.opposite(l, g)?;
                Some(self.done())
            }
            STEPS => self.go(),
            _ => None,
        }
    }

    /// The literals `a` and `b` contradict each other as numbers.
    fn opposite(&mut self, a: usize, b: usize) -> Option<()> {
        let is_apart = |l: &Lit| matches!(l, Lit::Same(_, _, false) | Lit::Test(Cond::Test(Rel::Eq, ..), false));
        for (x, y) in [(a, b), (b, a)] {
            if is_apart(&self.lits[x].0) {
                // `y` says that they are equal.
                let e = self.lit_row(y)?;
                let mut sides = Vec::new();
                for first in [true, false] {
                    let mut p = self.branch();
                    let less = p.less(x, first)?;
                    p.rows.push(less);
                    let n = p.rows.len() - 1;
                    let end = p.add(1, n, if first { -1 } else { 1 }, e)?;
                    p.wrong(end)?;
                    sides.extend(p.out);
                }
                self.byte(13);
                self.index(self.lits.len(), x);
                self.out.extend(sides);
                return Some(());
            }
        }
        for (x, y) in [(a, b), (b, a)] {
            if matches!(self.lits[x].0, Lit::Test(Cond::Test(Rel::Fits(_), ..), false)) {
                let mut sides = Vec::new();
                for high in [false, true] {
                    let mut p = self.branch();
                    let out = p.fits_row(x, high)?;
                    let out = p.keep(out);
                    let fits = p.bound(y, high)?;
                    let end = p.add(1, out, 1, fits)?;
                    p.wrong(end)?;
                    sides.extend(p.out);
                }
                self.byte(18);
                self.index(self.lits.len(), x);
                self.out.extend(sides);
                return Some(());
            }
        }
        let (x, y) = (self.lit_row(a)?, self.lit_row(b)?);
        let end = self.add(1, x, 1, y)?;
        self.wrong(end)
    }

    fn done(self) -> Vec<u8> {
        let mut out = self.out;
        out.extend(self.tail);
        out
    }

    /// The same state with nothing written.
    fn branch(&self) -> Self {
        Planner { out: Vec::new(), tail: Vec::new(), ..self.clone() }
    }

    // ----- bytes -----

    fn byte(&mut self, b: u8) {
        self.out.push(b);
    }

    /// The literal `i` of the question, 0 for the newest, among those that came since.
    fn newer(&self, i: usize) -> usize {
        i + self.lits.len() - self.learned.len() - self.first
    }

    /// Place `i` of `n` things, the last of which is 0.
    fn index(&mut self, n: usize, i: usize) {
        self.out.extend(u32::try_from(n - 1 - i).unwrap_or(u32::MAX).to_le_bytes());
    }

    fn row(&mut self, r: &Row) {
        r.written(&mut self.out);
    }

    // ----- facts -----

    fn keep(&mut self, r: Row) -> usize {
        self.rows.push(r);
        self.rows.len() - 1
    }

    /// `x` with a number of at most 2^61.
    fn small(&mut self, mut x: usize) -> Option<usize> {
        while self.rows[x].k.unsigned_abs() > 1 << 61 {
            let up = self.rows[x].k > 0;
            self.byte(4);
            let top = self.keep(Row::zero(Sort::Equal).more(1, -(1 << 62))?);
            // Not `add`, which comes back here if the units are too many.
            x = self.sum(1, x, if up { 1 } else { -1 }, top)?;
        }
        Some(x)
    }

    /// `f x + g y`.
    fn add(&mut self, f: i64, x: usize, g: i64, y: usize) -> Option<usize> {
        if self.rows[x].sum(f, &self.rows[y], g).is_some() {
            return self.sum(f, x, g, y);
        }
        let (x, y) = (self.small(x)?, self.small(y)?);
        if self.rows[x].sum(f, &self.rows[y], g).is_some() {
            return self.sum(f, x, g, y);
        }
        // One after the other, with a number that is made smaller each time.
        let (x, y) = (self.times(f.checked_abs()?, x)?, self.times(g.checked_abs()?, y)?);
        self.sum(f.signum(), x, g.signum(), y)
    }

    /// `f x` for `f` not below 0, with a number of at most 2^61.
    fn times(&mut self, f: i64, x: usize) -> Option<usize> {
        let r = if self.rows[x].sum(f, &self.rows[x], 0).is_some() {
            self.sum(f, x, 0, x)?
        } else if f > 1 {
            self.spend()?;
            let half = self.times(f / 2, x)?;
            self.sum(2, half, f % 2, x)?
        } else {
            return None;
        };
        self.small(r)
    }

    /// The same for numbers that are small enough as they are.
    fn sum(&mut self, f: i64, x: usize, g: i64, y: usize) -> Option<usize> {
        let r = self.rows[x].sum(f, &self.rows[y], g)?;
        let n = self.rows.len();
        self.byte(6);
        for (f, x) in [(f, x), (g, y)] {
            self.out.extend(f.unsigned_abs().to_le_bytes());
            self.index(n, x);
            self.byte(u8::from(f < 0));
        }
        Some(self.keep(r))
    }

    /// Nothing is at most what is on the right: a number that is below 0.
    fn free(&mut self, r: Row) -> usize {
        self.byte(3);
        self.row(&r);
        self.keep(r)
    }

    /// `total <= 0`.
    fn below(&mut self, total: i128) -> Option<usize> {
        if total > 0 {
            return None;
        }
        let (units, k) = (i64::try_from(total / UNIT).ok()?, i64::try_from(total % UNIT).ok()?);
        Some(self.free(Row::zero(Sort::AtMost).more(units, k)?))
    }

    /// `x`, an `=` or a `<=`, as `<=` with these numbers, which may be smaller together.
    fn adjust(&mut self, mut x: usize, units: i64, k: i64) -> Option<usize> {
        if self.rows[x].total() < i128::from(units) * UNIT + i128::from(k) || self.rows[x].sort == Sort::Near {
            return None;
        }
        if self.rows[x].sort == Sort::Equal {
            let zero = self.free(Row::zero(Sort::AtMost));
            x = self.add(1, x, 1, zero)?;
        }
        loop {
            let (more_units, more) = (i128::from(units) - i128::from(self.rows[x].c[0]), i128::from(k) - i128::from(self.rows[x].k));
            if more_units <= 0 && more <= 0 {
                if (more_units, more) != (0, 0) {
                    let part = self.free(Row::zero(Sort::AtMost).more(i64::try_from(more_units).ok()?, i64::try_from(more).ok()?)?);
                    x = self.add(1, x, 1, part)?;
                }
                break;
            }
            self.spend()?;
            self.byte(4);
            let top = self.keep(Row::zero(Sort::Equal).more(1, -(1 << 62))?);
            x = self.add(1, x, if more_units > 0 { 1 } else { -1 }, top)?;
        }
        Some(x)
    }

    /// Ends the plan with a fact that is false.
    fn wrong(&mut self, x: usize) -> Option<()> {
        let mut x = x;
        if self.rows[x].c[1..].iter().any(|c| *c != 0) {
            return None;
        }
        let mut total = self.rows[x].total();
        if self.rows[x].sort == Sort::Near {
            // It is less than 2^64, and more than its opposite.
            total = total.rem_euclid(WHOLE);
            x = self.near(x, total)?;
            let (units, k) = (self.rows[x].c[0], self.rows[x].k);
            let one = self.free(Row::zero(Sort::AtMost));
            let y = self.weaker(one, units - 4, k + 1)?;
            let one = self.free(Row::zero(Sort::AtMost));
            let z = self.weaker(one, -units - 4, 1 - k)?;
            x = self.close(x, y, z)?;
        }
        if self.rows[x].sort == Sort::Equal && total < 0 {
            x = self.add(-1, x, 0, x)?;
            total = -total;
        }
        if total <= 0 {
            return None;
        }
        let x = self.adjust(x, i64::try_from(total.div_euclid(UNIT)).ok()?, i64::try_from(total.rem_euclid(UNIT)).ok()?)?;
        self.byte(9);
        self.index(self.rows.len(), x);
        Some(())
    }

    fn weaker(&mut self, x: usize, units: i64, k: i64) -> Option<usize> {
        self.adjust(x, units, k)
    }

    /// `x`, near 0, with this number.
    fn near(&mut self, mut x: usize, total: i128) -> Option<usize> {
        let by = total - self.rows[x].total();
        if by % WHOLE != 0 {
            return None;
        }
        if by != 0 {
            self.byte(5);
            let whole = self.keep(Row::zero(Sort::Near).more(4, 0)?);
            x = self.add(1, x, i64::try_from(by / WHOLE).ok()?, whole)?;
        }
        Some(x)
    }

    /// `x`, near 0, is 0, because `y` and `z` say that it is less than 2^64 away.
    fn close(&mut self, x: usize, y: usize, z: usize) -> Option<usize> {
        let r = self.rows[x].clone();
        let y = self.adjust(y, r.c[0].checked_sub(4)?, r.k.checked_add(1)?)?;
        let z = self.adjust(z, (-r.c[0]).checked_sub(4)?, (-r.k).checked_add(1)?)?;
        let same = (0..PLACES).skip(1).all(|i| self.rows[y].c[i] == r.c[i] && self.rows[z].c[i] == -r.c[i]);
        if r.sort != Sort::Near || !same {
            return None;
        }
        let n = self.rows.len();
        self.byte(7);
        for i in [x, y, z] {
            self.index(n, i);
        }
        Some(self.keep(Row { sort: Sort::Equal, ..r }))
    }

    /// `x` divided by `d`, rounded up.
    fn divide(&mut self, x: usize, d: i128) -> Option<usize> {
        if d == 1 {
            return Some(x);
        }
        let total = self.rows[x].total();
        if self.rows[x].c[1..].iter().all(|c| *c == 0) {
            if total > 0 {
                // False, which ends the plan before it is divided.
                return Some(x);
            }
            return self.below(total.checked_add(d - 1)?.div_euclid(d));
        }
        let d = i64::try_from(d).ok()?;
        // As many units as `d` divides, with a number that is as near to 0 as can be: it is multiplied again where this is followed.
        let most = i128::from(d) * UNIT;
        let units = i64::try_from((total + most / 2).div_euclid(most)).ok()?.checked_mul(d)?;
        let k = i64::try_from(total - i128::from(units) * UNIT).ok();
        let Some(k) = k.filter(|k| *k != i64::MIN && (k.div_euclid(d) + 1).checked_mul(d).is_some()) else {
            // Too large for that: by 2 first, and then by the half of `d`.
            let half = if d % 2 == 0 { self.divide(x, 2)? } else { return None };
            return self.divide(half, i128::from(d / 2));
        };
        let x = self.adjust(x, units, k)?;
        let mut r = self.rows[x].clone();
        for c in &mut r.c {
            if *c % d != 0 {
                return None;
            }
            *c /= d;
        }
        r.k = r.k.div_euclid(d) + i64::from(r.k.rem_euclid(d) != 0);
        self.byte(8);
        self.index(self.rows.len(), x);
        self.out.extend(d.to_le_bytes());
        Some(self.keep(r))
    }

    // ----- terms -----

    /// The variable of the reader that the number is, if it has one.
    fn var_of(&self, n: usize) -> Option<usize> {
        let v = match self.q.nums[n] {
            Num::Const(_) => return None,
            Num::Unknown(u) | Num::If(u, ..) | Num::Bits(u, ..) => Var::Unknown(u),
            Num::Op(op, a, b) => {
                let (a, b) = (self.poly_of(a)?, self.poly_of(b)?);
                Var::Wrap(match op {
                    Op::Add => a.plus(&b, 1)?,
                    Op::Sub => a.plus(&b, -1)?,
                    Op::Mul => a.times(&b)?,
                    _ => return None,
                })
            }
        };
        self.r.vars.iter().position(|w| *w == v)
    }

    fn poly_of(&self, n: usize) -> Option<Poly> {
        match self.q.nums[n] {
            Num::Const(k) => Some(Poly::number(k.into())),
            _ => Poly::var(self.var_of(n)?),
        }
    }

    /// The first number with this variable. One without a place of its own comes before one of the program.
    fn num_of(&self, v: usize) -> Option<usize> {
        self.q.exact.keys().copied().chain(0..self.q.nums.len()).find(|n| self.var_of(*n) == Some(v))
    }

    /// The first number with the value of `n`.
    fn first(&self, n: usize) -> usize {
        self.var_of(n).and_then(|v| self.num_of(v)).unwrap_or(n)
    }

    fn place(&self, n: usize) -> Option<usize> {
        place(self.places, n)
    }

    /// `m` times the number.
    fn leaf(&self, r: &mut Row, m: i64, n: usize) -> Option<()> {
        if let Num::Const(k) = self.q.nums[n] {
            // 2^63 more than they are 0 and 2^64 - 1.
            if k == i64::MIN {
                return Some(());
            }
            if k == i64::MAX {
                *r = r.clone().more(m.checked_mul(4)?, m.checked_neg()?)?;
                return Some(());
            }
            *r = r.clone().more(m.checked_mul(2)?, m.checked_mul(k)?)?;
            return Some(());
        }
        if let Some(Exact { q, k, x, rest, .. }) = self.q.exact.get(&n).copied() {
            // 2^63 more than it is, from numbers that are 2^63 more.
            let m = if rest {
                self.leaf(r, m, self.first(x))?;
                m.checked_neg()?
            } else {
                *r = r.clone().more(m.checked_mul(2)?, 0)?;
                m
            };
            let i = self.place(self.first(q))?;
            let m = m.checked_mul(k)?;
            r.c[i] = r.c[i].checked_add(m)?;
            *r = r.clone().more(m.checked_mul(-2)?, 0)?;
            return Some(());
        }
        let i = self.place(n)?;
        r.c[i] = r.c[i].checked_add(m)?;
        Some(())
    }

    /// What is known of how often 2^64 goes into something, from the variable itself or from one of a number that is equal.
    fn carry(&self, v: usize) -> Option<(Carry, Option<usize>)> {
        let of = |v: usize| self.carries.iter().find(|c| c.var == v).copied();
        of(v).map(|c| (c, None)).or_else(|| {
            self.alike.iter().find_map(|(a, b, e)| {
                let other = if *a == v { *b } else { *a };
                (*a == v || *b == v).then(|| of(other)).flatten().map(|c| (c, Some(*e)))
            })
        })
    }

    /// The numbers in `p` and how often each is there, with the carries that are known put in, and what is left.
    fn numbers_of(&self, p: &Poly) -> Option<(Vec<(usize, i64)>, i128)> {
        let mut out: Vec<(usize, i64)> = Vec::new();
        let mut total = 0i128;
        for (vars, mut m) in p.terms() {
            let mut left = None;
            for v in vars {
                match self.carry(v) {
                    Some((c, _)) => m = m.checked_mul(c.is)?,
                    None if left.is_none() => left = Some(v),
                    None => return None,
                }
            }
            match left {
                None => total = total.checked_add(m)?,
                Some(v) => {
                    let (n, m) = (self.num_of(v)?, i64::try_from(m).ok()?);
                    match out.iter_mut().find(|(o, _)| *o == n) {
                        Some((_, o)) => *o = o.checked_add(m)?,
                        None => out.push((n, m)),
                    }
                }
            }
        }
        Some((out, total))
    }

    /// `p` as a row.
    fn row_of(&self, sort: Sort, p: &Poly) -> Option<Row> {
        let mut r = Row::zero(sort);
        let (numbers, mut total) = self.numbers_of(p)?;
        for (n, m) in numbers {
            self.leaf(&mut r, m, n)?;
            total = total.checked_sub(i128::from(m).checked_mul(2 * UNIT)?)?;
        }
        let units = total.checked_add(UNIT / 2)?.div_euclid(UNIT);
        r.more(i64::try_from(units).ok()?, i64::try_from(total - units * UNIT).ok()?)
    }

    /// The numbers `x` and `y`, with one more in the first if `less`.
    fn pair(&self, sort: Sort, x: usize, y: usize, less: bool) -> Option<Row> {
        let mut r = Row::zero(sort);
        self.leaf(&mut r, 1, x)?;
        self.leaf(&mut r, -1, y)?;
        r.more(0, i64::from(less))
    }

    /// `x < y` for the literal `x != y`, or `y < x`.
    fn less(&self, lit: usize, first: bool) -> Option<Row> {
        let (x, y) = match self.lits[lit].0 {
            Lit::Same(x, y, _) | Lit::Test(Cond::Test(_, x, y), _) => (x, y),
            _ => return None,
        };
        let (x, y) = if first { (x, y) } else { (y, x) };
        self.pair(Sort::AtMost, x, y, true)
    }

    /// The row of a literal about numbers.
    fn lit_row(&mut self, lit: usize) -> Option<usize> {
        if let Some(r) = self.lits[lit].1 {
            return Some(r);
        }
        let ((x, y), row) = match self.lits[lit].0 {
            Lit::Same(x, y, true) | Lit::Test(Cond::Test(Rel::Eq, x, y), true) => ((x, y), self.pair(Sort::Equal, x, y, false)?),
            Lit::Test(Cond::Test(Rel::Lt, x, y), true) => ((x, y), self.pair(Sort::AtMost, x, y, true)?),
            Lit::Test(Cond::Test(Rel::Lt, x, y), false) => ((x, y), self.pair(Sort::AtMost, y, x, false)?),
            Lit::Test(Cond::Test(Rel::Le, x, y), true) => ((x, y), self.pair(Sort::AtMost, x, y, false)?),
            Lit::Test(Cond::Test(Rel::Le, x, y), false) => ((x, y), self.pair(Sort::AtMost, y, x, true)?),
            _ => return None,
        };
        let learned = self.learned.get(lit).map(|l| (l.of, l.why));
        let r = match learned {
            None => {
                self.byte(0);
                self.index(self.lits.len(), lit);
                self.keep(row)
            }
            Some((of, Why::Known(how, from))) => {
                let place = u8::try_from(self.place(of)?).ok()?;
                self.out.extend([19, place, how]);
                from.iter().for_each(|i| self.out.extend(u32::try_from(self.newer(*i)).unwrap_or(u32::MAX).to_le_bytes()));
                self.keep(row)
            }
            Some((_, Why::Row(r))) => r,
            Some((of, Why::Quotient(high, _))) => {
                let e = self.q.exact.values().find(|e| e.q == of && !e.rest).copied()?;
                let r = self.product(e, high)?;
                let r = self.divide(r, e.k.into())?;
                // Equal numbers were put for each other in this one.
                let mut want = Row::zero(Sort::AtMost);
                let (first, end) = (self.first(of), if high { y } else { x });
                let (a, b) = if high { (first, end) } else { (end, first) };
                self.leaf(&mut want, 1, a)?;
                self.leaf(&mut want, -1, b)?;
                let r = self.adjust(r, want.c[0], want.k)?;
                self.lits[lit].1 = Some(r);
                return Some(r);
            }
            Some((of, Why::Share(how, ground))) => {
                let place = self.place(of)?;
                self.out.extend([20, u8::try_from(place).ok()?, how]);
                self.index(self.rows.len(), ground);
                let (exact, mut raw) = (self.q.exact.values().find(|e| e.q == of && how < 2).copied(), row);
                if let Some(Exact { k, x: of, .. }) = exact {
                    // As it is before equal numbers are put for each other.
                    let (m, units) = (if how == 0 { k } else { -k }, if how == 0 { 2 - 2 * k } else { 2 * k - 2 });
                    raw = Row::zero(Sort::AtMost).more(units, if how == 0 { 0 } else { 1 - k })?;
                    raw.c[place] = m;
                    raw.c[self.place(of)?] = -m.signum();
                    let r = self.keep(raw);
                    let r = self.first_names(r, &[place_of(self.places, place)?, of])?;
                    self.lits[lit].1 = Some(r);
                    return Some(r);
                }
                self.keep(raw)
            }
        };
        let r = self.first_names(r, &[x, y])?;
        self.lits[lit].1 = Some(r);
        Some(r)
    }

    /// What a literal says about arithmetic: that it is at least the smallest number, or at most the largest (`high`). If it says that it does not
    /// fit: that it is less, or more.
    fn fits_row(&self, lit: usize, high: bool) -> Option<Row> {
        let Lit::Test(Cond::Test(Rel::Fits(op), x, y), holds) = self.lits[lit].0 else { return None };
        let (mut r, first) = self.arith(op, |r, m| if high { r.clone().more(4 * m, -m).map(|n| *r = n) } else { Some(()) }, x, y)?;
        // The result stands on the left if `first`: it is to be on the right for the smallest number, where the arithmetic is more.
        if (first == high) == holds {
            r.c.iter_mut().for_each(|c| *c = -*c);
            r.k = r.k.checked_neg()?;
        }
        r.sort = Sort::AtMost;
        r.more(0, i64::from(!holds))
    }

    /// The row of a literal that says that arithmetic fits.
    fn bound(&mut self, lit: usize, high: bool) -> Option<usize> {
        let row = self.fits_row(lit, high)?;
        self.byte(16);
        self.index(self.lits.len(), lit);
        self.byte(u8::from(high));
        let r = self.keep(row);
        self.names_of(r, lit)
    }

    fn names_of(&mut self, r: usize, lit: usize) -> Option<usize> {
        match self.lits[lit].0 {
            Lit::Same(x, y, _) | Lit::Test(Cond::Test(_, x, y), _) => self.first_names(r, &[x, y]),
            _ => Some(r),
        }
    }

    /// The two sides of `z = x op y`, the second taken from the first: they are near. Whether `z` stands in the first one. `z`: adds it so often.
    fn arith(&self, op: Op, z: impl Fn(&mut Row, i64) -> Option<()>, x: usize, y: usize) -> Option<(Row, bool)> {
        let mut r = Row::zero(Sort::Near);
        Some(match (op, &self.q.nums[x], &self.q.nums[y]) {
            (Op::Add, ..) => {
                z(&mut r, 1)?;
                self.leaf(&mut r, -1, x)?;
                self.leaf(&mut r, -1, y)?;
                (r.more(2, 0)?, true)
            }
            (Op::Sub, ..) => {
                self.leaf(&mut r, 1, x)?;
                z(&mut r, -1)?;
                self.leaf(&mut r, -1, y)?;
                (r.more(2, 0)?, false)
            }
            (Op::Mul, Num::Const(k), _) | (Op::Mul, _, Num::Const(k)) => {
                let of = if matches!(self.q.nums[x], Num::Const(_)) { y } else { x };
                let k = Some(*k).filter(|k| *k != i64::MIN)?;
                z(&mut r, if k < 0 { -1 } else { 1 })?;
                self.leaf(&mut r, k.abs().checked_neg()?, of)?;
                let units = if k < 0 { k.checked_neg()?.checked_add(1)?.checked_mul(2)? } else { k.checked_sub(1)?.checked_mul(2)? };
                (r.more(units, 0)?, k >= 0)
            }
            _ => return None,
        })
    }

    /// `r` with the first number that has the same value for each of `nums`.
    fn first_names(&mut self, mut r: usize, nums: &[usize]) -> Option<usize> {
        for n in nums {
            let Some(first) = self.var_of(*n).and_then(|v| self.num_of(v)) else { continue };
            if first != *n {
                let m = self.rows[r].c[self.place(*n)?];
                if m != 0 {
                    let same = self.same_value(*n, first, None)?;
                    r = self.add(1, r, m.checked_neg()?, same)?;
                }
            }
        }
        Some(r)
    }

    /// That the arithmetic `n` is near to what it is made of.
    fn node(&mut self, n: usize) -> Option<usize> {
        if self.q.exact.contains_key(&n) {
            // It is written with what it is made of: 0 is near 0.
            self.byte(5);
            let whole = self.keep(Row::zero(Sort::Near).more(4, 0)?);
            return self.add(0, whole, 0, whole);
        }
        let Num::Op(op, x, y) = self.q.nums[n] else { return None };
        let (r, first) = self.arith(op, |r, m| self.leaf(r, m, n), x, y)?;
        let place = u8::try_from(self.place(n)?).ok()?;
        self.byte(1);
        self.byte(place);
        let mut r = self.keep(r);
        if !first {
            r = self.add(-1, r, 0, r)?;
        }
        self.first_names(r, &[x, y])
    }

    /// `a - b = 0` for arithmetic on numbers that are equal. `by`: a row that says so.
    fn same_value(&mut self, a: usize, b: usize, by: Option<usize>) -> Option<usize> {
        let (x, y) = (self.node(a)?, self.node(b)?);
        let mut s = self.add(1, x, -1, y)?;
        let mut apart = Row::zero(Sort::Equal);
        self.leaf(&mut apart, 1, a)?;
        self.leaf(&mut apart, -1, b)?;
        if let Some(e) = by {
            // It may say that the first operand less the second is 0, or the other way round.
            let m = [1, -1].into_iter().find(|m| (1..PLACES).all(|i| self.rows[s].c[i] + m * self.rows[e].c[i] == apart.c[i]))?;
            s = self.add(1, s, m, e)?;
        }
        let s = self.near(s, apart.total())?;
        let (high, low) = (self.apart_at_most(a, b)?, self.apart_at_most(b, a)?);
        self.close(s, high, low)
    }

    /// `a - b < 2^64`.
    fn apart_at_most(&mut self, a: usize, b: usize) -> Option<usize> {
        let (high, low) = (self.high(a)?, self.low(b)?);
        self.add(1, high, 1, low)
    }

    /// What it is at most or at least, for a number without a place of its own: `k q <= x <= k q + (k - 1)` and `0 <= x`.
    fn exact_bound(&mut self, n: usize, e: Exact, high: bool) -> Option<usize> {
        let mut want = Row::zero(Sort::AtMost);
        self.leaf(&mut want, if high { 1 } else { -1 }, n)?;
        let want = if high { want.more(-4, 1)? } else { want };
        let r = if e.rest { self.shared(e, !high)? } else { self.product(e, high)? };
        self.adjust(r, want.c[0], want.k)
    }

    /// The largest or the smallest that a number can be, and the literal that says so if there is one. It is counted from -2^63.
    fn end_of(&self, n: usize, up: bool) -> (i128, Option<usize>) {
        let mut end = (if up { WHOLE - 1 } else { 0 }, None);
        if self.q.exact.contains_key(&n) {
            return end;
        }
        for (i, l) in self.lits.iter().enumerate() {
            let (a, b, less) = match l.0 {
                Lit::Test(Cond::Test(Rel::Lt, a, b), true) => (a, b, 1),
                Lit::Test(Cond::Test(Rel::Le, a, b), true) => (a, b, 0),
                Lit::Test(Cond::Test(Rel::Lt, a, b), false) => (b, a, 0),
                Lit::Test(Cond::Test(Rel::Le, a, b), false) => (b, a, 1),
                _ => continue,
            };
            let (number, other) = if up { (b, a) } else { (a, b) };
            let Num::Const(k) = self.q.nums[number] else { continue };
            let at = i128::from(k) + WHOLE / 2 + if up { -less } else { less };
            if (if up { at < end.0 } else { at > end.0 }) && self.first(other) == n {
                end = (at, Some(i));
            }
        }
        end
    }

    /// `k q <= x`, or that `x` is less than `k` more.
    fn shared(&mut self, e: Exact, low: bool) -> Option<usize> {
        let why = Why::Share(u8::from(!low), e.ground);
        let l = self.learned.iter().position(|l| l.of == e.q && l.why == why)?;
        self.lit_row(l)
    }

    /// `k q` is at most the largest number, or at least `1 - k`.
    fn product(&mut self, e: Exact, high: bool) -> Option<usize> {
        let r = self.shared(e, high)?;
        let x = if high { self.high(self.first(e.x))? } else { self.first_names(e.ground, &[e.x])? };
        self.add(1, r, 1, x)
    }

    fn high(&mut self, n: usize) -> Option<usize> {
        if let Some(e) = self.q.exact.get(&n).copied() {
            return self.exact_bound(n, e, true);
        }
        let place = self.place(n)?;
        self.byte(2);
        self.byte(u8::try_from(place).ok()?);
        let mut r = Row::zero(Sort::AtMost).more(-4, 1)?;
        r.c[place] = 1;
        Some(self.keep(r))
    }

    fn low(&mut self, n: usize) -> Option<usize> {
        if let Some(e) = self.q.exact.get(&n).copied() {
            return self.exact_bound(n, e, false);
        }
        let mut r = Row::zero(Sort::AtMost);
        r.c[self.place(n)?] = -1;
        Some(self.free(r))
    }

    // ----- conditions -----

    /// The literals of one side of a split, the condition first.
    fn taken(l: &Lit, on: bool) -> Option<[Lit; 2]> {
        let Lit::Test(Cond::If(all), b) = l else { return None };
        let [s, yes, no] = &**all;
        Some([Lit::Test(s.clone(), on), Lit::Test(if on { yes } else { no }.clone(), *b)])
    }

    /// Whether the last `new` of `lits` contradict one another or one before them, and how. `deep`: how many conditions it may go into for that.
    fn refuted(q: &Question, lits: &mut Vec<Lit>, new: usize, deep: u32) -> Option<Vec<u8>> {
        let n = lits.len();
        let index = |out: &mut Vec<u8>, i: usize| out.extend(u32::try_from(n - 1 - i).unwrap_or(u32::MAX).to_le_bytes());
        for i in n - new..n {
            if let Lit::Test(Cond::Is(a), b) = &lits[i] {
                if a != b {
                    let mut out = vec![10];
                    index(&mut out, i);
                    return Some(out);
                }
            }
            if let Some(end) = q.never(&lits[i]) {
                let mut out = vec![if end.len() > 5 { 13 } else { 0 }];
                index(&mut out, i);
                out.extend(end);
                return Some(out);
            }
            let against = match &lits[i] {
                Lit::Test(c, b) => Lit::Test(c.clone(), !b),
                Lit::Same(x, y, b) => Lit::Same(*x, *y, !b),
                Lit::Both(..) => continue,
            };
            if let Some(j) = lits[..i].iter().position(|l| *l == against) {
                let mut out = vec![11];
                index(&mut out, i);
                index(&mut out, j);
                return Some(out);
            }
        }
        for i in n - new..n {
            if deep == 0 || Self::taken(&lits[i], true).is_none() {
                continue;
            }
            let mut out = vec![12];
            index(&mut out, i);
            let all = [true, false].into_iter().all(|on| {
                lits.extend(Self::taken(&lits[i], on).into_iter().flatten());
                let side = Self::refuted(q, lits, 2, deep - 1);
                lits.truncate(n);
                side.map(|s| out.extend(s)).is_some()
            });
            if all {
                return Some(out);
            }
        }
        None
    }

    /// Splits each literal of which one side is refuted at once. Whether the plan is at its end.
    fn settle(&mut self) -> Option<bool> {
        loop {
            let old = self.learned.len();
            let mut all: Vec<Lit> = self.lits[old..].iter().map(|l| l.0.clone()).collect();
            let new = self.lits.len() - self.seen;
            if new > 0 {
                if let Some(end) = Self::refuted(self.q, &mut all, new, 0) {
                    self.out.extend(end);
                    return Some(true);
                }
            }
            self.seen = self.lits.len();
            let n = all.len();
            let mut found = None;
            for i in (0..n).filter(|i| !self.lits[old + *i].2) {
                for on in [true, false] {
                    let Some(side) = Self::taken(&all[i], on) else { continue };
                    all.extend(side);
                    let end = Self::refuted(self.q, &mut all, 2, 3);
                    all.truncate(n);
                    if let Some(end) = end {
                        found = Some((i, on, end));
                        break;
                    }
                }
                if found.is_some() {
                    break;
                }
            }
            let Some((i, on, end)) = found else { return Some(false) };
            self.spend()?;
            self.byte(12);
            self.index(n, i);
            self.lits[old + i].2 = true;
            if on {
                self.out.extend(end);
            } else {
                let mut tail = end;
                tail.append(&mut self.tail);
                self.tail = tail;
            }
            self.lits.extend(Self::taken(&all[i], !on)?.map(|l| (l, None, false)));
        }
    }

    fn spend(&self) -> Option<()> {
        self.steps.set(self.steps.get() + 1);
        (self.steps.get() <= MOST_STEPS).then_some(())
    }

    /// Where what a part of a given fact says is known.
    fn part(&self, s: &Said) -> Vec<Known> {
        vec![match s {
            Said::Fact(f) => {
                let Some(i) = self.lits.iter().position(|l| self.q.fact(&l.0).as_ref() == Some(f)) else {
                    return vec![Known::Nowhere; if matches!(f, Fact { rel: Rel::Fits(_), holds: true, .. }) { 2 } else { 1 }];
                };
                match &self.lits[i].0 {
                    // The reader has the largest number first.
                    Lit::Test(Cond::Test(Rel::Fits(_), ..), true) => return vec![Known::Bound(i, true), Known::Bound(i, false)],
                    Lit::Test(Cond::Test(Rel::Fits(_), ..), false) => Known::Misfit(i),
                    Lit::Same(_, _, false) | Lit::Test(Cond::Test(Rel::Eq, ..), false) => Known::Apart(i),
                    Lit::Same(..) | Lit::Test(Cond::Test(..), _) => Known::Lit(i),
                    Lit::Test(..) | Lit::Both(..) => Known::Nowhere,
                }
            }
            Said::Any(all) => Known::Any(all.clone()),
            Said::All(_) => Known::Nowhere,
        }]
    }

    /// Whether the literals say it.
    fn said(&self, s: &Said) -> bool {
        match s {
            Said::Fact(f) => self.lits.iter().any(|l| self.q.fact(&l.0).as_ref() == Some(f)),
            Said::All(all) => all.iter().all(|s| self.said(s)),
            Said::Any(any) => any.iter().any(|s| self.said(s)),
        }
    }

    /// Notes where the facts are that the reader has got, which are the parts of `s`.
    fn parts(&mut self, s: &Said) {
        let new = self.r.facts.len() - self.known.len();
        let parts = match s {
            Said::All(all) => all.as_slice(),
            s => std::slice::from_ref(s),
        };
        let known: Vec<Known> = parts.iter().flat_map(|s| self.part(s)).take(new).collect();
        self.known.extend(known);
        self.fill();
    }

    /// Nothing is known about the rest.
    fn fill(&mut self) {
        self.known.resize(self.r.facts.len(), Known::Nowhere);
    }

    // ----- steps -----

    fn known_row(&mut self, i: usize) -> Option<usize> {
        match self.known.get(i)? {
            Known::Lit(l) => {
                let l = *l;
                self.lit_row(l)
            }
            Known::Bound(l, high) => {
                let (l, high) = (*l, *high);
                self.bound(l, high)
            }
            Known::Row(r) => Some(*r),
            _ => None,
        }
    }

    /// A row that is false, which ends the plan before the certificate ends: here a carry is a number.
    fn false_row(&self) -> Option<usize> {
        self.rows.iter().position(|r| {
            r.c[1..].iter().all(|c| *c == 0)
                && match r.sort {
                    Sort::AtMost => r.total() > 0,
                    Sort::Equal => r.total() != 0,
                    Sort::Near => r.total() % WHOLE != 0,
                }
        })
    }

    /// Follows the reader until a fact is false.
    fn go(mut self) -> Option<Vec<u8>> {
        loop {
            self.spend()?;
            self.carries.retain(|c| c.var < self.r.vars.len());
            self.alike.retain(|(v, w, _)| *v < self.r.vars.len() && *w < self.r.vars.len());
            if let Some(x) = self.false_row() {
                self.wrong(x)?;
                return Some(self.done());
            }
            if self.settle()? {
                return Some(self.done());
            }
            if self.r.bytes.first() == Some(&REFUTE) {
                match self.refute()? {
                    Ok(done) => return Some(done),
                    Err(next) => self = next,
                }
                continue;
            }
            if self.r.bytes.first() == Some(&FLOOR) {
                match self.floor()? {
                    Ok(done) => return Some(done),
                    Err(next) => self = next,
                }
                continue;
            }
            if self.step()? {
                self.end()?;
                return Some(self.done());
            }
        }
    }

    /// The last fact is false.
    fn end(&mut self) -> Option<()> {
        let last = match self.known.last()? {
            Known::Part(r, _) => *r,
            _ => self.known_row(self.known.len() - 1)?,
        };
        self.wrong(last)
    }

    /// Follows one step. Whether what it says is false.
    fn step(&mut self) -> Option<bool> {
        // `before` reads what the step names, and the reader itself says what it gives.
        let mut before = self.r.clone();
        let what = before.byte()?;
        let named = |r: &mut Reader| r.size().and_then(|back| r.facts.len().checked_sub(back));
        if what == GIVEN {
            let i = before.size()?;
            let said = before.given_form(i)?;
            let ends = self.r.step(1)?;
            self.parts(&said);
            return Some(ends);
        }
        let ends = self.r.step(1)?;
        match what {
            AT_MOST | EQUAL | DIVIDES => {
                let around = what == DIVIDES;
                if around && before.small()? != 64 {
                    // Not in a row, and what follows from it is not either.
                    self.fill();
                    return Some(ends);
                }
                let mut all = Vec::new();
                for _ in 0..before.number()? {
                    let (i, m) = (named(&mut before)?, before.signed()?);
                    let m = if around { m.rem_euclid(WHOLE) } else { m };
                    all.push((i, if around && m >= WHOLE / 2 { m - WHOLE } else { m }));
                }
                if what == AT_MOST {
                    before.number()?;
                }
                let by = if around { 1 } else { i128::try_from(before.number()?).ok()? };
                if what == EQUAL && by != 1 {
                    return None;
                }
                let row = if what == EQUAL && all.iter().any(|(i, _)| matches!(self.known.get(*i), Some(Known::Pair(..)))) {
                    let back: Vec<_> = all.iter().map(|(i, m)| (*i, -m)).collect();
                    match (self.combined(&all, 1, false), self.combined(&back, 1, false)) {
                        (Some(Known::Row(x)), Some(Known::Row(y))) => Known::Pair(x, y),
                        _ => Known::Nowhere,
                    }
                } else {
                    self.combined(&all, by, around).unwrap_or(Known::Nowhere)
                };
                self.known.push(row);
            }
            TIMES => {
                let i = named(&mut before)?;
                let mut q = before.poly()?.as_number()?;
                if matches!(self.r.facts.get(i)?, Form::Divides(64, _)) {
                    // The same number of times around 2^64, the smaller one.
                    q = (q + WHOLE / 2).rem_euclid(WHOLE) - WHOLE / 2;
                }
                let q = i64::try_from(q).ok()?;
                let known = match self.known.get(i)?.clone() {
                    Known::Pair(x, y) => {
                        let (x, y) = if q < 0 { (y, x) } else { (x, y) };
                        let m = q.checked_abs()?;
                        Known::Pair(self.add(m, x, 0, x)?, self.add(m, y, 0, y)?)
                    }
                    Known::Beside(x, mut beside) => {
                        for (_, _, m) in &mut beside {
                            *m = m.checked_mul(q)?;
                        }
                        Known::Beside(self.add(q, x, 0, x)?, beside)
                    }
                    _ => {
                        let x = self.known_row(i)?;
                        Known::Row(self.add(q, x, 0, x)?)
                    }
                };
                self.known.push(known);
            }
            CUT => {
                let p = before.poly()?;
                let cut = self.row_of(Sort::AtMost, &p).map_or(Known::Nowhere, Known::Cut);
                self.known.push(cut);
            }
            CLOSE => {
                let (x, y, z) = (named(&mut before)?, named(&mut before)?, named(&mut before)?);
                let Form::Equal(p) = self.r.facts.last()?.clone() else { return None };
                let is = self.row_of(Sort::Equal, &p)?;
                let close = if is == Row::zero(Sort::Equal) {
                    Known::Zero
                } else if matches!(self.r.facts.get(x)?, Form::Divides(0, _)) {
                    // Every number is a multiple of 1: it is 0 because it is at most 0 and at least 0.
                    Known::Pair(self.known_row(y)?, self.known_row(z)?)
                } else {
                    let (mut y, mut z) = (self.known_row(y)?, self.known_row(z)?);
                    let (x, beside) = match self.known.get(x)?.clone() {
                        Known::Beside(x, beside) => (x, beside),
                        _ => (self.known_row(x)?, Vec::new()),
                    };
                    let mut total = is.total();
                    for (low, high, m) in &beside {
                        total -= i128::from(*m) * self.rows[*low].total();
                        (y, z) = (self.pinned(y, (*low, *high), -m)?, self.pinned(z, (*low, *high), *m)?);
                    }
                    let x = if self.rows[x].sort == Sort::Equal && self.rows[x].total() == total {
                        x
                    } else {
                        let x = self.near(x, total)?;
                        self.close(x, y, z)?
                    };
                    if beside.is_empty() {
                        Known::Row(x)
                    } else {
                        let (mut low, mut high) = (x, self.add(-1, x, 0, x)?);
                        for (a, b, m) in beside {
                            (low, high) = (self.pinned(low, (a, b), m)?, self.pinned(high, (a, b), -m)?);
                        }
                        Known::Pair(low, high)
                    }
                };
                self.known.push(close);
            }
            RANGE => {
                let v = before.size()?;
                if let Some(n) = self.num_of(v) {
                    let (low, high) = (self.low(n)?, self.high(n)?);
                    self.known.extend([Known::Row(low), Known::Row(high)]);
                }
            }
            WRAP => {
                let v = before.size()?;
                let n = self.num_of(v)?;
                let r = self.node(n)?;
                self.known.push(Known::Row(r));
            }
            SAME => {
                let v = before.size()?;
                let Form::Equal(p) = self.r.facts.last()?.clone() else { return None };
                let w = p.terms().find_map(|(vars, _)| vars.first().copied().filter(|w| *w != v))?;
                let by = match before.size()? {
                    0 => None,
                    back => Some(self.known_row(before.facts.len().checked_sub(back)?)?),
                };
                if let (Var::Floor(_, 64), Some(e)) = (&self.r.vars[v], by) {
                    self.alike.push((v, w, e));
                    self.known.push(Known::Zero);
                } else {
                    let (a, b) = (self.num_of(v)?, self.num_of(w)?);
                    let r = self.same_value(a, b, by)?;
                    self.known.push(Known::Row(r));
                }
            }
            _ => {}
        }
        self.fill();
        Some(ends)
    }

    /// The row `x` and so often a number that is 0.
    fn pinned(&mut self, x: usize, (low, high): (usize, usize), m: i64) -> Option<usize> {
        self.add(1, x, m.checked_abs()?, if m > 0 { low } else { high })
    }

    /// The facts of the reader at these places, so often each, together and divided by `by`.
    fn combined(&mut self, all: &[(usize, i128)], by: i128, around: bool) -> Option<Known> {
        let mut rows = Vec::new();
        let mut beside = Vec::new();
        for (i, m) in all {
            rows.push(match self.known.get(*i)? {
                Known::Zero => continue,
                Known::Pair(x, y) if !around => (if *m > 0 { *x } else { *y }, m.abs(), 1),
                Known::Pair(x, y) => {
                    beside.push((*x, *y, i64::try_from(*m).ok()?));
                    continue;
                }
                Known::Part(r, d) if !around => (*r, *m, i128::from(*d)),
                Known::Beside(x, more) if around => {
                    let by = i64::try_from(*m).ok()?;
                    beside.extend(more.iter().map(|(a, b, n)| Some((*a, *b, n.checked_mul(by)?))).collect::<Option<Vec<_>>>()?);
                    (*x, *m, 1)
                }
                _ => (self.known_row(*i)?, *m, 1),
            });
        }
        // Times what all of them are divided by.
        let whole = rows.iter().try_fold(1i128, |n, (_, _, d)| if n % d == 0 { Some(n) } else { n.checked_mul(*d) })?;
        let mut sum: Option<usize> = None;
        let mut numbers = 0i128;
        for (x, m, d) in rows {
            let (r, m) = (&self.rows[x], m.checked_mul(whole / d)?);
            if r.c[1..].iter().all(|c| *c == 0) && !around {
                // A number alone, times one that can be large.
                numbers = numbers.checked_add(r.total().checked_mul(m)?)?;
                continue;
            }
            let m = i64::try_from(m).ok()?;
            sum = Some(match sum {
                Some(s) => self.add(1, s, m, x)?,
                None if m == 1 => x,
                None => self.add(m, x, 0, x)?,
            });
        }
        let sum = match sum {
            Some(s) if numbers == 0 => s,
            Some(s) => {
                let n = self.below(numbers)?;
                self.add(1, s, 1, n)?
            }
            None => self.below(numbers)?,
        };
        if !beside.is_empty() {
            return Some(Known::Beside(sum, beside));
        }
        let by = by.checked_mul(whole)?;
        Some(match self.divide(sum, by) {
            Some(r) => Known::Row(r),
            None => Known::Part(sum, i64::try_from(by).ok()?),
        })
    }

    /// `0 <= p - 2^64 k <= 2^64 - 1`, on a side of its own for each `k` that there can be.
    fn floor(mut self) -> Option<Result<Vec<u8>, Self>> {
        let mut before = self.r.clone();
        before.byte()?;
        let p = before.poly()?;
        if before.small()? != 64 {
            self.r.step(1)?;
            self.fill();
            return Some(Err(self));
        }
        self.r.step(1)?;
        let var = self.r.vars.iter().position(|v| *v == Var::Floor(p.clone(), 64))?;
        if let Some((c, by)) = self.carry(var) {
            let (mut from, mut to) = (c.from, c.to);
            if let Some(e) = by {
                let r = self.row_of(Sort::AtMost, &p)?;
                for (x, turn) in [(&mut from, -1), (&mut to, 1)] {
                    let same = |p: &Self, m: i64| (1..PLACES).all(|i| p.rows[*x].c[i] + m * p.rows[e].c[i] == turn * r.c[i]);
                    let m = [1, -1].into_iter().find(|m| same(&self, *m))?;
                    *x = self.add(1, *x, m, e)?;
                }
                self.carries.push(Carry { var, is: c.is, from, to });
            }
            self.known.extend([Known::Row(from), Known::Row(to)]);
            return Some(Err(self));
        }
        // A number that fits: it is known what `k q` and `x - k q` are at least and at most.
        let half = Poly::number(WHOLE / 2);
        let fits = |p: &Self, n: usize| match &p.r.vars[p.var_of(n)?] {
            Var::Wrap(w) => w.plus(&half, 1),
            _ => None,
        };
        if let Some(n) = self.q.exact.keys().copied().find(|n| fits(&self, *n).as_ref() == Some(&p)) {
            let (from, to) = (self.low(n)?, self.high(n)?);
            self.carries.push(Carry { var, is: 0, from, to });
            self.known.extend([Known::Row(from), Known::Row(to)]);
            return Some(Err(self));
        }
        // What `p` is at least and at most, from the bounds of the numbers in it.
        let r = self.row_of(Sort::AtMost, &p)?;
        let (numbers, _) = self.numbers_of(&p)?;
        let (mut low, mut high) = (r.total(), r.total());
        for (n, m) in &numbers {
            let mut part = Row::zero(Sort::AtMost);
            self.leaf(&mut part, *m, *n)?;
            let m = i128::from(*m);
            let (a, b) = (m * self.end_of(*n, m < 0).0, m * self.end_of(*n, m > 0).0);
            (low, high) = (low + a - part.total(), high + b - part.total());
        }
        let (first, last) = (low.div_euclid(WHOLE), high.div_euclid(WHOLE));
        if last - first > 4 {
            return None;
        }
        let bound = |p: &mut Self, upper: bool| {
            // The numbers of `r` one after the other, at their bounds.
            let zero = Row::zero(Sort::AtMost);
            let mut x = p.free(zero);
            for (n, m) in numbers.iter().filter(|(_, m)| *m != 0) {
                let up = (*m > 0) == upper;
                let y = match p.end_of(*n, up).1 {
                    Some(l) => p.lit_row(l)?,
                    None if up => p.high(*n)?,
                    None => p.low(*n)?,
                };
                x = p.add(1, x, m.checked_abs()?, y)?;
            }
            Some(x)
        };
        // `p - 2^64 (k + 1) + 1 <= 0`, and `2^64 k - p <= 0`.
        let top = |k: i128| r.clone().more(i64::try_from(-4 * (k + 1)).ok()?, 1);
        let bottom = |k: i128| {
            let mut over = r.clone().more(i64::try_from(-4 * k).ok()?, 0)?;
            over.c.iter_mut().for_each(|c| *c = -*c);
            over.k = over.k.checked_neg()?;
            Some(over)
        };
        let exact = |p: &mut Self, x: usize, want: &Row| p.adjust(x, want.c[0], want.k);
        let from = bound(&mut self, false)?;
        let mut from = exact(&mut self, from, &bottom(first)?)?;
        let to = bound(&mut self, true)?;
        let to = exact(&mut self, to, &top(last)?)?;
        if first == last {
            self.carries.push(Carry { var, is: first, from, to });
            self.known.extend([Known::Row(from), Known::Row(to)]);
            return Some(Err(self));
        }
        let mut sides = Vec::new();
        let mut rest = self.branch();
        for k in first..=last {
            let mut side = rest.clone();
            let to = if k == last {
                to
            } else {
                let cut = top(k)?;
                sides.push(14);
                rest.out.clear();
                rest.row(&cut);
                sides.append(&mut rest.out);
                side.keep(cut)
            };
            side.carries.push(Carry { var, is: k, from, to });
            side.known.extend([Known::Row(from), Known::Row(to)]);
            sides.extend(side.go()?);
            if k < last {
                from = rest.keep(bottom(k + 1)?);
            }
        }
        self.out.extend(sides);
        Some(Ok(self.done()))
    }

    /// One of several things is refuted. Either the whole plan from here, or the state behind it.
    fn refute(mut self) -> Option<Result<Vec<u8>, Self>> {
        let mut sub = self.r.clone();
        sub.byte()?;
        let Form::Any(mut any) = sub.fact()?.clone() else { return None };
        let at = {
            let mut r = self.r.clone();
            r.byte()?;
            r.size().and_then(|back| r.facts.len().checked_sub(back))?
        };
        let i = sub.size().filter(|i| *i < any.len())?;
        let mut after = self.r.clone();
        let after_ends = after.step(1)?;
        let sub_ends = sub.add(any.remove(i))?;
        match self.known.get(at)?.clone() {
            // A number alone: it is known which side holds.
            Known::Cut(r) if any.len() == 1 && r.c[1..].iter().all(|c| *c == 0) => {
                let first = r.total() <= 0;
                let mut row = r;
                if !first {
                    row.c[0] = -row.c[0];
                    row.k = row.k.checked_neg()?.checked_add(1)?;
                }
                let zero = self.free(Row::zero(Sort::AtMost));
                let x = self.adjust(zero, row.c[0], row.k)?;
                let here = first == (i == 0);
                self.r = if here { sub } else { after };
                self.known.push(Known::Row(x));
                self.fill();
                if if here { sub_ends } else { after_ends } {
                    self.end()?;
                    return Some(Ok(self.done()));
                }
                if !here {
                    return Some(Err(self));
                }
                let (out, tail) = (std::mem::take(&mut self.out), std::mem::take(&mut self.tail));
                Some(Ok([out, self.go()?, tail].concat()))
            }
            k @ (Known::Apart(_) | Known::Misfit(_) | Known::Cut(_)) if any.len() == 1 => {
                let mut sides = Vec::new();
                // The reader has too large first.
                for side in if matches!(k, Known::Misfit(_)) { [1, 0] } else { [0, 1] } {
                    let mut p = self.branch();
                    let row = match &k {
                        Known::Apart(l) => p.less(*l, side == 0)?,
                        Known::Misfit(l) => p.fits_row(*l, side == 0)?,
                        Known::Cut(r) if side == 0 => r.clone(),
                        Known::Cut(r) => {
                            let mut over = r.clone();
                            for c in &mut over.c {
                                *c = -*c;
                            }
                            over.k = (-over.k).checked_add(1)?;
                            over
                        }
                        _ => return None,
                    };
                    let mut r = p.keep(row);
                    if let Known::Apart(l) | Known::Misfit(l) = &k {
                        r = p.names_of(r, *l)?;
                    }
                    let ends = if side == i { sub_ends } else { after_ends };
                    p.r = if side == i { sub.clone() } else { after.clone() };
                    p.known.push(Known::Row(r));
                    p.fill();
                    if ends {
                        p.end()?;
                        sides.extend(p.done());
                    } else {
                        sides.extend(p.go()?);
                    }
                }
                match &k {
                    Known::Misfit(l) => {
                        self.byte(18);
                        self.index(self.lits.len(), *l);
                    }
                    Known::Apart(l) => {
                        self.byte(13);
                        self.index(self.lits.len(), *l);
                    }
                    Known::Cut(r) => {
                        self.byte(14);
                        self.row(r);
                    }
                    _ => {}
                }
                self.out.extend(sides);
                Some(Ok(self.done()))
            }
            Known::Any(mut all) => {
                match all.iter().position(|s| self.said(s)) {
                    Some(j) if j == i => {
                        self.r = sub;
                        self.parts(&all[i]);
                        if sub_ends {
                            self.end()?;
                            return Some(Ok(self.done()));
                        }
                        let (out, tail) = (std::mem::take(&mut self.out), std::mem::take(&mut self.tail));
                        Some(Ok([out, self.go()?, tail].concat()))
                    }
                    Some(_) => {
                        self.r = after;
                        all.remove(i);
                        if all.len() == 1 {
                            self.parts(&all[0]);
                        } else {
                            self.known.push(Known::Any(all));
                        }
                        if after_ends {
                            self.end()?;
                            return Some(Ok(self.done()));
                        }
                        Some(Err(self))
                    }
                    None => {
                        // The newest one that is not split.
                        let l = (0..self.lits.len()).rev().find(|l| !self.lits[*l].2 && Self::taken(&self.lits[*l].0, true).is_some())?;
                        let n = self.lits.len();
                        self.lits[l].2 = true;
                        let mut sides = Vec::new();
                        for on in [true, false] {
                            let mut p = self.branch();
                            p.lits.extend(Self::taken(&self.lits[l].0, on)?.map(|l| (l, None, false)));
                            sides.extend(p.go()?);
                        }
                        self.byte(12);
                        self.index(n, l);
                        self.out.extend(sides);
                        Some(Ok(self.done()))
                    }
                }
            }
            _ => {
                self.r = after;
                self.fill();
                if after_ends {
                    self.end()?;
                    return Some(Ok(self.done()));
                }
                Some(Err(self))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A question by its numbers and what is known, with the goal turned round in front.
    fn planned(nums: Vec<Num>, lits: Vec<Lit>) -> Option<Vec<u8>> {
        plan(&Question { nums, lits, ..Question::default() }).expect("the solver proves it").plan
    }

    fn test(rel: Rel, a: usize, b: usize, holds: bool) -> Lit {
        Lit::Test(Cond::Test(rel, a, b), holds)
    }

    #[test]
    fn sums_that_may_wrap_have_plans() {
        // 0 <= x and x < y: 0 <= x + 1.
        let nums = vec![Num::Const(0), Num::Op(Op::Add, 2, 3), Num::Unknown(2), Num::Const(1), Num::Unknown(4)];
        assert!(planned(nums, vec![test(Rel::Le, 0, 1, false), test(Rel::Le, 0, 2, true), test(Rel::Lt, 2, 4, true)]).is_some());
    }

    /// Numbers that no row has room for end the plan. They came back to where they were, until the stack was full.
    #[test]
    fn numbers_without_room_end() {
        let q = Question::default();
        let (places, steps) = (RefCell::new(Vec::new()), Cell::new(0));
        let r = Reader { bits: 64, bytes: &[], given: vec![], decided: vec![], vars: vec![], facts: vec![], used: vec![] };
        let mut p = Planner {
            q: &q,
            places: &places,
            steps: &steps,
            r,
            known: vec![],
            lits: vec![],
            learned: vec![],
            first: 0,
            seen: 0,
            rows: vec![],
            carries: vec![],
            alike: vec![],
            out: vec![],
            tail: vec![],
        };
        let x = p.keep(Row::zero(Sort::AtMost).more(i64::MAX, i64::MAX).unwrap());
        assert!(p.small(x).is_none() && p.add(2, x, 2, x).is_none());
        let y = p.keep(Row::zero(Sort::AtMost).more(1, i64::MAX).unwrap());
        assert!(p.small(y).is_some() && p.add(1, y, 1, y).is_some());
    }
}
