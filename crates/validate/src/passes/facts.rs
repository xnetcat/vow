//! What is known of terms on the way to a place in a graph: by the branches that lead there, and by how the terms are made.
//!
//! A fact is about the numbers that terms are in one run, so it holds wherever they are the same. Facts are taken back in the order in which
//! they came ([`Facts::undo`]).

use super::terms::{low, Map, Node, Op, Terms, WholeK, HALF, NONE, ONE, T, ZERO};
use crate::meaning::Whole;
use std::cell::{Cell, RefCell};

/// Some numbers in a row, which may go around the end: those from `lo` on, up to `lo + more`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Span {
    pub(crate) lo: u64,
    pub(crate) more: u64,
}

pub(crate) const ALL: Span = Span { lo: 0, more: u64::MAX };

impl Span {
    fn one(k: u64) -> Span {
        Span { lo: k, more: 0 }
    }

    /// The numbers that lie in `len` from `lo` on, or all others.
    fn of_question(lo: u64, len: u64, holds: bool) -> Span {
        if holds {
            Span { lo, more: len - 1 }
        } else {
            Span { lo: lo.wrapping_add(len), more: len.wrapping_neg() - 1 }
        }
    }

    fn hi(self) -> u64 {
        self.lo.wrapping_add(self.more)
    }

    fn up_to(most: u64) -> Span {
        Span { lo: 0, more: most }
    }

    /// From one number to another one, both with a sign. `None`: there is none.
    fn signed_from(lo: i128, hi: i128) -> Option<Span> {
        let (lo, hi) = (lo.max(i64::MIN.into()), hi.min(i64::MAX.into()));
        (lo <= hi).then(|| Span { lo: lo as i64 as u64, more: (hi - lo) as u64 })
    }

    pub(crate) fn has(self, k: u64) -> bool {
        k.wrapping_sub(self.lo) <= self.more
    }

    /// All of `self` is in `other`.
    pub(crate) fn within(self, other: Span) -> bool {
        other.more == u64::MAX || other.has(self.lo) && other.more - self.lo.wrapping_sub(other.lo) >= self.more
    }

    fn plus(self, other: Span) -> Span {
        match self.more.checked_add(other.more) {
            Some(more) => Span { lo: self.lo.wrapping_add(other.lo), more },
            None => ALL,
        }
    }

    fn times(self, by: u64) -> Span {
        if by > HALF {
            let s = self.times(by.wrapping_neg());
            return Span { lo: s.hi().wrapping_neg(), more: s.more };
        }
        self.more.checked_mul(by).map_or(ALL, |more| Span { lo: self.lo.wrapping_mul(by), more })
    }

    /// What is in both. `None`: nothing is. If it is not in one piece, one of the two.
    fn meet(self, other: Span) -> Option<Span> {
        if self.within(other) {
            return Some(self);
        }
        if other.within(self) {
            return Some(other);
        }
        match (self.has(other.lo), other.has(self.lo)) {
            (true, true) => Some(if self.more < other.more { self } else { other }),
            (true, false) => Some(Span { lo: other.lo, more: self.hi().wrapping_sub(other.lo) }),
            (false, true) => Some(Span { lo: self.lo, more: other.hi().wrapping_sub(self.lo) }),
            (false, false) => None,
        }
    }

    /// The least one with both.
    fn join(self, other: Span) -> Span {
        if self.within(other) {
            return other;
        }
        if other.within(self) {
            return self;
        }
        let from = |a: Span, b: Span| Span { lo: a.lo, more: b.hi().wrapping_sub(a.lo) };
        let (x, y) = (from(self, other), from(other, self));
        let fits = |s: Span| self.within(s) && other.within(s);
        match (fits(x), fits(y)) {
            (true, true) => {
                if x.more < y.more {
                    x
                } else {
                    y
                }
            }
            (true, false) => x,
            (false, true) => y,
            (false, false) => ALL,
        }
    }

    /// The least and the greatest one with a sign.
    pub(crate) fn signed(self) -> (i64, i64) {
        let (lo, hi) = (self.lo as i64, self.hi() as i64);
        if lo <= hi && self.more != u64::MAX && !(self.has(HALF) && lo != i64::MIN) {
            (lo, hi)
        } else {
            (i64::MIN, i64::MAX)
        }
    }

    /// And without one.
    pub(crate) fn unsigned(self) -> (u64, u64) {
        if self.lo <= self.hi() && self.more != u64::MAX {
            (self.lo, self.hi())
        } else {
            (0, u64::MAX)
        }
    }

    pub(crate) fn not_negative(self) -> bool {
        self.within(Span::up_to(HALF - 1))
    }
}

/// `x + j <= y + k + c`, all with a sign and as they are with their constants.
#[derive(Clone, Copy, Debug)]
struct AtMost {
    j: u64,
    y: T,
    k: u64,
    c: i64,
}

enum Undo {
    Inside(T, Option<Span>),
    Truth(T),
    AtMost(T),
    Memory(T),
}

#[derive(Default)]
pub(crate) struct Facts {
    inside: Map<T, Span>,
    truth: Map<T, bool>,
    at_most: Map<T, Vec<AtMost>>,
    /// Memories that have the same in them as another one.
    memory: Map<T, T>,
    log: Vec<Undo>,
    /// How often something was taken back.
    undone: u64,
    /// Terms of which a promise says where they lie, with its number, and which promises were asked for that.
    promised: Map<T, usize>,
    used: RefCell<Vec<bool>>,
    /// How many terms may still be looked at for the span that is asked for.
    left: Cell<u32>,
}

/// How deep a question goes into terms.
const DEEP: u32 = 14;
/// And how many terms it looks at.
const TERMS: u32 = 300;
/// How many comparisons in a row are put together.
const CHAIN: u32 = 4;
/// How many parts of a question are looked at for what it is about.
const MOST_WORDS: usize = 60;

impl Facts {
    pub(crate) fn mark(&self) -> usize {
        self.log.len()
    }

    /// Where `x` lies is what the promise with this number says. From here on it is known whether anything needs that ([`Facts::used`]).
    /// `needed`: something does already.
    pub(crate) fn is_promised(&mut self, t: &Terms, x: T, number: usize, needed: bool) {
        let used = self.used.get_mut();
        used.resize(used.len().max(number + 1), false);
        used[number] |= needed;
        // Two of one term are not told apart.
        if let Some(other) = self.promised.insert(t.split(x).0, number).filter(|o| *o != number) {
            used[other] = true;
            used[number] = true;
        }
    }

    pub(crate) fn used(&self) -> Vec<bool> {
        self.used.borrow().clone()
    }

    /// This is another one whenever something else is known.
    pub(crate) fn state(&self) -> (usize, u64) {
        (self.log.len(), self.undone)
    }

    pub(crate) fn undo(&mut self, mark: usize) {
        self.undone += u64::from(self.log.len() > mark);
        for u in self.log.drain(mark..).rev() {
            match u {
                Undo::Inside(t, Some(s)) => {
                    self.inside.insert(t, s);
                }
                Undo::Inside(t, None) => {
                    self.inside.remove(&t);
                }
                Undo::Truth(t) => {
                    self.truth.remove(&t);
                }
                Undo::AtMost(t) => {
                    self.at_most.get_mut(&t).and_then(Vec::pop);
                }
                Undo::Memory(m) => {
                    self.memory.remove(&m);
                }
            }
        }
    }

    /// Both have the same in them: what is read in the later one is read in the earlier one.
    pub(crate) fn same_memory(&mut self, a: T, b: T) {
        // So one of them leads to the other, and never back.
        let (old, new) = (a.min(b), a.max(b));
        if old != new && !self.memory.contains_key(&new) {
            self.memory.insert(new, old);
            self.log.push(Undo::Memory(new));
        }
    }

    // -----------------------------------------------------------------------------------
    // Ranges

    pub(crate) fn span(&self, t: &Terms, x: T) -> Span {
        self.left.set(TERMS);
        self.span_of(t, x, DEEP)
    }

    fn span_of(&self, t: &Terms, x: T, deep: u32) -> Span {
        if let Some(k) = t.is_constant(x) {
            return Span::one(k);
        }
        if t.is_tired() {
            return ALL;
        }
        let left = self.left.get().saturating_sub(1);
        self.left.set(left);
        let made = if left == 0 { Span::up_to(t.ones(x)) } else { self.made(t, x, deep) };
        let (base, k) = t.split(x);
        match self.inside.get(&base) {
            // That nothing is in both is no matter here: this place is never reached then.
            Some(s) => {
                if let Some(k) = self.promised.get(&base) {
                    self.used.borrow_mut()[*k] = true;
                }
                let s = Span { lo: s.lo.wrapping_add(k), more: s.more };
                made.meet(s).unwrap_or(s)
            }
            None => made,
        }
    }

    /// By how it is made.
    fn made(&self, t: &Terms, x: T, deep: u32) -> Span {
        let ones = Span::up_to(t.ones(x));
        let Some(deep) = deep.checked_sub(1) else { return ones };
        let of = |x: T| self.span_of(t, x, deep);
        let s = match t.node(x) {
            Node::Off(b, k) => rule!(of(b).plus(Span::one(k))),
            Node::Plus(ZERO, x, by) => rule!(of(x).times(by)),
            Node::Plus(rest, y, by) => {
                // Its parts say no more, and in a row of divisions each of them is in the one before it twice.
                if let Some(rest) = self.rest(t, x, deep) {
                    return rule!(rest.meet(ones).unwrap_or(ones));
                }
                let sum = of(rest).plus(of(y).times(by));
                let more = self.difference(t, x, deep).or_else(|| self.mended(t, x, deep));
                rule!(more.and_then(|m| m.meet(sum)).unwrap_or(sum))
            }
            Node::Op(Op::And, [a, b, _]) => match t.is_constant(b) {
                // Of a number below a mask of the lowest bits that is it.
                Some(m) if m & m.wrapping_add(1) == 0 && of(a).within(Span::up_to(m)) => rule!(of(a)),
                _ => ones,
            },
            Node::Op(Op::ShrU, [a, k, _]) => match t.is_constant(k) {
                Some(k) => {
                    let (lo, hi) = of(a).unsigned();
                    rule!(Span { lo: lo >> (k & 63), more: (hi >> (k & 63)) - (lo >> (k & 63)) })
                }
                None => rule!(Span::up_to(of(a).unsigned().1)),
            },
            Node::Op(Op::ShrS, [a, k, _]) => {
                let (lo, hi) = of(a).signed();
                let k = t.is_constant(k).map_or(0, |k| k & 63);
                let (lo, hi) = if k == 0 { (lo.min(0), hi.max(-1)) } else { (lo >> k, hi >> k) };
                rule!(Span { lo: lo as u64, more: hi.wrapping_sub(lo) as u64 })
            }
            Node::Op(Op::Signed(n), [a, ..]) => {
                let half = 1u64 << (n - 1);
                let all = Span { lo: half.wrapping_neg(), more: low(n.into()) };
                let of = of(a);
                rule!(if of.within(all) { of } else { all })
            }
            Node::Op(Op::Div, [a, b, _]) => {
                let ((lo, hi), (from, to)) = (of(a).signed(), of(b).signed());
                match t.is_constant(b).map(|b| b as i64) {
                    Some(d) if d != 0 && d != -1 => {
                        let (x, y) = (lo / d, hi / d);
                        let (x, y) = (x.min(y), x.max(y));
                        rule!(Span { lo: x as u64, more: y.wrapping_sub(x) as u64 })
                    }
                    // Nothing divides by 0.
                    _ if lo >= 0 && from >= 0 => rule!(Span { lo: (lo / to.max(1)) as u64, more: (hi - lo / to.max(1)) as u64 }),
                    _ => ALL,
                }
            }
            Node::Op(Op::Choose, [q, a, b]) => {
                let (x, y) = (self.chosen(t, q, true, a, deep), self.chosen(t, q, false, b, deep));
                rule!(x.join(y))
            }
            Node::Op(Op::HighS, [a, b, _]) => {
                let ((a, b), (c, d)) = (of(a).signed(), of(b).signed());
                let all = [(a, c), (a, d), (b, c), (b, d)].map(|(x, y)| ((i128::from(x) * i128::from(y)) >> 64) as i64);
                let (lo, hi) = all.iter().fold((i64::MAX, i64::MIN), |(lo, hi), x| (lo.min(*x), hi.max(*x)));
                rule!(Span { lo: lo as u64, more: hi.wrapping_sub(lo) as u64 })
            }
            Node::Op(Op::Zeros, [a, ..]) => rule!(Span::up_to(if of(a).has(0) { 64 } else { 63 })),
            Node::Op(Op::Mul, [a, b, _]) => {
                let ((a, b), (c, d)) = (of(a).signed(), of(b).signed());
                let all = [(a, c), (a, d), (b, c), (b, d)].map(|(x, y)| i128::from(x) * i128::from(y));
                let (lo, hi) = all.iter().fold((i128::MAX, i128::MIN), |(lo, hi), x| (lo.min(*x), hi.max(*x)));
                if lo >= i64::MIN.into() && hi <= i64::MAX.into() {
                    rule!(Span { lo: lo as i64 as u64, more: (hi - lo) as u64 })
                } else {
                    ALL
                }
            }
            _ => ones,
        };
        s.meet(ones).unwrap_or(ones)
    }

    /// `x` where `q` is this.
    fn chosen(&self, t: &Terms, q: T, holds: bool, x: T, deep: u32) -> Span {
        let is = self.span_of(t, x, deep);
        let more = match t.node(q) {
            Node::In(y, lo, len) => {
                let (y, j) = t.split(y);
                let s = if holds { Span { lo, more: len - 1 } } else { Span { lo: lo.wrapping_add(len), more: len.wrapping_neg() - 1 } };
                let s = Span { lo: s.lo.wrapping_sub(j), more: s.more };
                let sum = t.sum_of(x);
                match sum.parts() {
                    _ if t.split(x).0 == y => rule!(Some(s.plus(Span::one(sum.k)))),
                    [(b, by)] if *b == y => rule!(Some(s.times(*by).plus(Span::one(sum.k)))),
                    _ => None,
                }
            }
            Node::Op(Op::Less, [a, b, _]) if x == a || x == b => {
                let ((lo, hi), by) = (self.span_of(t, if x == a { b } else { a }, deep).signed(), i128::from(holds));
                // The lower one of them is below the other one.
                if (x == a) == holds {
                    rule!(Span::signed_from(i64::MIN.into(), i128::from(hi) - by))
                } else {
                    rule!(Span::signed_from(i128::from(lo) + by, i64::MAX.into()))
                }
            }
            _ => None,
        };
        more.and_then(|m| m.meet(is)).unwrap_or(is)
    }

    /// Of a sum with the rest of a division in it.
    fn rest(&self, t: &Terms, x: T, deep: u32) -> Option<Span> {
        let s = t.sum_of(x);
        let signed = |y: T| self.span_of(t, y, deep).signed();
        // `times * (n - q * d)`, for a `q` that is `n / d`: `n`, the most that such a rest can be, `times`.
        let of = |q: T, by: u64| match t.node(q) {
            Node::Op(Op::Div, [n, d, _]) => {
                let d = t.is_constant(d)? as i64;
                let times = (by as i64).checked_div(d).filter(|k| *k != 0 && k.checked_mul(d) == Some(by as i64))?;
                rule!(Some((n, d.unsigned_abs() - 1, times.wrapping_neg() as u64)))
            }
            Node::Op(Op::Mul, [a, b, _]) if by == u64::MAX => [(a, b), (b, a)].into_iter().find_map(|(q, d)| match t.node(q) {
                Node::Op(Op::Div, [n, by, _]) if by == d => {
                    let (lo, hi) = signed(d);
                    rule!(Some((n, lo.unsigned_abs().max(hi.unsigned_abs()).max(1) - 1, 1)))
                }
                _ => None,
            }),
            _ => None,
        };
        s.parts().iter().find_map(|&(q, by)| {
            let (n, bound, times) = of(q, by)?;
            // The other parts are those of `n` as often, and no more. One that is there a multiple of 2^64 times is none.
            let of_n = t.sum_of(n);
            let there = of_n.parts().iter().filter(|(_, by)| by.wrapping_mul(times) != 0).count();
            if s.parts().len() != there + 1 || !of_n.parts().iter().all(|(p, by)| s.factor(*p) == by.wrapping_mul(times)) {
                return None;
            }
            let (lo, hi) = signed(n);
            let least = if lo >= 0 { 0 } else { bound.min(lo.unsigned_abs()) };
            let most = if hi < 0 { 0 } else { bound.min(hi as u64) };
            let rest = Span { lo: least.wrapping_neg(), more: least.checked_add(most)? };
            // `n` may have a constant of its own.
            Some(rest.times(times).plus(Span::one(s.k.wrapping_sub(of_n.k.wrapping_mul(times)))))
        })
    }

    /// Of a sum in which there are numbers to which something is added only if they are in some span, each of them some times:
    /// `s * (r + d * (r < 0))`, and others.
    fn mended(&self, t: &Terms, x: T, deep: u32) -> Option<Span> {
        let deep = deep.checked_sub(1)?;
        let s = t.sum_of(x);
        let mut left = s.parts().to_vec();
        let mut sum: Option<Span> = None;
        for &(q, by) in s.parts() {
            let Node::In(y, lo, len) = t.node(q) else { continue };
            if !left.contains(&(q, by)) {
                continue;
            }
            // What the question is about is there, too, all of it as often.
            let of_y = t.sum_of(y);
            let factor = |p: T| left.iter().find(|(x, _)| *x == p).map_or(0, |(_, by)| *by);
            let Some(times) = of_y.parts().first().and_then(|(p, by)| (factor(*p) as i64).checked_div(*by as i64)) else { continue };
            let times = times as u64;
            if times == 0 || !of_y.parts().iter().all(|(p, by)| factor(*p) == by.wrapping_mul(times)) {
                continue;
            }
            left.retain(|(x, _)| *x != q && of_y.parts().iter().all(|(p, _)| p != x));
            let is = self.span_of(t, y, deep);
            let (yes, no) = (Span { lo, more: len - 1 }, Span { lo: lo.wrapping_add(len), more: len.wrapping_neg() - 1 });
            let without = Span::one(of_y.k.wrapping_neg().wrapping_mul(times));
            let yes = is.meet(yes).map(|y| y.times(times).plus(without).plus(Span::one(by)));
            let no = is.meet(no).map(|n| n.times(times).plus(without));
            let both = match (yes, no) {
                (Some(yes), Some(no)) => rule!(yes.join(no)),
                (one, other) => rule!(one.or(other)?),
            };
            sum = Some(sum.map_or(both, |s| s.plus(both)));
        }
        let first = sum?.plus(Span::one(s.k));
        rule!(Some(left.iter().fold(first, |s, (p, by)| s.plus(self.span_of(t, *p, deep).times(*by)))))
    }

    /// Of `x - y`, which has the numbers that comparisons of both leave.
    fn difference(&self, t: &Terms, d: T, deep: u32) -> Option<Span> {
        let s = t.sum_of(d);
        let (x, y) = match s.parts() {
            [(x, 1), (y, u64::MAX)] | [(y, u64::MAX), (x, 1)] => (*x, *y),
            _ => return None,
        };
        let (most, least) = (self.over(t, (x, 0), (y, 0), CHAIN, deep), self.over(t, (y, 0), (x, 0), CHAIN, deep));
        // They are no further apart than where they lie. So one that is below the other one differs from it by 1 at least, whatever wraps.
        let far = |(_, hi): (i64, i64), (lo, _): (i64, i64)| i128::from(hi) - i128::from(lo);
        let (x, y) = (self.span_of(t, x, deep).signed(), self.span_of(t, y, deep).signed());
        let (most, least) = (most.map_or(far(x, y), |m| m.min(far(x, y))), -least.map_or(far(y, x), |l| l.min(far(y, x))));
        let more = u64::try_from(most - least).ok()?;
        rule!(Some(Span { lo: least as u64, more }.plus(Span::one(s.k))))
    }

    // -----------------------------------------------------------------------------------
    // Comparisons

    /// Whether `x + k` with a sign is `x` with one, and `k` more.
    fn no_wrap(&self, t: &Terms, x: T, k: u64, deep: u32) -> bool {
        if k == 0 || x == ZERO {
            return true;
        }
        let (lo, hi) = self.span_of(t, x, deep).signed();
        lo.checked_add(k as i64).is_some() && hi.checked_add(k as i64).is_some()
    }

    /// The most that `x + j` is over `y + k`, with a sign.
    fn over(&self, t: &Terms, (x, j): (T, u64), (y, k): (T, u64), far: u32, deep: u32) -> Option<i128> {
        let wide = |k: u64| i128::from(k as i64);
        let mut best = None;
        let mut better = |n: i128| best = Some(best.map_or(n, |b: i128| b.min(n)));
        if x == y {
            if j == k {
                better(0);
            } else if self.no_wrap(t, x, j, deep) && self.no_wrap(t, x, k, deep) {
                rule!(better(wide(j) - wide(k)));
            }
            return best;
        }
        let (Some(far), Some(deep), false) = (far.checked_sub(1), deep.checked_sub(1), t.is_tired()) else { return None };
        for f in self.at_most.get(&x).into_iter().flatten() {
            t.works(1);
            // `x + j` is this much over `x + f.j`.
            let first = if f.j == j {
                0
            } else if self.no_wrap(t, x, j, deep) && self.no_wrap(t, x, f.j, deep) {
                wide(j) - wide(f.j)
            } else {
                continue;
            };
            if let Some(n) = self.over(t, (f.y, f.k), (y, k), far, deep) {
                rule!(better(first + i128::from(f.c) + n));
            }
        }
        best
    }

    /// `x <= y + c` with a sign.
    fn is_at_most(&self, t: &Terms, x: T, y: T, c: i128) -> bool {
        let ((_, hi), (lo, _)) = (self.span(t, x).signed(), self.span(t, y).signed());
        if i128::from(hi) <= i128::from(lo) + c {
            return true;
        }
        rule!(self.over(t, t.split(x), t.split(y), CHAIN, DEEP).is_some_and(|n| n <= c))
    }

    /// What `question` is, which is 1 or 0.
    pub(crate) fn decide(&self, t: &Terms, question: T) -> Option<bool> {
        self.decide_at(t, question, DEEP)
    }

    fn decide_at(&self, t: &Terms, q: T, deep: u32) -> Option<bool> {
        if let Some(k) = t.is_constant(q) {
            return rule!(Some(k != 0));
        }
        if let Some(q) = not(t, q) {
            return rule!(self.decide_at(t, q, deep).map(|holds| !holds));
        }
        if let Some(holds) = self.truth.get(&q) {
            return rule!(Some(*holds));
        }
        let deep = deep.checked_sub(1).filter(|_| !t.is_tired())?;
        match t.node(q) {
            Node::In(x, lo, len) => {
                let (s, all) = (self.span(t, x), Span { lo, more: len - 1 });
                if s.within(all) {
                    return rule!(Some(true));
                }
                rule!(s.meet(all).is_none().then_some(false))
            }
            Node::Op(op @ (Op::Less | Op::Below), [a, b, _]) => {
                if op == Op::Below {
                    let ((lo, hi), (from, to)) = (self.span(t, a).unsigned(), self.span(t, b).unsigned());
                    if hi < from || lo >= to {
                        return rule!(Some(hi < from));
                    }
                    // Then the sign makes no difference.
                    let (a, b) = (self.span(t, a), self.span(t, b));
                    if !a.not_negative() || !b.not_negative() {
                        return None;
                    }
                }
                if self.is_at_most(t, a, b, -1) {
                    return rule!(Some(true));
                }
                rule!(self.is_at_most(t, b, a, 0).then_some(false))
            }
            Node::Op(Op::Fits(WholeK(op)), [a, b, _]) => {
                let ((a, b), (c, d)) = (self.span(t, a).signed(), self.span(t, b).signed());
                let all = [(a, c), (a, d), (b, c), (b, d)].map(|(x, y)| exact(op, x, y));
                let is = |x: i128| i64::try_from(x).is_ok();
                if all.iter().all(|x| is(*x)) {
                    return rule!(Some(true));
                }
                let (least, most) = (all.iter().min()?, all.iter().max()?);
                rule!((*least > i64::MAX.into() || *most < i64::MIN.into()).then_some(false))
            }
            Node::Op(Op::And, [a, b, _]) if t.ones(q) == 1 => match (self.decide_at(t, a, deep), self.decide_at(t, b, deep)) {
                (Some(false), _) | (_, Some(false)) => rule!(Some(false)),
                (Some(true), Some(true)) => rule!(Some(true)),
                _ => None,
            },
            Node::Op(Op::Or, [a, b, _]) if t.ones(q) == 1 => match (self.decide_at(t, a, deep), self.decide_at(t, b, deep)) {
                (Some(true), _) | (_, Some(true)) => rule!(Some(true)),
                (Some(false), Some(false)) => rule!(Some(false)),
                _ => None,
            },
            Node::Op(Op::Choose, [c, a, b]) if t.ones(q) == 1 => match self.decide_at(t, c, deep) {
                Some(true) => rule!(self.decide_at(t, a, deep)),
                Some(false) => rule!(self.decide_at(t, b, deep)),
                None => {
                    let a = self.decide_at(t, a, deep)?;
                    rule!((self.decide_at(t, b, deep)? == a).then_some(a))
                }
            },
            _ => None,
        }
    }

    /// From here on `question` is this. `false`: it is not, so that this place is never reached.
    #[must_use]
    pub(crate) fn assume(&mut self, t: &mut Terms, q: T, holds: bool) -> bool {
        if let Some(is) = self.decide(t, q) {
            return is == holds;
        }
        if let Some(q) = not(t, q) {
            return self.assume(t, q, !holds);
        }
        self.truth.insert(q, holds);
        self.log.push(Undo::Truth(q));
        match t.node(q) {
            Node::In(x, lo, len) => {
                let s = Span::of_question(lo, len, holds);
                if !self.is_in(t, x, s) {
                    return false;
                }
                // Two that are the same.
                if s.more == 0 {
                    let sum = t.sum_of(x);
                    if let [(a, 1), (b, u64::MAX)] | [(b, u64::MAX), (a, 1)] = sum.parts() {
                        let (a, b) = (*a, *b);
                        rule!();
                        self.set_at_most((a, 0), (b, s.lo), 0);
                        self.set_at_most((b, s.lo), (a, 0), 0);
                    }
                }
                true
            }
            Node::Op(Op::Less, [a, b, _]) => self.less(t, a, b, holds),
            Node::Op(Op::Below, [a, b, _]) => {
                let small = |s: Span| s.not_negative();
                let (x, y) = (self.span(t, a), self.span(t, b));
                // The greater one of them has no sign, so the other one has none either.
                if small(if holds { y } else { x }) {
                    let (_, most) = if holds { y } else { x }.unsigned();
                    let (less, most) = if holds { (a, most.saturating_sub(1)) } else { (b, most) };
                    let (base, k) = t.split(less);
                    if !self.is_in(t, base, Span { lo: k.wrapping_neg(), more: most }) {
                        return false;
                    }
                    return rule!(self.less(t, a, b, holds));
                }
                true
            }
            Node::Op(Op::Fits(WholeK(op)), [a, b, _]) if holds => {
                // Then it is on the side of `a` that the sign of `b` says.
                let sum = match op {
                    Whole::Add => t.add(a, b),
                    Whole::Sub => t.sub(a, b),
                    _ => return true,
                };
                let of = |x: T| {
                    let (lo, hi) = self.span(t, x).signed();
                    (i128::from(lo), i128::from(hi))
                };
                let ((a_lo, a_hi), (b_lo, b_hi)) = (of(a), of(b));
                let (lo, hi) = if op == Whole::Add { (a_lo + b_lo, a_hi + b_hi) } else { (a_lo - b_hi, a_hi - b_lo) };
                let (base, k) = t.split(sum);
                let Some(s) = Span::signed_from(lo, hi) else { return false };
                if !self.is_in(t, base, Span { lo: s.lo.wrapping_sub(k), more: s.more }) {
                    return false;
                }
                let mut above = |x: T, (lo, hi): (i128, i128), y: T| {
                    // `y` is `x` and at least `lo` more, or at most `hi`.
                    if let Ok(c) = i64::try_from(-lo) {
                        self.set_at_most(t.split(x), t.split(y), c);
                    }
                    if let Ok(c) = i64::try_from(hi) {
                        self.set_at_most(t.split(y), t.split(x), c);
                    }
                };
                if op == Whole::Add {
                    rule!();
                    above(a, (b_lo, b_hi), sum);
                    above(b, (a_lo, a_hi), sum);
                } else {
                    rule!(above(a, (-b_hi, -b_lo), sum));
                }
                true
            }
            Node::Op(Op::And, [a, b, _]) if holds && t.ones(a) | t.ones(b) == 1 => {
                rule!(self.assume(t, a, true) && self.assume(t, b, true))
            }
            Node::Op(Op::Or, [a, b, _]) if !holds && t.ones(a) | t.ones(b) == 1 => {
                rule!(self.assume(t, a, false) && self.assume(t, b, false))
            }
            // One side of it is not what it is.
            Node::Op(Op::Choose, [c, a, b]) if t.ones(q) == 1 => {
                let (first, second) = (self.decide(t, a), self.decide(t, b));
                if first == Some(!holds) {
                    rule!(self.assume(t, c, false) && self.assume(t, b, holds))
                } else if second == Some(!holds) {
                    rule!(self.assume(t, c, true) && self.assume(t, a, holds))
                } else {
                    true
                }
            }
            _ => true,
        }
    }

    /// `a < b` with a sign, or not.
    fn less(&mut self, t: &mut Terms, a: T, b: T, holds: bool) -> bool {
        // The first one is the lower one, by so much at least.
        let (a, b, by) = if holds { (a, b, 1) } else { (b, a, 0) };
        let ((lo, _), (_, hi)) = (self.span(t, a).signed(), self.span(t, b).signed());
        let (x, y) = (t.split(a), t.split(b));
        self.set_at_most(x, y, -by);
        let part = |s: Option<Span>, k: u64| s.map(|s| Span { lo: s.lo.wrapping_sub(k), more: s.more });
        let Some(first) = part(Span::signed_from(i64::MIN.into(), i128::from(hi) - i128::from(by)), x.1) else { return false };
        let Some(second) = part(Span::signed_from(i128::from(lo) + i128::from(by), i64::MAX.into()), y.1) else { return false };
        rule!(self.is_in(t, x.0, first) && self.is_in(t, y.0, second))
    }

    fn set_at_most(&mut self, (x, j): (T, u64), (y, k): (T, u64), c: i64) {
        self.at_most.entry(x).or_default().push(AtMost { j, y, k, c });
        self.log.push(Undo::AtMost(x));
    }

    /// `x`, which has no constant part, is one of these. `false`: it is not.
    pub(crate) fn is_in(&mut self, t: &mut Terms, x: T, s: Span) -> bool {
        // Of a sum the opposite is a term of its own.
        if matches!(t.node(x), Node::Plus(rest, ..) if rest != ZERO) {
            let y = t.scale(x, u64::MAX);
            if !self.is_in_one(t, y, s.times(u64::MAX)) {
                return false;
            }
        }
        self.is_in_one(t, x, s)
    }

    fn is_in_one(&mut self, t: &Terms, x: T, s: Span) -> bool {
        if let Some(k) = t.is_constant(x) {
            return rule!(s.has(k));
        }
        let old = self.inside.get(&x).copied();
        let Some(new) = self.span(t, x).meet(s) else { return false };
        if old != Some(new) && new.more != u64::MAX {
            self.inside.insert(x, new);
            self.log.push(Undo::Inside(x, old));
        }
        true
    }

    // -----------------------------------------------------------------------------------
    // Terms

    /// Whether `n` bytes at `a` and `m` at `b` have none in common, by what is known of how far they are from each other.
    pub(crate) fn apart(&self, t: &mut Terms, (a, n): (T, u8), (b, m): (T, u8)) -> bool {
        let d = t.sub(b, a);
        // All of it but a constant comes in steps of a power of two, as with the fields of records in an array.
        let sum = t.sum_of(d);
        let step = sum.parts().iter().fold(0, |all, (_, by)| all | by).trailing_zeros();
        if let Some(step) = 1u64.checked_shl(step).filter(|_| !sum.parts().is_empty()) {
            let from = sum.k & (step - 1);
            if from >= n.into() && from + u64::from(m) <= step {
                return rule!(true);
            }
        }
        let s = self.span(t, d);
        rule!(s.within(Span { lo: n.into(), more: 0u64.wrapping_sub(m.into()).wrapping_sub(n.into()) }))
    }

    /// `x`, or if it is a product that is a quotient of the numbers that are possible here, that one.
    pub(crate) fn quotient(&self, t: &mut Terms, x: T) -> T {
        let most = |t: &Terms, x: T| self.span(t, x).unsigned().1;
        match t.node(x) {
            Node::Op(Op::ShrU | Op::ShrS | Op::HighS, [q, k, _]) => {
                // `n / d / 2^k`
                if let (Node::Op(Op::Div, [n, d, _]), Some(k)) = (t.node(q), t.is_constant(k)) {
                    let d = t.is_constant(d).filter(|d| !matches!(t.node(x), Node::Op(Op::HighS, _)) && *d <= 1 << 31 && k < 32 && *d > 0);
                    if let Some(d) = d.filter(|_| self.span(t, n).not_negative()) {
                        let d = t.constant(d << k);
                        return rule!(t.div(n, d));
                    }
                }
                rule!(t.unsigned_quotient(x, &most).unwrap_or(x))
            }
            Node::Op(Op::Div, [a, b, _]) if self.span(t, a).not_negative() => match t.is_constant(b) {
                Some(d) if d.is_power_of_two() => rule!(t.shr_const(a, d.trailing_zeros())),
                Some(d) => rule!(t.shortened(a, d, &most).unwrap_or(x)),
                None => x,
            },
            // What is left of a division.
            Node::Plus(..) | Node::Off(..) => {
                // And its sign, which is none here.
                let sum = t.sum_of(x);
                let is_sign = |q: T| match t.node(q) {
                    Node::In(q, 0, HALF) => matches!(t.node(q), Node::Op(Op::Div | Op::ShrU, _)) && self.span(t, q).not_negative(),
                    _ => false,
                };
                if let Some((q, by)) = sum.parts().iter().copied().find(|(q, _)| is_sign(*q)) {
                    let rest = t.add_times(x, q, by.wrapping_neg());
                    let rest = t.plus(rest, by);
                    return rule!(self.quotient(t, rest));
                }
                let part = sum.parts().iter().find(|(p, _)| matches!(t.node(*p), Node::Op(Op::Div, _))).copied();
                match part {
                    Some((p, by)) => match self.quotient(t, p) {
                        q if q == p => x,
                        q => {
                            let rest = t.add_times(x, p, by.wrapping_neg());
                            rule!(t.add_times(rest, q, by))
                        }
                    },
                    None => x,
                }
            }
            _ => x,
        }
    }

    /// The lowest bits of a quotient `n / d`, where `m` has them, as a sum: `n / d - 2^k * (n / d / 2^k)`.
    fn lowest_bits(&self, t: &mut Terms, q: T, m: u64) -> Option<T> {
        let Node::Op(Op::Div, [n, d, _]) = t.node(q) else { return None };
        let d = t.is_constant(d).filter(|d| *d > 0 && *d <= 1 << 31 && m & m.wrapping_add(1) == 0 && m < 1 << 31)?;
        if !self.span(t, n).not_negative() {
            return None;
        }
        let d = t.constant(d * (m + 1));
        let q = self.quotient(t, q);
        let next = t.div(n, d);
        let next = self.quotient(t, next);
        rule!(Some(t.add_times(q, next, (m + 1).wrapping_neg())))
    }

    /// `x` in the form that it has with all that is known here.
    pub(crate) fn reduce(&self, t: &mut Terms, x: T, seen: &mut Map<T, T>) -> T {
        self.reduce_at(t, x, seen, 40)
    }

    /// How much that is.
    pub(crate) fn assumed(&self) -> usize {
        self.truth.len()
    }

    /// What was assumed last.
    pub(crate) fn last(&self, n: usize) -> Vec<(T, bool)> {
        let all = self.log.iter().rev().filter_map(|u| if let Undo::Truth(q) = u { Some(*q) } else { None });
        all.filter_map(|q| Some((q, *self.truth.get(&q)?))).take(n).collect()
    }

    /// Says once more what is assumed, with all that is known by now. `false`: this place is never reached.
    pub(crate) fn renew(&mut self, t: &mut Terms) -> bool {
        let all: Vec<T> = self.log.iter().filter_map(|u| if let Undo::Truth(q) = u { Some(*q) } else { None }).collect();
        // Which only knows that some memories have the same in them. With more a question may be its own answer.
        let names = Facts { memory: self.memory.clone(), ..Facts::default() };
        let mut seen = Map::default();
        for q in all {
            let Some(holds) = self.truth.get(&q).copied() else { continue };
            // What is known of a number has one piece. With less of it, this may cut off more.
            if let Node::In(x, lo, len) = t.node(q) {
                if !self.is_in(t, x, Span::of_question(lo, len, holds)) {
                    return false;
                }
            }
            if !names.memory.is_empty() {
                let new = names.reduce_at(t, q, &mut seen, 40);
                if new != q && !self.assume(t, new, holds) {
                    return false;
                }
            }
            // What is known of a word that it asks for may come from it, too.
            let own = words(t, q);
            let hidden: Vec<(T, Span)> = own.into_iter().filter_map(|x| Some((x, self.inside.remove(&x)?))).collect();
            let new = self.reduce_once(t, q, &mut Map::default(), 40, false);
            let some = !hidden.is_empty();
            self.inside.extend(hidden);
            if new != q && !self.assume(t, new, holds) {
                return false;
            }
            // Or from elsewhere, and then it makes another question of this one.
            if some {
                let other = self.reduce_once(t, q, &mut Map::default(), 40, false);
                if other != q && other != new && !self.assume(t, other, holds) {
                    return false;
                }
            }
        }
        true
    }

    fn reduce_at(&self, t: &mut Terms, x: T, seen: &mut Map<T, T>, deep: u32) -> T {
        if t.is_constant(x).is_some() || deep == 0 || t.is_tired() {
            return x;
        }
        if let Some(y) = seen.get(&x) {
            return *y;
        }
        let mut y = x;
        // Until it stays as it is.
        for _ in 0..4 {
            let new = self.reduce_once(t, y, seen, deep - 1, true);
            if new == y {
                break;
            }
            y = new;
        }
        seen.insert(x, y);
        y
    }

    fn reduce_once(&self, t: &mut Terms, x: T, seen: &mut Map<T, T>, deep: u32, whole: bool) -> T {
        let s = self.span(t, x);
        if whole && s.more == 0 {
            return rule!(t.constant(s.lo));
        }
        if whole && t.ones(x) == 1 {
            if let Some(holds) = self.decide(t, x) {
                return rule!(if holds { ONE } else { ZERO });
            }
        }
        let small = |s: Span| s.not_negative();
        match t.node(x) {
            Node::Const(_) | Node::Leaf(_) | Node::Store(..) => x,
            Node::Load(m, at, n) => {
                let at = self.reduce_at(t, at, seen, deep);
                let m = self.memory.get(&m).copied().unwrap_or(m);
                rule!(t.load(m, at, n, &|t, a, b| self.apart(t, a, b)))
            }
            Node::Off(b, k) => {
                let b = self.reduce_at(t, b, seen, deep);
                t.plus(b, k)
            }
            Node::Plus(..) => {
                let sum = t.sum_of(x);
                let mut new = t.constant(sum.k);
                for (p, by) in sum.parts() {
                    let p = self.reduce_at(t, *p, seen, deep);
                    new = t.add_times(new, p, *by);
                }
                new
            }
            Node::In(y, lo, len) => {
                // What is known of `y` may come from this very question.
                let y = if whole { self.reduce_at(t, y, seen, deep) } else { self.reduce_once(t, y, seen, deep, false) };
                t.inside(y, lo, len)
            }
            Node::Op(op, args) => {
                let mut args = args;
                for a in &mut args {
                    *a = self.reduce_at(t, *a, seen, deep);
                }
                let [a, b, c] = args;
                let constant = t.is_constant(b);
                match op {
                    Op::And => match constant {
                        Some(m) if m & m.wrapping_add(1) == 0 && self.span(t, a).within(Span::up_to(m)) => rule!(a),
                        Some(m) => match self.lowest_bits(t, a, m) {
                            Some(x) => x,
                            None => t.and_const(a, m),
                        },
                        None => t.and(a, b),
                    },
                    Op::ShrU | Op::ShrS | Op::HighS => {
                        let y = match op {
                            Op::HighS => t.high(a, b, true),
                            Op::ShrS if !small(self.span(t, a)) => t.shr_s(a, b),
                            _ => rule!(t.shr_u(a, b)),
                        };
                        let most = |t: &Terms, x: T| self.span(t, x).unsigned().1;
                        rule!(t.unsigned_quotient(y, &most).unwrap_or(y))
                    }
                    Op::Div => {
                        let (x, y) = (self.span(t, a), self.span(t, b));
                        match constant {
                            // All of it is below what divides it.
                            _ if small(x) && small(y) && self.is_at_most(t, a, b, -1) => rule!(ZERO),
                            _ => {
                                let y = t.div(a, b);
                                self.quotient(t, y)
                            }
                        }
                    }
                    Op::Signed(n) => {
                        let half = 1u64 << (n - 1);
                        if self.span(t, a).within(Span { lo: half.wrapping_neg(), more: low(n.into()) }) {
                            rule!(a)
                        } else {
                            t.signed(a, n.into())
                        }
                    }
                    Op::Less => {
                        let signed = !(small(self.span(t, a)) && small(self.span(t, b)));
                        rule!(t.less(a, b, signed))
                    }
                    Op::Below => t.less(a, b, false),
                    Op::Zeros => t.zeros(a, false),
                    // What it is for 0 does not matter.
                    Op::ZerosOr => rule!(t.zeros(a, self.span(t, a).has(0))),
                    Op::Choose => match self.decide(t, a) {
                        Some(true) => rule!(b),
                        Some(false) => rule!(c),
                        None => t.choose(a, b, c),
                    },
                    _ => t.again(op, args),
                }
            }
        }
    }
}

/// The words from the memory in a term, and what is made of the lower half of one.
fn words(t: &Terms, x: T) -> Vec<T> {
    let (mut all, mut stack) = (Vec::new(), vec![x]);
    for _ in 0..MOST_WORDS {
        let Some(x) = stack.pop() else { break };
        match t.node(x) {
            Node::Load(_, at, _) => {
                all.push(x);
                stack.push(at);
            }
            Node::Op(op, args) => {
                if matches!(op, Op::Signed(_)) {
                    all.push(x);
                }
                stack.extend(args.into_iter().filter(|a| *a != NONE && *a != ZERO));
            }
            Node::Off(y, _) | Node::In(y, ..) => stack.push(y),
            Node::Plus(rest, y, _) => stack.extend([rest, y]),
            Node::Const(_) | Node::Leaf(_) | Node::Store(..) => {}
        }
    }
    all.sort_unstable();
    all.dedup();
    all
}

fn exact(op: Whole, a: i64, b: i64) -> i128 {
    let (a, b) = (i128::from(a), i128::from(b));
    match op {
        Whole::Add => a + b,
        Whole::Sub => a - b,
        _ => a * b,
    }
}

/// `q`, if this is `1 - q`.
fn not(t: &Terms, x: T) -> Option<T> {
    match t.node(x) {
        Node::Off(rest, 1) => match t.node(rest) {
            Node::Plus(ZERO, q, u64::MAX) if t.ones(q) == 1 => Some(q),
            _ => None,
        },
        _ => None,
    }
}
