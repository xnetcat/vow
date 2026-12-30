//! The steps of a certificate, one after the other in the order of the table in the parent module.

use super::form::says;
use super::poly::Poly;
use super::{Form, Reader, Var};
use crate::numbers::Op;

pub(super) const GIVEN: u8 = 0;
pub(super) const AT_MOST: u8 = 1;
pub(super) const EQUAL: u8 = 2;
pub(super) const DIVIDES: u8 = 3;
pub(super) const TIMES: u8 = 4;
const PRODUCT: u8 = 5;
const SQUARE: u8 = 6;
const CORNERS: u8 = 7;
pub(super) const CUT: u8 = 8;
pub(super) const REFUTE: u8 = 9;
pub(super) const CLOSE: u8 = 10;
pub(super) const RANGE: u8 = 11;
pub(super) const WRAP: u8 = 12;
pub(super) const FLOOR: u8 = 13;
const NAME: u8 = 14;
const CHOICE: u8 = 15;
const EITHER: u8 = 16;
const DIVIDE: u8 = 17;
const SIGN: u8 = 18;
const BOUND: u8 = 19;
const LIMIT: u8 = 20;
const UNIQUE: u8 = 21;
const MASK: u8 = 22;
const MASKS: u8 = 23;
const BOTH: u8 = 24;
const APART: u8 = 25;
const FEWER: u8 = 26;
const WITHIN: u8 = 27;
const COVER: u8 = 28;
const TURN: u8 = 29;
const SHIFTED: u8 = 30;
const MOVED: u8 = 31;
pub(super) const SAME: u8 = 32;
const XORS: u8 = 33;
const DEFINE: u8 = 34;

/// Exponents of `DIVIDES` and of bounds, so that `2^k` is an `i128`.
const MOST_BITS: u32 = 100;

/// `p - k <= 0`
fn up_to(p: &Poly, k: i128) -> Option<Form> {
    Some(Form::AtMost(p.plus(&Poly::number(k), -1)?))
}

/// `k - p <= 0`
fn from(k: i128, p: &Poly) -> Option<Form> {
    Some(Form::AtMost(Poly::number(k).plus(p, -1)?))
}

/// `p - q = 0`
fn equal(p: &Poly, q: &Poly) -> Option<Form> {
    Some(Form::Equal(p.plus(q, -1)?))
}

/// `p <= q`
fn below(p: &Poly, q: &Poly) -> Option<Form> {
    Some(Form::AtMost(p.plus(q, -1)?))
}

/// The parts of a chain of exclusive ors in order, without those that are there twice, and its numbers as one.
fn left_over(parts: Vec<Poly>) -> (i128, Vec<Poly>) {
    let (mut number, mut left) = (0, Vec::<Poly>::new());
    for p in parts {
        if let Some(k) = p.as_number() {
            number ^= k;
        } else if let Some(i) = left.iter().position(|q| *q == p) {
            left.remove(i);
        } else {
            left.push(p);
        }
    }
    left.sort_unstable();
    (number, left)
}

impl Reader<'_> {
    /// Reads a step and adds what it says. Whether that is false, which ends a certificate.
    pub(super) fn step(&mut self, depth: u32) -> Option<bool> {
        let what = self.byte()?;
        let new = match what {
            GIVEN => {
                let i = self.size()?;
                let said = self.given_form(i)?;
                self.form(&said)?
            }
            AT_MOST | EQUAL | DIVIDES => self.sum(what)?,
            TIMES => {
                let f = self.fact()?.clone();
                let q = self.poly()?;
                match f {
                    Form::Equal(p) => Form::Equal(p.times(&q)?),
                    Form::Divides(k, p) => Form::Divides(k, p.times_around(&q)?.modulo(k)),
                    _ => return None,
                }
            }
            PRODUCT => Form::AtMost(self.at_most()?.times(&self.at_most()?)?.scaled(-1)?),
            SQUARE => {
                let p = self.poly()?;
                Form::AtMost(p.times(&p)?.scaled(-1)?)
            }
            CORNERS => {
                let (p, q) = (self.poly()?, self.poly()?);
                let (a, b, c, d) = (self.least(&p)?, self.most(&p)?, self.least(&q)?, self.most(&q)?);
                let ends = [a.checked_mul(c)?, a.checked_mul(d)?, b.checked_mul(c)?, b.checked_mul(d)?];
                let (low, high) = ends.into_iter().fold((ends[0], ends[0]), |(l, h), x| (l.min(x), h.max(x)));
                let both = p.times(&q)?;
                Form::All(vec![from(low, &both)?, up_to(&both, high)?])
            }
            CUT => {
                let p = self.poly()?;
                Form::Any(vec![up_to(&p, 0)?, from(1, &p)?])
            }
            REFUTE => return self.one_less(depth),
            CLOSE => {
                let Form::Divides(k, p) = self.fact()?.clone() else { return None };
                let most = (1i128 << k) - 1;
                let x = self.at_most()?.plus(&Poly::number(most), 1)?;
                if self.at_most()? != x.scaled(-1)?.plus(&Poly::number(most), -1)? || x.plus_around(&p, -1)?.modulo(k) != Poly::number(0) {
                    return None;
                }
                Form::Equal(x)
            }
            RANGE => {
                let (n, v) = self.var_at()?;
                let half = 1i128 << (self.bits - 1);
                let (low, high) = match self.vars.get(n)? {
                    Var::Unknown(_) | Var::Wrap(_) => (-half, half - 1),
                    Var::Flag(_) => (0, 1),
                    _ => return None,
                };
                Form::All(vec![from(low, &v)?, up_to(&v, high)?])
            }
            WRAP => {
                let (n, v) = self.var_at()?;
                let Var::Wrap(p) = self.vars.get(n)? else { return None };
                Form::Divides(self.bits, v.plus_around(p, -1)?.modulo(self.bits))
            }
            FLOOR => {
                let p = self.poly()?;
                let c = self.small().filter(|c| (1..=self.bits).contains(c))?;
                let whole = self.floor(&p, c)?.scaled(1 << c)?;
                Form::All(vec![below(&whole, &p)?, up_to(&p.plus(&whole, -1)?, (1 << c) - 1)?])
            }
            NAME => {
                let p = self.poly()?;
                let v = self.var(Var::Name(p.clone()))?;
                equal(&v, &p)?
            }
            CHOICE => {
                let (n, v) = self.var_at()?;
                let Var::If(c, a, b) = self.vars.get(n)?.clone() else { return None };
                let mut arms = Vec::new();
                for (value, arm) in [(true, a), (false, b)] {
                    let said = says(self.bits, &c, value)?;
                    arms.push(Form::All(vec![self.form(&said)?, equal(&v, &arm)?]));
                }
                Form::Any(arms)
            }
            EITHER => {
                let (n, v) = self.var_at()?;
                let Var::If(_, a, b) = self.vars.get(n)?.clone() else { return None };
                let sign = self.sign()?;
                let rest = self.at_most()?.plus(&a, -sign)?;
                if rest != self.at_most()?.plus(&b, -sign)? {
                    return None;
                }
                Form::AtMost(rest.plus(&v, sign)?)
            }
            DIVIDE..=UNIQUE => self.division(what)?,
            MASK..=MOVED => self.bits(what)?,
            SAME => self.same()?,
            DEFINE => return self.define(),
            XORS => {
                let ((a, one), (b, other)) = (self.xor(depth)?, self.xor(depth)?);
                if left_over(one) != left_over(other) {
                    return None;
                }
                equal(&a, &b)?
            }
            _ => return None,
        };
        self.add(new)
    }

    fn sign(&mut self) -> Option<i128> {
        match self.byte()? {
            0 => Some(1),
            1 => Some(-1),
            _ => None,
        }
    }

    /// A chain of exclusive ors: its value and its parts. A byte says whether it is one part or two chains.
    fn xor(&mut self, depth: u32) -> Option<(Poly, Vec<Poly>)> {
        if depth > super::MOST_DEEP {
            return None;
        }
        if self.byte()? == 0 {
            let p = self.poly()?;
            return Some((p.clone(), vec![p]));
        }
        let ((a, mut parts), (b, more)) = (self.xor(depth + 1)?, self.xor(depth + 1)?);
        let both = self.and(&a, &b)?;
        parts.extend(more);
        Some((a.plus(&b, 1)?.plus(&both, -2)?, parts))
    }

    fn sum(&mut self, what: u8) -> Option<Form> {
        let k = if what == DIVIDES { self.small().filter(|k| *k <= MOST_BITS)? } else { 0 };
        let mut total = Poly::number(0);
        for _ in 0..self.number()? {
            let f = self.fact()?.clone();
            let m = self.signed()?;
            let p = match (what, f) {
                (_, Form::Equal(p)) => p,
                (AT_MOST, Form::AtMost(p)) if m > 0 => p,
                (DIVIDES, Form::Divides(j, p)) if j >= k => p,
                _ => return None,
            };
            total = if what == DIVIDES { total.plus_around(&p, m)? } else { total.plus(&p, m)? };
        }
        Some(match what {
            DIVIDES => Form::Divides(k, total.modulo(k)),
            AT_MOST => {
                let less = i128::try_from(self.number()?).ok()?;
                let by = i128::try_from(self.number()?).ok().filter(|d| *d > 0)?;
                Form::AtMost(total.plus(&Poly::number(less), -1)?.divided_up(by)?)
            }
            _ => {
                let by = i128::try_from(self.number()?).ok().filter(|d| *d > 0)?;
                let part = total.divided_up(by)?;
                if part.scaled(by)? != total {
                    return None;
                }
                Form::Equal(part)
            }
        })
    }

    /// Names a value, which says nothing about it. The kinds are those of [`Var`] in order, with one for each shift. An `if` has the condition
    /// of another one.
    fn define(&mut self) -> Option<bool> {
        let kind = self.byte()?;
        let v = match kind {
            0 => Var::Unknown(self.small()?),
            1 => Var::Flag(self.small()?),
            2 => Var::Wrap(self.poly()?),
            3 => Var::Floor(self.poly()?, self.small().filter(|c| (1..=self.bits).contains(c))?),
            4 => Var::Name(self.poly()?),
            5 => Var::Quotient(self.poly()?, self.poly()?),
            6 => Var::Remainder(self.poly()?, self.poly()?),
            7 => Var::And(self.poly()?, self.poly()?),
            8 => Var::Shift(Op::Shl, self.poly()?, self.poly()?),
            9 => Var::Shift(Op::ShrU, self.poly()?, self.poly()?),
            10 => Var::Shift(Op::ShrS, self.poly()?, self.poly()?),
            11 => {
                let (like, _) = self.var_at()?;
                let Var::If(c, ..) = self.vars.get(like)?.clone() else { return None };
                Var::If(c, self.poly()?, self.poly()?)
            }
            _ => return None,
        };
        self.var(v)?;
        Some(false)
    }

    /// Takes one away from several of which one holds, with a certificate that it does not.
    fn one_less(&mut self, depth: u32) -> Option<bool> {
        let Form::Any(mut any) = self.fact()?.clone() else { return None };
        let i = self.size().filter(|i| *i < any.len())?;
        let (vars, facts) = (self.vars.len(), self.facts.len());
        if !self.add(any.remove(i))? {
            self.refute(depth + 1)?;
        }
        self.vars.truncate(vars);
        self.facts.truncate(facts);
        self.add(Form::Any(any))
    }

    /// The value of a variable is that of the same operation on operands that facts say are equal. For each operand such a fact or 0.
    fn same(&mut self) -> Option<Form> {
        let (n, v) = self.var_at()?;
        let mut of = self.vars.get(n)?.clone();
        let operands = match &mut of {
            Var::Unknown(_) | Var::Flag(_) => return None,
            Var::Wrap(a) | Var::Floor(a, _) | Var::Name(a) => vec![a],
            Var::Quotient(a, b) | Var::Remainder(a, b) | Var::And(a, b) | Var::Shift(_, a, b) | Var::If(_, a, b) => vec![a, b],
        };
        for a in operands {
            if self.bytes.first() == Some(&0) {
                self.byte()?;
            } else {
                *a = a.plus(&self.equal()?, -1)?;
            }
        }
        let w = match &of {
            Var::And(a, b) => self.and(a, b)?,
            _ => self.var(of)?,
        };
        equal(&v, &w)
    }

    /// Quotient `q` and remainder `r` of `a` by `b`, truncating toward 0, where `b` is a number other than 0 or at least 1. For them
    /// `a = b q + r`, `|r| < |b|`, `|r| <= |a|` and `|q| <= |a|`; `r` has the sign of `a`, and `q` that of `a` or, by a number below 0, the other one.
    ///
    /// - `DIVIDE`: `a = b q + r` and `|r| < |b|`.
    /// - `SIGN`: when `a >= 0`, or `a <= 0`: the signs of `q` and `r`, and that they are no farther from 0 than `a`.
    /// - `BOUND`: when `a <= h`, or `-a <= h`: the farthest that `q` can go. A larger divisor brings it closer to 0.
    /// - `LIMIT`: when `a <= h` or `-a <= h` with `h >= 0`: `r <= h`, or `-r <= h`.
    /// - `UNIQUE`: when `a = b x + y`, `x >= 0` and `0 <= y < b`: `q = x` and `r = y`.
    fn division(&mut self, what: u8) -> Option<Form> {
        let (a, b) = (self.poly()?, self.poly()?);
        let q = self.var(Var::Quotient(a.clone(), b.clone()))?;
        let r = self.var(Var::Remainder(a.clone(), b.clone()))?;
        if what == UNIQUE {
            let (x, y) = (self.poly()?, self.poly()?);
            let fits = self.least(&x)? >= 0 && self.least(&y)? >= 0 && self.least(&b.plus(&y, -1)?)? >= 1;
            return if fits && a == b.times(&x)?.plus(&y, 1)? { Some(Form::All(vec![equal(&q, &x)?, equal(&r, &y)?])) } else { None };
        }
        let (size, turned) = match b.as_number() {
            Some(d) => (Poly::number(d.checked_abs().filter(|d| *d > 0)?), if d < 0 { -1 } else { 1 }),
            None => (self.least(&b)? >= 1).then_some((b.clone(), 1))?,
        };
        if what == DIVIDE {
            let whole = b.times(&q)?.plus(&r, 1)?;
            let less = size.plus(&Poly::number(1), -1)?;
            return Some(Form::All(vec![equal(&a, &whole)?, below(&r, &less)?, below(&r.scaled(-1)?, &less)?]));
        }
        let s = self.sign()?;
        let (a, q, r) = (a.scaled(s)?, q.scaled(s * turned)?, r.scaled(s)?);
        if what == SIGN {
            let holds = self.least(&a)? >= 0;
            return if holds { Some(Form::All(vec![from(0, &r)?, below(&r, &a)?, from(0, &q)?, below(&q, &a)?])) } else { None };
        }
        let h = self.most(&a)?;
        match what {
            LIMIT if h >= 0 => up_to(&r, h),
            BOUND if h >= 0 => up_to(&q, h / Some(self.least(&size)?).filter(|l| *l >= 1)?),
            // Not above 0, and at least as far from it as the least dividend by the greatest divisor.
            BOUND => up_to(&q, h.checked_div(self.most(&size)?)?),
            _ => None,
        }
    }

    /// The bits that `a` and `b` both have, `both`, in two's complement without an end. `a | b` is `a + b - both` and `a ^ b` is `a + b - 2 both`.
    ///
    /// - `MASK m b`: a run of ones in `m` from bit `i` to below bit `j` takes `2^i (floor(b / 2^i) - 2^(j - i) floor(b / 2^j))` of `b`. For
    ///   `m < 0` it is `b` without what `-m - 1` takes.
    /// - `MASKS m v`: `m & (k & x) = (m & k) & x`.
    /// - `BOTH`: `a & a = a`.
    /// - `APART`: 0, when `2^k` divides `a` and `0 <= b < 2^k`.
    /// - `FEWER`: when `a >= 0`, it is at least 0 and at most `a`.
    /// - `WITHIN`: when both are in `-2^k .. 2^k`, so are `&`, `|` and `^` of them.
    /// - `COVER`: when both are in `0 .. 2^k`, so are `|` and `^` of them.
    /// - `TURN`: `a & b = b & a`.
    /// - `XORS`: two chains of `^` with the same parts are equal, in whatever order, where a part that is there twice does not count.
    /// - `SHIFTED`: a shift by a number is what [`Reader::exact`] says; for the one to the right that fills with zeros the first operand has to be of the width.
    /// - `MOVED`: `a >= 0` of the width, shifted to the right, is at least 0 and at most `a`.
    fn bits(&mut self, what: u8) -> Option<Form> {
        if matches!(what, SHIFTED | MOVED) {
            let (n, v) = self.var_at()?;
            let Var::Shift(op, a, k) = self.vars.get(n)?.clone() else { return None };
            let half = 1i128 << (self.bits - 1);
            if what == MOVED {
                let fits = op != Op::Shl && self.least(&a)? >= 0 && self.most(&a)? < half;
                return if fits { Some(Form::All(vec![from(0, &v)?, below(&v, &a)?])) } else { None };
            }
            k.as_number()?;
            if op == Op::ShrU && !(self.least(&a)? >= -half && self.most(&a)? < half) {
                return None;
            }
            let exact = self.exact(op, &a, &k)?;
            return equal(&v, &exact);
        }
        if what == MASKS {
            let m = self.signed()?;
            let (n, v) = self.var_at()?;
            let Var::And(k, x) = self.vars.get(n)?.clone() else { return None };
            let (once, twice) = (self.and(&Poly::number(m & k.as_number()?), &x)?, self.and(&Poly::number(m), &v)?);
            return equal(&twice, &once);
        }
        let (a, b) = (self.poly()?, self.poly()?);
        let both = self.and(&a, &b)?;
        match what {
            MASK => {
                let m = a.as_number()?;
                let mut left = if m < 0 { -(m + 1) } else { m }.cast_unsigned();
                let (mut taken, mut at) = (Poly::number(0), 0);
                while left != 0 {
                    let from = left.trailing_zeros();
                    let len = (left >> from).trailing_ones();
                    left = left >> from >> len;
                    let (i, j) = (at + from, at + from + len);
                    if j > MOST_BITS {
                        return None;
                    }
                    let (low, high) = (self.floor(&b, i)?, self.floor(&b, j)?);
                    taken = taken.plus(&low, 1 << i)?.plus(&high, -(1 << j))?;
                    at = j;
                }
                equal(&both, &if m < 0 { b.plus(&taken, -1)? } else { taken })
            }
            BOTH => {
                let same = a == b || self.equal()? == a.plus(&b, -1)?;
                if same {
                    equal(&both, &a)
                } else {
                    None
                }
            }
            APART => {
                let Form::Divides(k, p) = self.fact()?.clone() else { return None };
                let divides = a.plus_around(&p, -1)?.modulo(k) == Poly::number(0);
                let fits = divides && self.least(&b)? >= 0 && self.most(&b)? < 1 << k;
                if fits {
                    equal(&both, &Poly::number(0))
                } else {
                    None
                }
            }
            FEWER => {
                let positive = self.least(&a)? >= 0;
                if positive {
                    Some(Form::All(vec![from(0, &both)?, below(&both, &a)?]))
                } else {
                    None
                }
            }
            WITHIN | COVER => {
                let k = self.small().filter(|k| *k <= MOST_BITS)?;
                let low = if what == WITHIN { -(1i128 << k) } else { 0 };
                for p in [&a, &b] {
                    if self.least(p)? < low || self.most(p)? >= 1 << k {
                        return None;
                    }
                }
                let (either, one) = (a.plus(&b, 1)?.plus(&both, -1)?, a.plus(&b, 1)?.plus(&both, -2)?);
                let top = (1 << k) - 1;
                let each = if what == COVER { vec![either, one] } else { vec![both, either, one] };
                let each: Option<Vec<_>> = each.iter().flat_map(|p| [from(low, p), up_to(p, top)]).collect();
                Some(Form::All(each?))
            }
            TURN => {
                let turned = self.and(&b, &a)?;
                equal(&both, &turned)
            }
            _ => None,
        }
    }
}
