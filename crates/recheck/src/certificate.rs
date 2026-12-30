//! The reader of certificates: why a fact about numbers follows from others (LANGUAGE.md 8.1).
//!
//! The solver (`crates/arith`) finds a proof and writes down each step of it. What is here follows the steps, with numbers, sums and rules
//! of its own, and believes nothing else: a certificate that it does not follow to the end proves nothing. Nothing is searched for.
//!
//! # What it says
//!
//! Fix values for the unknowns, numbers of `bits` bits, for which all facts hold and the goal does not. The reader holds a list of
//! **facts** about them, over the whole numbers:
//!
//! - `P <= 0`, `P = 0`, and `2^k` divides `P`, for a polynomial `P` with whole coefficients,
//! - one of several such things holds, or several do.
//!
//! Each step adds what follows from the facts before it. A fact that is false, such as `1 <= 0`, says that there are no such values, so
//! the goal follows. The variables of the polynomials are the unknowns and names for values that are computed from others ([`Var`]).
//! Each is a function of the unknowns, whatever numbers they are, and two variables with the same definition are one.
//!
//! An operation of the language has the value `wrap(m)`: the number of `bits` bits that is congruent to `m`, where `m` is what the operation
//! gives over the whole numbers ([`Reader::exact`]).
//!
//! # The steps
//!
//! | Step | From | Follows |
//! |---|---|---|
//! | `GIVEN i` | | the goal does not hold (0), or fact `i` holds |
//! | `AT_MOST`, `EQUAL`, `DIVIDES k` | facts, each with a factor | their sum: `<= 0` with factors above 0 for each `<= 0`, `= 0`, or that `2^k` divides it. One that is `<= 0` may get smaller, and be divided by a common divisor of all but the constant, which is rounded up; the variables are whole numbers |
//! | `TIMES` | `P = 0`, or `2^k` divides `P` | the same of `P Q` |
//! | `PRODUCT` | `P <= 0`, `Q <= 0` | `-P Q <= 0` |
//! | `SQUARE` | | `-P P <= 0` |
//! | `CORNERS` | `a <= P <= b`, `c <= Q <= d` | `P Q` lies between the least and the greatest of `a c`, `a d`, `b c`, `b d` |
//! | `CUT` | | `P <= 0` or `1 - P <= 0` |
//! | `REFUTE` | one of several, and a certificate that refutes it | one of the others |
//! | `CLOSE` | `2^k` divides `P`, and `P < 2^k`, `-P < 2^k` | `P = 0` |
//! | `RANGE` | | a number of the width, or a truth value, is within its bounds |
//! | `WRAP` | | `2^bits` divides `wrap(P) - P` |
//! | `FLOOR` | | `0 <= P - 2^c floor(P / 2^c) <= 2^c - 1` |
//! | `NAME` | | `v = P`, for a new `v` |
//! | `CHOICE`, `EITHER` | | `if c { a } else { b }`: `c` and it is `a`, or not `c` and it is `b`; and what is at most 0 for `a` and for `b` is so for it |
//! | `DIVIDE` .. `UNIQUE` | | quotient and remainder, truncating toward 0: see [`Reader::division`] |
//! | `MASK` .. `COVER` | | the operations on bits: see [`Reader::bits`] |
//! | `SAME` | the operands are equal to others | so is the value |
//! | `DEFINE` | | nothing: a value gets a variable |
//!
//! Before the steps a certificate may say `CASE i`: one certificate for the case that the first condition of an `if` in fact `i` holds, and
//! one for the case that it does not. In each the `if`s on that condition are the arm that it takes. Or it says only `GOAL i`: fact `i` is the goal.
//!
//! Numbers here are `i128`, and each operation on them is tested. What does not fit is refused.

use crate::numbers::{Fact, Number, Op, Rel};

mod form;
pub(crate) mod plan;
mod poly;
mod rules;

use form::{first_condition, says, Said};
use poly::Poly;

/// Facts inside of each other, and certificates.
const MOST_DEEP: u32 = 200;
/// Variables and facts of one certificate.
const MOST: usize = 1 << 14;

const GOAL: u8 = 1;
const CASE: u8 = 2;
const STEPS: u8 = 3;

/// What a variable of the polynomials stands for.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Var {
    /// An unknown number of the width.
    Unknown(u32),
    /// An unknown truth value, 0 or 1.
    Flag(u32),
    /// The number of the width that is congruent to this modulo `2^bits`.
    Wrap(Poly),
    /// This divided by `2^c`, rounded down.
    Floor(Poly, u32),
    /// Another name.
    Name(Poly),
    /// The quotient, truncated toward 0, and the remainder that goes with it. By 0: something that the two numbers determine.
    Quotient(Poly, Poly),
    Remainder(Poly, Poly),
    /// The bits that both have, in two's complement without an end.
    And(Poly, Poly),
    /// The first shifted by the second modulo `bits`, as the operation of the language does it.
    Shift(Op, Poly, Poly),
    /// The first if the fact holds, else the second.
    If(Fact, Poly, Poly),
}

/// What holds for the values that are to be refuted.
#[derive(Clone, Debug)]
enum Form {
    AtMost(Poly),
    Equal(Poly),
    /// `2^k` divides it. The coefficients count modulo `2^k`.
    Divides(u32, Poly),
    All(Vec<Form>),
    Any(Vec<Form>),
}

#[derive(Clone)]
struct Reader<'a> {
    bits: u32,
    bytes: &'a [u8],
    /// That the goal does not hold, and the facts.
    given: Vec<&'a Fact>,
    /// The conditions that a `CASE` decided, the first one first.
    decided: Vec<(Fact, bool)>,
    vars: Vec<Var>,
    facts: Vec<Form>,
    /// The places of the facts that it named.
    used: Vec<usize>,
}

/// Whether `certificate` shows that `goal` holds for all numbers of `bits` bits for which `facts` do.
pub fn proves(bits: u32, facts: &[Fact], goal: &Fact, certificate: &[u8]) -> bool {
    proves_from(bits, facts, goal, certificate).is_some()
}

/// [`proves`], with the places of the facts that the certificate names.
pub(crate) fn proves_from(bits: u32, facts: &[Fact], goal: &Fact, certificate: &[u8]) -> Option<Vec<usize>> {
    if !(2..=64).contains(&bits) {
        return None;
    }
    let given = [goal].into_iter().chain(facts).collect();
    let mut r = Reader { bits, bytes: certificate, given, decided: Vec::new(), vars: Vec::new(), facts: Vec::new(), used: Vec::new() };
    r.whole(0).filter(|()| r.bytes.is_empty())?;
    r.used.sort_unstable();
    r.used.dedup();
    Some(r.used)
}

impl Reader<'_> {
    // ----- bytes -----

    fn byte(&mut self) -> Option<u8> {
        let (b, rest) = self.bytes.split_first()?;
        self.bytes = rest;
        Some(*b)
    }

    /// A number of any length: seven bits in each byte, the lowest first, and one that says whether there are more.
    fn number(&mut self) -> Option<u128> {
        let (mut n, mut at) = (0u128, 0u32);
        loop {
            let b = self.byte()?;
            let part = u128::from(b & 127);
            let moved = part.checked_shl(at)?;
            if moved >> at != part {
                return None;
            }
            n |= moved;
            if b < 128 {
                return Some(n);
            }
            at += 7;
        }
    }

    fn small(&mut self) -> Option<u32> {
        u32::try_from(self.number()?).ok()
    }

    fn size(&mut self) -> Option<usize> {
        self.small().map(|n| n as usize)
    }

    /// The lowest bit says whether it is below 0.
    fn signed(&mut self) -> Option<i128> {
        let n = self.number()?;
        let half = i128::try_from(n >> 1).ok()?;
        if n & 1 == 0 {
            Some(half)
        } else {
            half.checked_neg()?.checked_sub(1)
        }
    }

    /// The number of terms, and for each its coefficient, the number of its variables and these.
    fn poly(&mut self) -> Option<Poly> {
        let mut p = Poly::number(0);
        for _ in 0..self.number()? {
            let c = self.signed()?;
            let mut term = Poly::number(c);
            for _ in 0..self.number()? {
                term = term.times(&self.var_at()?.1)?;
            }
            p = p.plus(&term, 1)?;
        }
        Some(p)
    }

    /// A variable by its number.
    fn var_at(&mut self) -> Option<(usize, Poly)> {
        let v = self.size()?;
        self.vars.get(v)?;
        Some((v, Poly::var(v)?))
    }

    /// A fact, counted from the last one, which is 1.
    fn fact(&mut self) -> Option<&Form> {
        let back = self.size()?;
        self.facts.get(self.facts.len().checked_sub(back)?)
    }

    fn at_most(&mut self) -> Option<Poly> {
        match self.fact()? {
            Form::AtMost(p) => Some(p.clone()),
            _ => None,
        }
    }

    fn equal(&mut self) -> Option<Poly> {
        match self.fact()? {
            Form::Equal(p) => Some(p.clone()),
            _ => None,
        }
    }

    /// The least value of `p` that a fact says, or `p` itself when it is a number and no fact is named (0).
    fn least(&mut self, p: &Poly) -> Option<i128> {
        if self.bytes.first() == Some(&0) {
            self.byte()?;
            return p.as_number();
        }
        // k - p <= 0
        self.at_most()?.plus(p, 1)?.as_number()
    }

    /// The greatest one.
    fn most(&mut self, p: &Poly) -> Option<i128> {
        self.least(&p.scaled(-1)?)?.checked_neg()
    }

    // ----- what it knows -----

    /// The variable with this definition.
    fn var(&mut self, v: Var) -> Option<Poly> {
        let n = match self.vars.iter().position(|w| *w == v) {
            Some(n) => n,
            None => {
                if self.vars.len() >= MOST {
                    return None;
                }
                self.vars.push(v);
                self.vars.len() - 1
            }
        };
        Poly::var(n)
    }

    /// Adds what holds. Whether it is false.
    fn add(&mut self, f: Form) -> Option<bool> {
        let wrong = match &f {
            Form::AtMost(p) => p.as_number().is_some_and(|k| k > 0),
            Form::Equal(p) | Form::Divides(_, p) => p.as_number().is_some_and(|k| k != 0),
            Form::All(_) | Form::Any(_) => false,
        };
        match f {
            Form::All(all) => {
                for f in all {
                    if self.add(f)? {
                        return Some(true);
                    }
                }
                Some(false)
            }
            Form::Any(mut any) if any.len() < 2 => match any.pop() {
                Some(f) => self.add(f),
                None => Some(true),
            },
            f => {
                if self.facts.len() >= MOST {
                    return None;
                }
                self.facts.push(f);
                Some(wrong)
            }
        }
    }

    // ----- certificates -----

    fn whole(&mut self, depth: u32) -> Option<()> {
        if depth > MOST_DEEP {
            return None;
        }
        match self.byte()? {
            GOAL => {
                let i = self.size()?;
                self.used.push(i.checked_sub(1)?);
                (self.given.get(i) == self.given.first()).then_some(())
            }
            CASE => {
                let i = self.size()?;
                let c = first_condition(&self.given_form(i)?)?.clone();
                for value in [true, false] {
                    self.decided.push((c.clone(), value));
                    self.whole(depth + 1)?;
                    self.decided.pop();
                }
                Some(())
            }
            STEPS => {
                self.vars.clear();
                self.facts.clear();
                self.refute(depth + 1)
            }
            _ => None,
        }
    }

    /// Follows steps until one gives a fact that is false.
    fn refute(&mut self, depth: u32) -> Option<()> {
        if depth > MOST_DEEP {
            return None;
        }
        while !self.step(depth)? {}
        Some(())
    }

    /// What fact `i` says in this case: the goal, that it does not hold, for 0, and behind the facts the conditions that were decided.
    fn given_form(&mut self, i: usize) -> Option<Said> {
        let (mut said, after) = match self.given.get(i) {
            Some(f) => {
                self.used.extend(i.checked_sub(1));
                (says(self.bits, f, i > 0)?, 0)
            }
            None => {
                let n = i.checked_sub(self.given.len())?;
                let (c, value) = self.decided.get(n)?;
                (says(self.bits, c, *value)?, n + 1)
            }
        };
        for (c, value) in self.decided.iter().skip(after) {
            said = said.when(self.bits, c, *value)?;
        }
        Some(said)
    }

    /// `said` over the whole numbers.
    fn form(&mut self, said: &Said) -> Option<Form> {
        Some(match said {
            Said::Fact(f) => self.relation(f)?,
            Said::All(all) => Form::All(all.iter().map(|s| self.form(s)).collect::<Option<_>>()?),
            Said::Any(any) => Form::Any(any.iter().map(|s| self.form(s)).collect::<Option<_>>()?),
        })
    }

    fn relation(&mut self, f: &Fact) -> Option<Form> {
        let (a, b) = (self.value(&f.lhs)?, self.value(&f.rhs)?);
        let d = a.plus(&b, -1)?;
        // P + k <= 0
        let below = |p: &Poly, k: i128| Some(Form::AtMost(p.plus(&Poly::number(1), k)?));
        Some(match (f.rel, f.holds) {
            (Rel::Eq, true) => Form::Equal(d),
            (Rel::Eq, false) => Form::Any(vec![below(&d, 1)?, below(&d.scaled(-1)?, 1)?]),
            (Rel::Le, true) => below(&d, 0)?,
            (Rel::Lt, true) => below(&d, 1)?,
            (Rel::Le, false) => below(&d.scaled(-1)?, 1)?,
            (Rel::Lt, false) => below(&d.scaled(-1)?, 0)?,
            (Rel::Fits(op), holds) => {
                let exact = self.exact(op, &a, &b)?;
                let minus = exact.scaled(-1)?;
                let half = 1i128 << (self.bits - 1);
                if holds {
                    Form::All(vec![below(&exact, 1 - half)?, below(&minus, -half)?])
                } else {
                    Form::Any(vec![below(&minus, half)?, below(&exact, half + 1)?])
                }
            }
        })
    }

    /// The value of `n`. The depth of `n` was looked at when it became a [`Said`].
    fn value(&mut self, n: &Number) -> Option<Poly> {
        match n {
            Number::Const(c) => Some(Poly::number(i128::from(form::wrapped(*c, self.bits)))),
            Number::Unknown(a) => self.var(Var::Unknown(*a)),
            Number::Flag(a) => self.var(Var::Flag(*a)),
            Number::Op(op, a, b) => {
                let (a, b) = (self.value(a)?, self.value(b)?);
                let exact = self.exact(*op, &a, &b)?;
                self.var(Var::Wrap(exact))
            }
            Number::If(c, a, b) => {
                let (a, b) = (self.value(a)?, self.value(b)?);
                self.var(Var::If((**c).clone(), a, b))
            }
        }
    }

    /// What `op` gives for `a` and `b` over the whole numbers. The operation of the language gives the number of the width that is
    /// congruent to it. For numbers of the width: `a | b = a + b - (a & b)` and `a ^ b = a + b - 2 (a & b)`, bit by bit; a shift to the
    /// right rounds down, and the one that fills with zeros gives `2^(bits - c)` more for a number below 0, where `floor(a / 2^(bits - 1))` is -1.
    fn exact(&mut self, op: Op, a: &Poly, b: &Poly) -> Option<Poly> {
        match op {
            Op::Add => a.plus(b, 1),
            Op::Sub => a.plus(b, -1),
            Op::Mul => a.times(b),
            Op::Div => self.var(Var::Quotient(a.clone(), b.clone())),
            Op::Rem => self.var(Var::Remainder(a.clone(), b.clone())),
            Op::And => self.and(a, b),
            Op::Or | Op::Xor => {
                let both = self.and(a, b)?;
                a.plus(b, 1)?.plus(&both, if op == Op::Or { -1 } else { -2 })
            }
            Op::Shl | Op::ShrS | Op::ShrU => {
                let Some(k) = b.as_number() else { return self.var(Var::Shift(op, a.clone(), b.clone())) };
                let c = u32::try_from(k.rem_euclid(i128::from(self.bits))).ok()?;
                match op {
                    Op::Shl => a.scaled(1 << c),
                    Op::ShrU if c > 0 => {
                        let sign = self.floor(a, self.bits - 1)?;
                        self.floor(a, c)?.plus(&sign, -(1 << (self.bits - c)))
                    }
                    _ => self.floor(a, c),
                }
            }
        }
    }

    fn floor(&mut self, p: &Poly, c: u32) -> Option<Poly> {
        if c == 0 {
            return Some(p.clone());
        }
        self.var(Var::Floor(p.clone(), c))
    }

    fn and(&mut self, a: &Poly, b: &Poly) -> Option<Poly> {
        match (a.as_number(), b.as_number()) {
            (Some(x), Some(y)) => Some(Poly::number(x & y)),
            _ => self.var(Var::And(a.clone(), b.clone())),
        }
    }
}

#[cfg(test)]
mod tests;
