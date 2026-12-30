//! What a fact says when an `if` stands in it.
//!
//! `(if a { b } else { 0 }) == 1` says `a` and `b`. So a comparison with an `if` on one side is written as its two cases when one of them
//! is decided, or when both sides are truth values. Any other `if` stays a number.

use crate::numbers::{Fact, Number, Op, Rel};

/// Facts, and what is said with "and" and "or". `All` of nothing is true, and `Any` of nothing false.
#[derive(Clone, PartialEq)]
pub(super) enum Said {
    Fact(Fact),
    All(Vec<Said>),
    Any(Vec<Said>),
}

/// Levels of a fact or a number, and facts that one becomes.
const MOST_DEEP: u32 = 110;
const MOST_FACTS: u32 = 4096;

const TRUE: Said = Said::All(Vec::new());
const FALSE: Said = Said::Any(Vec::new());

/// `x` as a number of `bits` bits.
pub(super) fn wrapped(x: i64, bits: u32) -> i64 {
    let unused = 64 - bits;
    x << unused >> unused
}

/// `f`, or that it does not hold. `None` if that is too large.
pub(super) fn says(bits: u32, f: &Fact, holds: bool) -> Option<Said> {
    fits(&f.lhs, 0)?;
    fits(&f.rhs, 0)?;
    Writer { bits, left: MOST_FACTS }.fact(f, holds, 0)
}

/// Whether `n` has few enough levels. What reads it goes down as deep.
fn fits(n: &Number, depth: u32) -> Option<()> {
    let deeper = Some(depth + 1).filter(|d| *d < MOST_DEEP)?;
    match n {
        Number::Const(_) | Number::Unknown(_) | Number::Flag(_) => Some(()),
        Number::Op(_, a, b) => fits(a, deeper).and_then(|()| fits(b, deeper)),
        Number::If(c, a, b) => [&c.lhs, &c.rhs, a, b].into_iter().try_for_each(|n| fits(n, deeper)),
    }
}

struct Writer {
    bits: u32,
    left: u32,
}

impl Writer {
    fn fact(&mut self, f: &Fact, holds: bool, depth: u32) -> Option<Said> {
        self.relation(f.rel, &f.lhs, &f.rhs, f.holds == holds, depth)
    }

    fn relation(&mut self, rel: Rel, lhs: &Number, rhs: &Number, holds: bool, depth: u32) -> Option<Said> {
        self.left = self.left.checked_sub(1)?;
        let deeper = Some(depth + 1).filter(|d| *d < MOST_DEEP)?;
        let same = || Said::Fact(Fact { rel, lhs: lhs.clone(), rhs: rhs.clone(), holds });
        if let (Number::Const(a), Number::Const(b)) = (lhs, rhs) {
            let (a, b) = (wrapped(*a, self.bits), wrapped(*b, self.bits));
            let is = match rel {
                Rel::Eq => a == b,
                Rel::Lt => a < b,
                Rel::Le => a <= b,
                Rel::Fits(op) => {
                    let (a, b, half) = (i128::from(a), i128::from(b), 1i128 << (self.bits - 1));
                    let exact = match op {
                        Op::Add => a + b,
                        Op::Sub => a - b,
                        Op::Mul => a * b,
                        _ => return None,
                    };
                    -half <= exact && exact < half
                }
            };
            return Some(if is == holds { TRUE } else { FALSE });
        }
        let before = self.left;
        let (c, x, y) = match (lhs, rhs) {
            (Number::If(c, x, y), _) => (c, self.relation(rel, x, rhs, holds, deeper)?, self.relation(rel, y, rhs, holds, deeper)?),
            (_, Number::If(c, x, y)) => (c, self.relation(rel, lhs, x, holds, deeper)?, self.relation(rel, lhs, y, holds, deeper)?),
            _ => return Some(same()),
        };
        let decided = |s: &Said| *s == TRUE || *s == FALSE;
        if !decided(&x) && !decided(&y) && !(is_truth(lhs) && is_truth(rhs)) {
            self.left = before;
            return Some(same());
        }
        // c and x, or not c and y. A case that is true says only what its condition is, and then the other one does not need to.
        if x == TRUE && y == TRUE {
            return Some(TRUE);
        }
        // Each only where it is needed: a condition has conditions in it, and both of each would be twice as many with every level.
        let mut when = |value| self.fact(c, value, deeper);
        Some(if y == FALSE {
            all(vec![when(true)?, x])
        } else if x == FALSE {
            all(vec![when(false)?, y])
        } else if x == TRUE {
            any(vec![y, when(true)?])
        } else if y == TRUE {
            any(vec![x, when(false)?])
        } else {
            any(vec![all(vec![when(true)?, x]), all(vec![when(false)?, y])])
        })
    }
}

/// All of `parts`, without an `All` in an `All`, and without what is true.
fn all(parts: Vec<Said>) -> Said {
    let mut out = Vec::new();
    for p in parts {
        match p {
            Said::All(ps) => out.extend(ps),
            Said::Any(ps) if ps.is_empty() => return FALSE,
            p => out.push(p),
        }
    }
    if out.len() == 1 {
        out.remove(0)
    } else {
        Said::All(out)
    }
}

/// The same for one of `parts`.
fn any(parts: Vec<Said>) -> Said {
    let mut out = Vec::new();
    for p in parts {
        match p {
            Said::Any(ps) => out.extend(ps),
            Said::All(ps) if ps.is_empty() => return TRUE,
            p => out.push(p),
        }
    }
    if out.len() == 1 {
        out.remove(0)
    } else {
        Said::Any(out)
    }
}

fn is_truth(n: &Number) -> bool {
    match n {
        Number::Const(_) | Number::Flag(_) => true,
        Number::If(_, a, b) => is_truth(a) && is_truth(b),
        _ => false,
    }
}

/// The first condition of an `if` in `s` that has no `if` in it.
pub(super) fn first_condition(s: &Said) -> Option<&Fact> {
    fn within(n: &Number) -> Option<&Fact> {
        match n {
            Number::Const(_) | Number::Unknown(_) | Number::Flag(_) => None,
            Number::Op(_, a, b) => within(a).or_else(|| within(b)),
            Number::If(c, ..) => Some(within(&c.lhs).or_else(|| within(&c.rhs)).unwrap_or(c)),
        }
    }
    match s {
        Said::Fact(f) => within(&f.lhs).or_else(|| within(&f.rhs)),
        Said::All(ps) | Said::Any(ps) => ps.iter().find_map(first_condition),
    }
}

/// `n` when `c` is `value`: each `if` on `c`, or on that it does not hold, is one of its arms.
pub(super) fn decide(n: &Number, c: &Fact, value: bool) -> Number {
    match n {
        Number::Const(_) | Number::Unknown(_) | Number::Flag(_) => n.clone(),
        Number::Op(op, a, b) => Number::Op(*op, Box::new(decide(a, c, value)), Box::new(decide(b, c, value))),
        Number::If(f, a, b) if f.rel == c.rel && f.lhs == c.lhs && f.rhs == c.rhs => {
            decide(if (f.holds == c.holds) == value { a } else { b }, c, value)
        }
        Number::If(f, a, b) => {
            let f = Fact { rel: f.rel, lhs: decide(&f.lhs, c, value), rhs: decide(&f.rhs, c, value), holds: f.holds };
            Number::If(Box::new(f), Box::new(decide(a, c, value)), Box::new(decide(b, c, value)))
        }
    }
}

impl Said {
    /// What is left of it when `c` is `value`.
    pub fn when(&self, bits: u32, c: &Fact, value: bool) -> Option<Said> {
        let each = |ps: &[Said]| ps.iter().map(|p| p.when(bits, c, value)).collect::<Option<Vec<_>>>();
        Some(match self {
            Said::Fact(f) if first_condition(self).is_none() => Said::Fact(f.clone()),
            Said::Fact(f) => {
                let f = Fact { rel: f.rel, lhs: decide(&f.lhs, c, value), rhs: decide(&f.rhs, c, value), holds: f.holds };
                says(bits, &f, true)?
            }
            Said::All(ps) => all(each(ps)?),
            Said::Any(ps) => any(each(ps)?),
        })
    }
}
