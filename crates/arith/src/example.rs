//! Numbers for which the hypotheses hold and the goal does not. When there are such numbers there is no proof, and the solver need not look
//! for one: more than a third of what the checkers ask is not provable, as one of several ways that they try.
//!
//! Nothing here can make the solver say yes. Finding no numbers says nothing.
//!
//! All unknowns start with the same number. Then each fact that is not as it should be is made so by changing one unknown in it, which may
//! spoil another one, and so on for a few rounds.

use crate::{Exact, Expr, Fact, Rel};

/// The numbers that all unknowns start with, one attempt after the other.
const STARTS: [i64; 2] = [0, 1];
const ROUNDS: usize = 4;
/// The nodes of terms that one attempt computes.
const MOST_WORK: u32 = 4_000;
/// Unknowns with a larger number than this are not tried.
const MOST_UNKNOWNS: u32 = 256;

/// Numbers of 64 bits for which `hyps` hold and `goal` does not: those of the unknowns and those of the truth values. One that is not
/// among them, because no fact asked for it, is the last number, the one that all started with.
pub(crate) fn found(hyps: &[Fact], goal: &Fact) -> Option<(Vec<i64>, Vec<i64>, i64)> {
    STARTS.into_iter().find_map(|start| {
        let mut n = Numbers { atoms: Vec::new(), flags: Vec::new(), start, right_first: true, left: MOST_WORK };
        let found = (0..ROUNDS).any(|_| {
            let mut all = true;
            for (fact, holds) in [(goal, false)].into_iter().chain(hyps.iter().map(|h| (h, true))) {
                all &= n.make(fact, holds) == Some(false);
            }
            n.right_first = !n.right_first;
            // All were right as they stood, so none was changed.
            all
        });
        found.then_some((n.atoms, n.flags, start))
    })
}

struct Numbers {
    atoms: Vec<i64>,
    flags: Vec<i64>,
    start: i64,
    /// Which side of a comparison is changed if both can be.
    right_first: bool,
    left: u32,
}

impl Numbers {
    /// The value as the program computes it. `None` for a division by 0, which the program never does, and when it is too much work.
    fn value(&mut self, e: &Expr) -> Option<i64> {
        self.left = self.left.checked_sub(1)?;
        let (a, b) = match e {
            Expr::Const(c) => return Some(*c),
            Expr::Atom(a) => return place(*a).map(|a| self.atoms.get(a).copied().unwrap_or(self.start)),
            Expr::Flag(a) => return place(*a).map(|a| self.flags.get(a).copied().unwrap_or(self.start)),
            Expr::If(c, a, b) => return if self.holds(c)? { self.value(a) } else { self.value(b) },
            Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b) | Expr::Rem(a, b) => (a, b),
            Expr::And(a, b) | Expr::Or(a, b) | Expr::Xor(a, b) | Expr::Shl(a, b) | Expr::ShrU(a, b) | Expr::ShrS(a, b) => (a, b),
        };
        let (x, y) = (self.value(a)?, self.value(b)?);
        // The number of places, modulo 64.
        let places = || u32::try_from(y & 63).ok();
        Some(match e {
            Expr::Add(..) => x.wrapping_add(y),
            Expr::Sub(..) => x.wrapping_sub(y),
            Expr::Mul(..) => x.wrapping_mul(y),
            // The smallest number by -1 is itself, with the rest 0.
            Expr::Div(..) if y != 0 => x.checked_div(y).unwrap_or(x),
            Expr::Rem(..) if y != 0 => x.checked_rem(y).unwrap_or(0),
            Expr::And(..) => x & y,
            Expr::Or(..) => x | y,
            Expr::Xor(..) => x ^ y,
            Expr::Shl(..) => x.wrapping_shl(places()?),
            Expr::ShrU(..) => x.cast_unsigned().wrapping_shr(places()?).cast_signed(),
            Expr::ShrS(..) => x.wrapping_shr(places()?),
            _ => return None,
        })
    }

    fn holds(&mut self, f: &Fact) -> Option<bool> {
        Some(is(f.rel, self.value(&f.lhs)?, self.value(&f.rhs)?) == f.holds)
    }

    /// Changes something so that `f` holds, or does not, unless that is so. Whether it changed something; the fact may still not be as it
    /// should. `None` when its sides have no value, or nothing in it can be changed.
    fn make(&mut self, f: &Fact, holds: bool) -> Option<bool> {
        let (x, y) = (self.value(&f.lhs)?, self.value(&f.rhs)?);
        if (is(f.rel, x, y) == f.holds) == holds {
            return Some(false);
        }
        // What the left side should be for this right side, and the other way round.
        let (left, right) = match (f.rel, f.holds == holds) {
            (Rel::Eq, true) => (y, x),
            (Rel::Eq, false) => (y.wrapping_add(1), x.wrapping_add(1)),
            (Rel::Lt, true) => (y.saturating_sub(1), x.saturating_add(1)),
            (Rel::Le, true) | (Rel::Lt, false) => (y, x),
            (Rel::Le, false) => (y.saturating_add(1), x.saturating_sub(1)),
            (Rel::Fits(_), true) => (0, 0),
            (Rel::Fits(op), false) => return self.too_large(f, op, y).then_some(true),
        };
        let mut sides = [(&f.lhs, left), (&f.rhs, right)];
        if self.right_first {
            sides.reverse();
        }
        sides.into_iter().any(|(e, to)| self.set(e, to)).then_some(true)
    }

    /// Makes the exact result of `op` too large or too small.
    fn too_large(&mut self, f: &Fact, op: Exact, y: i64) -> bool {
        let few = match op {
            Exact::Add | Exact::Sub => y == 0,
            Exact::Mul => (-1..=1).contains(&y),
        };
        if few && !self.set(&f.rhs, 2) {
            return false;
        }
        let end = if (y < 0) == (op == Exact::Sub) { i64::MAX } else { i64::MIN };
        self.set(&f.lhs, end) || self.set(&f.rhs, end)
    }

    /// Gives `e` this value, or one near it, by changing an unknown in it. Whether it changed one.
    fn set(&mut self, e: &Expr, to: i64) -> bool {
        match e {
            Expr::Atom(a) => put(&mut self.atoms, *a, to, self.start),
            Expr::Flag(a) => (0..=1).contains(&to) && put(&mut self.flags, *a, to, self.start),
            Expr::Add(a, b) => {
                let Some((x, y)) = self.value(a).zip(self.value(b)) else { return false };
                self.set(a, to.wrapping_sub(y)) || self.set(b, to.wrapping_sub(x))
            }
            Expr::Sub(a, b) => {
                let Some((x, y)) = self.value(a).zip(self.value(b)) else { return false };
                self.set(a, to.wrapping_add(y)) || self.set(b, x.wrapping_sub(to))
            }
            Expr::Mul(a, b) => match (&**a, &**b) {
                (x, Expr::Const(k)) | (Expr::Const(k), x) => to.checked_div(*k).is_some_and(|to| self.set(x, to)),
                _ => false,
            },
            // `a && b` is `b` if `a` holds and else 0.
            Expr::If(c, a, b) => {
                let first = match (&**a, &**b) {
                    (_, Expr::Const(k)) if *k != to => true,
                    (Expr::Const(k), _) if *k != to => false,
                    _ => match self.holds(c) {
                        Some(now) => now,
                        None => return false,
                    },
                };
                let turned = self.make(c, first) == Some(true);
                let arm = if first { a } else { b };
                (self.value(arm) != Some(to) && self.set(arm, to)) || turned
            }
            _ => false,
        }
    }
}

fn is(rel: Rel, x: i64, y: i64) -> bool {
    match rel {
        Rel::Eq => x == y,
        Rel::Lt => x < y,
        Rel::Le => x <= y,
        Rel::Fits(Exact::Add) => x.checked_add(y).is_some(),
        Rel::Fits(Exact::Sub) => x.checked_sub(y).is_some(),
        Rel::Fits(Exact::Mul) => x.checked_mul(y).is_some(),
    }
}

fn place(a: u32) -> Option<usize> {
    usize::try_from(a).ok().filter(|_| a < MOST_UNKNOWNS)
}

fn put(all: &mut Vec<i64>, a: u32, to: i64, start: i64) -> bool {
    let Some(a) = place(a) else { return false };
    if all.len() <= a {
        all.resize(a.saturating_add(1), start);
    }
    all.get_mut(a).map(|x| *x = to).is_some()
}
