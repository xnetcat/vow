//! The operations on bits: step 7 of the crate documentation.

use super::{Found, Key, Shift, Solver, Term};
use crate::num::{div_floor, Lin, Poly};
use crate::trace::{Id, Node, Op, Tid, Tight, What, PLAIN};

/// The operands of an exclusive or that is a variable, the chain of them, and that the chain less the variable is 0.
#[derive(Clone, Debug)]
pub(super) struct Parts {
    of: Vec<Lin>,
    chain: What,
    why: Id,
}

/// Forms for the same number: what the number less the form is, which is 0.
type Same = (Lin, Id);

/// Numbers that are not negative and below `2^k`: that less one, `k`, and the facts for the least and the greatest of each.
type Cover = (i128, u32, [Id; 4]);

fn lin(l: &Lin) -> What {
    What::Lin(l.clone())
}

fn xor(a: What, b: What) -> What {
    What::Xor(Box::new(a), Box::new(b))
}

/// `floor(l / 2^e)` divided by `2^c`, rounded down.
fn twice(l: &Lin, e: u32, c: u32) -> What {
    What::Floor(Box::new(What::floor(l, e)), c)
}

impl Solver<'_> {
    /// The value of the term `of` for an operation on bits.
    pub(super) fn on_bits(&mut self, op: Op, of: Tid, a: Term, b: Term) -> Option<Term> {
        for t in [&a, &b] {
            let whys = self.width_of(t);
            if self.trace.on {
                self.wide.entry(t.lin.clone()).or_insert(whys);
            }
        }
        let same =
            if a.why == PLAIN && b.why == PLAIN { PLAIN } else { self.trace.add(|| Node::Same(What::Inner(of), vec![a.why, b.why])) };
        let (x, y) = (a.lin.clone(), b.lin.clone());
        let ((lin, why), more, pieces) = match op {
            Op::And => (self.and(x, y)?, vec![(same, 1)], 0),
            Op::Or => (self.or(x, y)?, vec![(a.why, 1), (b.why, 1), (same, -1)], 2),
            Op::Xor => (self.xor(x, y)?, vec![(a.why, 1), (b.why, 1), (same, -2)], 4),
            _ => return self.shift(op, of, a, b, same),
        };
        // The value is congruent to the operation on the forms, which is of the width.
        let by = self.wrapping(of, more);
        let block = self.within(&a.lin, &b.lin);
        let (least, most) = (self.trace.piece(block, pieces), self.trace.piece(block, pieces.saturating_add(1)));
        let low = self.trace.sum(|| [(least, 1), (why, 1)]);
        let high = self.trace.sum(|| [(most, 1), (why, -1)]);
        Some(self.valued(of, by, Found { lin, why, low, high }))
    }

    /// That a form that was an operand is of the width.
    fn width(&self, l: &Lin) -> (Id, Id) {
        self.wide.get(l).copied().unwrap_or((PLAIN, PLAIN))
    }

    fn within(&mut self, a: &Lin, b: &Lin) -> Id {
        let ((l, h), (m, i)) = (self.width(a), self.width(b));
        let k = self.bits.saturating_sub(1);
        self.trace.add(|| Node::Within(a.clone(), b.clone(), k, [l, h, m, i]))
    }

    fn shift(&mut self, op: Op, of: Tid, a: Term, k: Term, same: Id) -> Option<Term> {
        let width = self.width_of(&a);
        let kind = match op {
            Op::Shl => Shift::Left,
            Op::ShrU => Shift::Logical,
            _ => Shift::Arithmetic,
        };
        let Some(by) = k.lin.as_const() else {
            let by = self.wrapping(of, vec![(same, 1)]);
            let keep = if op == Op::Shl { None } else { self.at_least(&a.lin, 0)? };
            let mut found = self.alone(Key::Shift(kind, a.lin.clone(), k.lin.clone()), of, by)?;
            if let (Some(least), Some(v)) = (keep, found.lin.as_var()) {
                let hi = self.range(&a.lin).1;
                let above = self.range_whys(&a.lin).1;
                // The shift is in 0 ..= a, so it is of the width, and the variable is the same.
                let block = self.trace.add(|| Node::ShiftedLess(op, a.lin.clone(), k.lin.clone(), [least, width.1]));
                let (low, high) = (self.trace.piece(block, 0), self.trace.piece(block, 1));
                let (made, (least, most)) = (self.info[v].made, self.width_of_var(v));
                let x = || What::Sum(vec![(What::Lin(Lin::var(v)), 1), (What::Shift(op, a.lin.clone(), k.lin.clone()), -1)]);
                let is = self.close(self.bits, [(made, 1)], [(most, 1), (low, 1)], [(least, 1), (high, 1), (width.1, 1)], x);
                let low = self.trace.sum(|| [(low, 1), (is, -1)]);
                let less = self.trace.sum(|| [(high, 1), (is, 1)]);
                let most = self.trace.sum(|| [(less, 1), (above, 1)]);
                self.at_least_and_most(v, (0, hi), (low, most));
                let (l, fixed) = self.fixed(v);
                let why = self.trace.sum(|| [(less, 1), (fixed, -1)]);
                self.defs.is_at_most_zero(l.add_scaled(&a.lin, -1), why); // r <= a
                found.why = self.trace.divides(self.bits, || [(made, -1), (fixed, 1)]);
                found.lin = l;
            }
            return Some(self.valued(of, by, found));
        };
        let c = u32::try_from(by.checked_rem_euclid(i128::from(self.bits))?).ok()?;
        let is = self.trace.add(|| Node::Shifted(of, a.lin.clone(), c, [a.why, k.why, width.0, width.1]));
        let by = self.wrapping(of, vec![(is, 1)]);
        let a = a.lin;
        let found = match kind {
            _ if c == 0 => Found { lin: a, why: PLAIN, low: width.0, high: width.1 },
            // By the literal that denotes 2^c, as in a product: `min` when c = bits - 1.
            Shift::Left => {
                let by_two = Lin::constant(self.wrap(1i128.checked_shl(c)?)?);
                self.multiplied(of, by, &a, &by_two)?
            }
            Shift::Arithmetic => {
                let high = self.high(&a, c)?;
                self.found_high(&a, c, high, width)?
            }
            Shift::Logical => {
                let top = 1i128.checked_shl(self.bits.checked_sub(c)?)?;
                let half = self.bits.checked_sub(1)?;
                if let Some(x) = a.as_const() {
                    // The representation read as an unsigned number, shifted.
                    let v = x.checked_rem_euclid(self.modulus)?.checked_shr(c)?;
                    let (high, sign) = (self.high(&a, c)?.1, self.high(&a, half)?.1);
                    let why = self.trace.sum(|| [(high, 1), (sign, top.saturating_neg())]);
                    return Some(self.valued(of, by, Found { lin: Lin::constant(v), why, low: PLAIN, high: PLAIN }));
                }
                let high = self.high(&a, c)?;
                let (sign_low, sign_high) = self.floor_whys(&a, half);
                if let Some(least) = self.at_least(&a, 0)? {
                    // Its sign bit is 0.
                    let none = self.floor_between(&a, half, 0, (least, width.1));
                    let mut found = self.found_high(&a, c, high, width)?;
                    found.why = self.trace.sum(|| [(found.why, 1), (none, top.saturating_neg())]);
                    return Some(self.valued(of, by, found));
                }
                // For a negative value, the bits shifted in are zeros and not ones: the
                // result is 2^(bits - c) more. The sign t of a: a + 2^(bits-1) t is in
                // 0 ..= max for exactly one t of 0 and 1.
                let name = What::Name(Box::new(What::Sum(vec![(What::floor(&a, half), -1)])));
                let named = self.trace.add(|| Node::Named(name.clone()));
                let half_of = self.min.checked_neg()?;
                let t_low = self.trace.tight(Tight::By(half_of), || [(sign_low, 1), (width.1, 1)]);
                let t_high = self.trace.tight(Tight::By(half_of), || [(sign_high, 1), (width.0, 1)]);
                let whys = (self.trace.sum(|| [(t_low, 1), (named, -1)]), self.trace.sum(|| [(t_high, 1), (named, 1)]));
                let t = self.var(Key::Sign(a.clone()), (0, 1), whys, || name)?;
                self.info[t].made = named;
                let whole = self.trace.sum(|| [(sign_low, 1), (named, half_of.saturating_neg())]);
                let rest = self.trace.sum(|| [(sign_high, 1), (named, half_of)]);
                if let Some(shifted) = a.add_scaled(&Lin::var(t), half_of) {
                    self.defs.is_at_most_zero(shifted.scale(-1), whole);
                    self.defs.is_at_most_zero(shifted.plus(self.max.checked_neg()?), rest);
                }
                let value = high.0.add_scaled(&Lin::var(t), top)?;
                // The shift less the value, and the value between 0 and top - 1.
                let why = self.trace.sum(|| [(high.1, 1), (named, top.saturating_neg())]);
                let (low, up) = self.floor_whys(&a, c);
                let d = 1i128.checked_shl(c)?;
                let least = self.trace.tight(Tight::By(d), || [(up, 1), (whole, 1), (t_low, half_of), (named, half_of.saturating_neg())]);
                let most = self.trace.tight(Tight::By(d), || [(low, 1), (rest, 1), (t_high, half_of), (named, half_of)]);
                let least = self.trace.sum(|| [(least, 1), (high.1, 1)]);
                let most = self.trace.sum(|| [(most, 1), (high.1, -1)]);
                let (lin, is) = self.named(Key::Logical(a, c), &value, (0, top.checked_sub(1)?), (least, most), why)?;
                let (low, high) = self.range_whys(&lin);
                let why = self.trace.sum(|| [(why, 1), (is, -1)]);
                Found { lin, why, low, high }
            }
        };
        Some(self.valued(of, by, found))
    }

    /// `floor(a / 2^c)` for an `a` of the width is of the width.
    fn found_high(&mut self, a: &Lin, c: u32, (lin, why): Same, width: (Id, Id)) -> Option<Found> {
        let d = 1i128.checked_shl(c)?;
        let (low, high) = self.floor_whys(a, c);
        let least = self.trace.tight(Tight::By(d), || [(high, 1), (width.0, 1)]);
        let most = self.trace.tight(Tight::By(d), || [(low, 1), (width.1, 1)]);
        let low = self.trace.sum(|| [(least, 1), (why, 1)]);
        let high = self.trace.sum(|| [(most, 1), (why, -1)]);
        Some(Found { lin, why, low, high })
    }

    /// `2^c floor(a / 2^c) - a <= 0` and `a - 2^c floor(a / 2^c) - (2^c - 1) <= 0`.
    fn floor_whys(&mut self, a: &Lin, c: u32) -> (Id, Id) {
        let block = self.trace.add(|| Node::Floor(lin(a), c));
        (self.trace.piece(block, 0), self.trace.piece(block, 1))
    }

    /// `floor(a / 2^c) - k = 0`, when the facts for the least and the greatest `a` leave only `k`.
    fn floor_between(&mut self, a: &Lin, c: u32, k: i128, (least, most): (Id, Id)) -> Id {
        let d = 1i128.checked_shl(c).unwrap_or(1);
        let (low, high) = self.floor_whys(a, c);
        let above = self.trace.tight(Tight::By(d), || [(low, 1), (most, 1)]);
        let below = self.trace.tight(Tight::By(d), || [(high, 1), (least, 1)]);
        let x = || What::Sum(vec![(What::floor(a, c), 1), (What::Lin(Lin::constant(k)), -1)]);
        self.trace.between([(above, 1)], [(below, 1)], x)
    }

    /// `floor(floor(l / 2^e) / 2^c) - floor(l / 2^(e + c)) = 0`.
    fn floor_twice(&mut self, l: &Lin, e: u32, c: u32) -> Id {
        if !self.trace.on {
            return PLAIN;
        }
        let whole = e.saturating_add(c);
        let (outer, d) = (twice(l, e, c), 1i128.checked_shl(e).unwrap_or(1));
        let all = 1i128.checked_shl(whole).unwrap_or(1);
        let (first_low, first_high) = self.floor_whys(l, e);
        let (once_low, once_high) = self.floor_whys(l, whole);
        let block = self.trace.add(|| Node::Floor(What::floor(l, e), c));
        let (low, high) = (self.trace.piece(block, 0), self.trace.piece(block, 1));
        let above = self.trace.tight(Tight::By(all), || [(low, d), (first_low, 1), (once_high, 1)]);
        let below = self.trace.tight(Tight::By(all), || [(high, d), (first_high, 1), (once_low, 1)]);
        let x = || What::Sum(vec![(outer, 1), (What::floor(l, whole), -1)]);
        self.trace.between([(above, 1)], [(below, 1)], x)
    }

    /// `floor(a / 2^c)`: the value of `a` without its low `c` bits, for `1 <= c < bits`.
    fn high(&mut self, a: &Lin, c: u32) -> Option<Same> {
        let d = 1i128.checked_shl(c)?;
        if let Some(x) = a.as_const() {
            let q = x.checked_div_euclid(d)?;
            return Some((Lin::constant(q), self.floor_between(a, c, q, (PLAIN, PLAIN))));
        }
        let low = self.low(a, c)?;
        let whole = a.add_scaled(&low.0, -1);
        if let Some(q) = whole.as_ref().and_then(|w| w.divided(d)) {
            // a - 2^c floor(a / 2^c) - low = 0, and a - low = 2^c q
            return Some((q, self.trace.tight(Tight::Exactly(d), || [(low.1, -1)])));
        }
        // Shifting twice is shifting by the sum.
        if let Some(v) = a.as_var() {
            let from = self.vars.iter().find_map(|(k, x)| match k {
                Key::High(l, e) if *x == v => Some((l.clone(), *e)),
                _ => None,
            });
            if let Some((l, e)) = from {
                let sum = e.checked_add(c)?;
                if sum < self.bits {
                    let (q, why) = self.high(&l, sum)?;
                    let twice = self.floor_twice(&l, e, c);
                    return Some((q, self.trace.sum(|| [(twice, 1), (why, 1)])));
                }
            }
        }
        self.split(a, c, &low)
    }

    /// The variable for `floor(a / 2^c)`, tied to `a` and its low `c` bits.
    fn split(&mut self, a: &Lin, c: u32, (low, why): &Same) -> Option<Same> {
        let d = 1i128.checked_shl(c)?;
        let (lo, hi) = self.range(a);
        let (least, most) = self.range_whys(a);
        let (below, above) = self.floor_whys(a, c);
        let whys =
            (self.trace.tight(Tight::By(d), || [(above, 1), (least, 1)]), self.trace.tight(Tight::By(d), || [(below, 1), (most, 1)]));
        let (q, fixed) = self.unknown(Key::High(a.clone(), c), (div_floor(lo, d)?, div_floor(hi, d)?), whys, || What::floor(a, c))?;
        // a - 2^c q - low = 0
        let is = self.trace.sum(|| [(*why, 1), (fixed, d)]);
        self.defs.is_zero(a.add_scaled(low, -1).and_then(|w| w.add_scaled(&q, d.checked_neg()?)), is);
        Some((q, fixed))
    }

    /// The low `c` bits of the value of `a`, `a - 2^c floor(a / 2^c)`, for `1 <= c < bits`.
    fn low(&mut self, a: &Lin, c: u32) -> Option<Same> {
        let d = 1i128.checked_shl(c)?;
        let top = d.checked_sub(1)?;
        let small = |s: &Self, l: &Lin| {
            let (lo, hi) = s.range(l);
            lo >= 0 && hi <= top
        };
        // Any form congruent to `a` modulo 2^c whose value lies in 0 .. 2^c.
        if small(self, a) {
            return Some((a.clone(), self.lowest(a, c, a, PLAIN)));
        }
        let own = self.residue_why(a);
        let p = self.residue(a);
        let low_mask = u64::MAX.checked_shr(64u32.checked_sub(c)?)?;
        let p = p.map(|p| Poly { terms: p.terms.into_iter().map(|(m, k)| (m, k & low_mask)).filter(|t| t.1 != 0).collect() });
        let linear = p.as_ref().and_then(|p| {
            let mut l = Lin::constant(0);
            for (m, k) in &p.terms {
                match m.as_slice() {
                    [] => l.k = i128::from(*k),
                    [v] => l = l.add_scaled(&Lin::var(*v), i128::from(*k))?,
                    _ => return None,
                }
            }
            Some(l)
        });
        let reduced = Lin {
            terms: a.terms.iter().map(|&(v, x)| Some((v, x.checked_rem_euclid(d)?))).collect::<Option<_>>()?,
            k: a.k.checked_rem_euclid(d)?,
        };
        let reduced = Lin { terms: reduced.terms.iter().copied().filter(|t| t.1 != 0).collect(), ..reduced };
        for (l, by) in [(Some(reduced), PLAIN), (linear, own)] {
            let Some(l) = l else { continue };
            if small(self, &l) {
                let why = self.lowest(a, c, &l, by);
                return Some((l, why));
            }
        }
        self.open = true;
        let (key, own) = match p {
            Some(p) => (Key::Low(p, c), own),
            None => (Key::LowLin(a.clone(), c), PLAIN),
        };
        let (lo, hi) = self.range(a);
        let name = What::Name(Box::new(What::Sum(vec![(lin(a), 1), (What::floor(a, c), d.checked_neg()?)])));
        let named = self.trace.add(|| Node::Named(name.clone()));
        let (below, above) = self.floor_whys(a, c);
        let whys = (self.trace.sum(|| [(below, 1), (named, -1)]), self.trace.sum(|| [(above, 1), (named, 1)]));
        let before = self.info.len();
        let v = self.var(key, (0, if lo >= 0 { top.min(hi) } else { top }), whys, || name)?;
        if v == before {
            // 2^c divides the variable less its residue, or less the form.
            self.info[v].made = self.trace.divides(c, || [(named, 1), (own, 1)]);
        }
        let made = self.info[v].made;
        let by = self.trace.divides(c, || [(own, 1), (made, -1)]);
        let var = self.lowest(a, c, &Lin::var(v), by);
        let (low, fixed) = self.fixed(v);
        let low = (low, self.trace.sum(|| [(var, 1), (fixed, 1)]));
        self.split(a, c, &low)?;
        Some(low)
    }

    /// `a - 2^c floor(a / 2^c) - l = 0`, for an `l` in `0 .. 2^c` where `2^c` divides `a - l`, as `by` says.
    fn lowest(&mut self, a: &Lin, c: u32, l: &Lin, by: Id) -> Id {
        if !self.trace.on {
            return PLAIN;
        }
        let d = 1i128.checked_shl(c).unwrap_or(1);
        let (below, above) = self.floor_whys(a, c);
        let (least, most) = self.range_whys(l);
        let x = || What::Sum(vec![(lin(a), 1), (What::floor(a, c), d.saturating_neg()), (lin(l), -1)]);
        self.close(c, [(by, 1)], [(above, 1), (least, 1)], [(below, 1), (most, 1)], x)
    }

    fn and(&mut self, a: Lin, b: Lin) -> Option<Same> {
        // A literal comes first, as it has no terms.
        let (a, b, turn) = if a <= b { (a, b, PLAIN) } else { (b.clone(), a.clone(), self.trace.add(|| Node::Turn(lin(&a), lin(&b)))) };
        let inner = a.as_const().zip(b.as_var()).and_then(|(m, v)| self.masked(m, v).map(|k| (m, v, k)));
        let (r, why) = self.and_of(a, b)?;
        // and(m, and(k, x)) is and(m & k, x), the same number bit by bit.
        if let Some((m, v, (k, x))) = inner {
            let at_once = self.and(Lin::constant(m & k), x.clone())?;
            let made = self.info[v].made;
            let of = What::and(&Lin::constant(m), &Lin::var(v));
            let same = if made == PLAIN { PLAIN } else { self.trace.add(|| Node::Same(of, vec![PLAIN, made])) };
            let masks = self.trace.add(|| Node::Masks(m, k, x));
            let is = self.trace.sum(|| [(why, -1), (same, 1), (masks, 1), (at_once.1, 1)]);
            self.defs.is_zero(r.add_scaled(&at_once.0, -1), is);
        }
        Some((r, self.trace.sum(|| [(turn, 1), (why, 1)])))
    }

    /// `k` and `x`, if the variable `v` stands for `and(k, x)` with a literal `k`.
    fn masked(&self, _: i128, v: usize) -> Option<(i128, Lin)> {
        self.vars.iter().find_map(|(key, var)| match key {
            Key::And(k, x) if *var == v => Some((k.as_const()?, x.clone())),
            _ => None,
        })
    }

    /// `and(a, b)` for operands in order.
    fn and_of(&mut self, a: Lin, b: Lin) -> Option<Same> {
        match (a.as_const(), b.as_const()) {
            // Sign extension to 128 bits commutes with these operations.
            (Some(x), Some(y)) => return Some((Lin::constant(x & y), PLAIN)),
            (Some(0), _) => return Some((a, self.trace.add(|| Node::Mask(0, b)))),
            (Some(-1), _) => return Some((b.clone(), self.trace.add(|| Node::Mask(-1, b)))),
            (Some(m), _) => {
                // The bits that a mask keeps and those it clears add up to the value.
                let (kept, mask) = if m > 0 { (true, m) } else { (false, m.checked_neg()?.checked_sub(1)?) };
                // For the part that a mask leaves out.
                let rest = |s: &mut Self, (part, why): Same| {
                    let (own, other) = (s.trace.add(|| Node::Mask(m, b.clone())), s.trace.add(|| Node::Mask(mask, b.clone())));
                    let why = s.trace.sum(|| [(own, 1), (other, 1), (why, -1)]);
                    Some((b.add_scaled(&part, -1)?, why))
                };
                if let Some(part) = self.runs(&b, mask)? {
                    return if kept { Some(part) } else { rest(self, part) };
                }
                if !kept {
                    let part = self.and(Lin::constant(mask), b.clone())?;
                    return rest(self, part);
                }
            }
            _ if a == b => {
                let why = self.trace.add(|| Node::Both(a.clone()));
                return Some((a, why));
            }
            _ => {}
        }
        for (x, y, turned) in [(&a, &b, false), (&b, &a, true)] {
            // `x` is a multiple of 2^k and `y` lies in 0 .. 2^k: no bit is set in both.
            let zeros = self.residue(x).map_or(0, |p| p.trailing_zeros()).min(self.bits.saturating_sub(1));
            let (lo, hi) = self.range(y);
            if lo >= 0 && hi < 1i128.checked_shl(zeros)? {
                let own = self.residue_why(x);
                let divides = self.trace.divided(zeros, own);
                let (least, most) = self.range_whys(y);
                let why = self.trace.add(|| Node::Apart(x.clone(), y.clone(), turned, [divides, least, most], zeros));
                return Some((Lin::constant(0), why));
            }
        }
        let (pos_a, pos_b) = (self.at_least(&a, 0)?, self.at_least(&b, 0)?);
        let mut bounds = (self.min, self.max);
        let block = self.within(&a, &b);
        let mut whys = (self.trace.piece(block, 0), self.trace.piece(block, 1));
        let mut fewer = [PLAIN; 2];
        for ((x, positive, turned), less) in [(&a, pos_a, false), (&b, pos_b, true)].into_iter().zip(&mut fewer) {
            if let Some(positive) = positive {
                let (x_first, other) = if turned { (&b, &a) } else { (&a, &b) };
                let block = self.trace.add(|| Node::Fewer(x_first.clone(), other.clone(), turned, positive));
                *less = self.trace.piece(block, 1);
                whys.0 = self.trace.piece(block, 0);
                bounds.0 = 0;
                let most = self.range(x).1;
                if most < bounds.1 {
                    bounds.1 = most;
                    let above = self.range_whys(x).1;
                    whys.1 = self.trace.sum(|| [(*less, 1), (above, 1)]);
                }
            }
        }
        let (r, fixed) = self.unknown(Key::And(a.clone(), b.clone()), bounds, whys, || What::and(&a, &b))?;
        for ((x, positive), less) in [(&a, pos_a), (&b, pos_b)].into_iter().zip(fewer) {
            if positive.is_some() {
                let why = self.trace.sum(|| [(less, 1), (fixed, -1)]);
                self.defs.is_at_most_zero(r.add_scaled(x, -1), why); // r <= x
            }
        }
        Some((r, fixed))
    }

    /// `and(m, b)` for a literal `m > 0` whose set bits form at most three runs: the run from
    /// bit `i` up to bit `j` is `2^i` times the low `j - i` bits of `floor(b / 2^i)`.
    fn runs(&mut self, b: &Lin, m: i128) -> Option<Option<Same>> {
        let mut rest = u128::try_from(m).ok()?;
        let (mut at, mut runs) = (0u32, Vec::new());
        while rest != 0 {
            let zeros = rest.trailing_zeros();
            rest = rest.checked_shr(zeros)?;
            let ones = rest.trailing_ones();
            rest = rest.checked_shr(ones)?;
            at = at.checked_add(zeros)?;
            runs.push((at, ones));
            at = at.checked_add(ones)?;
        }
        if runs.len() > 3 {
            return Some(None);
        }
        let several = runs.len() > 1;
        let mut sum = Lin::constant(0);
        let mut whys = vec![(self.trace.add(|| Node::Mask(m, b.clone())), 1)];
        for (from, len) in runs {
            let (x, high) = if from == 0 { (b.clone(), PLAIN) } else { self.high(b, from)? };
            let (part, low) = self.low(&x, len)?;
            let (d, ones) = (1i128.checked_shl(from)?, 1i128.checked_shl(len)?);
            if self.trace.on {
                // floor(b / 2^i) - x = 0, and x less its high bits less the part.
                whys.extend([(high, d), (low, d)]);
                if from > 0 {
                    // floor(floor(b / 2^i) / 2^len) is floor(x / 2^len), and also floor(b / 2^j).
                    let same = if high == PLAIN { PLAIN } else { self.trace.add(|| Node::Same(twice(b, from, len), vec![high])) };
                    let once = self.floor_twice(b, from, len);
                    whys.extend([(same, d.checked_mul(ones)?.checked_neg()?), (once, d.checked_mul(ones)?)]);
                }
            }
            match sum.add_scaled(&part, d) {
                Some(s) => sum = s,
                None => return Some(None),
            }
        }
        let why = self.trace.sum(|| whys);
        if !several {
            return Some(Some((sum, why)));
        }
        // The sum of the runs is one value, at most `m` and, if `b >= 0`, at most `b`.
        let positive = self.at_least(b, 0)?;
        let mask = Lin::constant(m);
        let block = self.trace.add(|| Node::Fewer(mask.clone(), b.clone(), false, PLAIN));
        let (least, most) = (self.trace.piece(block, 0), self.trace.piece(block, 1));
        let whys = (self.trace.sum(|| [(least, 1), (why, 1)]), self.trace.sum(|| [(most, 1), (why, -1)]));
        let (r, is) = self.named(Key::And(mask.clone(), b.clone()), &sum, (0, m), whys, why)?;
        let why = self.trace.sum(|| [(why, 1), (is, -1)]);
        if let Some(positive) = positive {
            let block = self.trace.add(|| Node::Fewer(b.clone(), mask, true, positive));
            let less = self.trace.piece(block, 1);
            let less = self.trace.sum(|| [(less, 1), (why, -1)]);
            self.defs.is_at_most_zero(r.add_scaled(b, -1), less);
        }
        Some(Some((r, why)))
    }

    /// The least `2^j - 1` that neither value exceeds, when both are known not to be negative.
    fn cover(&mut self, a: &Lin, b: &Lin) -> Option<Option<Cover>> {
        let Some(least_a) = self.at_least(a, 0)? else { return Some(None) };
        let Some(least_b) = self.at_least(b, 0)? else { return Some(None) };
        let hi = self.range(a).1.max(self.range(b).1).min(self.max);
        let ones = u128::try_from(hi).ok()?.checked_add(1)?.checked_next_power_of_two()?;
        let most = [a, b].map(|x| if self.range(x).1 > self.max { self.width(x).1 } else { self.range_whys(x).1 });
        Some(Some((i128::try_from(ones).ok()?.checked_sub(1)?, ones.trailing_zeros(), [least_a, most[0], least_b, most[1]])))
    }

    fn or(&mut self, a: Lin, b: Lin) -> Option<Same> {
        let (a, b, turn) = if a <= b { (a, b, PLAIN) } else { (b.clone(), a.clone(), self.trace.add(|| Node::Turn(lin(&a), lin(&b)))) };
        if let (Some(x), Some(y)) = (a.as_const(), b.as_const()) {
            return Some((Lin::constant(x | y), PLAIN));
        }
        // a | b = a + b - (a & b), over the integers.
        let (both, why) = self.and(a.clone(), b.clone())?;
        let value = a.add_scaled(&b, 1)?.add_scaled(&both, -1)?;
        let why = self.trace.sum(|| [(why, -1)]);
        let (r, why) = self.combined(Key::Or(a.clone(), b.clone()), &a, &b, (value, why))?;
        Some((r, self.trace.sum(|| [(turn, -1), (why, 1)])))
    }

    /// The value of a bitwise operation, which is that of `value`: in range by what it is,
    /// and with no bit that neither operand has when neither is negative.
    fn combined(&mut self, key: Key, a: &Lin, b: &Lin, (value, why): Same) -> Option<Same> {
        if value.terms.len() < 2 {
            return Some((value, why));
        }
        let xor = matches!(key, Key::Xor(..));
        let (bounds, block, piece) = match self.cover(a, b)? {
            Some((top, k, whys)) => {
                let block = self.trace.add(|| Node::Cover(a.clone(), b.clone(), k, whys));
                ((0, top), block, if xor { 2u32 } else { 0 })
            }
            None => ((self.min, self.max), self.within(a, b), if xor { 4 } else { 2 }),
        };
        let (lo, hi) = self.range(&value);
        if bounds.0 <= lo && hi <= bounds.1 {
            return Some((value, why));
        }
        let (least, most) = (self.trace.piece(block, piece), self.trace.piece(block, piece.saturating_add(1)));
        let whys = (self.trace.sum(|| [(least, 1), (why, 1)]), self.trace.sum(|| [(most, 1), (why, -1)]));
        let (r, is) = self.named(key, &value, bounds, whys, why)?;
        Some((r, self.trace.sum(|| [(why, 1), (is, -1)])))
    }

    fn xor(&mut self, a: Lin, b: Lin) -> Option<Same> {
        // The operands of an exclusive or that is one of several: equal ones cancel.
        let mut parts: Vec<Lin> = Vec::new();
        let mut k = 0i128;
        let whole = What::Xor(Box::new(lin(&a)), Box::new(lin(&b)));
        let (mut chains, mut eqs) = (Vec::new(), Vec::new());
        for x in [a, b] {
            let own = x.as_var().and_then(|v| self.xors.get(&v)).cloned();
            let own = own.unwrap_or_else(|| Parts { of: vec![x.clone()], chain: lin(&x), why: PLAIN });
            // The operand less its chain.
            eqs.push(self.trace.sum(|| [(own.why, -1)]));
            chains.push(own.chain);
            for p in own.of {
                match (p.as_const(), parts.iter().position(|q| *q == p)) {
                    (Some(c), _) => k ^= c,
                    (None, Some(i)) => {
                        parts.swap_remove(i);
                    }
                    (None, None) => parts.push(p),
                }
            }
        }
        if k != 0 || parts.is_empty() {
            parts.push(Lin::constant(k));
        }
        parts.sort_unstable();
        // Of the operands, of their chains, and of the parts in order: all the same.
        let chain = parts.iter().map(lin).reduce(xor)?;
        let mut why = PLAIN;
        if self.trace.on {
            let from = chains.pop().zip(chains.pop()).map(|(b, a)| xor(a, b))?;
            let same = if eqs.iter().all(|e| *e == PLAIN) { PLAIN } else { self.trace.add(|| Node::Same(whole, eqs)) };
            let xors = self.trace.add(|| Node::Xors(from, chain.clone()));
            why = self.trace.sum(|| [(same, 1), (xors, 1)]);
        }
        let (r, is) = match parts.as_slice() {
            [x] => return Some((x.clone(), why)),
            [x, y] => {
                // a ^ b = a + b - 2 (a & b), over the integers.
                let (both, why) = self.and(x.clone(), y.clone())?;
                let value = x.add_scaled(y, 1)?.add_scaled(&both, -2)?;
                let why = self.trace.sum(|| [(why, -2)]);
                self.combined(Key::Xor(x.clone(), y.clone()), x, y, (value, why))?
            }
            many => {
                let mut top = Some(0i128);
                for x in many {
                    let cover = self.cover(x, x)?.map(|c| c.0);
                    top = top.zip(cover).map(|(a, b)| a.max(b));
                }
                let bounds = top.map_or((self.min, self.max), |t| (0, t));
                let (whys, name) = (self.chain_whys(many, top), What::Name(Box::new(chain.clone())));
                let named = self.trace.add(|| Node::Named(name.clone()));
                let whys = (self.trace.sum(|| [(whys.0, 1), (named, -1)]), self.trace.sum(|| [(whys.1, 1), (named, 1)]));
                let key = Key::XorMany(many.to_vec());
                if let Some(v) = self.vars.get(&key).copied() {
                    self.info[v].made = named;
                }
                let (r, fixed) = self.unknown(key, bounds, whys, || name)?;
                if let Some(v) = r.as_var() {
                    self.info[v].made = named;
                }
                // The chain less the variable, and the variable less the form.
                (r, self.trace.sum(|| [(named, -1), (fixed, 1)]))
            }
        };
        if let Some(v) = r.as_var() {
            self.xors.insert(v, Parts { of: parts, chain, why: is });
        }
        Some((r, self.trace.sum(|| [(why, 1), (is, 1)])))
    }

    /// The facts that a chain of parts is at least 0 and at most `top`, or of the width.
    fn chain_whys(&mut self, parts: &[Lin], top: Option<i128>) -> (Id, Id) {
        let mut all = parts.iter();
        let (Some(first), true) = (all.next(), self.trace.on) else { return (PLAIN, PLAIN) };
        let k = top.map_or(self.bits.saturating_sub(1), |t| t.count_ones());
        let each = |s: &mut Self, x: &Lin| match top {
            Some(_) => {
                let (least, most) = s.range_whys(x);
                let least = s.at_least(x, 0).flatten().unwrap_or(least);
                (least, if s.range(x).1 > s.max { s.width(x).1 } else { most })
            }
            None => s.width(x),
        };
        let (mut of, mut whys) = (lin(first), each(self, first));
        for x in all {
            let (low, high) = each(self, x);
            let facts = [whys.0, whys.1, low, high];
            let block = self.trace.add(|| Node::Chain(of.clone(), x.clone(), k, facts, top.is_some()));
            whys = (self.trace.piece(block, 0), self.trace.piece(block, 1));
            of = xor(of, lin(x));
        }
        whys
    }
}
