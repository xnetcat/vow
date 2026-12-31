//! Quotients and remainders of integers through lanes of floats: no processor divides a vector of integers.
//!
//! [`how`] picks the narrowest floats that give the right number. Where nothing is known about the size of an operand, each round of
//! the loop looks at it first ([`Lower::guard`]): if one is too large for the floats, the round is not done, and the scalar loop does
//! what is left, that turn and those behind it. So a large number costs time and changes nothing.
//!
//! # Why the quotient is right
//!
//! `/` rounds towards 0, so the signs can be left out: let `x >= 0` and `d >= 1` be whole numbers, `k` the quotient that is wanted, and
//! floats have `p` binary digits (24 or 53).
//!
//! **By dividing.** `x / d` is rounded to the nearest float, `q`. `k` is a float, and `k <= x / d`, so `k <= q`. And `q < k + 1`: the
//! next whole number is at least `1 / d` away from `x / d`, because `(k + 1) * d - x` is a whole number above 0. The floats just below
//! `k + 1` are at most `(k + 1) * 2^-(p - 1)` apart, or half of that where `k + 1` is a power of 2, so rounding reaches `k + 1` only over a distance
//! of at most `(k + 1) * 2^-p`. That would need `(k + 1) * d >= 2^p`; but `(k + 1) * d <= x + d`. So cutting off the fraction of `q`
//! gives `k` if `x + d < 2^p`.
//!
//! **By multiplying**, if `d` is the same in every turn. `r` is the float above the one that is nearest to `1 / d`. So `r = (1 + e) / d`
//! with `0 < e <= 2^-(p - 1) + 2^-p`. The product `x * r` is not below `k`, nor is what it is rounded to. It is `x * e / d` above
//! `x / d`, and rounding adds `(k + 1) * 2^-p` at most, together less than `1 / d` if `x * e + (x + d) * 2^-p < 1`. For
//! `x, d <= 2^(p - 3)` that is at most `3/8 + 1/4`.
//!
//! The remainder is `x - k * d`, of which no part is above `x`: nothing is rounded there either.
//!
//! What a lane holds whose turn does not divide (a divisor of 0 under a condition that does not hold) becomes some number that nothing
//! looks at. No instruction here can end the program.

use super::graph::{Body, Node, N};
use super::lower::{fit, Lower, Plan};
use super::{Isa, Lane, Reg, Vi, Vop, NO};
use crate::mir::{Op, V};
use crate::range::Range;

/// Through which floats a quotient goes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum How {
    /// binary32, for operands of up to 2^21.
    Single,
    /// binary64, for operands and results that are signed numbers of 32 bits.
    Double,
    /// binary64, for operands of up to [`MOST`], which may have to be tested. The lanes have 64 bits.
    Long,
}

/// The largest operands, up or down.
pub(super) const MOST: i64 = 1 << 50;
const MOST_SINGLE: i64 = 1 << 21;

fn within(r: Range, most: i64) -> bool {
    -most <= r.lo && r.hi <= most
}

/// How `a / d` or its remainder is computed.
pub(super) fn how(a: Range, d: Range) -> How {
    let word = |r: Range| fit(r, 4) == Some(true) || r.lo >= 0 && r.hi <= i32::MAX.into();
    // -2^31 / -1 is no signed number of 32 bits.
    let over = a.lo == i32::MIN.into() && d.lo <= -1 && d.hi >= -1;
    if within(a, MOST_SINGLE) && within(d, MOST_SINGLE) {
        How::Single
    } else if word(a) && word(d) && !over {
        How::Double
    } else {
        How::Long
    }
}

/// Whether the shorter floats would be enough for `a / d` if one of the operands were smaller: whether that is `a`, and the interval. If it is the
/// same in every turn, one test in front of the loop is all that this takes.
pub(super) fn asked(a: Range, d: Range) -> Option<(bool, Range)> {
    let word = Range { lo: i32::MIN.into(), hi: i32::MAX.into() };
    let single = Range { lo: -MOST_SINGLE, hi: MOST_SINGLE };
    let part = |r: Range, of: Range| Range { lo: r.lo.max(of.lo), hi: r.hi.min(of.hi) };
    let small = |r: Range| fit(r, 4) == Some(true);
    let (first, r) = match (small(a), small(d)) {
        (true, false) if within(a, MOST_SINGLE) => (false, part(d, single)),
        // The least number has no quotient by -1 there, and few programs divide by a negative one that they do not know.
        (true, false) if a.lo == word.lo => (false, part(d, Range { lo: 1, ..word })),
        (true, false) => (false, part(d, word)),
        (false, true) => (true, part(a, Range { lo: word.lo + 1, ..word })),
        _ => return None,
    };
    (r.lo <= r.hi).then_some((first, r))
}

/// What is known of `a / d`, or of the remainder, besides what the intervals of any two numbers give.
pub(super) fn result(a: Range, d: Range) -> Range {
    let most = a.lo.unsigned_abs().max(a.hi.unsigned_abs());
    let (mut lo, mut hi) = (0i64.saturating_sub_unsigned(most), 0i64.saturating_add_unsigned(most));
    if how(a, d) != How::Long {
        (lo, hi) = (lo.max(i32::MIN.into()), hi.min(i32::MAX.into()));
    }
    Range { lo, hi }
}

/// Which operands have to be looked at before a quotient may be computed.
#[derive(Debug, Default)]
pub(super) struct Limits {
    /// Once, in front of the loop: what lies in which interval.
    pub(super) once: Vec<(V, Range)>,
    /// In every round.
    pub(super) each: Vec<N>,
}

/// The operands of the quotients of `b` of which nothing says that they are small. `None` if one can be no part of a vector loop:
/// `late` says which nodes need something that is read behind a write of the same turn.
pub(super) fn limits(b: &Body, plan: &Plan, late: &[bool]) -> Option<Limits> {
    let mut l = Limits { once: b.asked.clone(), each: Vec::new() };
    for (n, node) in b.nodes.iter().enumerate() {
        let Node::Quot { a, d, .. } = *node else { continue };
        if !plan.wanted(n as N) || how(b.range[a as usize], b.range[d as usize]) != How::Long {
            continue;
        }
        for x in [a, d] {
            if within(b.range[x as usize], MOST) {
                continue;
            }
            match b.nodes[x as usize] {
                Node::Inv(Op::V(v)) => l.once.push((v, Range { lo: -MOST, hi: MOST - 1 })),
                _ if plan.same(x) || late[x as usize] => return None,
                _ => l.each.push(x),
            }
        }
    }
    l.each.sort_unstable();
    l.each.dedup();
    l.once.sort_unstable_by_key(|(v, r)| (*v, r.lo, r.hi));
    l.once.dedup();
    Some(l)
}

/// Added to a whole number of up to 2^51 up or down, as an integer, this gives the bits of the float `2^52 + 2^51 + x`.
const SHIFTED: i64 = 0x4338_0000_0000_0000;

impl Lower<'_> {
    /// Ends the vector loop in front of this round if one of `each` is too large in one of its turns.
    pub(super) fn guard(&mut self, each: &[N]) -> Option<()> {
        let mut all: Option<Reg> = None;
        for n in each {
            for x in self.rep(*n, 8)? {
                // 0 to 2^51 for a number that is small enough: the bits above are 0. (2^51 itself is not used.)
                let up = self.splat(MOST, 8);
                let x = self.op(Vop::Add(Lane::W8), x, up);
                all = Some(all.map_or(x, |a| self.op(Vop::Or, a, x)));
            }
        }
        if let Some(a) = all {
            let b = self.splat(!(2 * MOST - 1), 8);
            self.push(Vi { op: Vop::LeaveAny, dst: NO, a, b, c: NO, mem: None });
        }
        Some(())
    }

    /// Node `n` as floats of the same value, each half of the lanes in a register of its own if they are twice as wide.
    fn floats(&mut self, n: N, how: How) -> Option<Vec<Reg>> {
        if let Some(r) = self.whole.get(&(n, how as u8)) {
            return Some(r.clone());
        }
        let parts = self.rep(n, if how == How::Long { 8 } else { 4 })?;
        // One that is the same in every turn is converted once.
        let count = if self.plan.same(n) { 1 } else { self.count(if how == How::Single { 4 } else { 8 }) };
        let mut out = Vec::new();
        for i in 0..count {
            out.push(match how {
                How::Single => self.op(Vop::FromI32(Lane::W4), parts[i], NO),
                How::Double if self.neon() => {
                    let x = self.widen(parts[i / 2], 4, true, i % 2 == 1);
                    self.op(Vop::FromI64, x, NO)
                }
                How::Double => {
                    let mut x = parts[i / 2];
                    if i % 2 == 1 {
                        x = self.op(if self.avx() { Vop::Upper } else { Vop::Swap }, x, NO);
                    }
                    self.op(Vop::FromI32(Lane::W8), x, NO)
                }
                How::Long => {
                    let up = self.splat(SHIFTED, 8);
                    let x = self.op(Vop::Add(Lane::W8), parts[i], up);
                    self.op(Vop::FSub(Lane::W8), x, up)
                }
            });
        }
        if !self.front {
            self.whole.insert((n, how as u8), out.clone());
        }
        Some(out)
    }

    /// The float above the nearest one to `1 / d`, in all lanes.
    fn reciprocal(&mut self, d: N, how: How) -> Option<Reg> {
        let w = if how == How::Single { 4 } else { 8 };
        if let Node::Inv(Op::I(d)) = self.b.nodes[d as usize] {
            let bits = if w == 4 { i64::from((1.0 / d as f32).to_bits()) } else { (1.0 / d as f64).to_bits() as i64 };
            return Some(self.splat(bits + 1, w));
        }
        let x = self.floats(d, how)?[0];
        let one = self.splat(if w == 4 { 1f32.to_bits().into() } else { 1f64.to_bits() as i64 }, w);
        let r = self.op(Vop::FDiv(Lane::of(w)), one, x);
        let next = self.splat(1, w);
        // For a negative number, too, the next bits are those of the next number away from 0.
        Some(self.op(Vop::Add(Lane::of(w)), r, next))
    }

    /// The registers of `a / d`, or with `rem` of the remainder.
    pub(super) fn quotient(&mut self, rem: bool, a: N, d: N) -> Option<Vec<Reg>> {
        let how = how(self.b.range[a as usize], self.b.range[d as usize]);
        let l = if how == How::Single { Lane::W4 } else { Lane::W8 };
        // SSE2 has no instruction that cuts the fraction off a large number, and two of them at once are no faster than
        // the division of integers of ARM64.
        if self.words() || how == How::Long && !matches!(self.isa, Isa::Avx2 | Isa::Wasm) {
            return None;
        }
        let q = match self.cut.get(&(a, d)) {
            Some(q) => q.clone(),
            None => {
                let xs = self.floats(a, how)?;
                let q: Vec<Reg> = if self.plan.same(d) && !self.plan.same(a) {
                    let r = self.reciprocal(d, how)?;
                    xs.into_iter().map(|x| self.op(Vop::FMul(l), x, r)).collect()
                } else {
                    let ds = self.floats(d, how)?;
                    let of = |v: &[Reg], i: usize| v[i.min(v.len() - 1)];
                    (0..xs.len().max(ds.len())).map(|i| self.op(Vop::FDiv(l), of(&xs, i), of(&ds, i))).collect()
                };
                let q = self.whole_numbers(&q, how);
                if !self.front {
                    self.cut.insert((a, d), q.clone());
                }
                q
            }
        };
        if how == How::Long {
            // Still floats, without a fraction.
            let mut q = q;
            if rem {
                let (xs, ds) = (self.floats(a, how)?, self.floats(d, how)?);
                let of = |v: &[Reg], i: usize| v[i.min(v.len() - 1)];
                for (i, q) in q.iter_mut().enumerate() {
                    let whole = self.op(Vop::FMul(l), *q, of(&ds, i));
                    *q = self.op(Vop::FSub(l), of(&xs, i), whole);
                }
            }
            let up = self.splat(SHIFTED, 8);
            return Some(
                q.into_iter()
                    .map(|q| {
                        let q = self.op(Vop::FAdd(l), q, up);
                        self.op(Vop::Sub(Lane::W8), q, up)
                    })
                    .collect(),
            );
        }
        if !rem {
            return Some(q);
        }
        let (xs, ds) = (self.rep(a, 4)?, self.rep(d, 4)?);
        let of = |v: &[Reg], i: usize| v[i.min(v.len() - 1)];
        (0..q.len())
            .map(|i| {
                let whole = self.multiply(q[i], of(&ds, i), 4, crate::range::ALL, crate::range::ALL)?;
                Some(self.op(Vop::Sub(Lane::W4), of(&xs, i), whole))
            })
            .collect()
    }

    /// Floats without their fractions: as integers of 32 bits, or for `Long` as floats.
    fn whole_numbers(&mut self, q: &[Reg], how: How) -> Vec<Reg> {
        match how {
            How::Single => q.iter().map(|q| self.op(Vop::ToI32(Lane::W4), *q, NO)).collect(),
            How::Long => q.iter().map(|q| self.op(Vop::Round(Lane::W8, 3), *q, NO)).collect(),
            How::Double => {
                let one = |s: &mut Self, q: Reg| s.op(if s.neon() { Vop::ToI64 } else { Vop::ToI32(Lane::W8) }, q, NO);
                let halves: Vec<Reg> = q.iter().map(|q| one(self, *q)).collect();
                // In every lane, if there is one number for all.
                let pairs: Vec<(Reg, Reg)> = halves.chunks(2).map(|c| (c[0], c[c.len() - 1])).collect();
                pairs
                    .into_iter()
                    .map(|(a, b)| match self.isa {
                        Isa::Neon => self.op(Vop::Even(Lane::W4), a, b),
                        Isa::Avx2 => self.op(Vop::Join, a, b),
                        _ => self.op(Vop::UnpackLow(Lane::W8), a, b),
                    })
                    .collect()
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The quotients by both ways, in one kind of float: by dividing, and by multiplying.
    fn both(x: i64, d: i64, single: bool) -> [i64; 2] {
        if single {
            let (a, b) = (x as f32, d as f32);
            [(a / b) as i64, (a * f32::from_bits((1.0 / b).to_bits() + 1)) as i64]
        } else {
            let (a, b) = (x as f64, d as f64);
            [(a / b) as i64, (a * f64::from_bits((1.0 / b).to_bits() + 1)) as i64]
        }
    }

    fn holds(x: i64, d: i64, single: bool) {
        for (x, d) in [(x, d), (-x, d), (x, -d), (-x, -d)] {
            assert_eq!(both(x, d, single), [x / d; 2], "{x} / {d}, single: {single}");
        }
    }

    /// A multiple of the divisor and the number below it are the ones that rounding could get wrong.
    #[test]
    fn quotients_of_floats_are_those_of_the_integers() {
        for (single, most) in [(true, MOST_SINGLE), (false, i64::from(i32::MAX) + 1), (false, MOST)] {
            let mut n = 1u64;
            let mut next = |below: i64| {
                n = n.wrapping_mul(0x5851_F42D_4C95_7F2D).wrapping_add(0x1405_7B7E_F767_814F);
                1 + (n >> 13) as i64 % below
            };
            let near = |k: i64| [k - 1, k, k + 1].into_iter().filter(|k| (1..=most).contains(k));
            let powers = (0..most.trailing_zeros() + 1).flat_map(|k| near(1 << k)).chain((1..200).flat_map(|k| near(most / k)));
            let mut divisors: Vec<i64> = powers.chain(1..1500).collect();
            divisors.extend((0..60_000).map(|k| next(most >> (k % most.trailing_zeros()))));
            for d in divisors {
                holds(most, d, single);
                for k in [1, 2, 3, most / d, most / d / 2, next(most / d), next(most / d), next(most / d)] {
                    for x in [k * d - 1, k * d, k * d + 1] {
                        if (0..=most).contains(&x) {
                            holds(x, d, single);
                        }
                    }
                }
            }
        }
    }

    /// Every divisor there is for the shorter floats, with the multiple that is nearest to the limit.
    #[test]
    fn every_small_divisor() {
        for d in 1..=MOST_SINGLE {
            let x = MOST_SINGLE / d * d;
            holds(x, d, true);
            holds(x - 1, d, true);
        }
    }
}
