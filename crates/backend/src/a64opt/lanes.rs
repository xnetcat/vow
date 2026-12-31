//! Operations on vectors in ARM64: [`Inst::Lanes`](crate::mir::Inst::Lanes), whose meaning is
//! `simd/lanewise.rs`. NEON has nearly all of them; what is missing is a shift to the right by a number that
//! is not known (it is one to the left by the negative number) and the highest bits of all lanes.

use crate::a64::neon::{self, Bits, V3, VF2, VF3};
use crate::a64::{self, F1};
use crate::simd::lanewise::{Act, Lanewise};
use vow_ir::{Lanes, SimdOp};

use super::{FTEMP, X16, ZR};

#[cfg(test)]
mod tests;

/// Where an operand is.
#[derive(Clone, Copy, Debug)]
pub(super) enum Arg {
    R(u8),
    /// A shift by this number, or an operand that is not there.
    Count(i64),
}

/// The instructions for `d = what(args)`. Of the registers they change `d`, [`FTEMP`] and [`X16`] only.
pub(super) fn lanes(what: Lanewise, d: u8, args: [Arg; 3]) -> Vec<u32> {
    debug_assert!(!what.wide, "`simd::lanewise::lower` makes halves");
    let Lanewise { act, lanes, .. } = what;
    let l = lanes.bytes().trailing_zeros() as u8;
    let signed = lanes != Lanes::U8;
    let double = lanes == Lanes::F64;
    let r = |k: usize| if let Arg::R(r) = args[k] { r } else { ZR };
    let (a, b, c) = (r(0), r(1), r(2));
    let int = |op: V3, n: u8, m: u8| vec![neon::three(op, l, d, n, m)];
    let float = |op: VF3, n: u8, m: u8| vec![neon::float3(op, double, d, n, m)];
    let of = |yes: bool, x: V3, y: V3| if yes { x } else { y };
    let op = match act {
        Act::Ir(op) => op,
        Act::Spread => return vec![neon::shr(true, l, d, a, 8 * lanes.bytes() as u8 - 1)],
        Act::AndNot => return vec![neon::bits(Bits::Bic, d, b, a)],
        Act::Blend if d == b => return vec![neon::bits(Bits::Bif, d, c, a)],
        Act::Blend if d == c => return vec![neon::bits(Bits::Bit, d, b, a)],
        Act::Blend => return [neon::mov(d, a), neon::bits(Bits::Bsl, d, b, c)][usize::from(d == a)..].to_vec(),
        Act::Sum => {
            // Sums of neighbours until the lowest lane, or for bytes each of the two lowest, has all.
            let steps = if l == 0 { 3 } else { 4 - l };
            let mut out: Vec<u32> = (0..steps)
                .map(|k| neon::three(V3::Pairs, l, FTEMP, if k == 0 { a } else { FTEMP }, if k == 0 { a } else { FTEMP }))
                .collect();
            out.push(neon::first(false, l.max(1), d, FTEMP));
            return out;
        }
        Act::SumBoth => {
            // Sums of neighbours: 16, those of `a` first, then 8 and then 4.
            let pairs = |n: u8, m: u8| neon::three(V3::Pairs, 0, FTEMP, n, m);
            return vec![pairs(a, b), pairs(FTEMP, FTEMP), pairs(FTEMP, FTEMP), neon::first(false, 2, d, FTEMP)];
        }
        Act::Repeat | Act::Table | Act::Steps => unreachable!("not for ARM64"),
    };
    match op {
        SimdOp::Splat => match lanes {
            Lanes::F64 => vec![neon::dup_lane(3, d, a, 0)],
            Lanes::F32 => vec![a64::float1(F1::Narrow, d, a), neon::dup_lane(2, d, d, 0)],
            _ => vec![neon::dup(l, d, a)],
        },
        SimdOp::Add if lanes.float() => float(VF3::Add, a, b),
        SimdOp::Sub if lanes.float() => float(VF3::Sub, a, b),
        SimdOp::Mul if lanes.float() => float(VF3::Mul, a, b),
        SimdOp::Div => float(VF3::Div, a, b),
        SimdOp::Min if lanes.float() => float(VF3::Min, a, b),
        SimdOp::Max if lanes.float() => float(VF3::Max, a, b),
        SimdOp::Eq if lanes.float() => float(VF3::Eq, a, b),
        SimdOp::Lt if lanes.float() => float(VF3::Gt, b, a),
        SimdOp::Le => float(VF3::Ge, b, a),
        SimdOp::Add => int(V3::Add, a, b),
        SimdOp::Sub => int(V3::Sub, a, b),
        SimdOp::AddSat => int(of(signed, V3::AddSatS, V3::AddSatU), a, b),
        SimdOp::SubSat => int(of(signed, V3::SubSatS, V3::SubSatU), a, b),
        SimdOp::Mul => int(V3::Mul, a, b),
        SimdOp::Min => int(of(signed, V3::MinS, V3::MinU), a, b),
        SimdOp::Max => int(of(signed, V3::MaxS, V3::MaxU), a, b),
        SimdOp::Eq => int(V3::Eq, a, b),
        SimdOp::Lt => int(of(signed, V3::Greater, V3::GreaterU), b, a),
        SimdOp::And => vec![neon::bits(Bits::And, d, a, b)],
        SimdOp::Or => vec![neon::bits(Bits::Or, d, a, b)],
        SimdOp::Xor => vec![neon::bits(Bits::Xor, d, a, b)],
        SimdOp::Shl | SimdOp::ShrU | SimdOp::ShrS => match args[1] {
            Arg::Count(0) => vec![neon::mov(d, a)],
            Arg::Count(k) if op == SimdOp::Shl => vec![neon::shl(l, d, a, k as u8)],
            Arg::Count(k) => vec![neon::shr(op == SimdOp::ShrS, l, d, a, k as u8)],
            Arg::R(count) => {
                let shift = of(op == SimdOp::ShrS, V3::ShiftS, V3::ShiftU);
                let mut out = Vec::new();
                let mut by = count;
                if op != SimdOp::Shl {
                    out.push(a64::sub(X16, ZR, count));
                    by = X16;
                }
                out.extend([neon::dup(l, FTEMP, by), neon::three(shift, l, d, a, FTEMP)]);
                out
            }
        },
        SimdOp::Neg => vec![neon::float2(VF2::Neg, double, d, a)],
        SimdOp::Abs => vec![neon::float2(VF2::Abs, double, d, a)],
        SimdOp::Sqrt => vec![neon::float2(VF2::Sqrt, double, d, a)],
        SimdOp::OfInt => vec![neon::float2(VF2::FromInt, false, d, a)],
        SimdOp::Shuffle => vec![neon::table(d, a, b)],
        SimdOp::Narrow => {
            // The first half is written before `b` is read.
            let to = if d == b { FTEMP } else { d };
            let half = |high: bool, n: u8| {
                if lanes == Lanes::F32 {
                    neon::narrow_float(high, to, n)
                } else {
                    neon::narrow(signed, high, l, to, n)
                }
            };
            let mut out = vec![half(false, a), half(true, b)];
            if to != d {
                out.push(neon::mov(d, to));
            }
            out
        }
        SimdOp::WidenLow | SimdOp::WidenHigh => {
            let high = op == SimdOp::WidenHigh;
            vec![if double { neon::widen_float(high, d, a) } else { neon::extend(lanes != Lanes::I16, high, l - 1, d, a, 0) }]
        }
        _ => unreachable!("{what:?} is made of others"),
    }
}
