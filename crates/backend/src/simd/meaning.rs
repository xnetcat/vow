//! What the operations on vectors mean, lane by lane, as `vow-ir` says it (`simd.rs`). The reference
//! interpreter runs this; it is written for being read, and the other ways to compute an operation
//! (`scalar.rs`, and the instructions of each target) are compared with it.

use crate::float;
use vow_ir::{Lanes, PrimOp, SimdOp};

/// The bytes of a `V128`, or of half a `V256`.
pub(crate) type Half = [u8; 16];

/// The number in a lane: an integer, or the bits of an `F64`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Num {
    Int(i64),
    Float(u64),
}

/// The number in lane `k`.
pub(crate) fn get(lanes: Lanes, x: &Half, k: usize) -> Num {
    let size = lanes.bytes() as usize;
    let mut bytes = [0u8; 8];
    bytes[..size].copy_from_slice(&x[k * size..][..size]);
    let raw = u64::from_le_bytes(bytes);
    match lanes {
        Lanes::U8 => Num::Int(raw as i64),
        Lanes::I16 => Num::Int(i64::from(raw as i16)),
        Lanes::I32 => Num::Int(i64::from(raw as i32)),
        Lanes::I64 => Num::Int(raw as i64),
        Lanes::F32 => Num::Float(float::bits(f64::from_bits(float::from_f32(raw as u32)))),
        Lanes::F64 => Num::Float(float::bits(f64::from_bits(raw))),
    }
}

/// Puts `n` into lane `k`: the low bits of an integer, or a float rounded to the format of the lane.
pub(crate) fn set(lanes: Lanes, x: &mut Half, k: usize, n: Num) {
    let size = lanes.bytes() as usize;
    let raw = match (n, lanes) {
        (Num::Int(n), _) => n as u64,
        (Num::Float(f), Lanes::F32) => u64::from(float::to_f32(f)),
        (Num::Float(f), _) => f,
    };
    x[k * size..][..size].copy_from_slice(&raw.to_le_bytes()[..size]);
}

/// The vector whose lane `k` is `f(k)`.
fn each(lanes: Lanes, mut f: impl FnMut(usize) -> Num) -> Half {
    let mut out = [0; 16];
    for k in 0..lanes.count() as usize {
        set(lanes, &mut out, k, f(k));
    }
    out
}

pub(crate) fn splat(lanes: Lanes, n: Num) -> Half {
    each(lanes, |_| n)
}

/// Whether the highest bit of lane `k` is 1.
fn sign(lanes: Lanes, x: &Half, k: usize) -> bool {
    let size = lanes.bytes() as usize;
    x[k * size + size - 1] >> 7 == 1
}

/// Bit `k` is the highest bit of lane `k`.
pub(crate) fn bits(lanes: Lanes, x: &Half) -> i64 {
    (0..lanes.count() as usize).map(|k| i64::from(sign(lanes, x, k)) << k).sum()
}

/// The least and the greatest number of an integer lane.
fn range(lanes: Lanes) -> (i64, i64) {
    match lanes {
        Lanes::U8 => (0, 255),
        Lanes::I16 => (i16::MIN.into(), i16::MAX.into()),
        Lanes::I32 => (i32::MIN.into(), i32::MAX.into()),
        _ => (i64::MIN, i64::MAX),
    }
}

/// `op` on two integers. Whether a comparison holds is -1 or 0.
fn ints(op: SimdOp, lanes: Lanes, a: i64, b: i64) -> Option<i64> {
    let (least, most) = range(lanes);
    let mask = |b: bool| -i64::from(b);
    Some(match op {
        SimdOp::Add => a.wrapping_add(b),
        SimdOp::Sub => a.wrapping_sub(b),
        SimdOp::AddSat => (a + b).clamp(least, most),
        SimdOp::SubSat => (a - b).clamp(least, most),
        SimdOp::Mul => a.wrapping_mul(b),
        SimdOp::Min => a.min(b),
        SimdOp::Max => a.max(b),
        SimdOp::Eq => mask(a == b),
        SimdOp::Lt => mask(a < b),
        SimdOp::And => a & b,
        SimdOp::Or => a | b,
        SimdOp::Xor => a ^ b,
        _ => return None,
    })
}

/// `op` on two floats. One operation on binary32 numbers, computed with 53 bits and then rounded to 24, is
/// the operation rounded once (docs/VECTORS.md).
fn floats(op: SimdOp, a: u64, b: u64) -> Option<Num> {
    let scalar = match op {
        SimdOp::Add => PrimOp::FAdd,
        SimdOp::Sub => PrimOp::FSub,
        SimdOp::Mul => PrimOp::FMul,
        SimdOp::Div => PrimOp::FDiv,
        SimdOp::Min => PrimOp::FMin,
        SimdOp::Max => PrimOp::FMax,
        SimdOp::Eq => PrimOp::FEq,
        SimdOp::Lt => PrimOp::FLt,
        SimdOp::Le => PrimOp::FLe,
        _ => return None,
    };
    match (float::binary(scalar, a, b), float::compare(scalar, a, b)) {
        (Some(r), _) => Some(Num::Float(r)),
        (_, Some(r)) => Some(Num::Int(-i64::from(r))),
        _ => None,
    }
}

/// An operation on two vectors.
pub(crate) fn binary(op: SimdOp, lanes: Lanes, a: &Half, b: &Half) -> Option<Half> {
    match op {
        SimdOp::Shuffle => {
            let at = |k: usize| usize::from(b[k]);
            return Some(std::array::from_fn(|k| if at(k) < 16 { a[at(k)] } else { 0 }));
        }
        SimdOp::Narrow => {
            let from = lanes.double()?;
            let n = from.count() as usize;
            let (least, most) = range(lanes);
            return Some(each(lanes, |k| match if k < n { get(from, a, k) } else { get(from, b, k - n) } {
                Num::Int(x) => Num::Int(x.clamp(least, most)),
                x => x,
            }));
        }
        _ => {}
    }
    let mut out = [0; 16];
    for k in 0..lanes.count() as usize {
        let n = match (get(lanes, a, k), get(lanes, b, k)) {
            (Num::Int(x), Num::Int(y)) => Num::Int(ints(op, lanes, x, y)?),
            (Num::Float(x), Num::Float(y)) => floats(op, x, y)?,
            _ => return None,
        };
        // A comparison of floats gives lanes full of ones, which are no float.
        let as_int = if lanes.float() && matches!(n, Num::Int(_)) {
            if lanes == Lanes::F32 {
                Lanes::I32
            } else {
                Lanes::I64
            }
        } else {
            lanes
        };
        set(as_int, &mut out, k, n);
    }
    Some(out)
}

/// An operation on one vector.
pub(crate) fn unary(op: SimdOp, lanes: Lanes, a: &Half) -> Option<Half> {
    let float = |op: PrimOp| {
        Some(each(lanes, |k| match get(lanes, a, k) {
            Num::Float(x) => Num::Float(float::unary(op, x).expect("an operation on one float")),
            n => n,
        }))
    };
    match op {
        SimdOp::Not => Some(a.map(|x| !x)),
        SimdOp::Neg => float(PrimOp::FNeg),
        SimdOp::Abs => float(PrimOp::FAbs),
        SimdOp::Sqrt => float(PrimOp::FSqrt),
        SimdOp::WidenLow => lanes.half().map(|from| each(lanes, |k| get(from, a, k))),
        SimdOp::WidenHigh => lanes.half().map(|from| each(lanes, |k| get(from, a, k + lanes.count() as usize))),
        SimdOp::OfInt => Some(each(lanes, |k| match get(Lanes::I32, a, k) {
            Num::Int(n) => Num::Float(float::from_i64(n)),
            n => n,
        })),
        _ => None,
    }
}

/// Every lane shifted by `count` modulo its size.
pub(crate) fn shift(op: SimdOp, lanes: Lanes, a: &Half, count: i64) -> Option<Half> {
    let by = count as u32 & (lanes.bits() - 1);
    let low = u64::MAX >> (64 - lanes.bits());
    matches!(op, SimdOp::Shl | SimdOp::ShrU | SimdOp::ShrS).then(|| {
        each(lanes, |k| match get(lanes, a, k) {
            Num::Int(x) => Num::Int(match op {
                SimdOp::Shl => x << by,
                SimdOp::ShrU => ((x as u64 & low) >> by) as i64,
                _ => x >> by,
            }),
            n => n,
        })
    })
}

pub(crate) fn select(lanes: Lanes, mask: &Half, a: &Half, b: &Half) -> Half {
    let size = lanes.bytes() as usize;
    std::array::from_fn(|i| if sign(lanes, mask, i / size) { a[i] } else { b[i] })
}
