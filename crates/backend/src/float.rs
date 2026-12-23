//! The operations on `F64`, computed as the IR defines them (see the module comment of
//! `vow-ir`). The interpreter and the optimiser's constant folding use these, so a folded
//! constant is what the interpreter gives; the emitters are tested against them.
//!
//! Rust's `f64` arithmetic is IEEE 754 binary64 in the default rounding mode, on the
//! compiler's own machine as on every target, except for the bits of a NaN, which it leaves
//! open. Every result here is therefore made canonical.

use vow_ir::PrimOp;

/// The bits of a NaN that a program can see.
pub(crate) const NAN: u64 = 0x7ff8_0000_0000_0000;

/// The bits of `x`, with one pattern for every NaN.
pub(crate) fn bits(x: f64) -> u64 {
    if x.is_nan() {
        NAN
    } else {
        x.to_bits()
    }
}

/// `FLoad32`: the number with these binary32 bits, which binary64 has, too.
pub(crate) fn from_f32(x: u32) -> u64 {
    bits(f64::from(f32::from_bits(x)))
}

/// `FStore32`: the bits of the nearest binary32 number, ties to even.
pub(crate) fn to_f32(x: u64) -> u32 {
    let y = f64::from_bits(x) as f32;
    if y.is_nan() {
        0x7fc0_0000
    } else {
        y.to_bits()
    }
}

/// `FMin`: NaN if either operand is, and `-0.0` below `0.0`.
pub(crate) fn min(a: f64, b: f64) -> f64 {
    if a.is_nan() || b.is_nan() {
        f64::NAN
    } else if a == b {
        // Equal numbers differ at most in the sign of a zero.
        f64::from_bits(a.to_bits() | b.to_bits())
    } else if a < b {
        a
    } else {
        b
    }
}

/// `FMax`: NaN if either operand is, and `0.0` above `-0.0`.
pub(crate) fn max(a: f64, b: f64) -> f64 {
    if a.is_nan() || b.is_nan() {
        f64::NAN
    } else if a == b {
        f64::from_bits(a.to_bits() & b.to_bits())
    } else if a > b {
        a
    } else {
        b
    }
}

/// The bits of the result of a binary operation on numbers, or `None` for another operation.
pub(crate) fn binary(op: PrimOp, a: u64, b: u64) -> Option<u64> {
    let (a, b) = (f64::from_bits(a), f64::from_bits(b));
    Some(bits(match op {
        PrimOp::FAdd => a + b,
        PrimOp::FSub => a - b,
        PrimOp::FMul => a * b,
        PrimOp::FDiv => a / b,
        PrimOp::FMin => min(a, b),
        PrimOp::FMax => max(a, b),
        _ => return None,
    }))
}

/// The bits of the result of a unary operation on a number, or `None` for another operation.
pub(crate) fn unary(op: PrimOp, a: u64) -> Option<u64> {
    let x = f64::from_bits(a);
    Some(bits(match op {
        PrimOp::FSqrt => x.sqrt(),
        PrimOp::FAbs => x.abs(),
        PrimOp::FNeg => -x,
        PrimOp::FFloor => x.floor(),
        PrimOp::FCeil => x.ceil(),
        PrimOp::FTrunc => x.trunc(),
        PrimOp::FNearest => x.round_ties_even(),
        PrimOp::FRound32 => f64::from(x as f32),
        _ => return None,
    }))
}

/// The result of a comparison, or `None` for another operation.
pub(crate) fn compare(op: PrimOp, a: u64, b: u64) -> Option<bool> {
    let (a, b) = (f64::from_bits(a), f64::from_bits(b));
    Some(match op {
        PrimOp::FEq => a == b,
        PrimOp::FLt => a < b,
        PrimOp::FLe => a <= b,
        _ => return None,
    })
}

/// `FFromI64`.
pub(crate) fn from_i64(n: i64) -> u64 {
    (n as f64).to_bits()
}

/// `FToI64`: Rust's conversion truncates and saturates, and gives 0 for NaN.
pub(crate) fn to_i64(a: u64) -> i64 {
    f64::from_bits(a) as i64
}

#[cfg(test)]
mod tests {
    use super::*;

    fn b(x: f64) -> u64 {
        x.to_bits()
    }

    #[test]
    fn min_and_max_order_zeros_and_spread_nan() {
        for (x, y) in [(0.0, -0.0), (-0.0, 0.0)] {
            assert_eq!(binary(PrimOp::FMin, b(x), b(y)), Some(b(-0.0)));
            assert_eq!(binary(PrimOp::FMax, b(x), b(y)), Some(b(0.0)));
        }
        for op in [PrimOp::FMin, PrimOp::FMax, PrimOp::FAdd, PrimOp::FSub, PrimOp::FMul, PrimOp::FDiv] {
            for nan in [NAN, 0xfff0_0000_0000_0001, u64::MAX] {
                assert_eq!(binary(op, nan, b(1.0)), Some(NAN));
                assert_eq!(binary(op, b(f64::INFINITY), nan), Some(NAN));
            }
        }
        assert_eq!(binary(PrimOp::FMin, b(1.0), b(2.0)), Some(b(1.0)));
        assert_eq!(binary(PrimOp::FMax, b(1.0), b(2.0)), Some(b(2.0)));
    }

    #[test]
    fn rounding_keeps_the_sign_and_breaks_ties_to_even() {
        for (op, x, want) in [
            (PrimOp::FFloor, -0.5, -1.0),
            (PrimOp::FFloor, 0.5, 0.0),
            (PrimOp::FFloor, -0.0, -0.0),
            (PrimOp::FCeil, -0.5, -0.0),
            (PrimOp::FCeil, 0.5, 1.0),
            (PrimOp::FTrunc, -0.9, -0.0),
            (PrimOp::FNearest, 0.5, 0.0),
            (PrimOp::FNearest, 1.5, 2.0),
            (PrimOp::FNearest, 2.5, 2.0),
            (PrimOp::FNearest, -0.5, -0.0),
            (PrimOp::FNearest, 0.49999999999999994, 0.0),
            (PrimOp::FNearest, 4503599627370497.5, 4503599627370498.0),
            (PrimOp::FFloor, f64::INFINITY, f64::INFINITY),
        ] {
            assert_eq!(unary(op, b(x)), Some(b(want)), "{op:?} {x}");
        }
        assert_eq!(unary(PrimOp::FNeg, NAN), Some(NAN));
        assert_eq!(unary(PrimOp::FSqrt, b(-1.0)), Some(NAN));
        assert_eq!(unary(PrimOp::FSqrt, b(-0.0)), Some(b(-0.0)));
    }

    #[test]
    fn conversions_saturate_and_round() {
        assert_eq!(to_i64(NAN), 0);
        assert_eq!(to_i64(b(f64::INFINITY)), i64::MAX);
        assert_eq!(to_i64(b(f64::NEG_INFINITY)), i64::MIN);
        assert_eq!(to_i64(b(9223372036854775808.0)), i64::MAX);
        assert_eq!(to_i64(b(-9223372036854775808.0)), i64::MIN);
        assert_eq!(to_i64(b(-1.9)), -1);
        assert_eq!(from_i64(i64::MAX), b(9223372036854775808.0));
        assert_eq!(from_i64((1 << 53) + 1), b(9007199254740992.0));
        assert_eq!(from_i64((1 << 53) + 3), b(9007199254740996.0));
    }
}
