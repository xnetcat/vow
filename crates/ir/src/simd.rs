//! Vectors: what [`PrimOp::Simd`](crate::PrimOp::Simd) does.
//!
//! A value of [`Ty::V128`](crate::Ty::V128) is 16 bytes and one of [`Ty::V256`](crate::Ty::V256) is
//! 32. Neither says what its bytes are: the operation does, by its [`Lanes`]. Lane `k` is made of the
//! bytes from `k` times the size of a lane on, little endian, on every target: so it is
//! the element that is `k` further on in memory after a load.
//!
//! # What an operation means
//!
//! `x[k]` is lane `k` of `x`. An integer lane is a number: from 0 to 255 for `U8`, and with a sign for
//! the others. Arithmetic on it wraps to the size of the lane. A float lane is a number of the
//! format it is named after, and arithmetic is that of IEEE 754 in this format, rounded once; the
//! rules for NaNs and zeros are those of the scalar operations. A NaN may have any bits.
//!
//! An operation on a `V256` (`wide`) does to each half what the one on a `V128` does to the whole,
//! also those that move values between lanes: `Shuffle`, `Narrow` and the two `Widen`s
//! never move anything from one half to the other. `Load`, `Store`, `Splat`, `Get`, `Set` and `Bits`
//! see all lanes of a `V256` in one row.

use crate::Ty;

/// What the bytes of a vector are for an operation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Lanes {
    /// Numbers from 0 to 255.
    U8,
    /// Integers with a sign.
    I16,
    I32,
    I64,
    /// IEEE 754 binary32 and binary64.
    F32,
    F64,
}

impl Lanes {
    pub const ALL: [Lanes; 6] = [Lanes::U8, Lanes::I16, Lanes::I32, Lanes::I64, Lanes::F32, Lanes::F64];

    /// The size of a lane in bytes.
    pub fn bytes(self) -> u32 {
        match self {
            Lanes::U8 => 1,
            Lanes::I16 => 2,
            Lanes::I32 | Lanes::F32 => 4,
            Lanes::I64 | Lanes::F64 => 8,
        }
    }

    pub fn bits(self) -> u32 {
        8 * self.bytes()
    }

    /// How many there are in 16 bytes.
    pub fn count(self) -> u32 {
        16 / self.bytes()
    }

    pub fn float(self) -> bool {
        matches!(self, Lanes::F32 | Lanes::F64)
    }

    /// The type of the number in a lane.
    pub fn scalar(self) -> Ty {
        if self.float() {
            Ty::F64
        } else {
            Ty::I64
        }
    }

    /// The lanes of half the size with which `Narrow` and `Widen` of these work.
    pub fn half(self) -> Option<Lanes> {
        match self {
            Lanes::I16 => Some(Lanes::U8),
            Lanes::I32 => Some(Lanes::I16),
            Lanes::I64 => Some(Lanes::I32),
            Lanes::F64 => Some(Lanes::F32),
            Lanes::U8 | Lanes::F32 => None,
        }
    }

    /// Those of twice the size.
    pub fn double(self) -> Option<Lanes> {
        Lanes::ALL.into_iter().find(|l| l.half() == Some(self))
    }
}

/// An operation on vectors. `V` below is `V256` if it is wide, else `V128`, and `S` the type of the
/// number in a lane: `F64` for floats, `I64` otherwise.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SimdOp {
    /// `(addr: I64) -> V`: the 16 or 32 bytes from `addr` on, which need not be a multiple of anything
    Load,
    /// `(addr: I64, V) -> Unit`
    Store,
    /// `(S) -> V`: the number in every lane. Of an integer the low bits, and a float is rounded to
    /// the format of the lane.
    Splat,
    /// `(V, lane: I64) -> S`: the number in this lane. The producer guarantees that there is one.
    Get,
    /// `(V, lane: I64, S) -> V`: the vector with this number, as `Splat` takes it, in this lane, which
    /// the producer guarantees to be there
    Set,
    /// `(V, V) -> V`, lane by lane
    Add,
    Sub,
    /// For `U8` and `I16`: the nearest number that fits the lane.
    AddSat,
    SubSat,
    /// Not for `U8` and `I64`.
    Mul,
    /// For floats.
    Div,
    /// Not for `I64`. Of floats as `FMin` and `FMax`.
    Min,
    Max,
    /// `(V, V) -> V`: all bits of the lane are 1 where the comparison holds, else 0
    Eq,
    Lt,
    /// For floats.
    Le,
    /// `(V, V) -> V`, bit by bit. With integer lanes, whose size does not matter.
    And,
    Or,
    Xor,
    /// `(V) -> V`
    Not,
    /// `(V, count: I64) -> V`: every lane by the same count, which is taken modulo the bits of the lane.
    /// For integers; `ShrS`, which repeats the sign, for `I16` and `I32`.
    Shl,
    ShrU,
    ShrS,
    /// `(V) -> V`, for floats
    Neg,
    Abs,
    Sqrt,
    /// `(mask: V, a: V, b: V) -> V`: the lane of `a` where the highest bit of the lane of `mask` is 1, else that of `b`
    Select,
    /// `(V) -> I64`: bit `k` is the highest bit of lane `k`, and the others are 0. For integers.
    Bits,
    /// `(V, at: V) -> V`: `x[at[k]]` in lane `k`, or 0 where `at[k]` is above 15. For `U8`.
    Shuffle,
    /// `(a: V, b: V) -> V`: the lanes of `a` and then those of `b`, which are twice as large, in lanes of
    /// this kind: the nearest number that fits, or for `F32` the number rounded. For those that have a
    /// [`Lanes::double`].
    Narrow,
    /// `(V) -> V`: the lower or the upper half of the lanes, which are half as large, in lanes of this
    /// kind, with the same numbers. For those that have a [`Lanes::half`].
    WidenLow,
    WidenHigh,
    /// `(V) -> V`: for `F32`, the numbers of lanes that are `I32`, rounded to the nearest, ties to even
    OfInt,
    /// `(V256) -> V128`: the lower half, with the lanes from 0 on, and the upper one
    Low,
    High,
    /// `(low: V128, high: V128) -> V256`
    Join,
}

impl SimdOp {
    pub const ALL: [SimdOp; 36] = [
        SimdOp::Load,
        SimdOp::Store,
        SimdOp::Splat,
        SimdOp::Get,
        SimdOp::Set,
        SimdOp::Add,
        SimdOp::Sub,
        SimdOp::AddSat,
        SimdOp::SubSat,
        SimdOp::Mul,
        SimdOp::Div,
        SimdOp::Min,
        SimdOp::Max,
        SimdOp::Eq,
        SimdOp::Lt,
        SimdOp::Le,
        SimdOp::And,
        SimdOp::Or,
        SimdOp::Xor,
        SimdOp::Not,
        SimdOp::Shl,
        SimdOp::ShrU,
        SimdOp::ShrS,
        SimdOp::Neg,
        SimdOp::Abs,
        SimdOp::Sqrt,
        SimdOp::Select,
        SimdOp::Bits,
        SimdOp::Shuffle,
        SimdOp::Narrow,
        SimdOp::WidenLow,
        SimdOp::WidenHigh,
        SimdOp::OfInt,
        SimdOp::Low,
        SimdOp::High,
        SimdOp::Join,
    ];
}

/// An operation with the lanes and the size of its vectors.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Simd {
    pub op: SimdOp,
    pub lanes: Lanes,
    /// On 32 bytes.
    pub wide: bool,
}

impl Simd {
    /// Whether there is this operation.
    pub fn exists(self) -> bool {
        use Lanes::{F32, I16, I32, I64, U8};
        let l = self.lanes;
        match self.op {
            SimdOp::Load | SimdOp::Store | SimdOp::Splat | SimdOp::Get | SimdOp::Set | SimdOp::Add | SimdOp::Sub => true,
            SimdOp::Eq | SimdOp::Lt | SimdOp::Select => true,
            SimdOp::AddSat | SimdOp::SubSat => matches!(l, U8 | I16),
            SimdOp::Mul => !matches!(l, U8 | I64),
            SimdOp::Min | SimdOp::Max => l != I64,
            SimdOp::Div | SimdOp::Le | SimdOp::Neg | SimdOp::Abs | SimdOp::Sqrt => l.float(),
            SimdOp::And | SimdOp::Or | SimdOp::Xor | SimdOp::Not | SimdOp::Shl | SimdOp::ShrU | SimdOp::Bits => !l.float(),
            SimdOp::ShrS => matches!(l, I16 | I32),
            SimdOp::Shuffle => l == U8,
            SimdOp::Narrow => matches!(l, U8 | I16 | F32),
            SimdOp::WidenLow | SimdOp::WidenHigh => l.half().is_some(),
            SimdOp::OfInt => l == F32,
            SimdOp::Low | SimdOp::High | SimdOp::Join => self.wide,
        }
    }

    /// Every operation there is.
    pub fn all() -> impl Iterator<Item = Simd> {
        let shapes = [false, true].into_iter().flat_map(|wide| Lanes::ALL.into_iter().map(move |lanes| (lanes, wide)));
        shapes.flat_map(|(lanes, wide)| SimdOp::ALL.into_iter().map(move |op| Simd { op, lanes, wide })).filter(|s| s.exists())
    }

    /// The type of the vectors it works on.
    pub fn vector(self) -> Ty {
        if self.wide {
            Ty::V256
        } else {
            Ty::V128
        }
    }

    /// The types of the operands and of the result.
    pub fn signature(self) -> (&'static [Ty], Ty) {
        macro_rules! sig {
            ($v:expr, $s:expr) => {
                match self.op {
                    SimdOp::Load => (&[Ty::I64], $v),
                    SimdOp::Store => (&[Ty::I64, $v], Ty::Unit),
                    SimdOp::Splat => (&[$s], $v),
                    SimdOp::Get => (&[$v, Ty::I64], $s),
                    SimdOp::Set => (&[$v, Ty::I64, $s], $v),
                    SimdOp::Not | SimdOp::Neg | SimdOp::Abs | SimdOp::Sqrt | SimdOp::WidenLow | SimdOp::WidenHigh | SimdOp::OfInt => {
                        (&[$v], $v)
                    }
                    SimdOp::Shl | SimdOp::ShrU | SimdOp::ShrS => (&[$v, Ty::I64], $v),
                    SimdOp::Select => (&[$v, $v, $v], $v),
                    SimdOp::Bits => (&[$v], Ty::I64),
                    SimdOp::Low | SimdOp::High => (&[Ty::V256], Ty::V128),
                    SimdOp::Join => (&[Ty::V128, Ty::V128], Ty::V256),
                    _ => (&[$v, $v], $v),
                }
            };
        }
        match (self.wide, self.lanes.float()) {
            (false, false) => sig!(Ty::V128, Ty::I64),
            (false, true) => sig!(Ty::V128, Ty::F64),
            (true, false) => sig!(Ty::V256, Ty::I64),
            (true, true) => sig!(Ty::V256, Ty::F64),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_operation_is_listed_once() {
        let all: Vec<Simd> = Simd::all().collect();
        for (i, s) in all.iter().enumerate() {
            assert!(!all[..i].contains(s), "{s:?}");
        }
        // Each kind of operation is there for some lanes.
        for op in SimdOp::ALL {
            assert!(all.iter().any(|s| s.op == op), "{op:?}");
        }
    }
}
