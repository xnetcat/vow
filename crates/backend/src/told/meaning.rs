//! What each instruction means (`vow_validate::meaning`), in the words of the validator. Only names change here: how an emitter
//! does it is nothing that this may know.

use crate::a64::{Else, Shift};
use crate::a64low::ArmOp;
use crate::mir::{min_max, BinOp, Cc, Cond, ConvOp, Elem, FBinOp, FUnOp, Inst, WideOp};
use crate::simd::lanewise::{Act, Lanewise};
use crate::single::SingleOp;
use vow_ir::{Lanes, SimdOp};
use vow_validate::meaning::{Asks, Lane, LaneOp, Meaning, Other, Real, RealOne, Whole};
use vow_validate::{Is, Test};

fn whole(op: BinOp) -> Whole {
    match op {
        BinOp::Add => Whole::Add,
        BinOp::Sub => Whole::Sub,
        BinOp::Mul => Whole::Mul,
        BinOp::And => Whole::And,
        BinOp::Or => Whole::Or,
        BinOp::Xor => Whole::Xor,
        BinOp::Shl => Whole::Shl,
        BinOp::ShrU => Whole::ShrU,
        BinOp::ShrS => Whole::ShrS,
        BinOp::Rotl => Whole::Rotate,
        BinOp::Rotl32 => Whole::Rotate32,
    }
}

fn real(op: FBinOp) -> Real {
    match op {
        FBinOp::Add => Real::Add,
        FBinOp::Sub => Real::Sub,
        FBinOp::Mul => Real::Mul,
        FBinOp::Div => Real::Div,
        FBinOp::Min => Real::Min,
        FBinOp::Max => Real::Max,
    }
}

fn one(op: FUnOp) -> RealOne {
    match op {
        FUnOp::Sqrt => RealOne::Root,
        FUnOp::Abs => RealOne::Abs,
        FUnOp::Neg => RealOne::Neg,
        FUnOp::Floor => RealOne::Down,
        FUnOp::Ceil => RealOne::Up,
        FUnOp::Trunc => RealOne::Cut,
        FUnOp::Nearest => RealOne::Nearest,
        FUnOp::Narrow => RealOne::Single,
    }
}

/// The question that a condition asks between floats, if it is one about them.
pub(super) fn real_test(cc: Cc) -> Option<Asks> {
    let (is, not) = match cc {
        Cc::FEq => (Is::Same, false),
        Cc::FNe => (Is::Same, true),
        Cc::FLt => (Is::Less, false),
        Cc::FNlt => (Is::Less, true),
        Cc::FLe => (Is::LessOrSame, false),
        Cc::FNle => (Is::LessOrSame, true),
        _ => return None,
    };
    Some(Asks::Real { is, not })
}

fn asks(test: Option<Test>, cond: &Cond) -> Option<Asks> {
    test.map(|t| Asks::Whole(Test { made: false, ..t })).or_else(|| real_test(cond.cc))
}

/// `test`: the condition of `i`, if it is one between integers. `zero`: a division by zero ends the program. `small`: this
/// is one of numbers that are both known to be below 2^32.
pub(super) fn of(i: &Inst, test: Option<Test>, zero: bool, small: bool) -> Meaning {
    match i {
        Inst::Bin { op, .. } | Inst::Exact { op, .. } | Inst::Fits { op, .. } => Meaning::Whole(whole(*op)),
        Inst::BinMem { op, .. } | Inst::Update { op, .. } => Meaning::Whole(whole(*op)),
        Inst::Div { rem, .. } => Meaning::Divide { rest: *rem, small, zero },
        Inst::DivWide { .. } => Meaning::DivideWide,
        Inst::MulHi { k, .. } => Meaning::HighOf(*k),
        Inst::MulHigh { .. } => Meaning::High { signed: false },
        Inst::Ctz { zero, .. } => Meaning::ZerosBelow { zero: *zero },
        Inst::Set { cond, .. } => asks(test, cond).map_or(Meaning::Elsewhere, Meaning::Ask),
        // Its operands are only those two.
        Inst::Select { cond, t, f, .. } if min_max(*cond, *t, *f).is_some() => {
            Meaning::Pick { more: min_max(*cond, *t, *f).is_some_and(|(op, ..)| op == FBinOp::Max) }
        }
        Inst::Select { cond, .. } => asks(test, cond).map_or(Meaning::Elsewhere, |a| Meaning::Choose(a, Other::Same)),
        Inst::FBin { op, .. } | Inst::FBinMem { op, .. } => Meaning::Real(real(*op)),
        Inst::FUn { op, .. } => Meaning::RealOne(one(*op)),
        Inst::Conv { op, .. } => match op {
            ConvOp::FromInt => Meaning::FromInt,
            ConvOp::ToInt => Meaning::ToInt,
            // It is a move, which is followed.
            ConvOp::ToBits | ConvOp::FromBits => Meaning::Elsewhere,
        },
        Inst::LoadAs { elem: Elem::F32, .. } => Meaning::LoadSingle,
        Inst::LoadAs { elem: Elem::Single, .. } => Meaning::LoadShort,
        Inst::Single { op, .. } => match op {
            SingleOp::Bin(op) => Meaning::Short(real(*op)),
            SingleOp::Un(op) => Meaning::ShortOne(one(*op)),
            SingleOp::Pick(more) => Meaning::ShortPick { more: *more },
            SingleOp::Shorten => Meaning::Shorten,
            SingleOp::Lengthen => Meaning::Lengthen,
            SingleOp::Zip => Meaning::Zip,
        },
        Inst::StoreAs { elem: Elem::F32, .. } => Meaning::StoreSingle,
        Inst::Wide { op, .. } => match op {
            WideOp::Float(op) => Meaning::PairReal(real(*op)),
            WideOp::Unary(op) => Meaning::PairOne(one(*op)),
            WideOp::Int(op) => Meaning::PairWhole(whole(*op)),
            WideOp::Shift(op, by) => Meaning::PairShift(whole(*op), *by),
            WideOp::Const(..) | WideOp::Splat(_) | WideOp::Join(_) | WideOp::Lane(..) | WideOp::Shuffle(..) => Meaning::Elsewhere,
        },
        Inst::Arm { op, .. } => arm(*op, test),
        Inst::Lanes { op, .. } => lanes(*op),
        _ => Meaning::Elsewhere,
    }
}

fn arm(op: ArmOp, test: Option<Test>) -> Meaning {
    match op {
        ArmOp::Memory => Meaning::Elsewhere,
        ArmOp::Pointer => Meaning::Whole(Whole::Add),
        ArmOp::MulAdd => Meaning::Product { less: false },
        ArmOp::MulSub => Meaning::Product { less: true },
        ArmOp::MulHigh => Meaning::High { signed: true },
        ArmOp::Shifted { op, not, shift, by } => {
            // To the right by `by` is to the left by what is missing to all bits.
            let (shift, by) = match shift {
                Shift::Lsl => (Whole::Shl, by),
                Shift::Lsr => (Whole::ShrU, by),
                Shift::Asr => (Whole::ShrS, by),
                Shift::Ror => (Whole::Rotate, (64 - by) % 64),
            };
            Meaning::Shifted { op: whole(op), not, shift, by }
        }
        ArmOp::Extract { signed, from, width } => Meaning::Extract { signed, from, width },
        ArmOp::Insert { signed, to, width } => Meaning::Insert { signed, to, width },
        ArmOp::Choose { other, .. } => {
            let other = match other {
                Else::Same => Other::Same,
                Else::Inc => Other::Inc,
                Else::Inv => Other::Inv,
                Else::Neg => Other::Neg,
            };
            test.map_or(Meaning::Elsewhere, |t| Meaning::Choose(Asks::Whole(Test { made: false, ..t }), other))
        }
    }
}

fn lanes(what: Lanewise) -> Meaning {
    let Lanewise { act, lanes, wide } = what;
    let lane = match lanes {
        Lanes::U8 => Lane::U8,
        Lanes::I16 => Lane::I16,
        Lanes::I32 => Lane::I32,
        Lanes::I64 => Lane::I64,
        Lanes::F32 => Lane::F32,
        Lanes::F64 => Lane::F64,
    };
    let op = match act {
        Act::Spread => LaneOp::Spread,
        Act::Blend => LaneOp::Blend,
        Act::AndNot => LaneOp::AndNot,
        Act::Repeat => LaneOp::Repeat,
        Act::Table => LaneOp::Table,
        Act::Steps => LaneOp::Table,
        Act::Sum => LaneOp::Total,
        Act::SumBoth => LaneOp::TotalOfBoth,
        Act::Ir(op) => match op {
            SimdOp::Splat => LaneOp::Splat,
            SimdOp::Add => LaneOp::Add,
            SimdOp::Sub => LaneOp::Sub,
            SimdOp::AddSat => LaneOp::AddSat,
            SimdOp::SubSat => LaneOp::SubSat,
            SimdOp::Mul => LaneOp::Mul,
            SimdOp::Div => LaneOp::Div,
            SimdOp::Min => LaneOp::Min,
            SimdOp::Max => LaneOp::Max,
            SimdOp::Eq => LaneOp::Same,
            SimdOp::Lt => LaneOp::Less,
            SimdOp::Le => LaneOp::LessOrSame,
            SimdOp::And => LaneOp::And,
            SimdOp::Or => LaneOp::Or,
            SimdOp::Xor => LaneOp::Xor,
            SimdOp::Shl => LaneOp::Shl,
            SimdOp::ShrU => LaneOp::ShrU,
            SimdOp::ShrS => LaneOp::ShrS,
            SimdOp::Neg => LaneOp::Neg,
            SimdOp::Abs => LaneOp::Abs,
            SimdOp::Sqrt => LaneOp::Root,
            SimdOp::Bits => LaneOp::Bits,
            SimdOp::Shuffle => LaneOp::Shuffle,
            SimdOp::Narrow => LaneOp::Narrow,
            SimdOp::WidenLow => LaneOp::WidenLow,
            SimdOp::WidenHigh => LaneOp::WidenHigh,
            SimdOp::OfInt => LaneOp::OfInt,
            SimdOp::Low => LaneOp::Low,
            SimdOp::High => LaneOp::High,
            SimdOp::Join => LaneOp::Join,
            // Made of others before.
            SimdOp::Load | SimdOp::Store | SimdOp::Get | SimdOp::Set | SimdOp::Not | SimdOp::Select => return Meaning::Elsewhere,
        },
    };
    Meaning::Lanes { op, lane, wide }
}
