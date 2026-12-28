//! What each instruction means (`vow_validate::meaning`), in the words of the validator. Only names change here: how an emitter
//! does it is nothing that this may know.

use crate::mir::{min_max, BinOp, Cc, Cond, FBinOp, Inst, WideOp};
use vow_validate::meaning::{Asks, Meaning, Other, Real, Whole};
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
        Inst::Set { cond, .. } => asks(test, cond).map_or(Meaning::Elsewhere, Meaning::Ask),
        // Its operands are only those two.
        Inst::Select { cond, t, f, .. } if min_max(*cond, *t, *f).is_some() => {
            Meaning::Pick { more: min_max(*cond, *t, *f).is_some_and(|(op, ..)| op == FBinOp::Max) }
        }
        Inst::Select { cond, .. } => asks(test, cond).map_or(Meaning::Elsewhere, |a| Meaning::Choose(a, Other::Same)),
        Inst::FBin { op, .. } | Inst::FBinMem { op, .. } => Meaning::Real(real(*op)),
        Inst::Wide { op, .. } => match op {
            WideOp::Float(op) => Meaning::PairReal(real(*op)),
            WideOp::Int(op) => Meaning::PairWhole(whole(*op)),
            WideOp::Shift(op, by) => Meaning::PairShift(whole(*op), *by),
            WideOp::Unary(_) | WideOp::Const(..) | WideOp::Splat(_) | WideOp::Join(_) | WideOp::Lane(..) | WideOp::Shuffle(..) => {
                Meaning::Elsewhere
            }
        },
        _ => Meaning::Elsewhere,
    }
}
