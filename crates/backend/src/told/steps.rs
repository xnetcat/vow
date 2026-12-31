//! Which kinds of steps the code of an instruction has to have (`vow_validate::Inst::steps`), as its meaning says. Both
//! emitters may choose how they do it, so an entry has all kinds that would do. Where the meaning leaves the code nothing to
//! compute, as for a sum with 0, there is no entry.

use crate::a64::{Else, Shift};
use crate::a64low::ArmOp;
use crate::mir::{BinOp, ConvOp, Elem, FBinOp, FUnOp, Inst, Op, WideOp};
use crate::simd::lanewise::{Act, Lanewise};
use crate::single::SingleOp;
use vow_ir::{Lanes, SimdOp};
use vow_validate::work::*;

type Steps = &'static [Works];

/// These kinds with the width of the lanes.
macro_rules! lanes {
    ($lanes:expr, $kind:expr $(, $more:expr)*) => {
        match $lanes.bits() {
            8 => &[$kind | W8 $(, $more)*],
            16 => &[$kind | W16 $(, $more)*],
            32 => &[$kind | W32 $(, $more)*],
            _ => &[$kind | W64 $(, $more)*],
        }
    };
}

pub(super) fn of(i: &Inst, known: bool, arm64: bool) -> Steps {
    match i {
        Inst::Bin { op, a, b, .. } => bin(*op, *a, *b, arm64),
        Inst::Exact { op, a, b, .. } => bin(*op, *a, *b, arm64),
        Inst::BinMem { op, .. } | Inst::Update { op, .. } => plain(*op),
        // A quotient by -1 is a difference, and the rest is 0.
        Inst::Div { rem, .. } => match (arm64, rem) {
            (true, false) => &[DIV | W64],
            (true, true) => &[DIV | W64, MUL_SUB | W64],
            (false, false) => &[DIV | DIV_U | SUB],
            (false, true) => &[REM | REM_U | CONST],
        },
        Inst::DivWide { .. } => &[DIV_U | W64],
        Inst::MulHi { .. } => &[HIGH | W64],
        Inst::MulHigh { .. } => &[HIGH_U | W64],
        Inst::Ctz { .. } if arm64 => &[REVERSE | W64, CLZ | W64],
        Inst::Ctz { .. } => &[CTZ | W64],
        Inst::Set { .. } | Inst::Select { .. } if known => &[],
        Inst::Set { .. } if arm64 => &[CHOOSE_INC | W64],
        // Of two conditions the second one may put the constant there.
        Inst::Set { .. } => &[SET | CONST],
        Inst::Select { cond, .. } if cond.cc.float() => &[CHOOSE | CHOOSE_INC | CHOOSE_INV | FMIN | FMAX | W64],
        Inst::Select { .. } => &[CHOOSE | CHOOSE_INC | CHOOSE_INV | W64],
        Inst::LoadAs { elem: Elem::F32, .. } => &[DOUBLE],
        Inst::StoreAs { elem: Elem::F32, .. } => &[SINGLE],
        Inst::FBin { op, .. } => float(*op, arm64),
        Inst::FBinMem { op, .. } => float(*op, true),
        Inst::FUn { op, .. } => one_float(*op, arm64),
        Inst::Conv { op: ConvOp::FromInt, a: Op::I(_), .. } => &[],
        Inst::Conv { op: ConvOp::FromInt, .. } => &[FROM_INT | W64],
        Inst::Conv { op: ConvOp::ToInt, .. } if arm64 => &[TO_INT | W64],
        // Of a number that does not fit it is a constant.
        Inst::Conv { op: ConvOp::ToInt, .. } => &[TO_INT | CONST | W64],
        Inst::Wide { op, .. } => wide(*op, arm64),
        Inst::Arm { op, args, .. } => arm(*op, args),
        Inst::Single { op, .. } => single(*op, arm64),
        Inst::Lanes { op, args, .. } if arm64 => neon(*op, args),
        Inst::Lanes { op, .. } => sse(*op),
        _ => &[],
    }
}

/// Of the sum by which the program may end.
pub(super) fn of_stop(i: &Inst, arm64: bool) -> Steps {
    match i {
        // The upper half of the product is nothing but the sign of the lower one.
        Inst::Fits { op: BinOp::Mul, a, b, .. } | Inst::Exact { op: BinOp::Mul, a, b, .. } if arm64 => match (a, b) {
            (Op::I(_), Op::I(_)) => &[],
            _ => &[MUL | W64, HIGH | W64],
        },
        Inst::Fits { op, a, b, .. } | Inst::Exact { op, a, b, .. } => bin(*op, *a, *b, arm64),
        Inst::BinMem { op, .. } | Inst::Update { op, .. } => plain(*op),
        _ => &[],
    }
}

fn plain(op: BinOp) -> Steps {
    match op {
        BinOp::Add => &[ADD | W64],
        BinOp::Sub => &[SUB | W64],
        BinOp::Mul => &[MUL | W64],
        BinOp::And => &[AND | W64],
        BinOp::Or => &[OR | W64],
        BinOp::Xor => &[XOR | W64],
        BinOp::Shl => &[SHL | W64],
        BinOp::ShrU => &[SHR_U | W64],
        BinOp::ShrS => &[SHR_S | W64],
        BinOp::Rotl => &[ROT | W64],
        BinOp::Rotl32 => &[ROT | W32],
    }
}

fn bin(op: BinOp, a: Op, b: Op, arm64: bool) -> Steps {
    match (op, a, b) {
        (_, Op::I(_), Op::I(_)) => &[],
        // The upper half goes, and nothing else changes.
        (BinOp::Rotl32, _, Op::I(k)) if k & 31 == 0 => &[ROT | ZEROS | W32],
        (_, _, Op::I(k)) if k == 0 || op.is_shift() && k & 63 == 0 => &[],
        (BinOp::Add | BinOp::Or | BinOp::Xor | BinOp::And | BinOp::Mul, Op::I(0), _) => &[],
        // ARM64 has them with constants above 0 only.
        (BinOp::Add, _, Op::I(k)) if arm64 && k < 0 => &[SUB | W64],
        (BinOp::Sub, _, Op::I(k)) if arm64 && k < 0 => &[ADD | W64],
        (BinOp::Xor, _, Op::I(-1)) if arm64 => &[OR_NOT | W64],
        // To the left by a negative count.
        (BinOp::Rotl, _, Op::V(_)) if arm64 => &[ROT | W64, SUB | W64],
        // `x + x`
        (BinOp::Shl, _, Op::I(k)) if !arm64 && k & 63 == 1 => &[SHL | ADD | W64],
        _ => plain(op),
    }
}

/// `one`: the processor has an instruction for all of them. Those of x86-64 for the smaller and the larger one do not
/// give what the graph wants for zeros and for what is no number.
fn float(op: FBinOp, one: bool) -> Steps {
    match op {
        FBinOp::Add => &[FADD | W64],
        FBinOp::Sub => &[FSUB | W64],
        FBinOp::Mul => &[FMUL | W64],
        FBinOp::Div => &[FDIV | W64],
        FBinOp::Min if one => &[FMIN | W64],
        FBinOp::Max if one => &[FMAX | W64],
        FBinOp::Min => &[FMIN | W64, OR],
        FBinOp::Max => &[FMAX | W64, XOR, OR, FSUB | W64],
    }
}

fn one_float(op: FUnOp, arm64: bool) -> Steps {
    match (op, arm64) {
        (FUnOp::Sqrt, _) => &[SQRT | W64],
        (FUnOp::Abs, true) => &[FABS | W64],
        (FUnOp::Neg, true) => &[FNEG | W64],
        (FUnOp::Abs, _) => &[AND],
        (FUnOp::Neg, _) => &[XOR],
        (FUnOp::Narrow, _) => &[SINGLE, DOUBLE],
        (FUnOp::Floor, true) => &[DOWN | W64],
        (FUnOp::Ceil, true) => &[UP | W64],
        (FUnOp::Trunc, true) => &[CUT | W64],
        (FUnOp::Nearest, true) => &[NEAREST | W64],
        // Without AVX in several steps, and a number that is too large to have a fraction stays as it is.
        (FUnOp::Floor, _) => &[DOWN | FROM_INT | OPERAND | W64, DOWN | FSUB | OPERAND | W64, DOWN | OR | OPERAND | W64],
        (FUnOp::Ceil, _) => &[UP | FROM_INT | OPERAND | W64, UP | FADD | OPERAND | W64, UP | OR | OPERAND | W64],
        (FUnOp::Trunc, _) => &[CUT | FROM_INT | OPERAND | W64, CUT | OR | OPERAND | W64],
        (FUnOp::Nearest, _) => &[NEAREST | FADD | OPERAND | W64, NEAREST | FSUB | OPERAND | W64, NEAREST | OR | OPERAND | W64],
    }
}

/// The same with 32 bits.
fn single(op: SingleOp, arm64: bool) -> Steps {
    match op {
        SingleOp::Bin(op) => match op {
            FBinOp::Add => &[FADD | W32],
            FBinOp::Sub => &[FSUB | W32],
            FBinOp::Mul => &[FMUL | W32],
            FBinOp::Div => &[FDIV | W32],
            FBinOp::Min if arm64 => &[FMIN | W32],
            FBinOp::Max if arm64 => &[FMAX | W32],
            FBinOp::Min => &[FMIN | W32, OR],
            FBinOp::Max => &[FMAX | W32, XOR, OR, FSUB | W32],
        },
        SingleOp::Pick(_) if arm64 => &[CHOOSE | W32],
        SingleOp::Pick(false) => &[FMIN | W32],
        SingleOp::Pick(true) => &[FMAX | W32],
        SingleOp::Un(op) => match (op, arm64) {
            (FUnOp::Sqrt, _) => &[SQRT | W32],
            (FUnOp::Abs, true) => &[FABS | W32],
            (FUnOp::Neg, true) => &[FNEG | W32],
            (FUnOp::Abs, _) => &[AND],
            (FUnOp::Neg, _) => &[XOR],
            _ => unreachable!("`single.rs` makes no others"),
        },
        SingleOp::Shorten => &[SINGLE],
        SingleOp::Lengthen => &[DOUBLE],
        SingleOp::Zip => &[ORDER],
    }
}

/// Where words only go to other places, [`words`] says it.
fn wide(op: WideOp, arm64: bool) -> Steps {
    match op {
        WideOp::Float(op) => float(op, arm64),
        WideOp::Unary(op) => one_float(op, arm64),
        WideOp::Int(BinOp::And) => &[AND],
        WideOp::Int(BinOp::Or) => &[OR],
        WideOp::Int(BinOp::Xor) => &[XOR],
        WideOp::Shift(_, 0) => &[],
        WideOp::Int(op) | WideOp::Shift(op, _) => plain(op),
        WideOp::Const(..) | WideOp::Splat(_) | WideOp::Join(_) | WideOp::Lane(..) | WideOp::Shuffle(..) => &[],
    }
}

/// The words of the operands that those of the result are, if it is made of nothing else.
pub(super) fn words(i: &Inst) -> &'static [(u8, u8)] {
    match i {
        Inst::Conv { op: ConvOp::ToBits | ConvOp::FromBits, .. } => &[(0, 0)],
        Inst::Wide { op, .. } => match op {
            WideOp::Splat(_) => &[(0, 0), (0, 0)],
            WideOp::Join(_) => &[(0, 0), (1, 0)],
            WideOp::Lane(_, 0) => &[(0, 0)],
            WideOp::Lane(..) => &[(0, 1)],
            WideOp::Shuffle(0, 0) => &[(0, 0), (1, 0)],
            WideOp::Shuffle(0, _) => &[(0, 0), (1, 1)],
            WideOp::Shuffle(_, 0) => &[(0, 1), (1, 0)],
            WideOp::Shuffle(..) => &[(0, 1), (1, 1)],
            _ => &[],
        },
        _ => &[],
    }
}

fn arm(op: ArmOp, args: &[Op; 4]) -> Steps {
    match op {
        ArmOp::Memory => &[],
        ArmOp::Pointer => match args[1] {
            Op::I(0) => &[],
            Op::I(_) => &[ADD | SUB | W64],
            _ => &[ADD | W64],
        },
        // To nothing it is the product.
        ArmOp::MulAdd if args[2] == Op::I(0) => &[MUL_ADD | MUL | W64],
        ArmOp::MulAdd => &[MUL_ADD | W64],
        ArmOp::MulSub => &[MUL_SUB | W64],
        ArmOp::MulHigh => &[HIGH | W64],
        ArmOp::Shifted { op, not, shift, by } => {
            macro_rules! shifted {
                ($kind:expr) => {
                    match shift {
                        _ if by == 0 => &[$kind | W64],
                        Shift::Lsl => &[$kind | W64, SHL],
                        Shift::Lsr => &[$kind | W64, SHR_U],
                        Shift::Asr => &[$kind | W64, SHR_S],
                        Shift::Ror => &[$kind | W64, ROT],
                    }
                };
            }
            match (op, not) {
                (BinOp::Add, _) => shifted!(ADD),
                (BinOp::Sub, _) => shifted!(SUB),
                (BinOp::And, false) => shifted!(AND),
                (BinOp::And, true) => shifted!(AND_NOT),
                (BinOp::Or, false) => shifted!(OR),
                (BinOp::Or, true) => shifted!(OR_NOT),
                (BinOp::Xor, false) => shifted!(XOR),
                (BinOp::Xor, true) => shifted!(XOR_NOT),
                _ => &[],
            }
        }
        ArmOp::Extract { signed: true, .. } => &[SIGNS | SHR_S | W64],
        ArmOp::Extract { .. } => &[ZEROS | SHR_U | W64],
        ArmOp::Insert { signed: true, .. } => &[UP_S | SIGNS | SHL | W64],
        ArmOp::Insert { .. } => &[UP_U | ZEROS | SHL | W64],
        ArmOp::Choose { other, .. } => match other {
            Else::Same => &[CHOOSE | W64],
            Else::Inc => &[CHOOSE_INC | W64],
            Else::Inv => &[CHOOSE_INV | W64],
            Else::Neg => &[CHOOSE_NEG | W64],
        },
    }
}

/// What both processors have as one instruction.
fn simple(op: SimdOp, lanes: Lanes) -> Option<Steps> {
    let float = lanes.float();
    Some(match op {
        SimdOp::Add if float => lanes!(lanes, FADD),
        SimdOp::Sub if float => lanes!(lanes, FSUB),
        SimdOp::Mul if float => lanes!(lanes, FMUL),
        SimdOp::Div => lanes!(lanes, FDIV),
        SimdOp::Eq if float => lanes!(lanes, FEQ),
        SimdOp::Lt if float => lanes!(lanes, FLT),
        SimdOp::Le => lanes!(lanes, FLE),
        SimdOp::Add => lanes!(lanes, ADD),
        SimdOp::Sub => lanes!(lanes, SUB),
        SimdOp::AddSat if lanes == Lanes::U8 => &[ADD_SAT_U | W8],
        SimdOp::AddSat => lanes!(lanes, ADD_SAT),
        SimdOp::SubSat if lanes == Lanes::U8 => &[SUB_SAT_U | W8],
        SimdOp::SubSat => lanes!(lanes, SUB_SAT),
        SimdOp::Min if !float && lanes == Lanes::U8 => &[MIN_U | W8],
        SimdOp::Min if !float => lanes!(lanes, MIN),
        SimdOp::Max if !float && lanes == Lanes::U8 => &[MAX_U | W8],
        SimdOp::Max if !float => lanes!(lanes, MAX),
        SimdOp::And => &[AND],
        SimdOp::Or => &[OR],
        SimdOp::Xor => &[XOR],
        SimdOp::Sqrt => lanes!(lanes, SQRT),
        SimdOp::OfInt => &[FROM_INT | W32],
        _ => return None,
    })
}

fn neon(what: Lanewise, args: &[Op; 3]) -> Steps {
    let Lanewise { act, lanes, .. } = what;
    let op = match act {
        Act::Ir(op) => op,
        Act::Spread => return lanes!(lanes, SHR_S),
        Act::Blend => return &[BLEND],
        Act::AndNot => return &[AND_NOT],
        Act::Sum | Act::SumBoth => return lanes!(lanes, PAIRS),
        Act::Repeat | Act::Table | Act::Steps => return &[],
    };
    if let Some(steps) = simple(op, lanes) {
        return steps;
    }
    match op {
        SimdOp::Mul => lanes!(lanes, MUL),
        SimdOp::Eq => lanes!(lanes, EQ),
        SimdOp::Lt if lanes == Lanes::U8 => &[MORE_U | W8],
        SimdOp::Lt => lanes!(lanes, MORE),
        SimdOp::Min => lanes!(lanes, FMIN),
        SimdOp::Max => lanes!(lanes, FMAX),
        SimdOp::Neg => lanes!(lanes, FNEG),
        SimdOp::Abs => lanes!(lanes, FABS),
        SimdOp::Splat if lanes == Lanes::F32 => &[SINGLE, ORDER],
        SimdOp::Splat => &[ORDER],
        SimdOp::Shuffle => &[TABLE],
        SimdOp::Shl | SimdOp::ShrU | SimdOp::ShrS if args[1] == Op::I(0) => &[],
        // By a register it is to the left, and to the right by the negative number.
        SimdOp::Shl | SimdOp::ShrU | SimdOp::ShrS => match (op, args[1]) {
            (SimdOp::Shl, Op::I(_)) => lanes!(lanes, SHL),
            (SimdOp::ShrU, Op::I(_)) => lanes!(lanes, SHR_U),
            (_, Op::I(_)) => lanes!(lanes, SHR_S),
            (SimdOp::Shl, _) => lanes!(lanes, SHIFT_U, ORDER),
            (SimdOp::ShrU, _) => lanes!(lanes, SHIFT_U, ORDER, SUB | W64),
            _ => lanes!(lanes, SHIFT_S, ORDER, SUB | W64),
        },
        SimdOp::Narrow => match lanes {
            Lanes::F32 => &[SINGLE],
            Lanes::U8 => &[NARROW_U | W8],
            _ => lanes!(lanes, NARROW),
        },
        SimdOp::WidenLow | SimdOp::WidenHigh => match (lanes, op == SimdOp::WidenHigh) {
            (Lanes::F64, false) => &[DOUBLE, LOWER],
            (Lanes::F64, true) => &[DOUBLE, UPPER],
            (Lanes::I16, false) => &[ZEROS | W8, LOWER],
            (Lanes::I16, true) => &[ZEROS | W8, UPPER],
            (Lanes::I32, false) => &[SIGNS | W16, LOWER],
            (Lanes::I32, true) => &[SIGNS | W16, UPPER],
            (_, false) => &[SIGNS | W32, LOWER],
            (_, true) => &[SIGNS | W32, UPPER],
        },
        _ => &[],
    }
}

/// With SSE2 only, or with AVX2: what the first one takes several steps for has a kind of the second one in each entry.
fn sse(what: Lanewise) -> Steps {
    let Lanewise { act, lanes, wide } = what;
    let op = match act {
        Act::Ir(op) => op,
        Act::Spread => {
            return match lanes {
                Lanes::I16 => &[SHR_S | W16],
                Lanes::I32 => &[SHR_S | W32],
                Lanes::U8 => &[MORE | W8],
                // The copies of the upper halves first.
                _ => &[MORE | ORDER | W64, MORE | SHR_S | W32 | W64],
            };
        }
        Act::Blend => return &[BLEND],
        Act::AndNot => return &[AND_NOT],
        Act::Table => return &[TABLE],
        Act::Repeat | Act::Steps | Act::Sum | Act::SumBoth => return &[],
    };
    if let Some(steps) = simple(op, lanes) {
        return steps;
    }
    match op {
        SimdOp::Mul if lanes == Lanes::I16 => &[MUL | W16],
        SimdOp::Mul => &[MUL | MUL_LONG | W32, MUL | ORDER | W32],
        SimdOp::Min => lanes!(lanes, FMIN, OR),
        SimdOp::Max if lanes == Lanes::F32 => &[FMAX | W32, XOR, OR, FSUB | W32],
        SimdOp::Max => &[FMAX | W64, XOR, OR, FSUB | W64],
        SimdOp::Eq if lanes == Lanes::I64 => &[EQ | W32 | W64, EQ | ORDER | W64, EQ | AND | W64],
        SimdOp::Eq => lanes!(lanes, EQ),
        SimdOp::Lt if lanes == Lanes::I64 => {
            &[MORE | W32 | W64, MORE | EQ | W32 | W64, MORE | SUB | W64, MORE | AND | W64, MORE | OR | W64, MORE | ORDER | W64]
        }
        SimdOp::Lt => lanes!(lanes, MORE),
        SimdOp::Splat if lanes == Lanes::F32 => &[SINGLE, ORDER],
        SimdOp::Splat => &[ORDER],
        SimdOp::Shl => lanes!(lanes, SHL),
        SimdOp::ShrU => lanes!(lanes, SHR_U),
        SimdOp::ShrS => lanes!(lanes, SHR_S),
        SimdOp::Narrow => match lanes {
            Lanes::F32 => &[SINGLE, ORDER],
            Lanes::U8 => &[NARROW_U | W8],
            _ => &[NARROW | W16],
        },
        SimdOp::WidenLow | SimdOp::WidenHigh => match (lanes, op == SimdOp::WidenHigh) {
            (Lanes::I16, false) => &[LOWER],
            (Lanes::I16, true) => &[UPPER],
            (Lanes::I32, false) => &[LOWER, SHR_S | W32],
            (Lanes::I32, true) => &[UPPER, SHR_S | W32],
            (Lanes::I64, false) => &[MORE | W32, LOWER],
            (Lanes::I64, true) => &[MORE | W32, UPPER],
            (_, false) if !wide => &[DOUBLE],
            _ => &[ORDER, DOUBLE],
        },
        SimdOp::Bits => match lanes.bits() {
            8 => &[MASK | W8],
            16 if wide => &[NARROW | W8, ORDER, MASK | W8],
            16 => &[NARROW | W8, MASK | W8, ZEROS | W8],
            32 => &[MASK | W32],
            _ => &[MASK | W64],
        },
        SimdOp::High | SimdOp::Join => &[UPPER],
        _ => &[],
    }
}
