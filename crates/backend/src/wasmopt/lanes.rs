//! Operations on vectors in WebAssembly: [`Inst::Lanes`](crate::mir::Inst::Lanes), whose meaning is
//! `simd/lanewise.rs`. `simd128` has nearly all of them.

use super::{op, Arg, Code, Imm, Order, Select, Vt};
use crate::mir::{Op, V};
use crate::simd::lanewise::{Act, Lanewise};
use vow_ir::{Lanes, SimdOp};

/// The number of the instruction for each kind of lanes, in the order of [`Lanes`]; 0: there is none.
type Numbers = [u32; 6];

/// Of an operation on two vectors.
fn two(op: SimdOp) -> Option<Numbers> {
    Some(match op {
        SimdOp::Add => [110, 142, 174, 206, 228, 240],
        SimdOp::Sub => [113, 145, 177, 209, 229, 241],
        SimdOp::AddSat => [112, 143, 0, 0, 0, 0],
        SimdOp::SubSat => [115, 146, 0, 0, 0, 0],
        SimdOp::Mul => [0, 149, 181, 213, 230, 242],
        SimdOp::Div => [0, 0, 0, 0, 231, 243],
        // Of floats the ones that give a NaN if there is one, and take -0 for less than 0.
        SimdOp::Min => [119, 150, 182, 0, 232, 244],
        SimdOp::Max => [121, 152, 184, 0, 233, 245],
        SimdOp::Eq => [35, 45, 55, 214, 65, 71],
        SimdOp::Lt => [38, 47, 57, 216, 67, 73],
        SimdOp::Le => [0, 0, 0, 0, 69, 75],
        SimdOp::And => [78; 6],
        SimdOp::Or => [80; 6],
        SimdOp::Xor => [81; 6],
        // Also here an index above 15 gives 0.
        SimdOp::Shuffle => [14, 0, 0, 0, 0, 0],
        SimdOp::Narrow => [102, 133, 0, 0, 0, 0],
        _ => return None,
    })
}

/// Of one with a count, or on one vector.
fn one(op: SimdOp) -> Option<Numbers> {
    Some(match op {
        SimdOp::Shl => [107, 139, 171, 203, 0, 0],
        SimdOp::ShrU => [109, 141, 173, 205, 0, 0],
        SimdOp::ShrS => [108, 140, 172, 204, 0, 0],
        SimdOp::Neg => [97, 129, 161, 193, 225, 237],
        SimdOp::Abs => [96, 128, 160, 192, 224, 236],
        SimdOp::Sqrt => [0, 0, 0, 0, 227, 239],
        SimdOp::WidenLow => [0, 137, 167, 199, 0, 95],
        SimdOp::WidenHigh => [0, 138, 168, 200, 0, 0],
        SimdOp::OfInt => [0, 0, 0, 0, 250, 0],
        _ => return None,
    })
}

const DEMOTE: u32 = 94;

impl Select<'_> {
    /// A step on the way to a result.
    fn step(&mut self, code: u32, imm: Imm, args: Vec<Arg>) -> Arg {
        let dst = self.fresh(Vt::V128);
        self.put(Code::Simd(code, imm), Order::Pure, args, vec![dst]);
        Arg::V(dst)
    }

    pub(super) fn lanes(&mut self, what: Lanewise, dst: V, args: [Op; 3]) {
        debug_assert!(!what.wide, "`simd::lanewise::lower` makes halves");
        let Lanewise { act, lanes, .. } = what;
        let number = |n: Numbers| {
            let n = n[Lanes::ALL.iter().position(|l| *l == lanes).expect("listed")];
            assert!(n != 0, "there is no {what:?}");
            n
        };
        let [x, y, z] = args;
        let (code, imm, args) = match act {
            Act::Ir(SimdOp::Splat) => match lanes {
                Lanes::U8 | Lanes::I16 | Lanes::I32 => (number([15, 16, 17, 0, 0, 0]), Imm::None, vec![self.low(x)]),
                Lanes::I64 | Lanes::F64 => (number([0, 0, 0, 18, 0, 20]), Imm::None, vec![self.wide(x)]),
                Lanes::F32 => {
                    let x = self.wide(x);
                    let both = self.step(20, Imm::None, vec![x]);
                    let small = self.step(DEMOTE, Imm::None, vec![both]);
                    (13, Imm::Lanes(0, 0), vec![small, small])
                }
            },
            Act::Ir(SimdOp::Bits) => {
                let bits = self.fresh(Vt::I32);
                let x = self.wide(x);
                self.put(Code::Simd(number([100, 132, 164, 196, 0, 0]), Imm::None), Order::Pure, vec![x], vec![bits]);
                return self.put(Code::Num(op::I64_EXTEND_I32_U), Order::Pure, vec![Arg::V(bits)], vec![dst]);
            }
            Act::Ir(SimdOp::Narrow) if lanes == Lanes::F32 => {
                let [low, high] = [x, y].map(|x| {
                    let x = self.wide(x);
                    self.step(DEMOTE, Imm::None, vec![x])
                });
                (13, Imm::Lanes(0, 2), vec![low, high])
            }
            Act::Ir(SimdOp::WidenHigh) if lanes == Lanes::F64 => {
                let x = self.wide(x);
                let high = self.step(13, Imm::Lanes(1, 1), vec![x, x]);
                (95, Imm::None, vec![high])
            }
            Act::Ir(op @ (SimdOp::Shl | SimdOp::ShrU | SimdOp::ShrS)) => {
                (number(one(op).expect("a shift")), Imm::None, vec![self.wide(x), self.low(y)])
            }
            Act::Spread => (number([108, 140, 172, 204, 0, 0]), Imm::None, vec![self.wide(x), Arg::I32(lanes.bits() as i32 - 1)]),
            // The mask is the last one.
            Act::Blend => (82, Imm::None, vec![self.wide(y), self.wide(z), self.wide(x)]),
            // The first and not the second.
            Act::AndNot => (79, Imm::None, vec![self.wide(y), self.wide(x)]),
            Act::Ir(op) => match (one(op), two(op)) {
                (Some(n), _) => (number(n), Imm::None, vec![self.wide(x)]),
                (_, Some(n)) => (number(n), Imm::None, vec![self.wide(x), self.wide(y)]),
                _ => unreachable!("{what:?} is made of others"),
            },
            Act::Repeat | Act::Table | Act::Steps | Act::Sum | Act::SumBoth => unreachable!("not for WebAssembly"),
        };
        self.put(Code::Simd(code, imm), Order::Pure, args, vec![dst]);
    }
}
