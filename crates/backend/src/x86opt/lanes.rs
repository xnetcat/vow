//! Operations on vectors in x86-64: [`Inst::Lanes`](crate::mir::Inst::Lanes), whose meaning is
//! `simd/lanewise.rs`.
//!
//! A function that has any is there twice: with SSE2 only, which every processor has, and with AVX2.
//! It begins with a test of the byte that `vector/x86.rs` sets at the start of the program, and jumps
//! to the second one if there is AVX2. In that one all instructions on these registers have the VEX
//! prefix ([`Body::vex`](super::Body)): one without it keeps the upper half of its register, which makes
//! it wait for what was there. Where it uses 32 bytes, it clears the upper halves before other code
//! runs (`upper.rs`).
//!
//! An operation takes one to three instructions with AVX2. With SSE2 the longest are a
//! product of 32-bit lanes (8) and [`Act::Steps`], a loop over the 16 bytes.

use super::{enc, sse, vex, Code, Form, Gen, Reach, Rm, Src, BEHIND, LEA, SD};
use crate::mir::Op;
use crate::ra::{Set, FTEMP, RAX, RDX, RSP, XMM0};
use crate::simd::lanewise::{Act, Lanewise};
use vow_ir::{Lanes, SimdOp};

/// The second one for steps in between.
const FTEMP2: u8 = XMM0 + 14;

/// Of integers, by [`Lanes`].
const ADD: [u8; 4] = [0xFC, 0xFD, 0xFE, 0xD4];
const SUB: [u8; 4] = [0xF8, 0xF9, 0xFA, 0xFB];
const EQ: [u8; 3] = [0x74, 0x75, 0x76];
const GREATER: [u8; 3] = [0x64, 0x65, 0x66];
const PXOR: Form = Form(1, 1, 0xEF);
const PSHUFD: Form = Form(1, 1, 0x70);
const UNPACK_LOW_64: Form = Form(1, 1, 0x6C);

/// What an operation destroys besides its result, whichever processor it is for.
pub(crate) fn clobbers(op: Lanewise, args: &[Op; 3]) -> Set {
    match op.act {
        Act::Steps => 1 << FTEMP | 1 << RAX | 1 << RDX,
        Act::Ir(SimdOp::Shl | SimdOp::ShrU | SimdOp::ShrS) if matches!(args[1], Op::I(_)) => 0,
        Act::Ir(SimdOp::Shl | SimdOp::ShrU | SimdOp::ShrS) => 1 << FTEMP,
        Act::Ir(SimdOp::Mul) if op.lanes == Lanes::I32 => 1 << FTEMP | 1 << FTEMP2,
        _ if op.one_instruction() => 0,
        Act::Table | Act::Blend | Act::Repeat | Act::Ir(SimdOp::Low | SimdOp::High | SimdOp::Join | SimdOp::OfInt) => 0,
        _ => 1 << FTEMP,
    }
}

/// Whether it leaves the flags as they are.
pub(super) fn keeps_flags(op: Lanewise) -> bool {
    op.act != Act::Steps
}

impl Gen<'_> {
    /// `d = a op b`. Without VEX `b` is not in `d`, unless `a` is as well.
    fn lane3(&mut self, wide: bool, f: Form, d: u8, a: u8, b: Rm) {
        if self.a.vex.is_some() {
            return vex(&mut self.a, wide, false, f, d, a, b);
        }
        debug_assert!(a == d || b != Rm::R(d), "an operand is overwritten");
        self.copy(d, a);
        self.legacy(f, d, b);
    }

    /// `d = op b`
    fn two(&mut self, wide: bool, f: Form, d: u8, b: Rm) {
        if self.a.vex.is_some() {
            return vex(&mut self.a, wide, false, f, d, 0, b);
        }
        self.legacy(f, d, b);
    }

    fn legacy(&mut self, f: Form, reg: u8, rm: Rm) {
        if f.0 != 0 {
            self.a.put(&[[0x66, 0xF3, 0xF2][f.0 as usize - 1]]);
        }
        debug_assert!(f.1 == 1, "not in SSE2");
        enc(&mut self.a, false, false, &[0x0F, f.2], reg, rm);
    }

    fn imm(&mut self, k: u8) {
        self.a.imm(k);
    }

    /// `d = a`, all of it.
    fn copy(&mut self, d: u8, a: u8) {
        self.load(d, Src::R(a), true);
    }

    fn zero(&mut self, d: u8) {
        sse(&mut self.a, 0, false, 0x57, d, Rm::R(d));
    }

    /// `d = a` shifted by a constant: `group` has the number of the instruction for the lanes, `ext` that of the shift.
    fn shift(&mut self, wide: bool, group: u8, ext: u8, d: u8, a: u8, by: u8) {
        let f = Form(1, 1, group);
        if self.a.vex.is_some() {
            vex(&mut self.a, wide, false, f, ext, d, Rm::R(a));
        } else {
            self.copy(d, a);
            self.legacy(f, ext, Rm::R(d));
        }
        self.imm(by);
    }

    /// `pshufd d, a, order`
    fn shuffle(&mut self, d: u8, a: u8, order: u8) {
        self.two(false, PSHUFD, d, Rm::R(a));
        self.imm(order);
    }

    pub(super) fn lanes(&mut self, what: Lanewise, d: u8, args: [Op; 3]) {
        let Lanewise { act, lanes, wide } = what;
        let avx = self.a.vex.is_some();
        debug_assert!(avx || !wide, "32 bytes need AVX2");
        let l = Lanes::ALL.iter().position(|x| *x == lanes).expect("listed");
        // Of binary32 no prefix, of binary64 one.
        let fp = u8::from(lanes == Lanes::F64);
        let regs = |s: &Self| {
            let r = |o: Op| if let Op::V(_) = o { s.reg(o) } else { 0 };
            (r(args[0]), r(args[1]), r(args[2]))
        };
        let act = match act {
            Act::Ir(op) => op,
            Act::Spread => {
                let (a, ..) = regs(self);
                match lanes {
                    Lanes::I16 => self.shift(wide, 0x71, 4, d, a, 15),
                    Lanes::I32 => self.shift(wide, 0x72, 4, d, a, 31),
                    Lanes::I64 if !avx => {
                        self.shuffle(d, a, 0xF5);
                        self.shift(false, 0x72, 4, d, d, 31);
                    }
                    // 0 > a
                    _ => {
                        self.zero(d);
                        let f = if lanes == Lanes::U8 { Form(1, 1, 0x64) } else { Form(1, 2, 0x37) };
                        self.lane3(wide, f, d, d, Rm::R(a));
                    }
                }
                return;
            }
            Act::Blend => {
                let (mask, a, b) = regs(self);
                vex(&mut self.a, wide, false, Form(1, 3, 0x4C), d, b, Rm::R(a)); // vpblendvb
                return self.imm((mask & 15) << 4);
            }
            Act::AndNot => {
                let (a, b, _) = regs(self);
                return self.lane3(wide, Form(1, 1, 0xDF), d, a, Rm::R(b));
            }
            Act::Table => {
                let (a, b, _) = regs(self);
                return self.lane3(wide, Form(1, 2, 0x00), d, a, Rm::R(b));
            }
            Act::Steps => return self.steps(d, args),
            Act::Repeat => {
                let [Op::I(x), Op::I(y), _] = args else { unreachable!("two constants") };
                return match (x, y) {
                    (0, 0) => self.zero(d),
                    (-1, -1) => self.lane3(true, Form(1, 1, 0x76), d, d, Rm::R(d)),
                    _ if x == y => {
                        let m = self.a.constant(x as u64);
                        self.two(true, Form(1, 2, 0x59), d, m); // vpbroadcastq
                    }
                    _ => {
                        let m = self.a.pooled([x as u64, y as u64, 0, 0], 16);
                        self.two(true, Form(1, 2, 0x5A), d, m); // vbroadcasti128
                    }
                };
            }
            Act::Sum | Act::SumBoth => unreachable!("only for ARM64"),
        };
        if act == SimdOp::Splat {
            return self.splat(lanes, wide, d, self.src(args[0]));
        }
        if let SimdOp::Shl | SimdOp::ShrU | SimdOp::ShrS = act {
            let (n, ext, by) = match act {
                SimdOp::Shl => ([0, 0x71, 0x72, 0x73][l], 6, 0xF0),
                SimdOp::ShrU => ([0, 0x71, 0x72, 0x73][l], 2, 0xD0),
                _ => ([0, 0x71, 0x72, 0][l], 4, 0xE0),
            };
            let a = self.reg(args[0]);
            debug_assert!(n != 0, "there is no {what:?}");
            return match self.src(args[1]) {
                Src::I(k) => self.shift(wide, n, ext, d, a, k as u8),
                count => {
                    self.load(FTEMP, count, true);
                    self.lane3(wide, Form(1, 1, by | l as u8), d, a, Rm::R(FTEMP));
                }
            };
        }
        let (mut a, mut b, _) = regs(self);
        if what.commutes() && b == d {
            std::mem::swap(&mut a, &mut b);
        }
        let (ra, rb) = (Rm::R(a), Rm::R(b));
        let float = lanes.float();
        match act {
            SimdOp::Add | SimdOp::Sub | SimdOp::Mul | SimdOp::Div if float => {
                let n = match act {
                    SimdOp::Add => 0x58,
                    SimdOp::Sub => 0x5C,
                    SimdOp::Mul => 0x59,
                    _ => 0x5E,
                };
                self.lane3(wide, Form(fp, 1, n), d, a, rb);
            }
            // As `Gen::min_max`, which says why.
            SimdOp::Min | SimdOp::Max if float => {
                let f = Form(fp, 1, if act == SimdOp::Min { 0x5D } else { 0x5F });
                self.lane3(wide, f, d, a, rb);
                self.lane3(wide, f, FTEMP, b, ra);
                if act == SimdOp::Min {
                    self.lane3(wide, Form(0, 1, 0x56), d, d, Rm::R(FTEMP));
                } else {
                    self.lane3(wide, Form(0, 1, 0x57), FTEMP, FTEMP, Rm::R(d));
                    self.lane3(wide, Form(0, 1, 0x56), d, d, Rm::R(FTEMP));
                    self.lane3(wide, Form(fp, 1, 0x5C), d, d, Rm::R(FTEMP));
                }
            }
            SimdOp::Eq | SimdOp::Lt | SimdOp::Le if float => {
                self.lane3(wide, Form(fp, 1, 0xC2), d, a, rb);
                self.imm(match act {
                    SimdOp::Eq => 0,
                    SimdOp::Lt => 1,
                    _ => 2,
                });
            }
            SimdOp::Add => self.lane3(wide, Form(1, 1, ADD[l]), d, a, rb),
            SimdOp::Sub => self.lane3(wide, Form(1, 1, SUB[l]), d, a, rb),
            SimdOp::AddSat => self.lane3(wide, Form(1, 1, [0xDC, 0xED][l]), d, a, rb),
            SimdOp::SubSat => self.lane3(wide, Form(1, 1, [0xD8, 0xE9][l]), d, a, rb),
            SimdOp::Mul if lanes == Lanes::I16 => self.lane3(wide, Form(1, 1, 0xD5), d, a, rb),
            SimdOp::Mul if avx => self.lane3(wide, Form(1, 2, 0x40), d, a, rb),
            SimdOp::Mul => {
                // The products of the even lanes and those of the odd ones, of 64 bits each.
                let product = Form(1, 1, 0xF4);
                self.shuffle(FTEMP, a, 0xF5);
                self.shuffle(FTEMP2, b, 0xF5);
                self.lane3(false, product, FTEMP, FTEMP, Rm::R(FTEMP2));
                self.lane3(false, product, d, a, rb);
                self.shuffle(d, d, 0x08);
                self.shuffle(FTEMP, FTEMP, 0x08);
                self.lane3(false, Form(1, 1, 0x62), d, d, Rm::R(FTEMP));
            }
            SimdOp::Min | SimdOp::Max if lanes == Lanes::I32 => {
                self.lane3(wide, Form(1, 2, if act == SimdOp::Min { 0x39 } else { 0x3D }), d, a, rb)
            }
            SimdOp::Min => self.lane3(wide, Form(1, 1, [0xDA, 0xEA][l]), d, a, rb),
            SimdOp::Max => self.lane3(wide, Form(1, 1, [0xDE, 0xEE][l]), d, a, rb),
            SimdOp::Eq if lanes == Lanes::I64 && avx => self.lane3(wide, Form(1, 2, 0x29), d, a, rb),
            SimdOp::Eq if lanes == Lanes::I64 => {
                self.lane3(false, Form(1, 1, EQ[2]), d, a, rb);
                self.shuffle(FTEMP, d, 0xB1);
                self.lane3(false, Form(1, 1, 0xDB), d, d, Rm::R(FTEMP));
            }
            SimdOp::Eq => self.lane3(wide, Form(1, 1, EQ[l]), d, a, rb),
            SimdOp::Lt if lanes == Lanes::I64 && avx => self.lane3(wide, Form(1, 2, 0x37), d, b, ra),
            SimdOp::Lt if lanes == Lanes::I64 => {
                // Where the upper halves are the same, `a - b` borrows from them if the lower one of `a` is less.
                self.lane3(false, Form(1, 1, EQ[2]), d, a, rb);
                self.lane3(false, Form(1, 1, SUB[3]), FTEMP, a, rb);
                self.lane3(false, Form(1, 1, 0xDB), d, d, Rm::R(FTEMP));
                self.lane3(false, Form(1, 1, GREATER[2]), FTEMP, b, ra);
                self.lane3(false, Form(1, 1, 0xEB), d, d, Rm::R(FTEMP));
                self.shuffle(d, d, 0xF5);
            }
            SimdOp::Lt => {
                debug_assert!(lanes != Lanes::U8, "there is none without a sign");
                self.lane3(wide, Form(1, 1, GREATER[l]), d, b, ra);
            }
            SimdOp::And => self.lane3(wide, Form(1, 1, 0xDB), d, a, rb),
            SimdOp::Or => self.lane3(wide, Form(1, 1, 0xEB), d, a, rb),
            SimdOp::Xor => self.lane3(wide, PXOR, d, a, rb),
            SimdOp::Sqrt => self.two(wide, Form(fp, 1, 0x51), d, ra),
            SimdOp::OfInt => self.two(wide, Form(0, 1, 0x5B), d, ra),
            SimdOp::Narrow if lanes == Lanes::F32 => {
                let narrow = Form(1, 1, 0x5A);
                self.two(wide, narrow, d, ra);
                self.two(wide, narrow, FTEMP, rb);
                if wide {
                    self.lane3(true, Form(1, 3, 0x38), d, d, Rm::R(FTEMP)); // vinserti128
                    self.imm(1);
                    self.quarters(d, d, 0xD8);
                } else {
                    self.lane3(false, UNPACK_LOW_64, d, d, Rm::R(FTEMP));
                }
            }
            SimdOp::Narrow => self.lane3(wide, Form(1, 1, [0x67, 0x6B][l]), d, a, rb),
            SimdOp::WidenLow | SimdOp::WidenHigh => {
                let high = act == SimdOp::WidenHigh;
                let up = if high { 8 } else { 0 };
                match lanes {
                    Lanes::I16 => {
                        self.zero(FTEMP);
                        self.lane3(wide, Form(1, 1, 0x60 + up), d, a, Rm::R(FTEMP));
                    }
                    // Each number twice, and then the upper one with its sign.
                    Lanes::I32 => {
                        self.lane3(wide, Form(1, 1, 0x61 + up), d, a, ra);
                        self.shift(wide, 0x72, 4, d, d, 16);
                    }
                    Lanes::I64 => {
                        self.zero(FTEMP);
                        self.lane3(wide, Form(1, 1, GREATER[2]), FTEMP, FTEMP, ra);
                        self.lane3(wide, Form(1, 1, 0x62 + up), d, a, Rm::R(FTEMP));
                    }
                    _ => {
                        let widen = Form(0, 1, 0x5A);
                        if wide {
                            self.quarters(FTEMP, a, if high { 0x0D } else { 0x08 });
                            self.two(true, widen, d, Rm::R(FTEMP));
                        } else if high {
                            self.shuffle(d, a, 0xEE);
                            self.two(false, widen, d, Rm::R(d));
                        } else {
                            self.two(false, widen, d, ra);
                        }
                    }
                }
            }
            SimdOp::Bits => match lanes {
                Lanes::U8 => self.two(wide, Form(1, 1, 0xD7), d, ra),
                Lanes::I16 => {
                    // Each as one byte, with its sign.
                    self.lane3(wide, Form(1, 1, 0x63), FTEMP, a, ra);
                    if wide {
                        self.quarters(FTEMP, FTEMP, 0xD8);
                    }
                    self.two(false, Form(1, 1, 0xD7), d, Rm::R(FTEMP));
                    if !wide {
                        enc(&mut self.a, false, true, &[0x0F, 0xB6], d, Rm::R(d));
                        // movzx d32, d8
                    }
                }
                _ => self.two(wide, Form(u8::from(lanes == Lanes::I64), 1, 0x50), d, ra),
            },
            SimdOp::Low => self.copy(d, a),
            SimdOp::High => {
                vex(&mut self.a, true, false, Form(1, 3, 0x39), a, 0, Rm::R(d)); // vextracti128
                self.imm(1);
            }
            SimdOp::Join => {
                self.lane3(true, Form(1, 3, 0x38), d, a, rb);
                self.imm(1);
            }
            _ => unreachable!("{what:?} is made of others"),
        }
    }

    /// `vpermq d, a, order`: quarters of 32 bytes.
    fn quarters(&mut self, d: u8, a: u8, order: u8) {
        vex(&mut self.a, true, true, Form(1, 3, 0x00), d, 0, Rm::R(a));
        self.imm(order);
    }

    fn splat(&mut self, lanes: Lanes, wide: bool, d: u8, x: Src) {
        if lanes == Lanes::F32 {
            let x = super::in_reg(x);
            if self.a.vex.is_some() {
                vex(&mut self.a, false, false, Form(3, 1, 0x5A), d, x, Rm::R(x));
            // vcvtsd2ss
            } else {
                sse(&mut self.a, SD, false, 0x5A, d, Rm::R(x));
            }
        } else if let (64, true) = (lanes.bits(), self.a.vex.is_some()) {
            // From where the number is. The bits of a float, too: not all of these have a form of their own for them.
            let from = match x {
                Src::R(r) if super::is_float(r) => Rm::R(r),
                Src::M(_) => x.rm(),
                _ => {
                    self.load(d, x, true);
                    Rm::R(d)
                }
            };
            let f = match (lanes, wide) {
                (Lanes::F64, true) => Form(1, 2, 0x19),  // vbroadcastsd
                (Lanes::F64, false) => Form(3, 1, 0x12), // vmovddup
                _ => Form(1, 2, 0x59),
            };
            return self.two(wide, f, d, from);
        } else {
            // The bits of an integer or of a float.
            self.load(d, x, true);
        }
        if self.a.vex.is_some() {
            let n = match lanes {
                Lanes::U8 => 0x78,
                Lanes::I16 => 0x79,
                Lanes::I32 | Lanes::F32 => 0x58,
                Lanes::I64 | Lanes::F64 => 0x59,
            };
            return self.two(wide, Form(1, 2, n), d, Rm::R(d)); // vpbroadcast
        }
        match lanes {
            Lanes::I32 | Lanes::F32 => return self.shuffle(d, d, 0),
            Lanes::I64 | Lanes::F64 => {}
            _ => {
                if lanes == Lanes::U8 {
                    self.lane3(false, Form(1, 1, 0x60), d, d, Rm::R(d));
                }
                self.two(false, Form(3, 1, 0x70), d, Rm::R(d)); // pshuflw
                self.imm(0);
            }
        }
        self.lane3(false, UNPACK_LOW_64, d, d, Rm::R(d));
    }

    /// [`Act::Steps`] behind the end of the stack: the table, a 0 behind it, the indices, and the result.
    fn steps(&mut self, d: u8, args: [Op; 3]) {
        // On Windows nothing behind the end of the stack is safe.
        let lowered = if self.a.reach == Reach::R15 { BEHIND } else { 0 };
        let (table, result) = (lowered - 64, lowered - 16);
        let (a, b) = (self.reg(args[0]), self.reg(args[1]));
        let at = |disp: i32| Rm::M { base: Some(RSP), index: None, disp };
        let store = |s: &mut Self, r: u8, disp: i32| sse(&mut s.a, 0, false, 0x11, r, at(disp)); // movups
        if lowered > 0 {
            enc(&mut self.a, true, false, &[LEA], RSP, at(-lowered));
        }
        store(self, a, table);
        self.zero(FTEMP);
        store(self, FTEMP, table + 16);
        // From 128 on it is 16, where the 0 is.
        self.copy(d, b);
        for (n, byte) in [(0xDB, 0x8F), (0xDA, 16)] {
            let m = self.a.mask(u64::from_le_bytes([byte; 8]));
            sse(&mut self.a, 0x66, false, n, d, m); // pand, pminub
        }
        store(self, d, table + 32);
        let top = self.a.label();
        super::mov_r_imm(&mut self.a, RDX, -16, true);
        self.a.bind(top);
        let next = |disp: i32| Rm::M { base: Some(RSP), index: Some((RDX, 0)), disp };
        enc(&mut self.a, false, false, &[0x0F, 0xB6], RAX, next(table + 48)); // movzx eax, byte
        enc(&mut self.a, false, false, &[0x0F, 0xB6], RAX, Rm::M { base: Some(RSP), index: Some((RAX, 0)), disp: table });
        enc(&mut self.a, false, true, &[0x88], RAX, next(result + 16));
        super::alu_imm(&mut self.a, 0, Rm::R(RDX), 1);
        self.a.jcc(super::CC_NE, top);
        sse(&mut self.a, 0, false, 0x10, d, at(result));
        if lowered > 0 {
            enc(&mut self.a, true, false, &[LEA], RSP, at(lowered));
        }
        self.flags = None;
    }
}
