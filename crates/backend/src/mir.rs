//! The middle representation of the optimising backends, x86-64 (`x86opt.rs`), ARM64
//! (`a64opt.rs`) and Wasm (`wasmopt.rs`): a control-flow graph in SSA form.
//!
//! A function is a list of basic blocks over virtual registers (`V`), one 64-bit vreg per
//! slot of a value (see `layout`). Every vreg has one definition: a function parameter, a
//! block parameter (what other compilers call a phi) or one instruction. An edge passes
//! one argument per parameter of its target. Operands (`Op`) are vregs or constants, so
//! constants, locals, constructors and match binders cost no instruction.
//!
//! A vreg has a [`Class`]: it holds an integer or a float ([`Fun::class`]). Instructions
//! that move a value (`Copy`, `Select`, `Load`, `Store`, calls, edges) take either, and the
//! operands say which; the others have float forms of their own (`FBin`, `FUn`, `Conv`,
//! `FConst`, `FBinMem`). A comparison of floats is a condition like any other, with a `Cc` of
//! its own. Nothing here depends on a target: how the operations are done is the emitter's
//! business. A NaN may have any bits; see `ToBits`.
//!
//! [`build`] makes the graph from the IR tree. A self tail call becomes a jump back to a
//! loop header whose parameters are the function's, so a Vow loop is a loop here; after
//! inlining (`mopt.rs`) a caller contains the loops of its callees. So does a self call
//! whose result is only added to something before it is returned ([`accumulate`]).
//!
//! [`verify`] checks the invariants (one definition, definitions dominate uses, edge
//! arities) and runs after every pass in builds with debug assertions.

use crate::a64low::ArmOp;
use crate::check::prim_signature;
pub(crate) use crate::layout::Class;
use crate::layout::Layout;
use crate::passes::{Before, Was};
use crate::range::calls::Given;
use crate::simd::lanewise::{self, Lanewise};
use crate::single::SingleOp;
use crate::vector::Kernel;
use crate::x86par::{self, Records, Routine};
use crate::BackendError;
use crate::{float, foreign};
use std::cell::RefCell;
use std::collections::BTreeSet;
use std::sync::Arc;
use vow_ir::{Expr, Func, FuncId, ParCall, PrimOp, Program, SysOp, Ty, INITIAL_MEMORY};

pub(crate) type V = u32;
pub(crate) type B = u32;

/// The most instructions a function may have here; larger ones go to the plain backend. No
/// program that `validate` accepts has one today, so the tests of this crate use less.
pub(crate) const MAX_INSTS: usize = if cfg!(test) { 20_000 } else { 1_000_000 };

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Op {
    V(V),
    I(i64),
    /// A float constant by its bits; a NaN has the canonical ones.
    F(u64),
}

impl Op {
    /// The constant that a slot of this class holds where a constructor does not use it.
    pub(crate) fn zero(class: Class) -> Op {
        match class {
            Class::Int => Op::I(0),
            Class::Float => Op::F(0),
            Class::Pair | Class::Quad => unreachable!("no slot of a value is a pair"),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum BinOp {
    Add,
    Sub,
    Mul,
    And,
    Or,
    Xor,
    Shl,
    ShrU,
    ShrS,
    /// Rotation to the left, by the count modulo 64. Only `mopt::lower` makes it, after the
    /// vector passes, which do not know it.
    Rotl,
    /// Rotation of the low 32 bits to the left, by the count modulo 32; the high 32 bits of the
    /// result are 0. By 0 it cuts a number to 32 bits. Made as `Rotl`, not for WebAssembly, and only
    /// by constants.
    Rotl32,
}

impl BinOp {
    pub(crate) fn commutes(self) -> bool {
        matches!(self, BinOp::Add | BinOp::Mul | BinOp::And | BinOp::Or | BinOp::Xor)
    }

    pub(crate) fn is_shift(self) -> bool {
        matches!(self, BinOp::Shl | BinOp::ShrU | BinOp::ShrS | BinOp::Rotl | BinOp::Rotl32)
    }

    pub(crate) fn eval(self, x: i64, y: i64) -> i64 {
        match self {
            BinOp::Add => x.wrapping_add(y),
            BinOp::Sub => x.wrapping_sub(y),
            BinOp::Mul => x.wrapping_mul(y),
            BinOp::And => x & y,
            BinOp::Or => x | y,
            BinOp::Xor => x ^ y,
            // `wrapping_shl` takes the count modulo 64, as the IR does.
            BinOp::Shl => x.wrapping_shl(y as u32),
            BinOp::ShrU => (x as u64).wrapping_shr(y as u32) as i64,
            BinOp::ShrS => x.wrapping_shr(y as u32),
            BinOp::Rotl => x.rotate_left(y as u32 & 63),
            BinOp::Rotl32 => i64::from((x as u32).rotate_left(y as u32 & 31)),
        }
    }
}

/// An operation of two floats, as in the IR.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum FBinOp {
    Add,
    Sub,
    Mul,
    Div,
    Min,
    Max,
}

impl FBinOp {
    /// Whether the operands can be exchanged. Only the bits of a NaN can depend on the order.
    pub(crate) fn commutes(self) -> bool {
        !matches!(self, FBinOp::Sub | FBinOp::Div)
    }

    /// The bits of the result on constants.
    pub(crate) fn eval(self, x: u64, y: u64) -> u64 {
        let op = match self {
            FBinOp::Add => PrimOp::FAdd,
            FBinOp::Sub => PrimOp::FSub,
            FBinOp::Mul => PrimOp::FMul,
            FBinOp::Div => PrimOp::FDiv,
            FBinOp::Min => PrimOp::FMin,
            FBinOp::Max => PrimOp::FMax,
        };
        float::binary(op, x, y).expect("a binary operation on floats")
    }
}

/// An operation from a float to a float, as in the IR.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum FUnOp {
    Sqrt,
    Abs,
    Neg,
    Floor,
    Ceil,
    Trunc,
    Nearest,
    /// To the nearest binary32 number.
    Narrow,
}

impl FUnOp {
    pub(crate) fn eval(self, x: u64) -> u64 {
        let op = match self {
            FUnOp::Sqrt => PrimOp::FSqrt,
            FUnOp::Abs => PrimOp::FAbs,
            FUnOp::Neg => PrimOp::FNeg,
            FUnOp::Floor => PrimOp::FFloor,
            FUnOp::Ceil => PrimOp::FCeil,
            FUnOp::Trunc => PrimOp::FTrunc,
            FUnOp::Nearest => PrimOp::FNearest,
            FUnOp::Narrow => PrimOp::FRound32,
        };
        float::unary(op, x).expect("a unary operation on floats")
    }
}

/// A conversion between an integer and a float.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum ConvOp {
    /// `FFromI64`
    FromInt,
    /// `FToI64`: saturating, 0 for NaN.
    ToInt,
    /// The bits as they are in the register, whatever they are for a NaN. So the result
    /// may only be stored, turned back into a float, or used where the value is known not to
    /// be a NaN; the IR's `FToBits` is this and a `Select` ([`Builder::to_bits`]).
    ToBits,
    /// `FFromBits`
    FromBits,
}

impl ConvOp {
    /// The class of the operand and of the result.
    pub(crate) fn classes(self) -> (Class, Class) {
        match self {
            ConvOp::FromInt | ConvOp::FromBits => (Class::Int, Class::Float),
            ConvOp::ToInt | ConvOp::ToBits => (Class::Float, Class::Int),
        }
    }

    /// The result on a constant of the operand's class.
    pub(crate) fn eval(self, a: Op) -> Option<Op> {
        Some(match (self, a) {
            (ConvOp::FromInt, Op::I(n)) => Op::F(float::from_i64(n)),
            (ConvOp::FromBits, Op::I(n)) => Op::F(float::bits(f64::from_bits(n as u64))),
            (ConvOp::ToInt, Op::F(x)) => Op::I(float::to_i64(x)),
            (ConvOp::ToBits, Op::F(x)) => Op::I(x as i64),
            _ => return None,
        })
    }
}

/// A comparison. The numbers of the integer ones are x86 condition codes. The `F` ones
/// compare floats: a NaN on either side makes `FEq`, `FLt` and `FLe` false, and so their
/// negations `FNe`, `FNlt` and `FNle` true. The `U` ones compare integers without sign: only
/// the optimiser makes them (`ranges` in `mopt.rs`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub(crate) enum Cc {
    E = 0x4,
    Ne = 0x5,
    L = 0xC,
    Ge = 0xD,
    Le = 0xE,
    G = 0xF,
    FEq = 0x10,
    FNe = 0x11,
    FLt = 0x12,
    FNlt = 0x13,
    FLe = 0x14,
    FNle = 0x15,
    UL = 0x2,
    UGe = 0x3,
    ULe = 0x6,
    UG = 0x7,
}

impl Cc {
    pub(crate) fn negate(self) -> Cc {
        match self {
            Cc::E => Cc::Ne,
            Cc::Ne => Cc::E,
            Cc::L => Cc::Ge,
            Cc::Ge => Cc::L,
            Cc::Le => Cc::G,
            Cc::G => Cc::Le,
            Cc::FEq => Cc::FNe,
            Cc::FNe => Cc::FEq,
            Cc::FLt => Cc::FNlt,
            Cc::FNlt => Cc::FLt,
            Cc::FLe => Cc::FNle,
            Cc::FNle => Cc::FLe,
            Cc::UL => Cc::UGe,
            Cc::UGe => Cc::UL,
            Cc::ULe => Cc::UG,
            Cc::UG => Cc::ULe,
        }
    }

    /// Whether it compares floats.
    pub(crate) fn float(self) -> bool {
        self as u8 >= Cc::FEq as u8
    }

    /// The condition for `b cc a`, given the one for `a cc b`, of integers. The ordered
    /// comparisons of floats have no such condition here.
    pub(crate) fn swap(self) -> Cc {
        debug_assert!(!self.float());
        match self {
            Cc::L => Cc::G,
            Cc::G => Cc::L,
            Cc::Le => Cc::Ge,
            Cc::Ge => Cc::Le,
            Cc::UL => Cc::UG,
            Cc::UG => Cc::UL,
            Cc::ULe => Cc::UGe,
            Cc::UGe => Cc::ULe,
            other => other,
        }
    }

    pub(crate) fn eval(self, a: i64, b: i64) -> bool {
        match self {
            Cc::E => a == b,
            Cc::Ne => a != b,
            Cc::L => a < b,
            Cc::Ge => a >= b,
            Cc::Le => a <= b,
            Cc::G => a > b,
            Cc::UL => (a as u64) < b as u64,
            Cc::UGe => a as u64 >= b as u64,
            Cc::ULe => a as u64 <= b as u64,
            Cc::UG => a as u64 > b as u64,
            _ => unreachable!("a comparison of floats"),
        }
    }

    pub(crate) fn eval_float(self, a: u64, b: u64) -> bool {
        let (op, want) = match self {
            Cc::FEq => (PrimOp::FEq, true),
            Cc::FNe => (PrimOp::FEq, false),
            Cc::FLt => (PrimOp::FLt, true),
            Cc::FNlt => (PrimOp::FLt, false),
            Cc::FLe => (PrimOp::FLe, true),
            Cc::FNle => (PrimOp::FLe, false),
            _ => unreachable!("a comparison of integers"),
        };
        float::compare(op, a, b).expect("a comparison of floats") == want
    }
}

/// `a cc b`, or with `test` (and `cc` `E` or `Ne`) `(a & b) cc 0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Cond {
    pub(crate) test: bool,
    pub(crate) cc: Cc,
    pub(crate) a: Op,
    pub(crate) b: Op,
}

impl Cond {
    pub(crate) fn cmp(cc: Cc, a: Op, b: Op) -> Cond {
        Cond { test: false, cc, a, b }
    }

    pub(crate) fn negate(self) -> Cond {
        Cond { cc: self.cc.negate(), ..self }
    }

    /// The outcome, if both operands are constants.
    pub(crate) fn known(self) -> Option<bool> {
        match (self.a, self.b) {
            (Op::I(x), Op::I(y)) if self.test => Some(self.cc.eval(x & y, 0)),
            (Op::I(x), Op::I(y)) => Some(self.cc.eval(x, y)),
            (Op::F(x), Op::F(y)) => Some(self.cc.eval_float(x, y)),
            _ => None,
        }
    }
}

/// `Some((op, a, b))` if a choice between floats is what one machine instruction does:
/// `a < b ? a : b` or `a > b ? a : b`, which is not `FMin` or `FMax` if one of them is a NaN
/// or they are zeros. `op` is `Min` or `Max`.
pub(crate) fn min_max(cond: Cond, t: Op, f: Op) -> Option<(FBinOp, Op, Op)> {
    let (t, f) = match cond.cc {
        Cc::FLt => (t, f),
        Cc::FNlt => (f, t),
        _ => return None,
    };
    if (cond.a, cond.b) == (t, f) {
        Some((FBinOp::Min, t, f))
    } else if (cond.b, cond.a) == (t, f) {
        Some((FBinOp::Max, t, f))
    } else {
        None
    }
}

/// The address `base + (index << shift) + disp`, wrapping. An absent part is `I(0)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Addr {
    pub(crate) base: Op,
    pub(crate) index: Op,
    pub(crate) shift: u8,
    pub(crate) disp: i64,
}

impl Addr {
    pub(crate) fn of(base: Op) -> Addr {
        Addr { base, index: Op::I(0), shift: 0, disp: 0 }.normal()
    }

    /// `disp` bytes behind `base`, which may be a constant.
    pub(crate) fn behind(base: Op, disp: i64) -> Addr {
        Addr { base, index: Op::I(0), shift: 0, disp }.normal()
    }

    /// Constant parts folded into the displacement; a lone unscaled index is the base.
    pub(crate) fn normal(mut self) -> Addr {
        if let Op::I(k) = self.index {
            self.disp = self.disp.wrapping_add(k.wrapping_shl(u32::from(self.shift)));
            self.index = Op::I(0);
            self.shift = 0;
        }
        if let Op::I(k) = self.base {
            self.disp = self.disp.wrapping_add(k);
            self.base = Op::I(0);
            if self.shift == 0 {
                std::mem::swap(&mut self.base, &mut self.index);
            }
        }
        self
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum RtFn {
    Print,
    Grow,
    PrintBytes,
    Fill,
    /// An import of the program, by `ImportId` (Wasm only).
    Host(u32),
    /// One operation of the outside world. The operands are as in the IR: an address is an
    /// offset into the memory, which the emitter turns into what its target needs. What it
    /// may do to the memory is in its row ([`SysOp::row`]).
    Sys(SysOp),
    /// Threads (`x86par.rs`).
    Thread(Routine),
    /// Counting for `Options::stoppable`, in Wasm only (`wasmopt/turns.rs`): counts as many as its operand says, and the
    /// result is less than 0 when it is time to call the host;
    Fuel,
    /// counts, and calls it if it is.
    Turn,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Inst {
    Bin {
        op: BinOp,
        dst: V,
        a: Op,
        b: Op,
    },
    /// Truncating division or remainder; the divisor is not zero when it is executed.
    Div {
        rem: bool,
        dst: V,
        a: Op,
        b: Op,
    },
    /// The high 64 bits of the signed 128-bit product `a * k`.
    MulHi {
        dst: V,
        a: Op,
        k: i64,
    },
    /// The high 64 bits of the 128-bit product of two numbers without sign (x86-64 only).
    MulHigh {
        dst: V,
        a: Op,
        b: Op,
    },
    /// `(high * 2^64 + low) / by` without the fraction, all without sign, where `high < by` (x86-64 only).
    DivWide {
        dst: V,
        high: Op,
        low: Op,
        by: Op,
    },
    /// How many zeros are below the lowest bit of `a` that is set. For 0 it is 64 if `zero`; otherwise `a` is
    /// not 0 where the result is used, and what comes out for 0 is any number.
    Ctz {
        dst: V,
        a: Op,
        zero: bool,
    },
    /// The address itself.
    Lea {
        dst: V,
        addr: Addr,
    },
    /// 1 if the condition holds, else 0.
    Set {
        dst: V,
        cond: Cond,
    },
    /// Between floats only what [`min_max`] knows.
    Select {
        dst: V,
        cond: Cond,
        t: Op,
        f: Op,
    },
    /// A constant in a register, where an instruction cannot take it as an immediate.
    Const {
        dst: V,
        val: i64,
    },
    Copy {
        dst: V,
        src: Op,
    },
    Load {
        wide: bool,
        dst: V,
        addr: Addr,
    },
    Store {
        wide: bool,
        addr: Addr,
        val: Op,
    },
    /// `dst = a op load64(addr)`; with a `text` it stops the program as [`Inst::Exact`] does.
    BinMem {
        op: BinOp,
        dst: V,
        a: Op,
        addr: Addr,
        text: Option<i64>,
    },
    /// `store64(addr, load64(addr) op val)`; with a `text` it stops the program as [`Inst::Exact`] does.
    Update {
        op: BinOp,
        addr: Addr,
        val: Op,
        text: Option<i64>,
    },
    /// Stops the program (`ud2`) unless the access at `addr` lies inside the memory.
    Check {
        wide: bool,
        addr: Op,
    },
    /// Ends the program, with the message at `text`, unless `op(a, b)` without wrapping is an `i64`; `op` is `Add`, `Sub` or
    /// `Mul`. The [`Inst::Bin`] that computes it stands behind this and knows nothing of it.
    Fits {
        op: BinOp,
        a: Op,
        b: Op,
        text: i64,
    },
    /// Both in one, as the machines do it (`mopt::join_checks`, just before code generation).
    Exact {
        op: BinOp,
        dst: V,
        a: Op,
        b: Op,
        text: i64,
    },
    MemSize {
        dst: V,
    },
    Call {
        func: u32,
        args: Vec<Op>,
        rets: Vec<V>,
    },
    Rt {
        f: RtFn,
        args: Vec<Op>,
        ret: Option<V>,
    },
    FBin {
        op: FBinOp,
        dst: V,
        a: Op,
        b: Op,
    },
    FUn {
        op: FUnOp,
        dst: V,
        a: Op,
    },
    Conv {
        op: ConvOp,
        dst: V,
        a: Op,
    },
    /// A float constant in a register.
    FConst {
        dst: V,
        bits: u64,
    },
    /// `dst = a op fload(addr)`.
    FBinMem {
        op: FBinOp,
        dst: V,
        a: Op,
        addr: Addr,
    },
    /// The word of the thread. Not pure: `Routine::SetOwn` changes it.
    Own {
        dst: V,
    },
    /// Reads or writes a number with fewer than 64 bits, or a pair.
    LoadAs {
        elem: Elem,
        dst: V,
        addr: Addr,
    },
    StoreAs {
        elem: Elem,
        addr: Addr,
        val: Op,
    },
    /// Reads the 64 bits of an integer that another thread may write meanwhile (`PrimOp::LoadWord`). In WebAssembly
    /// this and the next are a [`Routine`].
    ///
    /// They are instructions of their own, and [`Inst::access`] does not know them, so that a pass that moves, joins, forwards or
    /// drops loads and stores leaves them alone. Each happens where the program has it and as often: what one read gives
    /// says nothing about the next. Only a read whose value nobody uses may go.
    LoadShared {
        dst: V,
        addr: Addr,
    },
    /// Writes such a word (`PrimOp::StoreWord`).
    StoreShared {
        addr: Addr,
        val: Op,
    },
    /// A loop in vector instructions (`vector.rs`). The operands and results are those that
    /// [`Kernel`] describes, all of them integers.
    Vector {
        kernel: Arc<Kernel>,
        args: Vec<Op>,
        rets: Vec<V>,
    },
    /// A word of the process's secret: a constant whose value nobody knows here. Pure.
    Secret {
        dst: V,
        word: u8,
    },
    /// Works on two numbers at once ([`Class::Pair`]), or makes pairs or takes them apart. Pure.
    /// An operation without a second operand has `I(0)` there. `slp.rs` makes them.
    Wide {
        op: WideOp,
        dst: V,
        a: Op,
        b: Op,
    },
    /// An instruction only ARM64 has (`a64low.rs`), of up to four integers. Pure.
    Arm {
        op: ArmOp,
        dst: V,
        args: [Op; 4],
    },
    /// An operation on vectors that the program asks for (`simd/lanewise.rs`). Pure.
    Lanes {
        op: Lanewise,
        dst: V,
        args: [Op; 3],
    },
    /// An operation on floats of 32 bits (`single.rs`, just before registers are given out). Pure.
    Single {
        op: SingleOp,
        dst: V,
        a: Op,
        b: Op,
    },
}

/// What an [`Inst::Wide`] does. The two numbers of a pair are called lanes, and lane 0 is the
/// one at the lower address. A pair does not know whether its lanes are integers or floats.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum WideOp {
    /// The same operation in both lanes, with the results of [`Inst::FBin`].
    Float(FBinOp),
    /// `Sqrt`, `Abs` or `Neg`
    Unary(FUnOp),
    /// `Add`, `Sub`, `And`, `Or` or `Xor`
    Int(BinOp),
    /// `Shl` or `ShrU` of both lanes by a constant.
    Shift(BinOp, u8),
    Const(u64, u64),
    /// `a`, a number of this class, in both lanes.
    Splat(Class),
    /// `a` in lane 0 and `b` in lane 1, both numbers of this class.
    Join(Class),
    /// Lane 0 or 1 of `a`, as a number of this class.
    Lane(Class, u8),
    /// Lane `x` of `a` in lane 0, and lane `y` of `b` in lane 1.
    Shuffle(u8, u8),
}

impl WideOp {
    /// Whether the operands can be exchanged.
    pub(crate) fn commutes(self) -> bool {
        match self {
            WideOp::Float(op) => op.commutes(),
            WideOp::Int(op) => op.commutes(),
            _ => false,
        }
    }

    /// Whether there is a second operand.
    pub(crate) fn two(self) -> bool {
        self.classes().1.is_some()
    }

    /// The classes of the operands (`None`: there is none) and of the result.
    fn classes(self) -> (Option<Class>, Option<Class>, Class) {
        use Class::Pair;
        match self {
            WideOp::Float(_) | WideOp::Int(_) | WideOp::Shuffle(..) => (Some(Pair), Some(Pair), Pair),
            WideOp::Unary(_) | WideOp::Shift(..) => (Some(Pair), None, Pair),
            WideOp::Const(..) => (None, None, Pair),
            WideOp::Splat(c) => (Some(c), None, Pair),
            WideOp::Join(c) => (Some(c), Some(c), Pair),
            WideOp::Lane(c, _) => (Some(Pair), None, c),
        }
    }
}

/// What a load or store moves.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum Elem {
    /// A byte, zero-extended, and the same of two and four.
    U8,
    U16,
    U32,
    /// Sign-extended.
    I8,
    I16,
    I32,
    /// A binary32 number, which is a float (of 64 bits) here.
    F32,
    /// The 64 bits of a value of either class.
    Word,
    /// Two of them.
    Pair,
    /// Two pairs, for a [`Class::Quad`].
    Quad,
    /// The lowest 32 bits of a register for floats, whose other bits mean nothing (`single.rs`).
    Single,
    /// A word that is a length (`PrimOp::LoadLen`), from 0 to [`vow_ir::MAX_LEN`]. Only until the tests of sums are looked at:
    /// [`crate::range::plain_lengths`] makes ordinary loads of them, so that the emitters do not see them.
    Length,
}

impl Elem {
    pub(crate) fn bytes(self) -> i64 {
        match self {
            Elem::U8 | Elem::I8 => 1,
            Elem::U16 | Elem::I16 => 2,
            Elem::U32 | Elem::I32 | Elem::F32 | Elem::Single => 4,
            Elem::Word | Elem::Length => 8,
            Elem::Pair => 16,
            Elem::Quad => 32,
        }
    }

    /// What is loaded or stored by [`Inst::LoadAs`] and [`Inst::StoreAs`].
    pub(crate) fn class(self) -> Class {
        match self {
            Elem::F32 | Elem::Single => Class::Float,
            Elem::Pair => Class::Pair,
            Elem::Quad => Class::Quad,
            _ => Class::Int,
        }
    }

    /// What a [`Inst::Load`] or [`Inst::Store`] moves.
    pub(crate) fn of(wide: bool) -> Elem {
        if wide {
            Elem::Word
        } else {
            Elem::U8
        }
    }

    /// Whether a store of either writes the same bytes for a number that both can hold.
    pub(crate) fn same_bytes(self, other: Elem) -> bool {
        self == other || self.class() == Class::Int && other.class() == Class::Int && self.bytes() == other.bytes()
    }

    /// What is known of a word is known of a length, and the other way round.
    pub(crate) fn plain(self) -> Elem {
        if self == Elem::Length {
            Elem::Word
        } else {
            self
        }
    }

    /// The intervals of the integers it can hold: what is read lies in it.
    pub(crate) fn range(self) -> (i64, i64) {
        match self {
            Elem::U8 => (0, 255),
            Elem::U16 => (0, u16::MAX.into()),
            Elem::U32 => (0, u32::MAX.into()),
            Elem::I8 => (i8::MIN.into(), i8::MAX.into()),
            Elem::I16 => (i16::MIN.into(), i16::MAX.into()),
            Elem::I32 => (i32::MIN.into(), i32::MAX.into()),
            Elem::Length => (0, vow_ir::MAX_LEN),
            Elem::F32 | Elem::Single | Elem::Word | Elem::Pair | Elem::Quad => (i64::MIN, i64::MAX),
        }
    }
}

/// How long an operand must keep its register within its instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Until {
    /// Read before anything is written.
    Start = 1,
    /// Read after the fixed registers of the instruction are written, before its result.
    Clobber = 2,
    /// Read after the result may have been written.
    End = 3,
}

impl Inst {
    /// The result of a sum that stops the program if it does not fit, and that needs no register if nothing reads it.
    pub(crate) fn tested_sum(&self) -> Option<V> {
        match self {
            Inst::Exact { dst, .. } | Inst::BinMem { dst, text: Some(_), .. } => Some(*dst),
            _ => None,
        }
    }

    /// Calls `f` with each operand, how long it is needed, and whether the encoder accepts
    /// it in memory (a spilled vreg then needs no register).
    pub(crate) fn operands(&self, mut f: impl FnMut(Op, Until, bool)) {
        fn addr(a: &Addr, u: Until, f: &mut impl FnMut(Op, Until, bool)) {
            f(a.base, u, false);
            f(a.index, u, false);
        }
        match self {
            Inst::Bin { op, a, b, .. } if op.is_shift() => {
                f(*a, Until::Clobber, true);
                f(*b, Until::Start, true);
            }
            // The sum goes into a register of its own.
            Inst::Fits { op, a, b, .. } if *op != BinOp::Sub => {
                f(*a, Until::Start, true);
                f(*b, Until::Clobber, true);
            }
            Inst::Fits { a, b, .. } => {
                f(*a, Until::Start, false);
                f(*b, Until::Start, true);
            }
            Inst::Bin { op, a, b, .. } | Inst::Exact { op, a, b, .. } => {
                f(*a, Until::Start, true);
                let u = if op.commutes() || a == b { Until::Start } else { Until::End };
                f(*b, u, true);
            }
            Inst::Div { a, b, .. } | Inst::MulHigh { a, b, .. } => {
                f(*a, Until::Start, true);
                f(*b, Until::Clobber, true);
            }
            Inst::DivWide { high, low, by, .. } => {
                f(*high, Until::Start, true);
                f(*low, Until::Start, true);
                f(*by, Until::Clobber, true);
            }
            Inst::MulHi { a, .. } => f(*a, Until::Clobber, true),
            Inst::Ctz { a, .. } => f(*a, Until::Start, true),
            Inst::Lea { addr: a, .. } | Inst::Load { addr: a, .. } | Inst::LoadAs { addr: a, .. } | Inst::LoadShared { addr: a, .. } => {
                addr(a, Until::Start, &mut f)
            }
            Inst::Set { cond, .. } => {
                f(cond.a, Until::Start, true);
                f(cond.b, Until::Start, false);
            }
            Inst::Select { cond, t, f: e, .. } => {
                if let Some((_, a, b)) = min_max(*cond, *t, *e) {
                    f(a, Until::Start, true);
                    return f(b, Until::End, true);
                }
                f(cond.a, Until::Start, true);
                f(cond.b, Until::Start, false);
                if matches!(cond.cc, Cc::FEq | Cc::FNe) && cond.a != cond.b {
                    // Two conditional moves of the same value.
                    let first = |chosen: bool| if chosen { Until::Start } else { Until::End };
                    f(*t, first(cond.cc == Cc::FEq), true);
                    return f(*e, first(cond.cc == Cc::FNe), true);
                }
                // `mov dst, f; cmov dst, t`, or if `dst` holds `t`, `cmov dst, f`, which
                // cannot take a constant.
                f(*t, if matches!(e, Op::I(_)) { Until::End } else { Until::Start }, true);
                f(*e, Until::Start, true);
            }
            Inst::Const { .. } | Inst::MemSize { .. } | Inst::FConst { .. } | Inst::Own { .. } | Inst::Secret { .. } => {}
            Inst::Copy { src, .. } => f(*src, Until::Start, true),
            Inst::FBin { op: FBinOp::Min | FBinOp::Max, a, b, .. } => {
                f(*a, Until::End, true);
                f(*b, Until::End, true);
            }
            Inst::FBin { op, a, b, .. } => {
                f(*a, Until::Start, true);
                f(*b, if op.commutes() || a == b { Until::Start } else { Until::End }, true);
            }
            Inst::FUn { op, a, .. } => {
                // The rounding sequences read their operand again after they wrote the result.
                let once = matches!(op, FUnOp::Sqrt | FUnOp::Abs | FUnOp::Neg | FUnOp::Narrow);
                f(*a, if once { Until::Start } else { Until::End }, once);
            }
            Inst::Conv { op: ConvOp::ToInt, a, .. } => f(*a, Until::End, false),
            Inst::Conv { a, .. } => f(*a, Until::Start, true),
            Inst::FBinMem { a, addr: m, .. } => {
                f(*a, Until::Start, true);
                addr(m, Until::Start, &mut f);
            }
            Inst::Store { addr: a, val, .. }
            | Inst::StoreAs { addr: a, val, .. }
            | Inst::StoreShared { addr: a, val }
            | Inst::Update { addr: a, val, .. } => {
                addr(a, Until::Start, &mut f);
                f(*val, Until::Start, false);
            }
            Inst::BinMem { a, addr: m, .. } => {
                f(*a, Until::Start, true);
                addr(m, Until::End, &mut f);
            }
            Inst::Check { addr: a, .. } => f(*a, Until::Start, false),
            Inst::Arm { args, .. } => args.iter().for_each(|a| f(*a, Until::Start, false)),
            Inst::Call { args, .. } | Inst::Rt { args, .. } | Inst::Vector { args, .. } => {
                args.iter().for_each(|a| f(*a, Until::Start, true))
            }
            Inst::Wide { op, a, b, .. } => {
                // An operand of 16 bytes in memory would have to be aligned.
                let memory = matches!(op, WideOp::Splat(_) | WideOp::Join(_) | WideOp::Lane(..));
                let twice = matches!(op, WideOp::Float(FBinOp::Min | FBinOp::Max));
                f(*a, if twice { Until::End } else { Until::Start }, memory);
                f(*b, if !twice && (op.commutes() || a == b) { Until::Start } else { Until::End }, memory);
            }
            // Several instructions, some of them, of which the first writes the result.
            Inst::Lanes { op, args: [a, b, c], .. } => {
                let one = op.one_instruction();
                // The count of a shift goes to a register of its own first, if it is no constant.
                let counted = op.is_shift() && !matches!(b, Op::I(_));
                let first = if counted { Until::Clobber } else { Until::Start };
                f(*a, if one { first } else { Until::End }, false);
                f(*b, if one && (op.commutes() || a == b) { Until::Start } else { Until::End }, false);
                f(*c, Until::End, false);
            }
            Inst::Single { op, a, b, .. } => {
                f(*a, if op.twice() { Until::End } else { Until::Start }, true);
                if op.two() {
                    // From memory `unpcklps` would read 16 bytes.
                    let memory = *op != SingleOp::Zip;
                    f(*b, if !op.twice() && (op.commutes() || a == b) { Until::Start } else { Until::End }, memory);
                }
            }
        }
    }

    pub(crate) fn uses(&self, mut f: impl FnMut(V)) {
        self.operands(|o, _, _| {
            if let Op::V(v) = o {
                f(v)
            }
        });
    }

    pub(crate) fn ops_mut(&mut self, mut f: impl FnMut(&mut Op)) {
        fn addr(a: &mut Addr, f: &mut impl FnMut(&mut Op)) {
            f(&mut a.base);
            f(&mut a.index);
            *a = a.normal();
        }
        match self {
            Inst::Bin { a, b, .. }
            | Inst::Fits { a, b, .. }
            | Inst::Exact { a, b, .. }
            | Inst::Div { a, b, .. }
            | Inst::MulHigh { a, b, .. }
            | Inst::Wide { a, b, .. }
            | Inst::Single { a, b, .. } => {
                f(a);
                f(b);
            }
            Inst::DivWide { high, low, by, .. } => {
                f(high);
                f(low);
                f(by);
            }
            Inst::MulHi { a, .. } | Inst::Ctz { a, .. } => f(a),
            Inst::Lea { addr: a, .. } | Inst::Load { addr: a, .. } | Inst::LoadAs { addr: a, .. } | Inst::LoadShared { addr: a, .. } => {
                addr(a, &mut f)
            }
            Inst::Set { cond, .. } => {
                f(&mut cond.a);
                f(&mut cond.b);
            }
            Inst::Select { cond, t, f: e, .. } => {
                f(&mut cond.a);
                f(&mut cond.b);
                f(t);
                f(e);
            }
            Inst::Const { .. } | Inst::MemSize { .. } | Inst::FConst { .. } | Inst::Own { .. } | Inst::Secret { .. } => {}
            Inst::Copy { src, .. } => f(src),
            Inst::FBin { a, b, .. } => {
                f(a);
                f(b);
            }
            Inst::FUn { a, .. } | Inst::Conv { a, .. } => f(a),
            Inst::FBinMem { a, addr: m, .. } => {
                f(a);
                addr(m, &mut f);
            }
            Inst::Store { addr: a, val, .. }
            | Inst::StoreAs { addr: a, val, .. }
            | Inst::StoreShared { addr: a, val }
            | Inst::Update { addr: a, val, .. } => {
                addr(a, &mut f);
                f(val);
            }
            Inst::BinMem { a, addr: m, .. } => {
                f(a);
                addr(m, &mut f);
            }
            Inst::Check { addr: a, .. } => f(a),
            Inst::Call { args, .. } | Inst::Rt { args, .. } | Inst::Vector { args, .. } => args.iter_mut().for_each(f),
            Inst::Arm { args, .. } => args.iter_mut().for_each(f),
            Inst::Lanes { args, .. } => args.iter_mut().for_each(f),
        }
    }

    pub(crate) fn defs(&self, mut f: impl FnMut(V)) {
        match self {
            Inst::Call { rets, .. } | Inst::Vector { rets, .. } => rets.iter().for_each(|r| f(*r)),
            Inst::Rt { ret, .. } => ret.iter().for_each(|r| f(*r)),
            Inst::Store { .. }
            | Inst::StoreAs { .. }
            | Inst::StoreShared { .. }
            | Inst::Update { .. }
            | Inst::Check { .. }
            | Inst::Fits { .. } => {}
            _ => f(self.dst().expect("the others have one result")),
        }
    }

    /// The result of an instruction that has exactly one.
    pub(crate) fn dst(&self) -> Option<V> {
        match self {
            Inst::Bin { dst, .. }
            | Inst::Exact { dst, .. }
            | Inst::Div { dst, .. }
            | Inst::DivWide { dst, .. }
            | Inst::MulHi { dst, .. }
            | Inst::MulHigh { dst, .. }
            | Inst::Ctz { dst, .. }
            | Inst::Lea { dst, .. }
            | Inst::Set { dst, .. }
            | Inst::Select { dst, .. }
            | Inst::Const { dst, .. }
            | Inst::Copy { dst, .. }
            | Inst::Load { dst, .. }
            | Inst::BinMem { dst, .. }
            | Inst::FBin { dst, .. }
            | Inst::FUn { dst, .. }
            | Inst::Conv { dst, .. }
            | Inst::FConst { dst, .. }
            | Inst::FBinMem { dst, .. }
            | Inst::Own { dst }
            | Inst::Secret { dst, .. }
            | Inst::LoadAs { dst, .. }
            | Inst::LoadShared { dst, .. }
            | Inst::Wide { dst, .. }
            | Inst::Arm { dst, .. }
            | Inst::Lanes { dst, .. }
            | Inst::Single { dst, .. }
            | Inst::MemSize { dst } => Some(*dst),
            Inst::Store { .. }
            | Inst::StoreAs { .. }
            | Inst::StoreShared { .. }
            | Inst::Update { .. }
            | Inst::Check { .. }
            | Inst::Fits { .. }
            | Inst::Call { .. }
            | Inst::Rt { .. }
            | Inst::Vector { .. } => None,
        }
    }

    pub(crate) fn defs_mut(&mut self, mut f: impl FnMut(&mut V)) {
        match self {
            Inst::Bin { dst, .. }
            | Inst::Exact { dst, .. }
            | Inst::Div { dst, .. }
            | Inst::DivWide { dst, .. }
            | Inst::MulHi { dst, .. }
            | Inst::MulHigh { dst, .. }
            | Inst::Ctz { dst, .. }
            | Inst::Lea { dst, .. }
            | Inst::Set { dst, .. }
            | Inst::Select { dst, .. }
            | Inst::Const { dst, .. }
            | Inst::Copy { dst, .. }
            | Inst::Load { dst, .. }
            | Inst::BinMem { dst, .. }
            | Inst::FBin { dst, .. }
            | Inst::FUn { dst, .. }
            | Inst::Conv { dst, .. }
            | Inst::FConst { dst, .. }
            | Inst::FBinMem { dst, .. }
            | Inst::Own { dst }
            | Inst::Secret { dst, .. }
            | Inst::LoadAs { dst, .. }
            | Inst::LoadShared { dst, .. }
            | Inst::Wide { dst, .. }
            | Inst::Arm { dst, .. }
            | Inst::Lanes { dst, .. }
            | Inst::Single { dst, .. }
            | Inst::MemSize { dst } => f(dst),
            Inst::Store { .. }
            | Inst::StoreAs { .. }
            | Inst::StoreShared { .. }
            | Inst::Update { .. }
            | Inst::Check { .. }
            | Inst::Fits { .. } => {}
            Inst::Call { rets, .. } | Inst::Vector { rets, .. } => rets.iter_mut().for_each(f),
            Inst::Rt { ret, .. } => ret.iter_mut().for_each(f),
        }
    }

    /// Whether the value depends on the operands alone and computing it can neither trap
    /// nor be observed, so that it may be computed anywhere its operands are defined.
    pub(crate) fn pure(&self) -> bool {
        match self {
            Inst::Bin { .. }
            | Inst::MulHi { .. }
            | Inst::MulHigh { .. }
            | Inst::Ctz { .. }
            | Inst::Lea { .. }
            | Inst::Set { .. }
            | Inst::Select { .. }
            | Inst::Const { .. }
            | Inst::FBin { .. }
            | Inst::FUn { .. }
            | Inst::Conv { .. }
            | Inst::FConst { .. }
            | Inst::Secret { .. }
            | Inst::Wide { .. }
            | Inst::Arm { .. }
            | Inst::Lanes { .. }
            | Inst::Single { .. }
            | Inst::Copy { .. } => true,
            Inst::Div { b, .. } => matches!(b, Op::I(k) if *k != 0),
            _ => false,
        }
    }

    /// Where a load or store of one value is, and what it moves. Not for a [`Inst::LoadShared`] or [`Inst::StoreShared`].
    pub(crate) fn access(&self) -> Option<(&Addr, Elem)> {
        match self {
            Inst::Load { wide, addr, .. } | Inst::Store { wide, addr, .. } => Some((addr, Elem::of(*wide))),
            Inst::LoadAs { elem, addr, .. } | Inst::StoreAs { elem, addr, .. } => Some((addr, *elem)),
            _ => None,
        }
    }

    /// The address of a load or store, also of a word that threads share.
    pub(crate) fn address(&self) -> Option<&Addr> {
        match self {
            Inst::LoadShared { addr, .. } | Inst::StoreShared { addr, .. } => Some(addr),
            i => i.access().map(|(addr, _)| addr),
        }
    }

    /// Whether the instruction must stay even if nothing uses its result.
    pub(crate) fn effect(&self) -> bool {
        matches!(
            self,
            Inst::Store { .. }
                | Inst::StoreAs { .. }
                | Inst::StoreShared { .. }
                | Inst::Update { .. }
                | Inst::Check { .. }
                | Inst::Fits { .. }
                | Inst::Exact { .. }
                | Inst::BinMem { text: Some(_), .. }
                | Inst::Call { .. }
                | Inst::Rt { .. }
                | Inst::Vector { .. }
        )
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Edge {
    pub(crate) to: B,
    pub(crate) args: Vec<Op>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Term {
    Jmp(Edge),
    Br {
        cond: Cond,
        t: Edge,
        f: Edge,
    },
    /// Edge `v`, or the last one if there is none (`v` counts as unsigned). `exact`: `v` is
    /// always in range.
    Switch {
        v: Op,
        edges: Vec<Edge>,
        exact: bool,
    },
    Ret(Vec<Op>),
    /// A call in tail position that reuses the frame (only made just before code generation).
    Tail {
        func: u32,
        args: Vec<Op>,
    },
    /// Ends the program with this status.
    Exit(Op),
}

impl Term {
    pub(crate) fn edges(&self) -> impl Iterator<Item = &Edge> + Clone {
        let (a, b, rest): (Option<&Edge>, Option<&Edge>, &[Edge]) = match self {
            Term::Jmp(e) => (Some(e), None, &[]),
            Term::Br { t, f, .. } => (Some(t), Some(f), &[]),
            Term::Switch { edges, .. } => (None, None, edges),
            _ => (None, None, &[]),
        };
        a.into_iter().chain(b).chain(rest)
    }

    pub(crate) fn edges_mut(&mut self) -> impl Iterator<Item = &mut Edge> {
        let (a, b, rest): (Option<&mut Edge>, Option<&mut Edge>, &mut [Edge]) = match self {
            Term::Jmp(e) => (Some(e), None, &mut []),
            Term::Br { t, f, .. } => (Some(t), Some(f), &mut []),
            Term::Switch { edges, .. } => (None, None, edges),
            _ => (None, None, &mut []),
        };
        a.into_iter().chain(b).chain(rest)
    }

    /// Every operand except edge arguments.
    pub(crate) fn own_ops(&self, mut f: impl FnMut(Op, bool)) {
        match self {
            Term::Jmp(_) => {}
            Term::Br { cond, .. } => {
                f(cond.a, true);
                f(cond.b, false);
            }
            Term::Switch { v, .. } => f(*v, false),
            Term::Ret(vals) => vals.iter().for_each(|v| f(*v, true)),
            Term::Tail { args, .. } => args.iter().for_each(|v| f(*v, true)),
            Term::Exit(v) => f(*v, true),
        }
    }

    pub(crate) fn uses(&self, mut f: impl FnMut(V)) {
        let mut g = |o: Op| {
            if let Op::V(v) = o {
                f(v)
            }
        };
        self.own_ops(|o, _| g(o));
        for e in self.edges() {
            e.args.iter().for_each(|a| g(*a));
        }
    }

    pub(crate) fn ops_mut(&mut self, mut f: impl FnMut(&mut Op)) {
        match self {
            Term::Jmp(_) => {}
            Term::Br { cond, .. } => {
                f(&mut cond.a);
                f(&mut cond.b);
            }
            Term::Switch { v, .. } | Term::Exit(v) => f(v),
            Term::Ret(vals) => vals.iter_mut().for_each(&mut f),
            Term::Tail { args, .. } => args.iter_mut().for_each(&mut f),
        }
        for e in self.edges_mut() {
            e.args.iter_mut().for_each(&mut f);
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) struct Block {
    pub(crate) params: Vec<V>,
    pub(crate) insts: Vec<Inst>,
    pub(crate) term: Term,
    /// It runs seldom, next to what is around it (`vector.rs`): nothing moves from here into
    /// what runs more often, and registers go to the others first.
    pub(crate) rare: bool,
    /// Which one it was before the passes (`passes.rs`).
    pub(crate) was: Was,
}

/// What each vreg holds. Those not mentioned are integers.
#[derive(Clone, Debug, Default)]
pub(crate) struct Classes(Vec<Class>);

impl Classes {
    pub(crate) fn get(&self, v: V) -> Class {
        self.0.get(v as usize).copied().unwrap_or(Class::Int)
    }

    pub(crate) fn of(&self, o: Op) -> Class {
        match o {
            Op::V(v) => self.get(v),
            Op::I(_) => Class::Int,
            Op::F(_) => Class::Float,
        }
    }

    pub(crate) fn set(&mut self, v: V, class: Class) {
        if class == self.get(v) {
            return;
        }
        if self.0.len() <= v as usize {
            self.0.resize(v as usize + 1, Class::Int);
        }
        self.0[v as usize] = class;
    }
}

/// A function. Block 0 is the entry; it has no parameters and no predecessors.
#[derive(Clone, Debug, Default)]
pub(crate) struct Fun {
    pub(crate) blocks: Vec<Block>,
    pub(crate) nv: V,
    pub(crate) params: Vec<V>,
    /// What [`Cfg::new`] returned last.
    cfg: RefCell<Option<Arc<Cfg>>>,
    pub(crate) classes: Classes,
    /// What the calls of the program tell about the parameters and the results of calls.
    pub(crate) given: Given,
    /// Results of divisions by a variable whose operands both are in 0..2^32. This holds at the division, which
    /// is not moved to where less is known; a copy of it under another name is not here.
    pub(crate) narrow: Vec<V>,
    /// Results of loads of a length, for `lengths.rs`. A copy of a load is not here.
    pub(crate) lengths: Vec<V>,
    /// What it was, if the validator is to compare it with that (`passes.rs`).
    pub(crate) before: Option<Box<Before>>,
}

impl Fun {
    /// What `v` holds.
    pub(crate) fn class(&self, v: V) -> Class {
        self.classes.get(v)
    }

    pub(crate) fn set_class(&mut self, v: V, class: Class) {
        self.classes.set(v, class);
    }

    /// What `o` is.
    pub(crate) fn class_of(&self, o: Op) -> Class {
        self.classes.of(o)
    }

    /// A new vreg that holds what `v` does.
    pub(crate) fn fresh_like(&mut self, v: V) -> V {
        let new = self.fresh_of(self.class(v));
        self.is_like(new, v);
        new
    }

    /// A new vreg of a class.
    pub(crate) fn fresh_of(&mut self, class: Class) -> V {
        let v = self.fresh();
        self.set_class(v, class);
        v
    }

    pub(crate) fn fresh(&mut self) -> V {
        self.nv += 1;
        self.nv - 1
    }

    pub(crate) fn add_block(&mut self, params: Vec<V>, insts: Vec<Inst>, term: Term) -> B {
        self.blocks.push(Block { params, insts, term, rare: false, was: Was::Nothing });
        self.blocks.len() as B - 1
    }

    pub(crate) fn size(&self) -> usize {
        self.blocks.iter().map(|b| b.insts.len() + 1).sum()
    }
}

// ---------------------------------------------------------------------------------------
// Construction

struct Builder<'a> {
    program: &'a Program,
    layout: &'a Layout,
    /// How calls are handed to other threads.
    records: &'a Records,
    fid: FuncId,
    f: Fun,
    cur: B,
    env: Vec<Vec<Op>>,
    header: B,
    bounds_checks: bool,
    insts: usize,
    /// The most instructions there may be.
    most: usize,
}

fn cc_of(op: PrimOp) -> Cc {
    match op {
        PrimOp::Eq => Cc::E,
        PrimOp::Lt => Cc::L,
        PrimOp::FEq => Cc::FEq,
        PrimOp::FLt => Cc::FLt,
        PrimOp::FLe => Cc::FLe,
        _ => Cc::Le,
    }
}

fn fbin_of(op: PrimOp) -> Option<FBinOp> {
    Some(match op {
        PrimOp::FAdd => FBinOp::Add,
        PrimOp::FSub => FBinOp::Sub,
        PrimOp::FMul => FBinOp::Mul,
        PrimOp::FDiv => FBinOp::Div,
        PrimOp::FMin => FBinOp::Min,
        PrimOp::FMax => FBinOp::Max,
        _ => return None,
    })
}

fn fun_of(op: PrimOp) -> Option<FUnOp> {
    Some(match op {
        PrimOp::FSqrt => FUnOp::Sqrt,
        PrimOp::FAbs => FUnOp::Abs,
        PrimOp::FNeg => FUnOp::Neg,
        PrimOp::FFloor => FUnOp::Floor,
        PrimOp::FCeil => FUnOp::Ceil,
        PrimOp::FTrunc => FUnOp::Trunc,
        PrimOp::FNearest => FUnOp::Nearest,
        PrimOp::FRound32 => FUnOp::Narrow,
        _ => return None,
    })
}

fn bin_of(op: PrimOp) -> Option<BinOp> {
    Some(match op {
        PrimOp::Add => BinOp::Add,
        PrimOp::Sub => BinOp::Sub,
        PrimOp::Mul => BinOp::Mul,
        PrimOp::And => BinOp::And,
        PrimOp::Or => BinOp::Or,
        PrimOp::Xor => BinOp::Xor,
        PrimOp::Shl => BinOp::Shl,
        PrimOp::ShrU => BinOp::ShrU,
        PrimOp::ShrS => BinOp::ShrS,
        _ => return None,
    })
}

/// The graph of `func`, function `fid` of `program`. `Err`: it has over [`MAX_INSTS`] instructions.
pub(crate) fn build(
    program: &Program,
    layout: &Layout,
    records: &Records,
    fid: FuncId,
    func: &Func,
    bounds_checks: bool,
) -> Result<Fun, BackendError> {
    let mut f = build_within(MAX_INSTS, program, layout, records, fid, func, bounds_checks)?;
    if layout.slots(func.ret) == 1 {
        accumulate(&mut f, fid.0, HEADER);
    }
    Ok(f)
}

/// The graph of a function of any size as the program has it, with every check: no recursion but
/// a tail call becomes a loop (LANGUAGE.md 9.5). For a backend that has no other one behind it.
pub(crate) fn build_plain(program: &Program, layout: &Layout, records: &Records, fid: FuncId, func: &Func) -> Result<Fun, BackendError> {
    build_within(usize::MAX, program, layout, records, fid, func, true)
}

/// The block where a function starts again after a tail call to itself.
const HEADER: B = 1;

fn build_within(
    most: usize,
    program: &Program,
    layout: &Layout,
    records: &Records,
    fid: FuncId,
    func: &Func,
    bounds_checks: bool,
) -> Result<Fun, BackendError> {
    let mut b = Builder {
        program,
        layout,
        records,
        fid,
        f: Fun::default(),
        cur: 0,
        env: vec![Vec::new(); func.locals.len()],
        header: HEADER,
        bounds_checks: bounds_checks && !crate::library::is_lent_memory(program),
        insts: 0,
        most,
    };
    let params = &func.locals[..func.params as usize];
    b.f.params = params.iter().flat_map(|t| b.fresh(*t)).collect();
    let entry_args = b.f.params.iter().map(|v| Op::V(*v)).collect();
    b.f.add_block(vec![], vec![], Term::Jmp(Edge { to: HEADER, args: entry_args }));
    // The loop header; `simplify` removes it from a function that is no loop.
    let loop_params: Vec<V> = params.iter().flat_map(|t| b.fresh(*t)).collect();
    b.cur = b.block(loop_params.clone());
    let mut next = 0;
    for i in 0..func.params as usize {
        let n = layout.slots(func.locals[i]) as usize;
        b.env[i] = loop_params[next..next + n].iter().map(|v| Op::V(*v)).collect();
        next += n;
    }
    b.eval(&func.body, true)?;
    Ok(b.f)
}

/// `run(which, record)`: makes the call in a record and writes its results there. `Err`: it has over `most`
/// instructions.
pub(crate) fn build_run(program: &Program, layout: &Layout, records: &Records, most: usize) -> Result<Fun, BackendError> {
    let fid = FuncId(program.funcs.len() as u32);
    let mut b = Builder {
        program,
        layout,
        records,
        fid,
        f: Fun::default(),
        cur: 0,
        env: vec![],
        header: NONE,
        bounds_checks: false,
        insts: 0,
        most,
    };
    let (which, record) = (b.f.fresh(), b.f.fresh());
    b.f.params = vec![which, record];
    b.cur = b.block(vec![]);
    let blocks: Vec<B> = records.targets.iter().map(|_| b.block(vec![])).collect();
    let edges = blocks.iter().map(|to| Edge { to: *to, args: vec![] }).collect();
    b.finish(Term::Switch { v: Op::V(which), edges, exact: true }, 0);
    for (func, block) in records.targets.iter().zip(blocks) {
        b.cur = block;
        let f = &program.funcs[func.0 as usize];
        let args = b.read_record(Op::V(record), 0, &f.locals[..f.params as usize])?;
        let results = b.call(*func, args)?;
        for (i, val) in (0..).zip(results) {
            b.put(Op::V(record), x86par::VALUES + 8 * i, val)?;
        }
        b.finish(Term::Ret(vec![]), block);
    }
    Ok(b.f)
}

/// A self call followed only by an addition to its result, `f(x) + v`.
struct Accumulation {
    block: B,
    args: Vec<Op>,
    /// The block's instructions without the call and the additions.
    insts: Vec<Inst>,
    /// What is added, in order (`Add` or `Sub`), or multiplied (`Mul`).
    parts: Vec<(BinOp, Op)>,
    /// The messages of the tests that the additions fit.
    tests: Vec<i64>,
}

/// 2^32 of these are needed for a sum that does not fit, and as many calls take 32 GiB of stack or more.
const FEW: i64 = 1 << 31;

/// Whether the results of `f` are sums of numbers that are not negative: constants, and other results of
/// `f` itself. Then the sum of some of them is no larger than that of all, so that in whatever order they
/// are added some sum does not fit in `i64` just when the whole does not. And since `f` does nothing that
/// can be seen, nobody can tell which one it was, or when.
///
/// Another test, like that of `n - 1` in `1 + f(n - 1)`, has another message, and the recursion comes to all of them before it adds
/// anything. So then each part has to be a constant up to [`FEW`]: the sums cannot fail before calls that no stack has room for.
/// Where each part is one, a call that ends the recursion may return any number `x`: the sums grow from it, so that one of them does
/// not fit just when `x` and all parts together do not, and that is the last sum of the loop.
fn only_grows(f: &Fun, fid: u32, sites: &[Accumulation]) -> bool {
    let mut results = BTreeSet::<V>::new();
    for i in f.blocks.iter().flat_map(|b| &b.insts) {
        match i {
            Inst::Call { func, rets, .. } if *func == fid => results.extend(rets),
            i if i.effect() && !matches!(i, Inst::Fits { .. }) => return false,
            _ => {}
        }
    }
    let grows = |o: &Op| match o {
        Op::I(k) => *k >= 0,
        Op::V(v) => results.contains(v),
        Op::F(_) => false,
    };
    let tests = f.blocks.iter().flat_map(|b| &b.insts).filter(|i| matches!(i, Inst::Fits { .. })).count();
    let few = sites.iter().all(|s| s.parts.iter().all(|(_, p)| matches!(p, Op::I(0..=FEW))));
    (few || tests == sites.iter().map(|s| s.tests.len()).sum::<usize>())
        && sites.iter().all(|s| s.parts.iter().all(|(op, p)| *op == BinOp::Add && grows(p)))
        && f.blocks.iter().enumerate().all(|(b, block)| match &block.term {
            Term::Ret(ret) => few || sites.iter().any(|s| s.block == b as B) || ret.iter().all(grows),
            Term::Tail { .. } | Term::Exit(_) => false,
            _ => true,
        })
}

/// Turns `return f(x) + v`, in `f` itself, into a jump back to `header` that adds `v` to a
/// new parameter, which every other return adds to its value; the same for products. Both
/// wrap around, so the order of the additions does not matter. `v` must not depend on the
/// call, and all that follows the call must be pure, since it now happens before it.
///
/// Sums that stop the program if they do not fit keep doing so: see [`only_grows`].
fn accumulate(f: &mut Fun, fid: u32, header: B) {
    let mut found: Vec<Accumulation> = Vec::new();
    // The operation of the first call decides; a function has one accumulator.
    let mut product = None;
    for (b, block) in f.blocks.iter().enumerate() {
        let Term::Ret(ret) = &block.term else { continue };
        let Some(at) = block.insts.iter().rposition(|i| matches!(i, Inst::Call { func, .. } if *func == fid)) else { continue };
        let Inst::Call { args, rets, .. } = &block.insts[at] else { unreachable!("found a call") };
        let mut last = rets[0];
        let mut sums = BTreeSet::from([last]);
        let mut insts = block.insts[..at].to_vec();
        let mut parts = Vec::new();
        let mut tests = Vec::new();
        let ok = block.insts[at + 1..].iter().all(|i| match *i {
            Inst::Fits { op: BinOp::Add, a, b, text } if a == Op::V(last) || b == Op::V(last) => {
                tests.push(text);
                tests.len() == parts.len() + 1
            }
            Inst::Bin { op, dst, a, b } if a == Op::V(last) && b != a && matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) => {
                parts.push((op, b));
                last = dst;
                sums.insert(dst)
            }
            Inst::Bin { op, dst, a, b } if b == Op::V(last) && b != a && matches!(op, BinOp::Add | BinOp::Mul) => {
                parts.push((op, a));
                last = dst;
                sums.insert(dst)
            }
            _ => {
                insts.push(i.clone());
                i.pure()
            }
        });
        // Nothing else may use the call's result or a partial sum.
        let mut free = ret[..] == [Op::V(last)];
        insts[at..].iter().for_each(|i| i.uses(|v| free &= !sums.contains(&v)));
        parts.iter().for_each(|(_, p)| free &= !matches!(p, Op::V(v) if sums.contains(v)));
        let Some((first, _)) = parts.first() else { continue };
        let mul = *first == BinOp::Mul;
        if ok && free && parts.iter().all(|(op, _)| (*op == BinOp::Mul) == mul) && *product.get_or_insert(mul) == mul {
            found.push(Accumulation { block: b as B, args: args.clone(), insts, parts, tests });
        }
    }
    let Some(product) = product else { return };
    // One message for all sums, or none.
    let text = found.iter().flat_map(|s| &s.tests).next().copied();
    if text.is_some_and(|t| {
        found.iter().any(|s| s.tests.len() != s.parts.len() || s.tests.iter().any(|x| *x != t)) || !only_grows(f, fid, &found)
    }) {
        return;
    }
    // Integers: only their sums and products may be regrouped.
    let mut fresh = || {
        f.nv += 1;
        f.nv - 1
    };
    let total = fresh();
    let sites: Vec<(Accumulation, V)> = found
        .into_iter()
        .map(|mut site| {
            let mut sum = total;
            for (op, part) in std::mem::take(&mut site.parts) {
                let dst = fresh();
                site.insts.extend(text.map(|text| Inst::Fits { op, a: Op::V(sum), b: part, text }));
                site.insts.push(Inst::Bin { op, dst, a: Op::V(sum), b: part });
                sum = dst;
            }
            (site, sum)
        })
        .collect();
    let op = if product { BinOp::Mul } else { BinOp::Add };
    for (b, block) in f.blocks.iter_mut().enumerate() {
        for e in block.term.edges_mut().filter(|e| e.to == header) {
            e.args.push(if b == 0 { Op::I(i64::from(product)) } else { Op::V(total) });
        }
        if let Term::Ret(ret) = &mut block.term {
            if sites.iter().all(|(s, _)| s.block != b as B) {
                f.nv += 1;
                block.insts.extend(text.map(|text| Inst::Fits { op, a: Op::V(total), b: ret[0], text }));
                block.insts.push(Inst::Bin { op, dst: f.nv - 1, a: Op::V(total), b: ret[0] });
                ret[0] = Op::V(f.nv - 1);
            }
        }
    }
    f.blocks[header as usize].params.push(total);
    for (site, sum) in sites {
        let block = &mut f.blocks[site.block as usize];
        block.insts = site.insts;
        let mut args = site.args;
        args.push(Op::V(sum));
        block.term = Term::Jmp(Edge { to: header, args });
    }
}

impl Builder<'_> {
    /// New vregs for a value of `ty`, one per slot.
    fn fresh(&mut self, ty: Ty) -> Vec<V> {
        (0..self.layout.slots(ty)).map(|s| self.f.fresh_of(self.layout.class(ty, s))).collect()
    }

    /// The field `field` of a constructor, whose slots start at slot `from` of a value of the
    /// data type `data`. `ops` are its slots as the field holds them, and the result as the
    /// data value does, or with `out` the other way round: a slot that holds a float in this
    /// constructor and an integer in another one is an integer slot.
    fn recast(&mut self, data: Ty, from: u32, field: Ty, ops: Vec<Op>, out: bool) -> Result<Vec<Op>, BackendError> {
        let mut recast = ops;
        for (s, o) in recast.iter_mut().enumerate() {
            let s = s as u32;
            let inner = self.layout.class(field, s);
            if inner != self.layout.class(data, from + s) {
                let (op, class) = if out { (ConvOp::FromBits, Class::Float) } else { (ConvOp::ToBits, Class::Int) };
                let dst = self.f.fresh_of(class);
                self.push(Inst::Conv { op, dst, a: *o })?;
                *o = Op::V(dst);
            }
        }
        Ok(recast)
    }

    /// The bits a program sees of the float `x`: those of the one NaN for every NaN.
    fn canonical_bits(&mut self, x: Op) -> Result<Op, BackendError> {
        let (raw, dst) = (self.f.fresh(), self.f.fresh());
        self.push(Inst::Conv { op: ConvOp::ToBits, dst: raw, a: x })?;
        let cond = Cond::cmp(Cc::FNe, x, x);
        self.push(Inst::Select { dst, cond, t: Op::I(float::NAN as i64), f: Op::V(raw) })?;
        Ok(Op::V(dst))
    }

    /// A new block, whose terminator is a placeholder until it is finished.
    fn block(&mut self, params: Vec<V>) -> B {
        self.f.add_block(params, vec![], Term::Exit(Op::I(0)))
    }

    fn push(&mut self, i: Inst) -> Result<(), BackendError> {
        self.insts += 1;
        if self.insts > self.most {
            return Err(BackendError::limit("function too large for the optimising backend"));
        }
        self.f.blocks[self.cur as usize].insts.push(i);
        Ok(())
    }

    fn finish(&mut self, term: Term, next: B) {
        self.f.blocks[self.cur as usize].term = term;
        self.cur = next;
    }

    fn jump(&mut self, to: B, args: Vec<Op>, next: B) {
        self.finish(Term::Jmp(Edge { to, args }), next);
    }

    fn one(&mut self, e: &Expr) -> Result<Op, BackendError> {
        let v = self.eval(e, false)?;
        v.first().copied().ok_or_else(|| BackendError::new("internal error: expected a one-slot value"))
    }

    fn slots(&self, ty: Ty) -> u32 {
        self.layout.slots(ty)
    }

    /// Builds the `Let`s and `Par`s that `e` starts with; returns what comes after them.
    fn bindings<'e>(&mut self, mut e: &'e Expr) -> Result<&'e Expr, BackendError> {
        loop {
            match e {
                Expr::Let { local, val, body } => {
                    let v = self.eval(val, false)?;
                    self.env[local.0 as usize] = v;
                    e = body;
                }
                Expr::Par { calls, body } => {
                    self.par(calls)?;
                    e = body;
                }
                e => return Ok(e),
            }
        }
    }

    fn routine(&mut self, r: Routine, args: Vec<Op>, result: bool) -> Result<Op, BackendError> {
        let ret = result.then(|| self.f.fresh());
        self.push(Inst::Rt { f: RtFn::Thread(r), args, ret })?;
        Ok(ret.map_or(Op::I(0), Op::V))
    }

    /// Calls `func` with `args`; its results are new vregs.
    fn call(&mut self, func: FuncId, args: Vec<Op>) -> Result<Vec<Op>, BackendError> {
        let rets = self.fresh(self.program.funcs[func.0 as usize].ret);
        self.push(Inst::Call { func: func.0, args, rets: rets.clone() })?;
        Ok(rets.into_iter().map(Op::V).collect())
    }

    /// Writes the call to the record at `record + at`.
    fn fill_record(&mut self, record: Op, at: i32, func: FuncId, args: Vec<Op>) -> Result<(), BackendError> {
        self.put(record, at + x86par::CODE, Op::I(self.records.code(func)))?;
        self.put(record, at + x86par::THIEF, Op::I(0))?;
        for (i, val) in (0..).zip(args) {
            self.put(record, at + x86par::VALUES + 8 * i, val)?;
        }
        Ok(())
    }

    /// Writes one word of a record.
    fn put(&mut self, record: Op, disp: i32, mut val: Op) -> Result<(), BackendError> {
        let disp = i64::from(disp);
        if !self.records.wasm {
            return self.push(Inst::Store { wide: true, addr: Addr::behind(record, disp), val });
        }
        match val {
            Op::F(bits) => val = Op::I(bits as i64),
            Op::V(v) if self.f.class(v) == Class::Float => {
                let dst = self.f.fresh();
                self.push(Inst::Conv { op: ConvOp::ToBits, dst, a: val })?;
                val = Op::V(dst);
            }
            _ => {}
        }
        self.routine(Routine::Put, vec![record, Op::I(disp), val], false)?;
        Ok(())
    }

    /// Reads one word of a record into `dst`.
    fn get(&mut self, record: Op, disp: i32, dst: V) -> Result<(), BackendError> {
        let disp = i64::from(disp);
        if !self.records.wasm {
            return self.push(Inst::Load { wide: true, dst, addr: Addr::behind(record, disp) });
        }
        let args = vec![record, Op::I(disp)];
        let f = RtFn::Thread(Routine::Get);
        if self.f.class(dst) == Class::Int {
            return self.push(Inst::Rt { f, args, ret: Some(dst) });
        }
        let bits = self.f.fresh();
        self.push(Inst::Rt { f, args, ret: Some(bits) })?;
        self.push(Inst::Conv { op: ConvOp::FromBits, dst, a: Op::V(bits) })
    }

    /// The values of `ty` in the record at `record + at`.
    fn read_record(&mut self, record: Op, at: i32, types: &[Ty]) -> Result<Vec<Op>, BackendError> {
        let mut out = Vec::new();
        for ty in types {
            for dst in self.fresh(*ty) {
                self.get(record, at + x86par::VALUES + 8 * out.len() as i32, dst)?;
                out.push(Op::V(dst));
            }
        }
        Ok(out)
    }

    /// A `Par` whose last call gets the first record (`x86par.rs`):
    ///
    /// ```text
    ///   r = open(n - 1);  if r == 0 { all calls in order }
    ///   else { fill the records; push(n - 1); call 0; for each other one:
    ///          if pop() { the call, with what is in the record } else { await; the results } }
    /// ```
    fn par(&mut self, calls: &[ParCall]) -> Result<(), BackendError> {
        let mut args = Vec::new();
        for c in calls {
            let mut a = Vec::new();
            for arg in &c.args {
                a.extend(self.eval(arg, false)?);
            }
            args.push(a);
        }
        let others = calls.len() as i64 - 1;
        let at = |i: usize| (calls.len() - 1 - i) as i32 * self.records.size;
        let record = self.routine(Routine::Open, vec![Op::I(others)], true)?;
        let params: Vec<Vec<V>> = calls.iter().map(|c| self.fresh(self.program.funcs[c.func.0 as usize].ret)).collect();
        let (full, offer, done) = (self.block(vec![]), self.block(vec![]), self.block(params.concat()));
        let edge = |to| Edge { to, args: vec![] };
        self.finish(Term::Br { cond: Cond::cmp(Cc::E, record, Op::I(0)), t: edge(full), f: edge(offer) }, full);
        let mut results = Vec::new();
        for (c, a) in calls.iter().zip(&args) {
            results.extend(self.call(c.func, a.clone())?);
        }
        self.jump(done, results, offer);
        for (i, a) in args.iter_mut().enumerate().skip(1) {
            self.fill_record(record, at(i), calls[i].func, std::mem::take(a))?;
        }
        self.routine(Routine::Push, vec![Op::I(others)], false)?;
        let mut results = self.call(calls[0].func, args.swap_remove(0))?;
        for (i, c) in calls.iter().enumerate().skip(1) {
            let callee = &self.program.funcs[c.func.0 as usize];
            let values = self.fresh(callee.ret);
            let (here, there, next) = (self.block(vec![]), self.block(vec![]), self.block(values.clone()));
            let popped = self.routine(Routine::Pop, vec![], true)?;
            self.finish(Term::Br { cond: Cond::cmp(Cc::Ne, popped, Op::I(0)), t: edge(here), f: edge(there) }, here);
            let a = self.read_record(record, at(i), &callee.locals[..callee.params as usize])?;
            let r = self.call(c.func, a)?;
            self.jump(next, r, there);
            let that = Op::V(self.f.fresh());
            let Op::V(dst) = that else { unreachable!("made here") };
            self.push(Inst::Bin { op: BinOp::Add, dst, a: record, b: Op::I(i64::from(at(i))) })?;
            self.routine(Routine::Await, vec![that], false)?;
            let r = self.read_record(record, at(i), &[callee.ret])?;
            self.jump(next, r, next);
            results.extend(values.into_iter().map(Op::V));
        }
        self.jump(done, results, done);
        for (c, p) in calls.iter().zip(params) {
            self.env[c.local.0 as usize] = p.into_iter().map(Op::V).collect();
        }
        Ok(())
    }

    /// Builds `e`. In tail position its value is returned and the current block is dead.
    fn eval(&mut self, e: &Expr, tail: bool) -> Result<Vec<Op>, BackendError> {
        let e = self.bindings(e)?;
        let ops = match e {
            Expr::Let { .. } | Expr::Par { .. } => unreachable!("consumed above"),
            Expr::Local(l) => self.env[l.0 as usize].clone(),
            Expr::Int(n) => vec![Op::I(*n)],
            Expr::Bool(b) => vec![Op::I(i64::from(*b))],
            Expr::Unit => vec![],
            Expr::F64(bits) => vec![Op::F(*bits)],
            Expr::CallImport { import, args } if self.program.imports[import.0 as usize].c.is_some() => {
                let mut a = Vec::with_capacity(args.len());
                for arg in args {
                    a.push(self.one(arg)?);
                }
                let func = foreign::first_stub(self.program, self.records) as u32 + import.0;
                let ty = self.program.imports[import.0 as usize].ret;
                let rets = self.fresh(ty);
                self.push(Inst::Call { func, args: a, rets: rets.clone() })?;
                rets.into_iter().map(Op::V).collect()
            }
            Expr::CallImport { import, args } => {
                let mut a = Vec::with_capacity(args.len());
                for (arg, ty) in args.iter().zip(&self.program.imports[import.0 as usize].params) {
                    let mut o = self.one(arg)?;
                    if *ty == Ty::F64 {
                        // The host sees one NaN.
                        let bits = self.canonical_bits(o)?;
                        let dst = self.f.fresh_of(Class::Float);
                        self.push(Inst::Conv { op: ConvOp::FromBits, dst, a: bits })?;
                        o = Op::V(dst);
                    }
                    a.push(o);
                }
                let ty = self.program.imports[import.0 as usize].ret;
                let ret = self.fresh(ty).first().copied();
                self.push(Inst::Rt { f: RtFn::Host(import.0), args: a, ret })?;
                match ret {
                    None => vec![],
                    // The host may answer with any number for true.
                    Some(v) if ty == Ty::Bool => {
                        let dst = self.f.fresh();
                        self.push(Inst::Set { dst, cond: Cond::cmp(Cc::Ne, Op::V(v), Op::I(0)) })?;
                        vec![Op::V(dst)]
                    }
                    Some(v) => vec![Op::V(v)],
                }
            }
            Expr::Spawn { func, args } => {
                let mut a = Vec::new();
                for arg in args {
                    a.extend(self.eval(arg, false)?);
                }
                let record = self.routine(Routine::Fresh, vec![], true)?;
                self.fill_record(record, 0, *func, a)?;
                self.routine(Routine::Start, vec![record], false)?;
                vec![]
            }
            Expr::Call { func, args } => {
                let mut a = Vec::new();
                for arg in args {
                    a.extend(self.eval(arg, false)?);
                }
                if tail && *func == self.fid {
                    let header = self.header;
                    let cur = self.cur;
                    self.jump(header, a, cur);
                    return Ok(vec![]);
                }
                let rets = self.fresh(self.program.funcs[func.0 as usize].ret);
                self.push(Inst::Call { func: func.0, args: a, rets: rets.clone() })?;
                rets.into_iter().map(Op::V).collect()
            }
            Expr::Prim { op, args } => self.prim(*op, args)?,
            Expr::Ctor { ty, ctor, args } => {
                let mut out = vec![Op::I(i64::from(*ctor))];
                let data = Ty::Data(*ty);
                let fields = &self.program.types[ty.0 as usize].ctors[*ctor as usize].fields;
                for (arg, field) in args.iter().zip(fields) {
                    let ops = self.eval(arg, false)?;
                    out.extend(self.recast(data, out.len() as u32, *field, ops, false)?);
                }
                for s in out.len() as u32..self.slots(data) {
                    out.push(Op::zero(self.layout.class(data, s)));
                }
                out
            }
            Expr::If { cond, then, els, result } => {
                let (t, f) = (self.block(vec![]), self.block(vec![]));
                self.cond(cond, t, f)?;
                let params = self.fresh(if tail { Ty::Unit } else { *result });
                let join = if tail { 0 } else { self.block(params.clone()) };
                self.cur = t;
                self.branch(then, tail, join)?;
                self.cur = f;
                self.branch(els, tail, join)?;
                if tail {
                    return Ok(vec![]);
                }
                self.cur = join;
                params.into_iter().map(Op::V).collect()
            }
            Expr::Match { scrut, ty, arms, result } => {
                let s = self.eval(scrut, false)?;
                let blocks: Vec<B> = arms.iter().map(|_| self.block(vec![])).collect();
                let edges: Vec<Edge> = blocks.iter().map(|b| Edge { to: *b, args: vec![] }).collect();
                let cur = self.cur;
                self.finish(Term::Switch { v: s[0], edges, exact: true }, cur);
                let params = self.fresh(if tail { Ty::Unit } else { *result });
                let join = if tail { 0 } else { self.block(params.clone()) };
                for (c, arm) in arms.iter().enumerate() {
                    self.cur = blocks[c];
                    let fields = &self.program.types[ty.0 as usize].ctors[c].fields;
                    for (j, (binder, field)) in arm.binders.iter().zip(fields).enumerate() {
                        let from = self.layout.field_offset(*ty, c as u32, j) as usize;
                        let n = self.slots(*field) as usize;
                        let ops = s[from..from + n].to_vec();
                        self.env[binder.0 as usize] = self.recast(Ty::Data(*ty), from as u32, *field, ops, true)?;
                    }
                    self.branch(&arm.body, tail, join)?;
                }
                if tail {
                    return Ok(vec![]);
                }
                self.cur = join;
                params.into_iter().map(Op::V).collect()
            }
        };
        if tail {
            let cur = self.cur;
            self.finish(Term::Ret(ops), cur);
            return Ok(vec![]);
        }
        Ok(ops)
    }

    /// One branch of an `If` or `Match`: returned in tail position, else passed to `join`.
    fn branch(&mut self, e: &Expr, tail: bool, join: B) -> Result<(), BackendError> {
        let v = self.eval(e, tail)?;
        if !tail {
            let cur = self.cur;
            self.jump(join, v, cur);
        }
        Ok(())
    }

    /// Jumps to `t` if the `Bool` expression `e` is true, else to `f`.
    fn cond(&mut self, e: &Expr, t: B, f: B) -> Result<(), BackendError> {
        let e = self.bindings(e)?;
        let cond = match e {
            Expr::If { cond, then, els, .. } => {
                let (x, y) = (self.block(vec![]), self.block(vec![]));
                self.cond(cond, x, y)?;
                self.cur = x;
                self.cond(then, t, f)?;
                self.cur = y;
                return self.cond(els, t, f);
            }
            Expr::Prim { op: op @ (PrimOp::Eq | PrimOp::Lt | PrimOp::Le | PrimOp::FEq | PrimOp::FLt | PrimOp::FLe), args } => {
                let a = self.one(&args[0])?;
                let b = self.one(&args[1])?;
                Cond::cmp(cc_of(*op), a, b)
            }
            _ => Cond::cmp(Cc::Ne, self.one(e)?, Op::I(0)),
        };
        let cur = self.cur;
        let edge = |to| Edge { to, args: vec![] };
        self.finish(Term::Br { cond, t: edge(t), f: edge(f) }, cur);
        Ok(())
    }

    fn check(&mut self, addr: Op, wide: bool) -> Result<(), BackendError> {
        let width = if wide { 8 } else { 1 };
        match addr {
            // The memory never shrinks.
            Op::I(k) if (0..=INITIAL_MEMORY - width).contains(&k) => Ok(()),
            _ if self.bounds_checks => self.push(Inst::Check { wide, addr }),
            _ => Ok(()),
        }
    }

    fn prim(&mut self, op: PrimOp, args: &[Expr]) -> Result<Vec<Op>, BackendError> {
        if let PrimOp::Simd(s) = op {
            let slots = args.iter().map(|a| self.eval(a, false)).collect::<Result<Vec<_>, _>>()?;
            let (insts, result) = lanewise::build(&mut self.f, s, &slots);
            insts.into_iter().try_for_each(|i| self.push(i))?;
            return Ok(result);
        }
        let mut a = Vec::with_capacity(2);
        for arg in args {
            a.push(self.one(arg)?);
        }
        if op == PrimOp::FToBits {
            return Ok(vec![self.canonical_bits(a[0])?]);
        }
        let float = prim_signature(op).1 == Ty::F64;
        let routine = match op {
            PrimOp::Lock => Some(Routine::Lock),
            PrimOp::Unlock => Some(Routine::Unlock),
            PrimOp::Wait => Some(Routine::Wait),
            PrimOp::Wake => Some(Routine::Wake),
            PrimOp::SetOwn => Some(Routine::SetOwn),
            PrimOp::StoreWord if self.records.wasm => Some(Routine::StoreWord),
            _ => None,
        };
        if let Some(r) = routine {
            self.routine(r, a, false)?;
            return Ok(vec![]);
        }
        let dst = self.f.fresh_of(if float { Class::Float } else { Class::Int });
        let inst = match op {
            PrimOp::Own => Inst::Own { dst },
            PrimOp::Secret(word) => Inst::Secret { dst, word },
            PrimOp::MulHigh => Inst::MulHigh { dst, a: a[0], b: a[1] },
            PrimOp::DivWide => Inst::DivWide { dst, high: a[0], low: a[1], by: a[2] },
            PrimOp::AddOrStop | PrimOp::SubOrStop | PrimOp::MulOrStop => {
                let op = match op {
                    PrimOp::AddOrStop => BinOp::Add,
                    PrimOp::SubOrStop => BinOp::Sub,
                    _ => BinOp::Mul,
                };
                let Op::I(text) = a[2] else { return Err(BackendError::new("internal error: a message at an unknown address")) };
                self.push(Inst::Fits { op, a: a[0], b: a[1], text })?;
                Inst::Bin { op, dst, a: a[0], b: a[1] }
            }
            PrimOp::Ctz => Inst::Ctz { dst, a: a[0], zero: true },
            PrimOp::LoadWord if self.records.wasm => Inst::Rt { f: RtFn::Thread(Routine::LoadWord), args: a, ret: Some(dst) },
            PrimOp::LoadWord => {
                self.check(a[0], true)?;
                Inst::LoadShared { dst, addr: Addr::of(a[0]) }
            }
            PrimOp::StoreWord => {
                self.check(a[0], true)?;
                self.push(Inst::StoreShared { addr: Addr::of(a[0]), val: a[1] })?;
                return Ok(vec![]);
            }
            PrimOp::LoadLen => {
                self.check(a[0], true)?;
                Inst::LoadAs { elem: Elem::Length, dst, addr: Addr::of(a[0]) }
            }
            PrimOp::Load64 | PrimOp::Load8 | PrimOp::FLoad => {
                let wide = op != PrimOp::Load8;
                self.check(a[0], wide)?;
                Inst::Load { wide, dst, addr: Addr::of(a[0]) }
            }
            PrimOp::Store64 | PrimOp::Store8 | PrimOp::FStore => {
                let wide = op != PrimOp::Store8;
                self.check(a[0], wide)?;
                self.push(Inst::Store { wide, addr: Addr::of(a[0]), val: a[1] })?;
                return Ok(vec![]);
            }
            PrimOp::Load8S
            | PrimOp::Load16
            | PrimOp::Load16U
            | PrimOp::Load32
            | PrimOp::Load32U
            | PrimOp::FLoad32
            | PrimOp::Store16
            | PrimOp::Store32
            | PrimOp::FStore32 => {
                let elem = match op {
                    PrimOp::Load16 | PrimOp::Store16 => Elem::I16,
                    PrimOp::Load32 | PrimOp::Store32 => Elem::I32,
                    PrimOp::Load8S => Elem::I8,
                    PrimOp::Load16U => Elem::U16,
                    PrimOp::Load32U => Elem::U32,
                    _ => Elem::F32,
                };
                self.check(a[0], false)?;
                // The last byte. If the first lies in the memory, the sum does not wrap.
                let last = match a[0] {
                    Op::I(k) => Op::I(k.wrapping_add(elem.bytes() - 1)),
                    first if self.bounds_checks => {
                        let last = self.f.fresh();
                        self.push(Inst::Bin { op: BinOp::Add, dst: last, a: first, b: Op::I(elem.bytes() - 1) })?;
                        Op::V(last)
                    }
                    first => first,
                };
                self.check(last, false)?;
                let addr = Addr::of(a[0]);
                if let Some(val) = a.get(1) {
                    self.push(Inst::StoreAs { elem, addr, val: *val })?;
                    return Ok(vec![]);
                }
                Inst::LoadAs { elem, dst, addr }
            }
            PrimOp::MemSize => Inst::MemSize { dst },
            PrimOp::PrintI64 | PrimOp::PrintBytes | PrimOp::Fill64 => {
                let f = match op {
                    PrimOp::PrintI64 => RtFn::Print,
                    PrimOp::PrintBytes => RtFn::PrintBytes,
                    // Checks its range itself, once.
                    _ => RtFn::Fill,
                };
                self.push(Inst::Rt { f, args: a, ret: None })?;
                return Ok(vec![]);
            }
            PrimOp::MemGrow => Inst::Rt { f: RtFn::Grow, args: a, ret: Some(dst) },
            // Checks its ranges itself.
            PrimOp::Sys(op) => Inst::Rt { f: RtFn::Sys(op), args: a, ret: Some(dst) },
            PrimOp::Abort => {
                // What follows is unreachable.
                let next = self.block(vec![]);
                self.finish(Term::Exit(a[0]), next);
                return Ok(vec![]);
            }
            PrimOp::Div | PrimOp::Rem => Inst::Div { rem: op == PrimOp::Rem, dst, a: a[0], b: a[1] },
            PrimOp::Eq | PrimOp::Lt | PrimOp::Le | PrimOp::FEq | PrimOp::FLt | PrimOp::FLe => {
                Inst::Set { dst, cond: Cond::cmp(cc_of(op), a[0], a[1]) }
            }
            PrimOp::FFromI64 => Inst::Conv { op: ConvOp::FromInt, dst, a: a[0] },
            PrimOp::FToI64 => Inst::Conv { op: ConvOp::ToInt, dst, a: a[0] },
            PrimOp::FFromBits => Inst::Conv { op: ConvOp::FromBits, dst, a: a[0] },
            _ if fbin_of(op).is_some() => Inst::FBin { op: fbin_of(op).expect("tested"), dst, a: a[0], b: a[1] },
            _ if fun_of(op).is_some() => Inst::FUn { op: fun_of(op).expect("tested"), dst, a: a[0] },
            _ => {
                let op = bin_of(op).ok_or_else(|| BackendError::new("internal error: unhandled operation"))?;
                Inst::Bin { op, dst, a: a[0], b: a[1] }
            }
        };
        self.push(inst)?;
        Ok(vec![Op::V(dst)])
    }
}

// ---------------------------------------------------------------------------------------
// Control flow facts

pub(crate) const NONE: u32 = u32::MAX;

#[derive(Clone, Debug)]
pub(crate) struct Loop {
    pub(crate) header: B,
    /// The blocks of the loop, inner loops included.
    pub(crate) blocks: Vec<B>,
    pub(crate) parent: u32,
}

/// A list for each block, all in one piece of memory.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Lists<T> {
    /// Where each list ends in `items`, after a leading 0.
    ends: Vec<u32>,
    items: Vec<T>,
}

impl<T: Copy> Lists<T> {
    fn with_capacity(lists: usize, items: usize) -> Lists<T> {
        let mut ends = Vec::with_capacity(lists + 1);
        ends.push(0);
        Lists { ends, items: Vec::with_capacity(items) }
    }

    fn push(&mut self, list: impl Iterator<Item = T>) {
        self.items.extend(list);
        self.ends.push(self.items.len() as u32);
    }

    pub(crate) fn of<I: Iterator<Item = T>>(lists: impl Iterator<Item = I>) -> Lists<T> {
        let mut all = Lists::with_capacity(0, 0);
        lists.for_each(|l| all.push(l));
        all
    }

    /// `n` lists: each item goes to the end of the list named with it.
    pub(crate) fn group<I: Iterator<Item = (B, T)>>(n: usize, items: impl Fn() -> I) -> Lists<T> {
        let mut ends = vec![0u32; n + 2];
        items().for_each(|(b, _)| ends[b as usize + 2] += 1);
        for i in 2..n + 2 {
            ends[i] += ends[i - 1];
        }
        // `ends[b + 1]` is now where list `b` starts, and moves to where it ends.
        let mut out = Vec::new();
        if let Some((_, first)) = items().next() {
            out = vec![first; ends[n + 1] as usize];
        }
        for (b, x) in items() {
            let at = &mut ends[b as usize + 1];
            out[*at as usize] = x;
            *at += 1;
        }
        ends.pop();
        Lists { ends, items: out }
    }
}

impl<T> Lists<T> {
    pub(crate) fn len(&self) -> usize {
        self.ends.len() - 1
    }
}

impl<T> std::ops::Index<usize> for Lists<T> {
    type Output = [T];
    fn index(&self, b: usize) -> &[T] {
        &self.items[self.ends[b] as usize..self.ends[b + 1] as usize]
    }
}

/// A fast hash for the small keys of the passes, which come from the program being
/// compiled in an order that does not depend on the hash.
#[derive(Clone, Copy, Default)]
pub(crate) struct Mix(u64);

impl std::hash::Hasher for Mix {
    fn finish(&self) -> u64 {
        self.0 ^ self.0 >> 32
    }
    fn write(&mut self, bytes: &[u8]) {
        bytes.iter().for_each(|b| self.write_u64(u64::from(*b)));
    }
    fn write_u8(&mut self, x: u8) {
        self.write_u64(u64::from(x));
    }
    fn write_u32(&mut self, x: u32) {
        self.write_u64(u64::from(x));
    }
    fn write_u64(&mut self, x: u64) {
        self.0 = (self.0.rotate_left(5) ^ x).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    }
    fn write_usize(&mut self, x: usize) {
        self.write_u64(x as u64);
    }
}

pub(crate) type Map<K, V> = std::collections::HashMap<K, V, std::hash::BuildHasherDefault<Mix>>;

/// Predecessors, dominators and natural loops of the reachable blocks.
#[derive(Clone, Debug)]
pub(crate) struct Cfg {
    succ: Lists<B>,
    /// Reachable blocks in reverse postorder, the entry first.
    pub(crate) rpo: Vec<B>,
    /// Position in `rpo`, or `NONE` if unreachable.
    pub(crate) index: Vec<u32>,
    /// One entry per edge, so a block may be listed twice.
    pub(crate) preds: Lists<B>,
    pub(crate) idom: Vec<B>,
    /// Entry and exit times in a walk of the dominator tree.
    span: Vec<(u32, u32)>,
    /// Outer loops come before the loops inside them.
    pub(crate) loops: Vec<Loop>,
    /// The innermost loop of a block, or `NONE`.
    pub(crate) loop_of: Vec<u32>,
    pub(crate) depth: Vec<u32>,
}

impl Cfg {
    /// The graph of `f`; the one computed last if no edge changed since.
    pub(crate) fn new(f: &Fun) -> Arc<Cfg> {
        let n = f.blocks.len();
        let mut succ = Lists::with_capacity(n, 2 * n);
        f.blocks.iter().for_each(|b| succ.push(b.term.edges().map(|e| e.to)));
        let mut last = f.cfg.borrow_mut();
        if let Some(cfg) = last.as_ref().filter(|c| c.succ == succ) {
            return cfg.clone();
        }
        let cfg = Arc::new(Cfg::of(n, succ));
        *last = Some(cfg.clone());
        cfg
    }

    pub(crate) fn of(n: usize, succ: Lists<B>) -> Cfg {
        let mut state = vec![0u8; n];
        let mut post = Vec::with_capacity(n);
        let mut stack: Vec<(B, usize)> = vec![(0, 0)];
        state[0] = 1;
        while let Some((b, i)) = stack.last_mut() {
            // Last successor first, so that the first one follows its block in the order.
            let s = &succ[*b as usize];
            if *i < s.len() {
                let t = s[s.len() - 1 - *i];
                *i += 1;
                if state[t as usize] == 0 {
                    state[t as usize] = 1;
                    stack.push((t, 0));
                }
            } else {
                post.push(*b);
                stack.pop();
            }
        }
        post.reverse();
        let rpo = post;
        let mut index = vec![NONE; n];
        for (i, b) in rpo.iter().enumerate() {
            index[*b as usize] = i as u32;
        }
        let preds = Lists::group(n, || rpo.iter().flat_map(|&b| succ[b as usize].iter().map(move |t| (*t, b))));
        // Cooper, Harvey and Kennedy's iteration.
        let mut idom = vec![NONE; n];
        idom[0] = 0;
        let mut changed = true;
        while changed {
            changed = false;
            for &b in &rpo[1..] {
                let mut new = NONE;
                for &p in &preds[b as usize] {
                    if idom[p as usize] == NONE {
                        continue;
                    }
                    if new == NONE {
                        new = p;
                        continue;
                    }
                    let (mut x, mut y) = (p, new);
                    while x != y {
                        while index[x as usize] > index[y as usize] {
                            x = idom[x as usize];
                        }
                        while index[y as usize] > index[x as usize] {
                            y = idom[y as usize];
                        }
                    }
                    new = x;
                }
                if idom[b as usize] != new {
                    idom[b as usize] = new;
                    changed = true;
                }
            }
        }
        let mut cfg =
            Cfg { succ, rpo, index, preds, idom, span: vec![(0, 0); n], loops: Vec::new(), loop_of: vec![NONE; n], depth: vec![0; n] };
        cfg.number_tree(n);
        cfg.find_loops(n);
        cfg
    }

    /// The children of each block in the dominator tree, in reverse postorder.
    pub(crate) fn children(&self, n: usize) -> Lists<B> {
        Lists::group(n, || self.rpo[1..].iter().map(|&b| (self.idom[b as usize], b)))
    }

    fn number_tree(&mut self, n: usize) {
        let children = self.children(n);
        let mut time = 0;
        let mut stack = vec![(0u32, 0usize)];
        while let Some((b, i)) = stack.last_mut() {
            if *i == 0 {
                self.span[*b as usize].0 = time;
                time += 1;
            }
            match children[*b as usize].get(*i) {
                Some(&c) => {
                    *i += 1;
                    stack.push((c, 0));
                }
                None => {
                    self.span[*b as usize].1 = time;
                    stack.pop();
                }
            }
        }
    }

    pub(crate) fn dominates(&self, a: B, b: B) -> bool {
        let (x, y) = (self.span[a as usize], self.span[b as usize]);
        x.0 <= y.0 && y.0 < x.1
    }

    /// The nearest block that dominates both.
    pub(crate) fn meet(&self, mut a: B, mut b: B) -> B {
        while a != b {
            if self.index[a as usize] > self.index[b as usize] {
                a = self.idom[a as usize];
            } else {
                b = self.idom[b as usize];
            }
        }
        a
    }

    pub(crate) fn reachable(&self, b: B) -> bool {
        self.index[b as usize] != NONE
    }

    fn find_loops(&mut self, n: usize) {
        let mut mark = vec![NONE; n];
        // Headers in reverse postorder: an outer loop's header comes first.
        for &h in &self.rpo {
            let latches: Vec<B> = self.preds[h as usize].iter().copied().filter(|&p| self.dominates(h, p)).collect();
            if latches.is_empty() {
                continue;
            }
            let id = self.loops.len() as u32;
            let mut blocks = vec![h];
            mark[h as usize] = id;
            let mut work = latches;
            while let Some(b) = work.pop() {
                if mark[b as usize] == id {
                    continue;
                }
                mark[b as usize] = id;
                blocks.push(b);
                work.extend(self.preds[b as usize].iter().copied());
            }
            blocks.sort_by_key(|b| self.index[*b as usize]);
            let parent = self.loop_of[h as usize];
            for &b in &blocks {
                self.loop_of[b as usize] = id;
                self.depth[b as usize] += 1;
            }
            self.loops.push(Loop { header: h, blocks, parent });
        }
    }

    /// Whether block `b` is inside loop `l`.
    pub(crate) fn in_loop(&self, b: B, l: u32) -> bool {
        let mut m = self.loop_of[b as usize];
        while m != NONE {
            if m == l {
                return true;
            }
            m = self.loops[m as usize].parent;
        }
        false
    }
}

/// The block defining each vreg (function parameters count as defined by the entry).
pub(crate) fn def_blocks(f: &Fun) -> Vec<B> {
    let mut def = vec![NONE; f.nv as usize];
    for p in &f.params {
        def[*p as usize] = 0;
    }
    for (b, block) in f.blocks.iter().enumerate() {
        block.params.iter().for_each(|p| def[*p as usize] = b as B);
        for i in &block.insts {
            i.defs(|v| def[v as usize] = b as B);
        }
    }
    def
}

/// Panics unless `f` is well formed (reachable code only).
pub(crate) fn verify(f: &Fun, what: &str) {
    let cfg = Cfg::new(f);
    assert!(f.blocks[0].params.is_empty() && cfg.preds[0].is_empty(), "{what}: the entry block is a target");
    // (block, position); parameters at 0, instruction i at i + 1.
    let mut def: Vec<Option<(B, usize)>> = vec![None; f.nv as usize];
    let mut define = |v: V, at: (B, usize)| {
        let d = &mut def[v as usize];
        assert!(d.is_none(), "{what}: v{v} is defined twice\n{}", show(f));
        *d = Some(at);
    };
    f.params.iter().for_each(|p| define(*p, (0, 0)));
    for &b in &cfg.rpo {
        let block = &f.blocks[b as usize];
        block.params.iter().for_each(|p| define(*p, (b, 0)));
        for (i, inst) in block.insts.iter().enumerate() {
            inst.defs(|v| define(v, (b, i + 1)));
        }
    }
    for &b in &cfg.rpo {
        let block = &f.blocks[b as usize];
        let check = |v: V, at: usize| {
            let Some((d, i)) = def[v as usize] else { panic!("{what}: v{v} is used in b{b} but not defined\n{}", show(f)) };
            let ok = if d == b { i <= at } else { cfg.dominates(d, b) };
            assert!(ok, "{what}: the use of v{v} in b{b} is not dominated by its definition in b{d}\n{}", show(f));
        };
        for (i, inst) in block.insts.iter().enumerate() {
            inst.uses(|v| check(v, i));
        }
        block.term.uses(|v| check(v, block.insts.len()));
        for e in block.term.edges() {
            let params = &f.blocks[e.to as usize].params;
            assert_eq!(e.args.len(), params.len(), "{what}: arity of b{b} -> b{}\n{}", e.to, show(f));
            for (a, p) in e.args.iter().zip(params) {
                assert_eq!(f.class_of(*a), f.class(*p), "{what}: class of {a:?} given to v{p} in b{b}\n{}", show(f));
            }
        }
        for i in &block.insts {
            assert!(well_classed(f, i), "{what}: classes in b{b}: {i:?}\n{}", show(f));
        }
        if let Term::Br { cond, .. } = &block.term {
            assert!(cond_classed(f, cond), "{what}: classes in b{b}: {cond:?}\n{}", show(f));
        }
    }
}

/// Whether both sides of `cond` are what it compares.
fn cond_classed(f: &Fun, cond: &Cond) -> bool {
    let want = if cond.cc.float() { Class::Float } else { Class::Int };
    f.class_of(cond.a) == want && f.class_of(cond.b) == want && !(cond.test && cond.cc.float())
}

/// Whether each operand and the result of `i` is of the class that `i` works on. A call's
/// are not checked here: its signature is elsewhere.
fn well_classed(f: &Fun, i: &Inst) -> bool {
    use Class::{Float, Int};
    let is = |o: &Op, c: Class| f.class_of(*o) == c;
    let addr = |a: &Addr| is(&a.base, Int) && is(&a.index, Int);
    let dst = |c: Class| i.dst().is_some_and(|d| f.class(d) == c);
    match i {
        Inst::Bin { a, b, .. } | Inst::Exact { a, b, .. } | Inst::Div { a, b, .. } | Inst::MulHigh { a, b, .. } => {
            is(a, Int) && is(b, Int) && dst(Int)
        }
        Inst::DivWide { high, low, by, .. } => is(high, Int) && is(low, Int) && is(by, Int) && dst(Int),
        Inst::MulHi { a, .. } | Inst::Ctz { a, .. } => is(a, Int) && dst(Int),
        Inst::Lea { addr: a, .. } => addr(a) && dst(Int),
        Inst::Set { cond, .. } => cond_classed(f, cond) && dst(Int),
        Inst::Select { cond, dst, t, f: e } => {
            let float = f.class(*dst) == Float;
            cond_classed(f, cond) && is(t, f.class(*dst)) && is(e, f.class(*dst)) && (!float || min_max(*cond, *t, *e).is_some())
        }
        Inst::Const { .. } | Inst::MemSize { .. } | Inst::Own { .. } | Inst::Secret { .. } => dst(Int),
        Inst::Copy { dst, src } => is(src, f.class(*dst)),
        Inst::Load { wide, addr: a, .. } => addr(a) && (*wide || dst(Int)),
        Inst::Store { wide, addr: a, val } => addr(a) && (*wide || is(val, Int)),
        Inst::BinMem { a, addr: m, .. } => is(a, Int) && addr(m) && dst(Int),
        Inst::Update { addr: a, val, .. } => addr(a) && is(val, Int),
        Inst::Check { addr: a, .. } => is(a, Int),
        Inst::Fits { a, b, .. } => is(a, Int) && is(b, Int),
        Inst::Arm { args, .. } => args.iter().all(|a| is(a, Int)) && dst(Int),
        Inst::Call { .. } | Inst::Rt { f: RtFn::Host(_), .. } => true,
        Inst::Rt { args, ret, .. } => args.iter().all(|a| is(a, Int)) && ret.is_none_or(|r| f.class(r) == Int),
        Inst::FBin { a, b, .. } => is(a, Float) && is(b, Float) && dst(Float),
        Inst::FUn { a, .. } => is(a, Float) && dst(Float),
        Inst::Single { a, b, .. } => is(a, Float) && is(b, Float) && dst(Float),
        Inst::Conv { op, a, .. } => is(a, op.classes().0) && dst(op.classes().1),
        Inst::FConst { .. } => dst(Float),
        Inst::FBinMem { a, addr: m, .. } => is(a, Float) && addr(m) && dst(Float),
        Inst::LoadAs { elem, addr: a, .. } => addr(a) && dst(elem.class()),
        Inst::StoreAs { elem, addr: a, val } => addr(a) && is(val, elem.class()),
        Inst::LoadShared { addr: a, .. } => addr(a) && dst(Int),
        Inst::StoreShared { addr: a, val } => addr(a) && is(val, Int),
        Inst::Vector { kernel, args, rets } => {
            args.len() == kernel.args()
                && rets.len() == kernel.rets()
                && args.iter().all(|a| is(a, Int))
                && rets.iter().all(|r| f.class(*r) == Int)
        }
        Inst::Wide { op, a, b, .. } => {
            let (x, y, z) = op.classes();
            is(a, x.unwrap_or(Int)) && is(b, y.unwrap_or(Int)) && dst(z)
        }
        Inst::Lanes { op, args, .. } => {
            let (of, to) = op.classes();
            args.iter().zip(of).all(|(a, c)| is(a, c.unwrap_or(Int))) && dst(to)
        }
    }
}

/// A readable listing, for failures and debugging.
pub(crate) fn show(f: &Fun) -> String {
    let mut s = format!("params {:?}\n", f.params);
    let cfg = Cfg::new(f);
    for &b in &cfg.rpo {
        let block = &f.blocks[b as usize];
        s += &format!("b{}{:?} depth {}\n", b, block.params, cfg.depth[b as usize]);
        for i in &block.insts {
            s += &format!("  {:?}\n", i);
        }
        s += &format!("  {:?}\n", block.term);
    }
    s
}
