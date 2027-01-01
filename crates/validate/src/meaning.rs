//! What an instruction of the graph computes, and values on which another way to compute it shows. The validator runs the code
//! of an instruction on these (`trial.rs`) and compares what comes out with what is said here.
//!
//! This is written from the meaning of the language and not from what an emitter does.

use crate::{Is, Test};

/// A value: a number is in the first word, a vector in two or four.
pub type Words = [u64; 4];

/// Operations on two integers. A count is taken modulo the width.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Whole {
    Add,
    Sub,
    Mul,
    And,
    Or,
    Xor,
    Shl,
    ShrU,
    ShrS,
    /// To the left.
    Rotate,
    /// Of the lowest 32 bits, with zeros above.
    Rotate32,
}

/// Operations on two floats. The smaller and the larger one are not a number if one of the operands is none, and -0 is below 0.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Real {
    Add,
    Sub,
    Mul,
    Div,
    Min,
    Max,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RealOne {
    Root,
    Abs,
    Neg,
    Down,
    Up,
    Cut,
    /// Of two that are as near the even one.
    Nearest,
    /// To the nearest number of 32 bits.
    Single,
}

/// A question about two operands.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Asks {
    Whole(Test),
    /// Between floats: `Same`, `Less` or `LessOrSame`, which no comparison with what is no number is; with `not` the opposite.
    Real {
        is: Is,
        not: bool,
    },
}

/// What a choice gives if the condition does not hold: the last operand, one more, all bits of it inverted, or the negative.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Other {
    Same,
    Inc,
    Inv,
    Neg,
}

/// The number in a lane.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lane {
    /// From 0 to 255.
    U8,
    I16,
    I32,
    I64,
    F32,
    F64,
}

/// Operations on vectors, lane by lane. Whether something holds is said by all bits of the lane.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LaneOp {
    /// A number in all lanes.
    Splat,
    Add,
    Sub,
    /// The nearest number that fits.
    AddSat,
    SubSat,
    Mul,
    Div,
    Min,
    Max,
    Same,
    Less,
    LessOrSame,
    And,
    Or,
    Xor,
    /// `!x & y`
    AndNot,
    /// By a number from 0 to one less than the bits of a lane.
    Shl,
    ShrU,
    ShrS,
    Root,
    Neg,
    Abs,
    /// The highest bit of each lane as a number.
    Bits,
    /// The byte of `x` that the byte of `y` names, or 0 for a name above 15.
    Shuffle,
    /// The same, but only the highest bit makes it 0: else the lowest four are the name. In each half for itself.
    Table,
    /// The lanes of `x` and then those of `y`, which are twice as large: the nearest number that fits. In each half for itself,
    /// and so are the next two.
    Narrow,
    /// The lower or upper half of the lanes, which are half as large.
    WidenLow,
    WidenHigh,
    /// From lanes that are integers of 32 bits.
    OfInt,
    /// The halves of a vector of four words, and one of two halves.
    Low,
    High,
    Join,
    /// The highest bit of each lane in the whole lane.
    Spread,
    /// The bits of `y` where those of `x` are 1, else those of `z`.
    Blend,
    /// Two numbers, in each half.
    Repeat,
    /// The sum of all lanes; of bytes for each half, that of the upper one 256 times.
    Total,
    /// The same for the bytes of two vectors, those of the second one in the next two bytes.
    TotalOfBoth,
}

/// What an instruction computes from its operands `a`, `b`, `c` and `d`, in their order. If it reads memory, the word there is one
/// operand more: the first one if it is stored there again, else the last one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Meaning {
    /// Nothing is tried: other checks say all of it, or nobody here knows what it is.
    Elsewhere,
    Whole(Whole),
    /// `a / b` without the fraction, or the rest. `small`: both are below 2^32, which the compiler knows. `zero`: the program ends
    /// if `b` is 0; else it never is.
    Divide {
        rest: bool,
        small: bool,
        zero: bool,
    },
    /// `(a * 2^64 + b) / c` without the fraction, all without a sign. The compiler knows that `a < c`.
    DivideWide,
    /// The upper half of the product, with a sign or without.
    High {
        signed: bool,
    },
    /// The same with this constant, both with a sign.
    HighOf(i64),
    /// How many zeros are below the lowest 1. `zero`: `a` may be 0, for which it is 64.
    ZerosBelow {
        zero: bool,
    },
    /// 1 or 0.
    Ask(Asks),
    /// `c` or something of `d`.
    Choose(Asks, Other),
    /// `a` if it is less than `b`, or with `more` greater, and else `b`: also if one of them is no number, or both are zeros.
    Pick {
        more: bool,
    },
    /// `a op (b shifted by a constant)`, with `not` of the inverted one.
    Shifted {
        op: Whole,
        not: bool,
        shift: Whole,
        by: u8,
    },
    /// `c + a * b`, or with `less` `c - a * b`.
    Product {
        less: bool,
    },
    /// `width` bits from `from` on as a number.
    Extract {
        signed: bool,
        from: u8,
        width: u8,
    },
    /// The lowest `width` bits as a number, `to` bits further up.
    Insert {
        signed: bool,
        to: u8,
        width: u8,
    },
    Real(Real),
    RealOne(RealOne),
    FromInt,
    /// The nearest integer that there is, and 0 for what is no number.
    ToInt,
    /// The same bits.
    Same,
    /// A float of 32 bits that is read from memory, or written there.
    LoadSingle,
    StoreSingle,
    /// Operands and result are the lowest 32 bits of registers, and what is above them means nothing.
    Short(Real),
    ShortOne(RealOne),
    /// As `Pick`.
    ShortPick {
        more: bool,
    },
    /// Such a number from memory.
    LoadShort,
    /// The nearest one to a float of 64 bits, and the float of 64 bits that has the same value.
    Shorten,
    Lengthen,
    /// Two numbers of 32 bits next to each other, the first one in the lowest bits.
    Zip,
    /// The same for each word of a pair.
    PairWhole(Whole),
    PairShift(Whole, u8),
    PairReal(Real),
    PairOne(RealOne),
    /// `wide`: of four words.
    Lanes {
        op: LaneOp,
        lane: Lane,
        wide: bool,
    },
}

/// How a result is compared: every number that is none is as good as another one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Like {
    Bits,
    Single,
    Double,
    /// The lowest 32 bits as `Single`; the others are not looked at.
    Short,
}

impl Like {
    pub(crate) fn same(self, a: u64, b: u64) -> bool {
        let single = |x: u64, y: u64| x as u32 == y as u32 || f32::from_bits(x as u32).is_nan() && f32::from_bits(y as u32).is_nan();
        match self {
            _ if a == b => true,
            Like::Bits => false,
            Like::Short => single(a, b),
            Like::Single => single(a, b) && single(a >> 32, b >> 32),
            Like::Double => f64::from_bits(a).is_nan() && f64::from_bits(b).is_nan(),
        }
    }
}

/// What comes out for some operands.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Gives {
    Value(Words),
    /// The program ends.
    End,
    /// Nobody says: the operands are none that there are.
    Anything,
}

fn whole(op: Whole, a: u64, b: u64) -> u64 {
    let by = (b & 63) as u32;
    match op {
        Whole::Add => a.wrapping_add(b),
        Whole::Sub => a.wrapping_sub(b),
        Whole::Mul => a.wrapping_mul(b),
        Whole::And => a & b,
        Whole::Or => a | b,
        Whole::Xor => a ^ b,
        Whole::Shl => a << by,
        Whole::ShrU => a >> by,
        Whole::ShrS => (a as i64 >> by) as u64,
        Whole::Rotate => a.rotate_left(by),
        Whole::Rotate32 => (a as u32).rotate_left(by & 31).into(),
    }
}

/// Whether the exact result is an integer of 64 bits.
fn fits(op: Whole, a: u64, b: u64) -> bool {
    let (a, b) = (i128::from(a as i64), i128::from(b as i64));
    let exact = match op {
        Whole::Add => a + b,
        Whole::Sub => a - b,
        Whole::Mul => a * b,
        _ => return true,
    };
    i64::try_from(exact).is_ok()
}

macro_rules! reals {
    ($real:ident, $one:ident, $f:ident, $u:ident) => {
        pub(crate) fn $real(op: Real, x: $u, y: $u) -> $u {
            let (a, b) = ($f::from_bits(x), $f::from_bits(y));
            let none = a.is_nan() || b.is_nan();
            match op {
                Real::Add => (a + b).to_bits(),
                Real::Sub => (a - b).to_bits(),
                Real::Mul => (a * b).to_bits(),
                Real::Div => (a / b).to_bits(),
                Real::Min | Real::Max if none => $f::NAN.to_bits(),
                // Of the two zeros the one with the sign is below.
                Real::Min if a == b => x | y,
                Real::Max if a == b => x & y,
                Real::Min => {
                    if a < b {
                        x
                    } else {
                        y
                    }
                }
                Real::Max => {
                    if a > b {
                        x
                    } else {
                        y
                    }
                }
            }
        }

        pub(crate) fn $one(op: RealOne, x: $u) -> $u {
            let a = $f::from_bits(x);
            match op {
                RealOne::Root => a.sqrt(),
                RealOne::Abs => a.abs(),
                RealOne::Neg => -a,
                RealOne::Down => a.floor(),
                RealOne::Up => a.ceil(),
                RealOne::Cut => a.trunc(),
                RealOne::Nearest => a.round_ties_even(),
                RealOne::Single => $f::from(a as f32),
            }
            .to_bits()
        }
    };
}

reals!(double, double_one, f64, u64);
reals!(single, single_one, f32, u32);

impl Is {
    /// Between two floats.
    pub(crate) fn between(self, a: f64, b: f64) -> bool {
        match self {
            Is::Same => a == b,
            Is::Less => a < b,
            Is::LessOrSame => a <= b,
            _ => false,
        }
    }
}

impl Asks {
    pub(crate) fn holds(self, a: u64, b: u64) -> bool {
        match self {
            Asks::Whole(t) if t.and => t.is.holds(a & b, 0),
            Asks::Whole(t) => t.is.holds(a, b),
            Asks::Real { is, not } => is.between(f64::from_bits(a), f64::from_bits(b)) != not,
        }
    }
}

impl Lane {
    fn bytes(self) -> usize {
        match self {
            Lane::U8 => 1,
            Lane::I16 => 2,
            Lane::I32 | Lane::F32 => 4,
            Lane::I64 | Lane::F64 => 8,
        }
    }

    fn real(self) -> bool {
        matches!(self, Lane::F32 | Lane::F64)
    }

    fn half(self) -> Lane {
        match self {
            Lane::I16 => Lane::U8,
            Lane::I32 => Lane::I16,
            Lane::I64 => Lane::I32,
            _ => Lane::F32,
        }
    }

    fn double(self) -> Lane {
        match self {
            Lane::U8 => Lane::I16,
            Lane::I16 => Lane::I32,
            Lane::I32 => Lane::I64,
            _ => Lane::F64,
        }
    }

    fn least(self) -> i64 {
        match self {
            Lane::U8 => 0,
            Lane::I16 => i16::MIN.into(),
            Lane::I32 => i32::MIN.into(),
            _ => i64::MIN,
        }
    }

    fn most(self) -> i64 {
        match self {
            Lane::U8 => 255,
            Lane::I16 => i16::MAX.into(),
            Lane::I32 => i32::MAX.into(),
            _ => i64::MAX,
        }
    }

    /// The bits of lane `k`.
    fn raw(self, x: &Words, k: usize) -> u64 {
        let bits = 8 * self.bytes();
        x[k * bits / 64] >> (k * bits % 64) & (u64::MAX >> (64 - bits))
    }

    /// The integer in lane `k`.
    fn get(self, x: &Words, k: usize) -> i64 {
        let (raw, up) = (self.raw(x, k), 64 - 8 * self.bytes());
        if self == Lane::U8 {
            raw as i64
        } else {
            (raw << up) as i64 >> up
        }
    }

    fn put(self, x: &mut Words, k: usize, n: u64) {
        let bits = 8 * self.bytes();
        let (at, mask) = (k * bits % 64, u64::MAX >> (64 - bits));
        let w = &mut x[k * bits / 64];
        *w = *w & !(mask << at) | (n & mask) << at;
    }
}

fn lanes(op: LaneOp, lane: Lane, wide: bool, [x, y, z]: &[Words; 3]) -> Words {
    let half = 16 / lane.bytes();
    let n = if wide { 2 * half } else { half };
    let each = |f: &dyn Fn(usize) -> u64| {
        let mut out = [0; 4];
        (0..n).for_each(|k| lane.put(&mut out, k, f(k)));
        out
    };
    let bits = |f: &dyn Fn(u64, u64, u64) -> u64| std::array::from_fn(|k| if k < 2 || wide { f(x[k], y[k], z[k]) } else { 0 });
    let real = |op: Real| {
        each(&|k| match lane {
            Lane::F32 => single(op, lane.raw(x, k) as u32, lane.raw(y, k) as u32).into(),
            _ => double(op, lane.raw(x, k), lane.raw(y, k)),
        })
    };
    let one = |op: RealOne| {
        each(&|k| match lane {
            Lane::F32 => single_one(op, lane.raw(x, k) as u32).into(),
            _ => double_one(op, lane.raw(x, k)),
        })
    };
    let ints = |f: &dyn Fn(i64, i64) -> i64| each(&|k| f(lane.get(x, k), lane.get(y, k)) as u64);
    let asks = |is: Is| {
        each(&|k| {
            let holds = match lane {
                Lane::F32 => is.between(f32::from_bits(lane.raw(x, k) as u32).into(), f32::from_bits(lane.raw(y, k) as u32).into()),
                Lane::F64 => is.between(f64::from_bits(lane.raw(x, k)), f64::from_bits(lane.raw(y, k))),
                _ => is.holds(lane.get(x, k) as u64, lane.get(y, k) as u64),
            };
            if holds {
                u64::MAX
            } else {
                0
            }
        })
    };
    let by = y[0] as u32 & 63;
    let near = |n: i64| n.clamp(lane.least(), lane.most());
    // Of four words each half is a vector for itself, also where the lanes get another width.
    let widened = |k: usize, upper: usize| {
        let (from, k) = (lane.half(), k / half * 2 * half + k % half + upper);
        match from {
            Lane::F32 => f64::from(f32::from_bits(from.raw(x, k) as u32)).to_bits(),
            _ => from.get(x, k) as u64,
        }
    };
    match op {
        LaneOp::Splat => each(&|_| if lane == Lane::F32 { (f64::from_bits(x[0]) as f32).to_bits().into() } else { x[0] }),
        LaneOp::Add if lane.real() => real(Real::Add),
        LaneOp::Sub if lane.real() => real(Real::Sub),
        LaneOp::Mul if lane.real() => real(Real::Mul),
        LaneOp::Min if lane.real() => real(Real::Min),
        LaneOp::Max if lane.real() => real(Real::Max),
        LaneOp::Div => real(Real::Div),
        LaneOp::Add => ints(&|a, b| a.wrapping_add(b)),
        LaneOp::Sub => ints(&|a, b| a.wrapping_sub(b)),
        LaneOp::Mul => ints(&|a, b| a.wrapping_mul(b)),
        LaneOp::Min => ints(&|a, b| a.min(b)),
        LaneOp::Max => ints(&|a, b| a.max(b)),
        LaneOp::AddSat => ints(&|a, b| near(a.saturating_add(b))),
        LaneOp::SubSat => ints(&|a, b| near(a.saturating_sub(b))),
        LaneOp::Same => asks(Is::Same),
        LaneOp::Less => asks(Is::Less),
        LaneOp::LessOrSame => asks(Is::LessOrSame),
        LaneOp::And => bits(&|a, b, _| a & b),
        LaneOp::Or => bits(&|a, b, _| a | b),
        LaneOp::Xor => bits(&|a, b, _| a ^ b),
        LaneOp::AndNot => bits(&|a, b, _| !a & b),
        LaneOp::Blend => bits(&|a, b, c| a & b | !a & c),
        LaneOp::Shl => each(&|k| lane.raw(x, k) << by),
        LaneOp::ShrU => each(&|k| lane.raw(x, k) >> by),
        LaneOp::ShrS => each(&|k| (lane.get(x, k) >> by) as u64),
        LaneOp::Root => one(RealOne::Root),
        LaneOp::Neg => one(RealOne::Neg),
        LaneOp::Abs => one(RealOne::Abs),
        LaneOp::Bits => [(0..n).fold(0, |m, k| m | (lane.raw(x, k) >> (8 * lane.bytes() - 1)) << k), 0, 0, 0],
        LaneOp::Shuffle => each(&|k| Some(lane.raw(y, k)).filter(|at| *at < 16).map_or(0, |at| lane.raw(x, at as usize + (k & 16)))),
        LaneOp::Table => each(&|k| Some(lane.raw(y, k)).filter(|at| *at < 128).map_or(0, |at| lane.raw(x, at as usize & 15 | k & 16))),
        LaneOp::Narrow => {
            let from = lane.double();
            each(&|k| {
                let (of, k, some) = (k / half, k % half, half / 2);
                let (v, k) = if k < some { (x, of * some + k) } else { (y, of * some + k - some) };
                match from {
                    Lane::F64 => (f64::from_bits(v[k]) as f32).to_bits().into(),
                    _ => near(from.get(v, k)) as u64,
                }
            })
        }
        LaneOp::WidenLow => each(&|k| widened(k, 0)),
        LaneOp::WidenHigh => each(&|k| widened(k, half)),
        LaneOp::OfInt => each(&|k| (Lane::I32.get(x, k) as i32 as f32).to_bits().into()),
        LaneOp::Low => [x[0], x[1], 0, 0],
        LaneOp::High => [x[2], x[3], 0, 0],
        LaneOp::Join => [x[0], x[1], y[0], y[1]],
        LaneOp::Spread => each(&|k| if lane.raw(x, k) >> (8 * lane.bytes() - 1) == 1 { u64::MAX } else { 0 }),
        LaneOp::Repeat => [x[0], y[0], x[0], y[0]],
        LaneOp::Total | LaneOp::TotalOfBoth if lane == Lane::U8 => {
            let of = |w: u64| w.to_le_bytes().iter().fold(0u8, |s, b| s.wrapping_add(*b));
            let words = if op == LaneOp::Total { &x[..2] } else { &[x[0], x[1], y[0], y[1]] };
            [words.iter().rev().fold(0, |sum, w| sum << 8 | u64::from(of(*w))), 0, 0, 0]
        }
        LaneOp::Total | LaneOp::TotalOfBoth => {
            let sum = (0..n).fold(0, |s: i64, k| s.wrapping_add(lane.get(x, k)));
            [sum as u64 & (u64::MAX >> (64 - 8 * lane.bytes())), 0, 0, 0]
        }
    }
}

impl Meaning {
    /// What comes out of the operands `x`. `stops`: the program ends if the result does not fit.
    pub(crate) fn gives(self, x: &[Words; 4], stops: bool) -> Gives {
        let [a, b, c, d] = x.map(|w| w[0]);
        let word = |w: u64| Gives::Value([w, 0, 0, 0]);
        let pair = |f: &dyn Fn(usize) -> u64| Gives::Value([f(0), f(1), 0, 0]);
        let mask = |width: u8| u64::MAX >> (64 - u32::from(width));
        match self {
            Meaning::Elsewhere => Gives::Anything,
            Meaning::Whole(op) if stops && !fits(op, a, b) => Gives::End,
            Meaning::Whole(op) => word(whole(op, a, b)),
            Meaning::Divide { zero, .. } if b == 0 => {
                if zero {
                    Gives::End
                } else {
                    Gives::Anything
                }
            }
            Meaning::Divide { small: true, .. } if (a | b) >> 32 != 0 => Gives::Anything,
            Meaning::Divide { rest: false, .. } => word((a as i64).wrapping_div(b as i64) as u64),
            Meaning::Divide { .. } => word((a as i64).wrapping_rem(b as i64) as u64),
            Meaning::DivideWide if c <= a => Gives::Anything,
            Meaning::DivideWide => word(((u128::from(a) << 64 | u128::from(b)) / u128::from(c)) as u64),
            Meaning::HighOf(k) => word(((i128::from(a as i64) * i128::from(k)) >> 64) as u64),
            Meaning::High { signed: true } => word(((i128::from(a as i64) * i128::from(b as i64)) >> 64) as u64),
            Meaning::High { .. } => word(((u128::from(a) * u128::from(b)) >> 64) as u64),
            Meaning::ZerosBelow { zero } if a == 0 && !zero => Gives::Anything,
            Meaning::ZerosBelow { .. } => word(a.trailing_zeros().into()),
            Meaning::Ask(asks) => word(asks.holds(a, b).into()),
            Meaning::Choose(asks, _) if asks.holds(a, b) => word(c),
            Meaning::Pick { more } => {
                let (x, y) = (f64::from_bits(a), f64::from_bits(b));
                word(if if more { x > y } else { x < y } { a } else { b })
            }
            Meaning::Choose(_, other) => word(match other {
                Other::Same => d,
                Other::Inc => d.wrapping_add(1),
                Other::Inv => !d,
                Other::Neg => d.wrapping_neg(),
            }),
            Meaning::Shifted { op, not, shift, by } => {
                let y = whole(shift, b, by.into());
                word(whole(op, a, if not { !y } else { y }))
            }
            Meaning::Product { less } => {
                let product = a.wrapping_mul(b);
                word(if less { c.wrapping_sub(product) } else { c.wrapping_add(product) })
            }
            Meaning::Extract { signed, from, width } | Meaning::Insert { signed, to: from, width } => {
                let low = if let Meaning::Extract { .. } = self { a >> from } else { a } & mask(width);
                let up = 64 - u32::from(width);
                let number = if signed { ((low << up) as i64 >> up) as u64 } else { low };
                word(if let Meaning::Insert { .. } = self { number << from } else { number })
            }
            Meaning::Real(op) => word(double(op, a, b)),
            Meaning::RealOne(op) => word(double_one(op, a)),
            Meaning::FromInt => word((a as i64 as f64).to_bits()),
            Meaning::ToInt => word(f64::from_bits(a) as i64 as u64),
            Meaning::Same => word(a),
            // Of a load the operand is what is in memory.
            Meaning::LoadSingle => word(f64::from(f32::from_bits(c as u32)).to_bits()),
            Meaning::StoreSingle => word((f64::from_bits(c) as f32).to_bits().into()),
            Meaning::Short(op) => word(single(op, a as u32, b as u32).into()),
            Meaning::ShortOne(op) => word(single_one(op, a as u32).into()),
            Meaning::ShortPick { more } => {
                let (x, y) = (f32::from_bits(a as u32), f32::from_bits(b as u32));
                word(if if more { x > y } else { x < y } { a } else { b })
            }
            Meaning::LoadShort => word(c & u64::from(u32::MAX)),
            Meaning::Shorten => word((f64::from_bits(a) as f32).to_bits().into()),
            Meaning::Lengthen => word(f64::from(f32::from_bits(a as u32)).to_bits()),
            Meaning::Zip => word(a & u64::from(u32::MAX) | b << 32),
            Meaning::PairWhole(op) => pair(&|k| whole(op, x[0][k], x[1][k])),
            Meaning::PairShift(op, by) => pair(&|k| whole(op, x[0][k], by.into())),
            Meaning::PairReal(op) => pair(&|k| double(op, x[0][k], x[1][k])),
            Meaning::PairOne(op) => pair(&|k| double_one(op, x[0][k])),
            Meaning::Lanes { op, lane, wide } => Gives::Value(lanes(op, lane, wide, &[x[0], x[1], x[2]])),
        }
    }

    /// The result is the lowest 32 bits of what is in its place.
    pub(crate) fn short(self) -> bool {
        use Meaning::{LoadShort, Short, ShortOne, ShortPick, Shorten};
        matches!(self, Short(_) | ShortOne(_) | ShortPick { .. } | LoadShort | Shorten)
    }

    pub(crate) fn like(self) -> Like {
        match self {
            Meaning::Real(_) | Meaning::RealOne(_) | Meaning::LoadSingle | Meaning::PairReal(_) | Meaning::PairOne(_) => Like::Double,
            Meaning::StoreSingle => Like::Single,
            Meaning::Lengthen => Like::Double,
            _ if self.short() => Like::Short,
            // What a comparison, an order of lanes or an operation on bits gives is no float.
            Meaning::Lanes { op, lane: Lane::F32, .. } if op.computes() => Like::Single,
            Meaning::Lanes { op, lane: Lane::F64, .. } if op.computes() => Like::Double,
            _ => Like::Bits,
        }
    }
}

impl LaneOp {
    /// Its result is a number, and not bits or an answer.
    pub(crate) fn computes(self) -> bool {
        use LaneOp::*;
        matches!(self, Splat | Add | Sub | Mul | Div | Min | Max | Root | Neg | Abs | Narrow | WidenLow | WidenHigh | OfInt)
    }
}
