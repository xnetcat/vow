//! Vectors in the graphs of `mir.rs`: the instruction [`Inst::Lanes`], how the operations of the IR
//! become such instructions, and which of them each target has.
//!
//! In the IR a `V128` is a value of its own. In the graph it is a vreg of class
//! [`Class::Pair`], and a `V256` one of class [`Class::Quad`], but only within a
//! function: where values are kept in slots (arguments, results, fields of data types, and so also
//! parameters of blocks as the graph is first built) they are two and four integers. [`fuse`] makes
//! parameters of blocks whole again.
//!
//! What an instruction means is in one of these places: `meaning.rs` for those that the IR has as well, and
//! [`Act`] for the few that are made here. Nothing traps, and nothing depends on more than the operands.
//!
//! - [`build`]: the instructions for one operation of the IR, the same for all targets.
//! - [`simplify`]: what is known without computing it.
//! - [`fuse`]: parameters of blocks.
//! - [`lower`]: an operation that the target does not have, in those that it has. It comes before the
//!   passes that move what is the same in each turn out of a loop, so constants are loaded once.

use super::meaning::{self, Half, Num};
use crate::mir::{Addr, BinOp, Cc, Class, Cond, ConvOp, Edge, Elem, Fun, Inst, Op, WideOp, B, V};
use std::collections::HashMap;
use vow_ir::{Lanes, Simd, SimdOp};

/// What an [`Inst::Lanes`] does with its operands `x`, `y` and `z`. Vectors unless it says otherwise.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Act {
    /// The operation of the IR. `Splat` takes a number, and `Shl`, `ShrU` and `ShrS` take a count from
    /// 0 to the bits of a lane, less one, as the second operand, which may be a constant. The bits of
    /// `And`, `Or` and `Xor` are always those of [`Lanes::I64`]. `Shuffle` and `Bits` are as in the IR.
    /// Not used: `Load`, `Store`, `Get`, `Set`, `Not` and `Select`.
    Ir(SimdOp),
    /// The highest bit of each lane in the whole lane.
    Spread,
    /// The bits of `y` where those of `x` are 1, else those of `z`.
    Blend,
    /// `!x & y`
    AndNot,
    /// The two constants `x` and `y`, which are integers, in each half. Wide.
    Repeat,
    /// x86-64: `x[y[k] & 15]` in lane `k`, or 0 where the highest bit of `y[k]` is 1.
    Table,
    /// The same in many steps, for SSE2.
    Steps,
    /// ARM64: the sum of the lanes of `x`, an integer; for `U8` those of each half apart, that of the
    /// upper one 256 times.
    Sum,
    /// ARM64: for `U8` those of `x`, and in the next two bytes those of `y`.
    SumBoth,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Lanewise {
    pub(crate) act: Act,
    pub(crate) lanes: Lanes,
    /// On 32 bytes.
    pub(crate) wide: bool,
}

impl Lanewise {
    pub(crate) fn ir(op: SimdOp, lanes: Lanes, wide: bool) -> Lanewise {
        Lanewise { act: Act::Ir(op), lanes, wide }
    }

    /// The classes of the operands (`None`: there is none, and it is `I(0)`) and of the result.
    pub(crate) fn classes(self) -> ([Option<Class>; 3], Class) {
        let v = if self.wide { Class::Quad } else { Class::Pair };
        let number = if self.lanes.float() { Class::Float } else { Class::Int };
        let (x, y) = (Some(v), Some(v));
        match self.act {
            Act::Ir(SimdOp::Splat) => ([Some(number), None, None], v),
            Act::Ir(SimdOp::Shl | SimdOp::ShrU | SimdOp::ShrS) => ([x, Some(Class::Int), None], v),
            Act::Ir(SimdOp::Bits) | Act::Sum => ([x, None, None], Class::Int),
            Act::SumBoth => ([x, y, None], Class::Int),
            Act::Ir(SimdOp::Low | SimdOp::High) => ([Some(Class::Quad), None, None], Class::Pair),
            Act::Ir(SimdOp::Join) => ([Some(Class::Pair), Some(Class::Pair), None], Class::Quad),
            Act::Repeat => ([Some(Class::Int), Some(Class::Int), None], v),
            Act::Blend => ([x, y, x], v),
            Act::Spread => ([x, None, None], v),
            Act::Ir(op) if one_vector(op) => ([x, None, None], v),
            _ => ([x, y, None], v),
        }
    }

    /// Whether `x` and `y` can be exchanged.
    pub(crate) fn commutes(self) -> bool {
        use SimdOp::{Add, AddSat, And, Eq, Max, Min, Mul, Or, Xor};
        matches!(self.act, Act::Ir(Add | AddSat | Mul | Min | Max | Eq | And | Or | Xor))
    }

    /// Whether one instruction of x86-64 does it, which reads all operands before it writes, the first of them
    /// in the register of the result, whatever the processor has. (`x86.rs` in this folder.)
    pub(crate) fn one_instruction(self) -> bool {
        use SimdOp::{Add, AddSat, And, Div, Eq, Max, Min, Mul, Or, Shl, ShrS, ShrU, Splat, Sqrt, Sub, SubSat, Xor};
        match self.act {
            Act::Ir(Add | Sub | AddSat | SubSat | Div | And | Or | Xor | Shl | ShrU | ShrS | Splat | Sqrt) | Act::AndNot => true,
            Act::Ir(Mul) => self.lanes != Lanes::I32,
            Act::Ir(Eq) => self.lanes != Lanes::I64,
            Act::Ir(Min | Max) => !self.lanes.float(),
            _ => false,
        }
    }

    /// Whether it shifts each lane by the same count, its second operand.
    pub(crate) fn is_shift(self) -> bool {
        matches!(self.act, Act::Ir(SimdOp::Shl | SimdOp::ShrU | SimdOp::ShrS))
    }

    /// What it costs to compute it when nobody may need it (`mopt::speculation_cost`).
    pub(crate) fn cost(self) -> u32 {
        match self.act {
            Act::Ir(SimdOp::Div | SimdOp::Sqrt) => 12,
            Act::Ir(SimdOp::Mul | SimdOp::Bits | SimdOp::Shuffle) => 3,
            _ => 1,
        }
    }
}

/// Operations of the IR from one vector to another.
fn one_vector(op: SimdOp) -> bool {
    use SimdOp::{Abs, Neg, Not, OfInt, Sqrt, WidenHigh, WidenLow};
    matches!(op, Not | Neg | Abs | Sqrt | WidenLow | WidenHigh | OfInt)
}

/// Integer lanes of the same size.
fn as_ints(lanes: Lanes) -> Lanes {
    match lanes {
        Lanes::F32 => Lanes::I32,
        Lanes::F64 => Lanes::I64,
        l => l,
    }
}

fn halves(x: Half) -> (u64, u64) {
    let half = |k: usize| u64::from_le_bytes(std::array::from_fn(|i| x[8 * k + i]));
    (half(0), half(1))
}

fn bytes(x: u64, y: u64) -> Half {
    let mut out = [0; 16];
    out[..8].copy_from_slice(&x.to_le_bytes());
    out[8..].copy_from_slice(&y.to_le_bytes());
    out
}

// ---------------------------------------------------------------------------------------
// From the IR

/// New instructions for `f`, in order.
struct Code<'a> {
    f: &'a mut Fun,
    out: Vec<Inst>,
}

impl Code<'_> {
    fn emit(&mut self, class: Class, make: impl FnOnce(V) -> Inst) -> Op {
        let dst = self.f.fresh_of(class);
        self.out.push(make(dst));
        Op::V(dst)
    }

    fn lanes(&mut self, op: Lanewise, args: &[Op]) -> Op {
        let mut all = [Op::I(0); 3];
        all[..args.len()].copy_from_slice(args);
        self.emit(op.classes().1, |dst| Inst::Lanes { op, dst, args: all })
    }

    fn ir(&mut self, op: SimdOp, lanes: Lanes, wide: bool, args: &[Op]) -> Op {
        self.lanes(Lanewise::ir(op, lanes, wide), args)
    }

    fn pair(&mut self, op: WideOp, a: Op, b: Op) -> Op {
        let class = if let WideOp::Lane(c, _) = op { c } else { Class::Pair };
        self.emit(class, |dst| Inst::Wide { op, dst, a, b })
    }

    fn int(&mut self, op: BinOp, a: Op, b: Op) -> Op {
        match (a, b) {
            (Op::I(x), Op::I(y)) => Op::I(op.eval(x, y)),
            _ => self.emit(Class::Int, |dst| Inst::Bin { op, dst, a, b }),
        }
    }

    /// The constant `x` in each half.
    fn constant(&mut self, wide: bool, x: Half) -> Op {
        let (low, high) = halves(x);
        if wide {
            self.lanes(Lanewise { act: Act::Repeat, lanes: Lanes::I64, wide }, &[Op::I(low as i64), Op::I(high as i64)])
        } else {
            self.pair(WideOp::Const(low, high), Op::I(0), Op::I(0))
        }
    }

    /// The integer `n` in each lane.
    fn all(&mut self, lanes: Lanes, wide: bool, n: i64) -> Op {
        self.constant(wide, meaning::splat(lanes, Num::Int(n)))
    }

    fn splat(&mut self, lanes: Lanes, wide: bool, x: Op) -> Op {
        match x {
            Op::I(n) => self.all(lanes, wide, n),
            Op::F(bits) => self.constant(wide, meaning::splat(lanes, Num::Float(bits))),
            Op::V(_) => self.ir(SimdOp::Splat, lanes, wide, &[x]),
        }
    }

    /// The vector in these slots.
    fn gather(&mut self, slots: &[Op]) -> Op {
        match slots {
            [a, b] => self.pair(WideOp::Join(Class::Int), *a, *b),
            [a, b, c, d] => {
                let (low, high) = (self.gather(&[*a, *b]), self.gather(&[*c, *d]));
                self.ir(SimdOp::Join, Lanes::U8, true, &[low, high])
            }
            _ => unreachable!("a vector has 2 or 4 slots"),
        }
    }

    /// The slots of a vector.
    fn scatter(&mut self, v: Op, wide: bool) -> Vec<Op> {
        let halves =
            if wide { vec![self.ir(SimdOp::Low, Lanes::U8, true, &[v]), self.ir(SimdOp::High, Lanes::U8, true, &[v])] } else { vec![v] };
        halves.into_iter().flat_map(|h| [0, 1].map(|k| self.pair(WideOp::Lane(Class::Int, k), h, Op::I(0)))).collect()
    }

    fn choose(&mut self, bit: Op, t: Op, f: Op) -> Op {
        self.emit(Class::Int, |dst| Inst::Select { dst, cond: Cond::cmp(Cc::Ne, bit, Op::I(0)), t, f })
    }

    fn get(&mut self, lanes: Lanes, wide: bool, v: Op, k: Op) -> Op {
        let size = i64::from(lanes.bytes());
        // A lane that is known, of floats, does not go through a register for integers.
        if let (true, Op::I(k)) = (lanes.float(), k) {
            let k = k as u32;
            let v = if wide { self.ir(if k < lanes.count() { SimdOp::Low } else { SimdOp::High }, Lanes::U8, true, &[v]) } else { v };
            let mut k = k % lanes.count();
            let mut from = v;
            if lanes == Lanes::F32 {
                from = self.ir(if k < 2 { SimdOp::WidenLow } else { SimdOp::WidenHigh }, Lanes::F64, false, &[v]);
                k %= 2;
            }
            return self.pair(WideOp::Lane(Class::Float, k as u8), from, Op::I(0));
        }
        let slots = self.scatter(v, wide);
        let at = self.int(BinOp::Mul, k, Op::I(size));
        let word = match at {
            Op::I(at) => slots[(at / 8) as usize & (slots.len() - 1)],
            _ => {
                let bit = self.int(BinOp::And, at, Op::I(8));
                let mut words: Vec<Op> = slots.chunks(2).map(|w| self.choose(bit, w[1], w[0])).collect();
                if wide {
                    let bit = self.int(BinOp::And, at, Op::I(16));
                    let high = words.remove(1);
                    words[0] = self.choose(bit, high, words[0]);
                }
                words[0]
            }
        };
        let within = self.int(BinOp::And, at, Op::I(7));
        let shift = self.int(BinOp::Shl, within, Op::I(3));
        let low = if shift == Op::I(0) { word } else { self.int(BinOp::ShrU, word, shift) };
        match lanes {
            Lanes::U8 => self.int(BinOp::And, low, Op::I(255)),
            Lanes::I16 | Lanes::I32 => {
                let rest = Op::I(64 - 8 * size);
                let up = self.int(BinOp::Shl, low, rest);
                self.int(BinOp::ShrS, up, rest)
            }
            Lanes::I64 => low,
            Lanes::F64 => self.emit(Class::Float, |dst| Inst::Conv { op: ConvOp::FromBits, dst, a: low }),
            Lanes::F32 => {
                let bits = self.splat(Lanes::I32, false, low);
                let number = self.ir(SimdOp::WidenLow, Lanes::F64, false, &[bits]);
                self.pair(WideOp::Lane(Class::Float, 0), number, Op::I(0))
            }
        }
    }

    fn set(&mut self, lanes: Lanes, wide: bool, v: Op, k: Op, x: Op) -> Op {
        let new = self.splat(lanes, wide, x);
        let ints = as_ints(lanes);
        let n = lanes.count();
        if let (2, false, Op::I(k)) = (n, wide, k) {
            return if k == 0 { self.pair(WideOp::Shuffle(0, 1), new, v) } else { self.pair(WideOp::Shuffle(0, 0), v, new) };
        }
        // The mask: which lane has this number.
        let halves: Vec<Half> = (0..=u32::from(wide))
            .map(|h| {
                let mut x = [0; 16];
                (0..n).for_each(|i| meaning::set(ints, &mut x, i as usize, Num::Int(i64::from(h * n + i))));
                x
            })
            .collect();
        let ones =
            |lane: i64| move |h: Half| meaning::binary(SimdOp::Eq, ints, &h, &meaning::splat(ints, Num::Int(lane))).expect("a comparison");
        let known = if let Op::I(k) = k { Some(halves.iter().copied().map(ones(k)).collect::<Vec<Half>>()) } else { None };
        let consts: Vec<Op> = known.as_ref().unwrap_or(&halves).iter().map(|h| self.constant(false, *h)).collect();
        let whole = if wide { self.ir(SimdOp::Join, Lanes::U8, true, &consts) } else { consts[0] };
        let mask = if known.is_some() {
            whole
        } else {
            let at = self.splat(ints, wide, k);
            self.ir(SimdOp::Eq, ints, wide, &[at, whole])
        };
        self.lanes(Lanewise { act: Act::Blend, lanes: Lanes::I64, wide }, &[mask, new, v])
    }
}

/// The instructions for `s`, given the slots of its operands, and the slots of its result.
pub(crate) fn build(f: &mut Fun, s: Simd, args: &[Vec<Op>]) -> (Vec<Inst>, Vec<Op>) {
    let mut c = Code { f, out: Vec::new() };
    let Simd { op, lanes, wide } = s;
    let x: Vec<Op> = args.iter().map(|a| if a.len() > 1 { c.gather(a) } else { a[0] }).collect();
    let elem = if wide { Elem::Quad } else { Elem::Pair };
    let result = match op {
        SimdOp::Load => c.emit(elem.class(), |dst| Inst::LoadAs { elem, dst, addr: Addr::of(x[0]) }),
        SimdOp::Store => {
            c.out.push(Inst::StoreAs { elem, addr: Addr::of(x[0]), val: x[1] });
            return (c.out, Vec::new());
        }
        SimdOp::Splat => c.splat(lanes, wide, x[0]),
        SimdOp::Get => c.get(lanes, wide, x[0], x[1]),
        SimdOp::Set => c.set(lanes, wide, x[0], x[1], x[2]),
        SimdOp::Not => {
            let ones = c.all(Lanes::I64, wide, -1);
            c.ir(SimdOp::Xor, Lanes::I64, wide, &[x[0], ones])
        }
        SimdOp::And | SimdOp::Or | SimdOp::Xor => c.ir(op, Lanes::I64, wide, &x),
        SimdOp::Shl | SimdOp::ShrU | SimdOp::ShrS => {
            let count = c.int(BinOp::And, x[1], Op::I(i64::from(lanes.bits()) - 1));
            c.ir(op, lanes, wide, &[x[0], count])
        }
        SimdOp::Select => {
            let mask = c.lanes(Lanewise { act: Act::Spread, lanes: as_ints(lanes), wide }, &x[..1]);
            c.lanes(Lanewise { act: Act::Blend, lanes: Lanes::I64, wide }, &[mask, x[1], x[2]])
        }
        SimdOp::Low | SimdOp::High | SimdOp::Join => c.ir(op, Lanes::U8, true, &x),
        _ => c.ir(op, lanes, wide, &x),
    };
    let slots = match c.f.class_of(result) {
        Class::Pair => c.scatter(result, false),
        Class::Quad => c.scatter(result, true),
        _ => vec![result],
    };
    (c.out, slots)
}

// ---------------------------------------------------------------------------------------
// What is known without computing it

/// What an instruction on vectors gives.
pub(crate) enum Known {
    /// This operand.
    Is(Op),
    /// The result of this instruction, which is simpler.
    Inst(Inst),
}

type Def<'a> = &'a dyn Fn(Op) -> Option<&'a Inst>;

/// The constant in a pair, or in each half of a quad.
fn constant(def: Def, x: Op) -> Option<Half> {
    match def(x)? {
        Inst::Wide { op: WideOp::Const(a, b), .. } => Some(bytes(*a, *b)),
        Inst::Lanes { op: Lanewise { act: Act::Repeat, .. }, args: [Op::I(a), Op::I(b), _], .. } => Some(bytes(*a as u64, *b as u64)),
        _ => None,
    }
}

/// Whether no byte of `x` is from 16 to 127.
fn low_index(def: Def, x: Op) -> bool {
    let fits = |x: Op| constant(def, x).is_some_and(|c| c.iter().all(|b| b & 0x70 == 0));
    let Some(Inst::Lanes { op, args, .. }) = def(x) else { return fits(x) };
    match op.act {
        Act::Ir(SimdOp::And) => fits(args[0]) || fits(args[1]),
        Act::Ir(SimdOp::ShrU) => op.lanes == Lanes::U8 && matches!(args[1], Op::I(4..=7)),
        _ => fits(x),
    }
}

/// Whether all bits of each lane of `x` are the same.
fn full(def: Def, x: Op, lanes: Lanes, fuel: u32) -> bool {
    if let Some(c) = constant(def, x) {
        let size = lanes.bytes() as usize;
        return c.chunks(size).all(|l| l.iter().all(|b| *b == l[0]) && matches!(l[0], 0 | 255));
    }
    let Some(Inst::Lanes { op, args, .. }) = def(x) else { return false };
    let more = |x: Op| fuel > 0 && full(def, x, lanes, fuel - 1);
    match op.act {
        Act::Ir(SimdOp::Eq | SimdOp::Lt | SimdOp::Le) | Act::Spread => op.lanes.bytes() >= lanes.bytes(),
        Act::Ir(SimdOp::And | SimdOp::Or | SimdOp::Xor | SimdOp::Join) | Act::AndNot => more(args[0]) && more(args[1]),
        Act::Ir(SimdOp::Low | SimdOp::High) => more(args[0]),
        _ => false,
    }
}

/// An instruction on constants, or one that gives back an operand. `def` finds the instruction that
/// computes a value.
pub(crate) fn simplify<'a>(def: Def<'a>, i: &Inst) -> Option<Known> {
    let pair = |dst: V, x: Half| {
        let (a, b) = halves(x);
        Known::Inst(Inst::Wide { op: WideOp::Const(a, b), dst, a: Op::I(0), b: Op::I(0) })
    };
    match *i {
        Inst::Wide { op: WideOp::Join(c), dst, a, b } => {
            match (a, b) {
                (Op::I(x), Op::I(y)) => return Some(pair(dst, bytes(x as u64, y as u64))),
                (Op::F(x), Op::F(y)) => return Some(pair(dst, bytes(x, y))),
                _ => {}
            }
            match (def(a)?, def(b)?) {
                (Inst::Wide { op: WideOp::Lane(x, 0), a: v, .. }, Inst::Wide { op: WideOp::Lane(y, 1), a: w, .. })
                    if v == w && (*x, *y) == (c, c) =>
                {
                    Some(Known::Is(*v))
                }
                _ => None,
            }
        }
        Inst::Wide { op: WideOp::Lane(c, k), a, .. } => {
            if let Some(x) = constant(def, a) {
                let (low, high) = halves(x);
                let bits = if k == 0 { low } else { high };
                return Some(Known::Is(if c == Class::Int { Op::I(bits as i64) } else { Op::F(crate::float::bits(f64::from_bits(bits))) }));
            }
            match def(a)? {
                Inst::Wide { op: WideOp::Join(from), a: x, b: y, .. } if *from == c => Some(Known::Is(if k == 0 { *x } else { *y })),
                Inst::Wide { op: WideOp::Splat(from), a: x, .. } if *from == c => Some(Known::Is(*x)),
                _ => None,
            }
        }
        Inst::Lanes { op, dst, args } => lanes(def, op, dst, args),
        _ => None,
    }
}

fn lanes<'a>(def: Def<'a>, op: Lanewise, dst: V, args: [Op; 3]) -> Option<Known> {
    let of = |x: Op| constant(def, x);
    let made = |x: Half| {
        let (a, b) = halves(x);
        Some(Known::Inst(match op.classes().1 {
            Class::Pair => Inst::Wide { op: WideOp::Const(a, b), dst, a: Op::I(0), b: Op::I(0) },
            _ => Inst::Lanes {
                op: Lanewise { act: Act::Repeat, lanes: Lanes::I64, wide: true },
                dst,
                args: [Op::I(a as i64), Op::I(b as i64), Op::I(0)],
            },
        }))
    };
    let is = |x: Op| Some(Known::Is(x));
    match op.act {
        Act::Spread if full(def, args[0], op.lanes, 8) => is(args[0]),
        Act::Blend if args[1] == args[2] => is(args[1]),
        Act::Blend => match of(args[0])? {
            m if m == [0; 16] => is(args[2]),
            m if m == [255; 16] => is(args[1]),
            _ => None,
        },
        Act::Ir(o @ (SimdOp::Low | SimdOp::High)) => {
            if let Some(x) = of(args[0]) {
                return made(x);
            }
            match def(args[0])? {
                Inst::Lanes { op: Lanewise { act: Act::Ir(SimdOp::Join), .. }, args: [low, high, _], .. } => {
                    is(if o == SimdOp::Low { *low } else { *high })
                }
                _ => None,
            }
        }
        Act::Ir(SimdOp::Join) => {
            if let (Some(x), Some(y)) = (of(args[0]), of(args[1])) {
                return if x == y { made(x) } else { None };
            }
            match (def(args[0])?, def(args[1])?) {
                (
                    Inst::Lanes { op: Lanewise { act: Act::Ir(SimdOp::Low), .. }, args: [x, ..], .. },
                    Inst::Lanes { op: Lanewise { act: Act::Ir(SimdOp::High), .. }, args: [y, ..], .. },
                ) if x == y => is(*x),
                _ => None,
            }
        }
        Act::Ir(o @ (SimdOp::Shl | SimdOp::ShrU | SimdOp::ShrS)) => match args[1] {
            Op::I(0) => is(args[0]),
            Op::I(n) => made(meaning::shift(o, op.lanes, &of(args[0])?, n)?),
            _ => None,
        },
        Act::Ir(SimdOp::Bits) => {
            let x = of(args[0])?;
            let bits = meaning::bits(op.lanes, &x);
            is(Op::I(if op.wide { bits | bits << op.lanes.count() } else { bits }))
        }
        Act::Ir(SimdOp::Splat) => match args[0] {
            Op::I(n) => made(meaning::splat(op.lanes, Num::Int(n))),
            Op::F(x) => made(meaning::splat(op.lanes, Num::Float(x))),
            Op::V(_) => None,
        },
        Act::Ir(o) if one_vector(o) => made(meaning::unary(o, op.lanes, &of(args[0])?)?),
        Act::Ir(o) => {
            let (x, y) = (of(args[0]), of(args[1]));
            // The constant that changes nothing.
            let neutral = match o {
                SimdOp::And => Some([255; 16]),
                SimdOp::Or | SimdOp::Xor => Some([0; 16]),
                _ => None,
            };
            if neutral.is_some() && y == neutral || matches!(o, SimdOp::And | SimdOp::Or) && args[0] == args[1] {
                return is(args[0]);
            }
            if neutral.is_some() && x == neutral {
                return is(args[1]);
            }
            made(meaning::binary(o, op.lanes, &x?, &y?)?)
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------------------
// Parameters of blocks

/// Makes two parameters of a block that are only the halves of one vector a parameter that is the
/// vector, so that it stays in its register from one turn of a loop to the next. Where the block comes
/// from they are joined, and in it they are taken out again; [`simplify`] removes both.
///
/// Only operations on vectors join two integers (`slp.rs` comes later), and what they join are the slots
/// of one value.
pub(crate) fn fuse(f: &mut Fun) {
    let join = |i: &Inst| match i {
        Inst::Wide { op: WideOp::Join(Class::Int), a: Op::V(x), b: Op::V(y), .. } => Some((*x, *y, Class::Pair)),
        Inst::Lanes { op: Lanewise { act: Act::Ir(SimdOp::Join), .. }, args: [Op::V(x), Op::V(y), _], .. } => Some((*x, *y, Class::Quad)),
        _ => None,
    };
    loop {
        let joins: Vec<(V, V, Class)> = f.blocks.iter().flat_map(|b| &b.insts).filter_map(join).collect();
        if joins.is_empty() {
            return;
        }
        let mut home: HashMap<V, B> = HashMap::new();
        for (b, block) in f.blocks.iter().enumerate() {
            block.params.iter().for_each(|p| {
                home.insert(*p, b as B);
            });
        }
        let mut found: Vec<(B, V, V, Class)> = Vec::new();
        for (x, y, class) in joins {
            if let (Some(b), true) = (home.get(&x).copied(), x != y && home.get(&x) == home.get(&y)) {
                home.remove(&x);
                home.remove(&y);
                found.push((b, x, y, class));
            }
        }
        if found.is_empty() {
            return;
        }
        for (b, x, y, class) in found {
            let whole = f.fresh_of(class);
            let params = &mut f.blocks[b as usize].params;
            let at = |v: V, params: &[V]| params.iter().position(|p| *p == v).expect("a parameter");
            let (i, k) = (at(x, params), at(y, params));
            params[i] = whole;
            params.remove(k);
            f.blocks[b as usize].insts.splice(0..0, halves_of(whole, x, y, class));
            for from in 0..f.blocks.len() {
                for e in 0..f.blocks[from].term.edges().count() {
                    let edge: &Edge = f.blocks[from].term.edges().nth(e).expect("counted");
                    if edge.to != b {
                        continue;
                    }
                    let (low, high) = (edge.args[i], edge.args[k]);
                    let dst = f.fresh_of(class);
                    let edge = f.blocks[from].term.edges_mut().nth(e).expect("counted");
                    edge.args[i] = Op::V(dst);
                    edge.args.remove(k);
                    f.blocks[from].insts.push(match class {
                        Class::Pair => Inst::Wide { op: WideOp::Join(Class::Int), dst, a: low, b: high },
                        _ => Inst::Lanes { op: Lanewise::ir(SimdOp::Join, Lanes::U8, true), dst, args: [low, high, Op::I(0)] },
                    });
                }
            }
        }
    }
}

/// `x` and `y` are the halves of `whole`.
fn halves_of(whole: V, x: V, y: V, class: Class) -> [Inst; 2] {
    let half = |dst: V, k: u8| match class {
        Class::Pair => Inst::Wide { op: WideOp::Lane(Class::Int, k), dst, a: Op::V(whole), b: Op::I(0) },
        _ => {
            let op = Lanewise::ir(if k == 0 { SimdOp::Low } else { SimdOp::High }, Lanes::U8, true);
            Inst::Lanes { op, dst, args: [Op::V(whole), Op::I(0), Op::I(0)] }
        }
    };
    [half(x, 0), half(y, 1)]
}

// ---------------------------------------------------------------------------------------
// What each target has

/// The instructions that are there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Has {
    /// x86-64 with SSE2 and nothing after it
    Sse2,
    /// with AVX2: the only one with registers of 32 bytes
    Avx2,
    Neon,
    Wasm,
}

/// Whether `f` has any instruction of this file or any vector of 32 bytes, also one that nothing computes any more.
pub(crate) fn any(f: &Fun) -> bool {
    f.blocks.iter().flat_map(|b| &b.insts).any(|i| matches!(i, Inst::Lanes { .. })) || (0..f.nv).any(|v| f.class(v) == Class::Quad)
}

/// Leaves only instructions that the target has.
pub(crate) fn lower(f: &mut Fun, has: Has) {
    if has != Has::Avx2 {
        halve(f, has);
    }
    // Constants, what bounds the numbers in a shuffle, and what makes masks.
    let mut known: HashMap<V, Inst> = HashMap::new();
    for i in f.blocks.iter().flat_map(|b| &b.insts) {
        match i {
            Inst::Wide { op: WideOp::Const(..), dst, .. }
            | Inst::Lanes { op: Lanewise { act: Act::Repeat | Act::Ir(SimdOp::And | SimdOp::ShrU), .. }, dst, .. } => {
                known.insert(*dst, i.clone());
            }
            Inst::Lanes { dst, .. } if has == Has::Neon => {
                known.insert(*dst, i.clone());
            }
            _ => {}
        }
    }
    for b in 0..f.blocks.len() {
        let insts = std::mem::take(&mut f.blocks[b].insts);
        let mut c = Code { f, out: Vec::with_capacity(insts.len()) };
        for i in insts {
            match i {
                Inst::Lanes { op, dst, args } => match c.lowered(has, op, args, &known) {
                    Some(v) => c.out.push(Inst::Copy { dst, src: v }),
                    None => c.out.push(i),
                },
                i => c.out.push(i),
            }
        }
        let out = c.out;
        f.blocks[b].insts = out;
    }
}

impl Code<'_> {
    /// The value of `op` in instructions that the target has, or `None`: it has `op`.
    fn lowered(&mut self, has: Has, op: Lanewise, args: [Op; 3], known: &HashMap<V, Inst>) -> Option<Op> {
        let Lanewise { act, lanes, wide } = op;
        let [x, y, z] = args;
        let of = |x: Op| {
            let find = |x: Op| if let Op::V(v) = x { known.get(&v) } else { None };
            constant(&find, x)
        };
        let x86 = matches!(has, Has::Sse2 | Has::Avx2);
        let bitwise = Lanes::I64;
        Some(match act {
            // There are shifts of 16 bits, and then a mask.
            Act::Ir(o @ (SimdOp::Shl | SimdOp::ShrU)) if x86 && lanes == Lanes::U8 => {
                let moved = self.ir(o, Lanes::I16, wide, &[x, y]);
                let all = Op::I(255);
                let left = self.int(if o == SimdOp::Shl { BinOp::Shl } else { BinOp::ShrU }, all, y);
                let mask = self.splat(Lanes::U8, wide, left);
                self.ir(SimdOp::And, bitwise, wide, &[moved, mask])
            }
            // Integers without a sign are only compared for being equal.
            Act::Ir(SimdOp::Lt) if x86 && lanes == Lanes::U8 => {
                let (a, b) = (of(x), of(y));
                if let Some(b) = b.filter(|b| !b.contains(&0)) {
                    let most = self.constant(wide, b.map(|b| b - 1));
                    let least = self.ir(SimdOp::Min, lanes, wide, &[x, most]);
                    return Some(self.ir(SimdOp::Eq, lanes, wide, &[least, x]));
                }
                if let Some(a) = a.filter(|a| !a.contains(&255)) {
                    let least = self.constant(wide, a.map(|a| a + 1));
                    let most = self.ir(SimdOp::Max, lanes, wide, &[y, least]);
                    return Some(self.ir(SimdOp::Eq, lanes, wide, &[most, y]));
                }
                let most = self.ir(SimdOp::Max, lanes, wide, &[x, y]);
                let not = self.ir(SimdOp::Eq, lanes, wide, &[most, x]);
                let ones = self.all(bitwise, wide, -1);
                self.ir(SimdOp::Xor, bitwise, wide, &[not, ones])
            }
            // From 16 on the highest bit is 1, which stays so by not going round.
            Act::Ir(SimdOp::Shuffle) if x86 => {
                let find = |x: Op| if let Op::V(v) = x { known.get(&v) } else { None };
                let small = low_index(&find, y);
                let at = if small {
                    y
                } else {
                    let up = self.all(Lanes::U8, wide, 0x70);
                    self.ir(SimdOp::AddSat, Lanes::U8, wide, &[y, up])
                };
                self.lanes(Lanewise { act: if has == Has::Avx2 { Act::Table } else { Act::Steps }, lanes, wide }, &[x, at])
            }
            Act::Ir(o @ (SimdOp::Neg | SimdOp::Abs)) if x86 => {
                let sign = if lanes == Lanes::F32 { 1 << 31 | 1 << 63 } else { i64::MIN };
                let (o, bits) = if o == SimdOp::Neg { (SimdOp::Xor, sign) } else { (SimdOp::And, !sign) };
                let mask = self.all(bitwise, wide, bits);
                self.ir(o, bitwise, wide, &[x, mask])
            }
            Act::Ir(o @ (SimdOp::Min | SimdOp::Max)) if has == Has::Sse2 && lanes == Lanes::I32 => {
                let (a, b) = if o == SimdOp::Min { (x, y) } else { (y, x) };
                let less = self.ir(SimdOp::Lt, lanes, wide, &[a, b]);
                self.blend(less, x, y)
            }
            Act::Blend if has == Has::Sse2 => self.blend(x, y, z),
            // One bit of each lane, and their sum. With `y`, which `halve` gives, those of 32 bytes.
            Act::Ir(SimdOp::Bits) if has == Has::Neon => {
                let mut bits = [0; 16];
                (0..lanes.count())
                    .for_each(|k| meaning::set(lanes, &mut bits, k as usize, Num::Int(1 << if lanes == Lanes::U8 { k % 8 } else { k })));
                let bits = self.constant(wide, bits);
                let mut one = |x: Op| {
                    // A comparison has the highest bit in all of the lane already.
                    let find = |x: Op| if let Op::V(v) = x { known.get(&v) } else { None };
                    let spread = Lanewise { act: Act::Spread, lanes, wide };
                    let all = if full(&find, x, lanes, 4) { x } else { self.lanes(spread, &[x]) };
                    self.ir(SimdOp::And, bitwise, wide, &[all, bits])
                };
                if y == Op::I(0) {
                    let one = one(x);
                    self.lanes(Lanewise { act: Act::Sum, lanes, wide }, &[one])
                } else {
                    let both = [one(x), one(y)];
                    self.lanes(Lanewise { act: Act::SumBoth, lanes, wide }, &both)
                }
            }
            _ => return None,
        })
    }

    fn blend(&mut self, mask: Op, a: Op, b: Op) -> Op {
        let yes = self.ir(SimdOp::And, Lanes::I64, false, &[mask, a]);
        let no = self.lanes(Lanewise { act: Act::AndNot, lanes: Lanes::I64, wide: false }, &[mask, b]);
        self.ir(SimdOp::Or, Lanes::I64, false, &[yes, no])
    }
}

/// Makes two pairs of each quad.
fn halve(f: &mut Fun, has: Has) {
    let quads: Vec<V> = (0..f.nv).filter(|v| f.class(*v) == Class::Quad).collect();
    if quads.is_empty() {
        return;
    }
    // Its own number is that of the lower half, so none of the class is left, not even without a use.
    quads.iter().for_each(|v| f.set_class(*v, Class::Pair));
    let half: HashMap<V, [V; 2]> = quads.into_iter().map(|v| (v, [v, f.fresh_of(Class::Pair)])).collect();
    let both = |o: Op| if let Op::V(v) = o { half.get(&v).map(|h| h.map(Op::V)) } else { None };
    let split = |ops: &mut Vec<Op>| *ops = ops.iter().flat_map(|o| both(*o).map_or(vec![*o], |h| h.to_vec())).collect();
    for b in 0..f.blocks.len() {
        let block = &mut f.blocks[b];
        block.params = block.params.iter().flat_map(|p| half.get(p).map_or(vec![*p], |h| h.to_vec())).collect();
        block.term.edges_mut().for_each(|e| split(&mut e.args));
        let insts = std::mem::take(&mut block.insts);
        let mut c = Code { f, out: Vec::with_capacity(insts.len()) };
        for i in insts {
            c.halved(i, &half, &both, has);
        }
        let out = c.out;
        f.blocks[b].insts = out;
    }
}

impl Code<'_> {
    fn halved(&mut self, i: Inst, half: &HashMap<V, [V; 2]>, both: &dyn Fn(Op) -> Option<[Op; 2]>, has: Has) {
        let next = |addr: Addr, k: usize| Addr { disp: addr.disp.wrapping_add(16 * k as i64), ..addr };
        match i {
            Inst::LoadAs { elem: Elem::Quad, dst, addr } => {
                (0..2).for_each(|k| self.out.push(Inst::LoadAs { elem: Elem::Pair, dst: half[&dst][k], addr: next(addr, k) }));
            }
            Inst::StoreAs { elem: Elem::Quad, addr, val } => {
                let val = both(val).expect("a quad");
                (0..2).for_each(|k| self.out.push(Inst::StoreAs { elem: Elem::Pair, addr: next(addr, k), val: val[k] }));
            }
            Inst::Copy { dst, src } if half.contains_key(&dst) => {
                let src = both(src).expect("a quad");
                (0..2).for_each(|k| self.out.push(Inst::Copy { dst: half[&dst][k], src: src[k] }));
            }
            Inst::Lanes { op: Lanewise { act, lanes, wide: true }, dst, args } => match act {
                Act::Ir(o @ (SimdOp::Low | SimdOp::High)) => {
                    let src = both(args[0]).expect("a quad")[usize::from(o == SimdOp::High)];
                    self.out.push(Inst::Copy { dst, src });
                }
                Act::Ir(SimdOp::Join) => (0..2).for_each(|k| self.out.push(Inst::Copy { dst: half[&dst][k], src: args[k] })),
                Act::Repeat => {
                    let [Op::I(x), Op::I(y), _] = args else { unreachable!("two constants") };
                    let op = WideOp::Const(x as u64, y as u64);
                    half[&dst].iter().for_each(|dst| self.out.push(Inst::Wide { op, dst: *dst, a: Op::I(0), b: Op::I(0) }));
                }
                // The sums of the halves have steps in common.
                Act::Ir(SimdOp::Bits) if has == Has::Neon && lanes == Lanes::U8 => {
                    let [low, high] = both(args[0]).expect("a quad");
                    self.out.push(Inst::Lanes { op: Lanewise { act, lanes, wide: false }, dst, args: [low, high, Op::I(0)] });
                }
                Act::Ir(SimdOp::Bits) => {
                    let [low, high] = both(args[0]).expect("a quad").map(|h| self.ir(SimdOp::Bits, lanes, false, &[h]));
                    let high = self.int(BinOp::Shl, high, Op::I(i64::from(lanes.count())));
                    self.out.push(Inst::Bin { op: BinOp::Or, dst, a: low, b: high });
                }
                Act::Ir(SimdOp::Splat) => {
                    let one = self.ir(SimdOp::Splat, lanes, false, &args[..1]);
                    half[&dst].iter().for_each(|dst| self.out.push(Inst::Copy { dst: *dst, src: one }));
                }
                _ => (0..2).for_each(|k| {
                    let args = args.map(|a| both(a).map_or(a, |h| h[k]));
                    self.out.push(Inst::Lanes { op: Lanewise { act, lanes, wide: false }, dst: half[&dst][k], args });
                }),
            },
            i => self.out.push(i),
        }
    }
}
