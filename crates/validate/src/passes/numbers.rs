//! For tests: what terms are, if the values without a definition are these. It is written from what each operation means, and knows no rule.

use super::terms::{LaneK, LaneOpK, Map, Node, OneK, Op, RealK, Terms, WholeK, T};
use crate::meaning::{double, double_one, Gives, Like, Meaning, Whole, Words};
use std::collections::BTreeMap;
use std::rc::Rc;

/// All that is no number is the same one.
pub(super) fn tidy(bits: u64) -> u64 {
    if f64::from_bits(bits).is_nan() {
        0x7ff8 << 48
    } else {
        bits
    }
}

/// The same for a float of 32 bits, with zeros above.
pub(super) fn tidy_short(bits: u64) -> u64 {
    if f32::from_bits(bits as u32).is_nan() {
        0x7fc0_0000
    } else {
        bits & 0xffff_ffff
    }
}

/// And for all floats of a value.
pub(super) fn tidy_all(like: Like, x: Words) -> Words {
    match like {
        Like::Bits => x,
        Like::Double => x.map(tidy),
        Like::Short => [tidy_short(x[0]), 0, 0, 0],
        Like::Single => x.map(|w| tidy_short(w) | tidy_short(w >> 32) << 32),
    }
}

pub(super) fn long(bits: u64) -> u64 {
    tidy(f64::from(f32::from_bits(bits as u32)).to_bits())
}

pub(super) fn short(bits: u64) -> u64 {
    tidy_short((f64::from_bits(bits) as f32).to_bits().into())
}

pub(super) fn fits(op: Whole, a: u64, b: u64) -> bool {
    let (a, b) = (i128::from(a as i64), i128::from(b as i64));
    let exact = match op {
        Whole::Add => a + b,
        Whole::Sub => a - b,
        _ => a * b,
    };
    i64::try_from(exact).is_ok()
}

/// A memory: what was written since the start, where each byte is some other one.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Bytes(pub(super) BTreeMap<u64, u8>);

impl Bytes {
    fn first(at: u64) -> u8 {
        (at.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 56) as u8
    }

    pub(super) fn read(&self, at: u64, n: u8) -> u64 {
        let byte = |k: u8| at.wrapping_add(k.into());
        (0..n).fold(0, |w, k| w | u64::from(self.0.get(&byte(k)).copied().unwrap_or(Bytes::first(byte(k)))) << (8 * k))
    }

    pub(super) fn write(&mut self, at: u64, n: u8, x: u64) {
        for k in 0..n {
            let (at, x) = (at.wrapping_add(k.into()), (x >> (8 * k)) as u8);
            // What is there again is as if nobody had written it.
            if x == Bytes::first(at) {
                self.0.remove(&at);
            } else {
                self.0.insert(at, x);
            }
        }
    }
}

#[derive(Clone, Debug)]
enum Is {
    Words(Words),
    Memory(Rc<Bytes>),
}

/// One choice of the values without a definition, and what follows from it.
#[derive(Clone, Default)]
pub(super) struct Numbers {
    is: Map<T, Is>,
    /// How many words a leaf has, if it is not one.
    sizes: Map<T, usize>,
}

impl Numbers {
    pub(super) fn of(leaves: &Map<T, u64>) -> Numbers {
        let mut all = Numbers::default();
        leaves.iter().for_each(|(t, x)| all.set(*t, [*x, 0, 0, 0]));
        all
    }

    pub(super) fn set(&mut self, leaf: T, x: Words) {
        self.is.insert(leaf, Is::Words(x));
    }

    /// A value of two or of four words.
    pub(super) fn set_wide(&mut self, leaf: T, words: usize, x: Words) {
        self.set(leaf, x);
        self.sizes.insert(leaf, words);
    }

    pub(super) fn set_memory(&mut self, leaf: T, x: Bytes) {
        self.is.insert(leaf, Is::Memory(Rc::new(x)));
    }

    pub(super) fn word(&mut self, t: &Terms, x: T) -> u64 {
        self.words(t, x)[0]
    }

    /// Of a pair the words of both of its parts.
    pub(super) fn words(&mut self, t: &Terms, x: T) -> Words {
        match self.get(t, x) {
            Is::Words(x) => x,
            Is::Memory(_) => panic!("{} is a memory", t.shown(x, 4)),
        }
    }

    pub(super) fn memory(&mut self, t: &Terms, x: T) -> Rc<Bytes> {
        match self.get(t, x) {
            Is::Memory(m) => m,
            Is::Words(_) => panic!("{} is no memory", t.shown(x, 4)),
        }
    }

    fn get(&mut self, t: &Terms, x: T) -> Is {
        if let Some(is) = self.is.get(&x) {
            return is.clone();
        }
        let is = match t.node(x) {
            Node::Leaf(_) => panic!("nobody says what {} is", t.shown(x, 1)),
            Node::Const(k) => Is::Words([k, 0, 0, 0]),
            Node::Off(x, k) => Is::Words([self.word(t, x).wrapping_add(k), 0, 0, 0]),
            Node::Plus(rest, x, by) => Is::Words([self.word(t, rest).wrapping_add(self.word(t, x).wrapping_mul(by)), 0, 0, 0]),
            Node::In(x, lo, len) => Is::Words([(self.word(t, x).wrapping_sub(lo) < len).into(), 0, 0, 0]),
            Node::Load(m, at, n) => {
                let at = self.word(t, at);
                Is::Words([self.memory(t, m).read(at, n), 0, 0, 0])
            }
            Node::Store(m, at, n, x) => {
                let (mut m, at, x) = (Bytes::clone(&self.memory(t, m)), self.word(t, at), self.word(t, x));
                m.write(at, n, x);
                Is::Memory(Rc::new(m))
            }
            Node::Op(op, args) => Is::Words(self.op(t, op, args)),
        };
        self.is.insert(x, is.clone());
        is
    }

    fn op(&mut self, t: &Terms, op: Op, args: [T; 3]) -> Words {
        let mut x = [[0; 4]; 3];
        for (x, a) in x.iter_mut().zip(args).filter(|(_, a)| *a != super::terms::NONE) {
            *x = self.words(t, a);
        }
        let [a, b, c] = x.map(|x| x[0]);
        let signed = |a: u64, b: u64| i128::from(a as i64) * i128::from(b as i64);
        let f = f64::from_bits;
        let one = match op {
            Op::Add => a.wrapping_add(b),
            Op::Mul => a.wrapping_mul(b),
            Op::And => a & b,
            Op::Or => a | b,
            Op::Xor => a ^ b,
            Op::Shl => a << (b & 63),
            Op::ShrU => a >> (b & 63),
            Op::ShrS => (a as i64 >> (b & 63)) as u64,
            Op::Rotate => a.rotate_left((b & 63) as u32),
            Op::Signed(n) => ((a << (64 - n)) as i64 >> (64 - n)) as u64,
            Op::HighS => (signed(a, b) >> 64) as u64,
            Op::HighU => ((u128::from(a) * u128::from(b)) >> 64) as u64,
            // Whoever divides by 0 does not get here.
            Op::Div if b == 0 => 0,
            Op::Div => (a as i64).wrapping_div(b as i64) as u64,
            Op::DivWide if c <= a => 0,
            Op::DivWide => ((u128::from(a) << 64 | u128::from(b)) / u128::from(c)) as u64,
            Op::Zeros | Op::ZerosOr => a.trailing_zeros().into(),
            Op::Less => ((a as i64) < b as i64).into(),
            Op::Below => (a < b).into(),
            Op::Equal => (f(a) == f(b)).into(),
            Op::LessF => (f(a) < f(b)).into(),
            Op::LessOrEqualF => (f(a) <= f(b)).into(),
            Op::Choose => return if a == 0 { x[2] } else { x[1] },
            Op::Real(RealK(op)) => tidy(double(op, a, b)),
            // Vectors of integers are written in this way, too, so of these two it is the bits.
            Op::One(OneK(crate::meaning::RealOne::Neg)) => a ^ 1 << 63,
            Op::One(OneK(crate::meaning::RealOne::Abs)) => a & !(1 << 63),
            Op::One(OneK(op)) => tidy(double_one(op, a)),
            Op::FromInt => (a as i64 as f64).to_bits(),
            Op::ToInt => f(a) as i64 as u64,
            Op::Short => short(a),
            Op::Long => long(a),
            Op::Fits(WholeK(op)) => fits(op, a, b).into(),
            Op::Pair => {
                return if self.size(t, args[0]) == 1 { [a, b, 0, 0] } else { [a, x[0][1], b, x[1][1]] };
            }
            Op::Word(k) => {
                let half = self.size(t, args[0]) / 2;
                let mut part = [0; 4];
                part[..half].copy_from_slice(&x[0][half * usize::from(k)..half * (usize::from(k) + 1)]);
                return part;
            }
            Op::Lanes(LaneOpK(op), LaneK(lane), wide) => {
                let does = Meaning::Lanes { op, lane, wide };
                let Gives::Value(all) = does.gives(&[x[0], x[1], x[2], [0; 4]], false) else { panic!("it has a value") };
                return tidy_all(does.like(), all);
            }
        };
        [one, 0, 0, 0]
    }

    /// How many words `x` has, by how it is made.
    fn size(&self, t: &Terms, x: T) -> usize {
        match t.node(x) {
            Node::Op(Op::Pair, [a, ..]) => 2 * self.size(t, a),
            Node::Op(Op::Word(_), [a, ..]) => self.size(t, a) / 2,
            Node::Op(Op::Choose, [_, a, _]) => self.size(t, a),
            Node::Op(Op::Lanes(LaneOpK(op), _, wide), _) => match op {
                crate::meaning::LaneOp::Bits | crate::meaning::LaneOp::Total | crate::meaning::LaneOp::TotalOfBoth => 1,
                _ if wide => 4,
                _ => 2,
            },
            Node::Leaf(_) => self.sizes.get(&x).copied().unwrap_or(1),
            _ => 1,
        }
    }
}
