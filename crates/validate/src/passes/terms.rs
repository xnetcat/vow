//! Values as terms, each in one form: two terms with the same number are the same value for all numbers that come in.
//!
//! What the passes may change in how a value is computed is written here once more, as the rules by which a term gets its form. They are
//! about words of 64 bits and hold for all of them; what holds only where something is known is in `facts.rs`. `rules.rs` tries each of
//! them on numbers.
//!
//! - Sums, differences, products by a constant and shifts to the left are one sum of terms times constants, modulo 2^64.
//! - What is 1 or 0 is a term that asks, and its opposite is 1 less it. A comparison of a term with a constant asks whether the term is in an
//!   interval, which may go around the end.
//! - A quotient by a constant is one term, however it is computed.
//! - A float is its bits. All that is no number counts as the same.
//! - A word of memory is what was stored last at its address, or that word of the memory at an earlier point.

use super::known::Known;
use crate::meaning::{Lane, LaneOp, Real, RealOne, Whole};
use std::cell::Cell;
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

/// Whether two places of so many bytes have none in common, by what is known where somebody asks.
pub(crate) type Apart<'a> = dyn Fn(&mut Terms, (T, u8), (T, u8)) -> bool + 'a;

/// The number of a term.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct T(pub(crate) u32);

pub(crate) const ZERO: T = T(0);
pub(crate) const ONE: T = T(1);
/// No term.
pub(crate) const NONE: T = T(u32::MAX);

const LOW32: u64 = 0xffff_ffff;
pub(crate) const HALF: u64 = 1 << 63;
const NAN: u64 = 0x7ff8 << 48;
/// Factors below this one are looked for in what a product is divided by.
const SMALL_FACTOR: u64 = 64;

/// What a term computes from others, where no rule says more of it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Op {
    /// A sum with too many parts to be one.
    Add,
    Mul,
    And,
    Or,
    Xor,
    Shl,
    ShrU,
    ShrS,
    Rotate,
    /// The lowest so many bits as a number with a sign.
    Signed(u8),
    HighS,
    HighU,
    /// `a / b` with a sign, and for a constant other than 0 `b`. The rest is `a - b * (a / b)`.
    Div,
    /// The quotient of `a * 2^64 + b` by `c`.
    DivWide,
    /// How many zeros are below the lowest 1. The second one is any number for 0.
    Zeros,
    ZerosOr,
    /// `a < b`, with a sign and without.
    Less,
    Below,
    /// Of floats.
    Equal,
    LessF,
    LessOrEqualF,
    /// `b` if `a`, else `c`.
    Choose,
    Real(RealK),
    One(OneK),
    FromInt,
    ToInt,
    /// The 32 bits of the nearest `f32`, and the `f64` of the same value.
    Short,
    Long,
    /// Two words, or two pairs.
    Pair,
    /// The first or second word of a value of two.
    Word(u8),
    Lanes(LaneOpK, LaneK, bool),
    /// 1 if the sum, the difference or the product of two numbers with a sign is one of 64 bits.
    Fits(WholeK),
}

// They are asked for their hash here, and only here.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct RealK(pub(crate) Real);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct OneK(pub(crate) RealOne);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct LaneOpK(pub(crate) LaneOp);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct WholeK(pub(crate) Whole);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct LaneK(pub(crate) Lane);

macro_rules! by_number {
    ($($name:ident)*) => {
        $(impl std::hash::Hash for $name {
            fn hash<H: Hasher>(&self, h: &mut H) {
                h.write_u8(self.0 as u8);
            }
        })*
    };
}
by_number!(RealK OneK LaneOpK LaneK WholeK);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Node {
    Const(u64),
    /// Something that nobody knows more of.
    Leaf(u32),
    /// `base + k`, where `base` is no sum with a constant and `k` is not 0.
    Off(T, u64),
    /// `rest + t * k`: `rest` is 0, or another one of these for terms with a lower number. `t` is no sum. A single term times 1 is that term.
    Plus(T, T, u64),
    Op(Op, [T; 3]),
    /// 1 if `x - lo`, without a sign, is below `len`, which is not 0. The numbers in it do not go around the end, and the last one of all is not
    /// among them: else it is the opposite of this.
    In(T, u64, u64),
    /// So many bytes from this address, with zeros above.
    Load(T, T, u8),
    /// The memory `mem`, but for so many bytes at this address.
    Store(T, T, u8, T),
}

#[derive(Default)]
pub(crate) struct Mix(u64);

impl Hasher for Mix {
    fn write(&mut self, bytes: &[u8]) {
        bytes.iter().for_each(|b| self.write_u64((*b).into()));
    }
    fn write_u8(&mut self, n: u8) {
        self.write_u64(n.into());
    }
    fn write_u32(&mut self, n: u32) {
        self.write_u64(n.into());
    }
    fn write_u64(&mut self, n: u64) {
        self.0 = (self.0.rotate_left(5) ^ n).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
    fn write_usize(&mut self, n: usize) {
        self.write_u64(n as u64);
    }
    fn write_isize(&mut self, n: isize) {
        self.write_u64(n as u64);
    }
    fn finish(&self) -> u64 {
        self.0 ^ self.0 >> 29
    }
}

pub(crate) type Map<K, V> = HashMap<K, V, BuildHasherDefault<Mix>>;

/// The most parts of a sum.
const PARTS: usize = 40;
/// How many stores are looked at for a load, or for one that makes an earlier one needless.
const STORES: usize = 512;
const EARLIER: usize = 64;

/// A sum of terms times constants. The terms are in the order of their numbers.
#[derive(Clone, Copy)]
pub(crate) struct Sum {
    parts: [(T, u64); PARTS],
    n: usize,
    pub(crate) k: u64,
}

impl Sum {
    fn of(k: u64) -> Sum {
        Sum { parts: [(ZERO, 0); PARTS], n: 0, k }
    }

    pub(crate) fn parts(&self) -> &[(T, u64)] {
        &self.parts[..self.n]
    }

    /// The factor of `t`.
    pub(crate) fn factor(&self, t: T) -> u64 {
        self.parts().binary_search_by_key(&t, |p| p.0).map_or(0, |at| self.parts[at].1)
    }

    /// `false`: it has too many parts.
    #[must_use]
    fn add(&mut self, t: T, by: u64) -> bool {
        match self.parts().binary_search_by_key(&t, |p| p.0) {
            Ok(at) => {
                self.parts[at].1 = self.parts[at].1.wrapping_add(by);
                if self.parts[at].1 == 0 {
                    self.parts.copy_within(at + 1..self.n, at);
                    self.n -= 1;
                }
            }
            Err(_) if by == 0 => {}
            Err(_) if self.n == PARTS => return false,
            Err(at) => {
                self.parts.copy_within(at..self.n, at + 1);
                self.parts[at] = (t, by);
                self.n += 1;
            }
        }
        true
    }
}

/// The lowest `n` bits, of 64.
pub(crate) fn low(n: u32) -> u64 {
    u64::MAX.checked_shr(64u32.saturating_sub(n)).unwrap_or(0)
}

/// All bits up to the highest one of `x`.
fn filled(x: u64) -> u64 {
    low(64 - x.leading_zeros())
}

pub(crate) struct Terms {
    nodes: Vec<Node>,
    /// For each term the bits that may be 1.
    ones: Vec<u64>,
    known: Known,
    leaves: u32,
    /// Leaves that are floats with no more than 32 bits.
    singles: Map<T, ()>,
    /// How many terms were looked at, which is the time that everything here takes and the same on each machine, and how many may be.
    work: Cell<u64>,
    most_work: u64,
}

/// How many terms are looked at for what one is made of.
const MOST_LEAVES: usize = 40;
/// How many choices are within each other where something goes into both of their sides.
const CHOICES: u32 = 6;

/// `x + x * 2^32` is `x * TWICE`.
const TWICE: u64 = (1 << 32) + 1;

impl Terms {
    pub(crate) fn new() -> Terms {
        let mut t = Terms {
            nodes: Vec::new(),
            ones: Vec::new(),
            known: Known::default(),
            leaves: 0,
            singles: Map::default(),
            work: Cell::new(0),
            most_work: u64::MAX,
        };
        assert_eq!([t.constant(0), t.constant(1)], [ZERO, ONE]);
        t
    }

    /// So many terms will probably be needed.
    pub(crate) fn reserve(&mut self, terms: usize) {
        self.nodes.reserve(terms);
        self.ones.reserve(terms);
        self.known.grow(terms, &self.nodes);
    }

    pub(crate) fn work(&self) -> u64 {
        self.work.get()
    }

    /// Something else took as long as `n` terms.
    pub(crate) fn works(&self, n: usize) {
        self.work.set(self.work.get() + n as u64);
    }

    pub(crate) fn has_at_most(&mut self, work: u64) {
        self.most_work = work;
    }

    /// It was too much. From then on whoever could take long says that nothing is known, which is never wrong.
    pub(crate) fn is_tired(&self) -> bool {
        self.work.get() > self.most_work
    }

    pub(crate) fn node(&self, t: T) -> Node {
        self.work.set(self.work.get() + 1);
        self.nodes[t.0 as usize]
    }

    pub(crate) fn ones(&self, t: T) -> u64 {
        self.ones[t.0 as usize]
    }

    /// The values without a definition that `t` is made of, as far as it does not take long to see them.
    pub(crate) fn leaves(&self, t: T) -> Vec<T> {
        let (mut all, mut stack) = (Vec::new(), vec![t]);
        for _ in 0..MOST_LEAVES {
            let Some(t) = stack.pop() else { break };
            match self.node(t) {
                Node::Leaf(_) => all.push(t),
                Node::Op(_, args) => stack.extend(args.into_iter().filter(|a| *a != NONE)),
                Node::Off(x, _) | Node::In(x, ..) => stack.push(x),
                Node::Plus(rest, x, _) => stack.extend([x, rest]),
                Node::Const(_) | Node::Load(..) | Node::Store(..) => {}
            }
        }
        all.sort_unstable();
        all.dedup();
        all
    }

    fn put(&mut self, node: Node) -> T {
        match self.known.find(&node, &self.nodes) {
            Ok(t) => t,
            Err(place) => {
                let next = T(self.nodes.len() as u32);
                let ones = self.bits(node);
                self.nodes.push(node);
                self.ones.push(ones);
                self.known.put(place, next);
                self.known.make_room(&self.nodes);
                next
            }
        }
    }

    /// The bits that may be 1.
    fn bits(&self, node: Node) -> u64 {
        match node {
            Node::Const(k) => k,
            Node::In(..) => 1,
            Node::Leaf(_) | Node::Store(..) => u64::MAX,
            Node::Off(base, k) => self.bits_of_sum(self.ones(base), k),
            Node::Plus(rest, t, by) => {
                let one = self.ones(t);
                let part = if by.is_power_of_two() {
                    one << by.trailing_zeros()
                } else {
                    // Below its lowest bit there is nothing, and above its highest one if it does not wrap.
                    let zeros = u64::MAX.checked_shl(one.trailing_zeros() + by.trailing_zeros()).unwrap_or(0);
                    one.checked_mul(by).map_or(u64::MAX, filled) & zeros
                };
                self.bits_of_sum(self.ones(rest), part)
            }
            Node::Load(_, _, n) => low(8 * u32::from(n)),
            Node::Op(op, [a, b, c]) => match op {
                Op::And => self.ones(a) & self.ones(b),
                Op::Or | Op::Xor => self.ones(a) | self.ones(b),
                Op::Choose => self.ones(b) | self.ones(c),
                Op::ShrU => match self.node(b) {
                    Node::Const(k) => self.ones(a) >> (k & 63),
                    _ => filled(self.ones(a)),
                },
                Op::Less | Op::Below | Op::Equal | Op::LessF | Op::LessOrEqualF | Op::Fits(_) => 1,
                Op::Zeros => 127,
                Op::Short => LOW32,
                _ => u64::MAX,
            },
        }
    }

    /// Those of a sum, by those of its parts.
    fn bits_of_sum(&self, a: u64, b: u64) -> u64 {
        if a & b == 0 {
            return a | b;
        }
        let zeros = u64::MAX << (a | b).trailing_zeros();
        a.checked_add(b).map_or(u64::MAX, filled) & zeros
    }

    pub(crate) fn constant(&mut self, k: u64) -> T {
        self.put(Node::Const(k))
    }

    pub(crate) fn is_constant(&self, t: T) -> Option<u64> {
        match self.node(t) {
            Node::Const(k) => Some(k),
            _ => None,
        }
    }

    /// A value that is like no other one.
    pub(crate) fn leaf(&mut self) -> T {
        self.leaves += 1;
        self.put(Node::Leaf(self.leaves))
    }

    pub(crate) fn op(&mut self, op: Op, args: [T; 3]) -> T {
        self.put(Node::Op(op, args))
    }

    /// `n` bytes from another address of the same memory.
    pub(crate) fn word_at(&mut self, mem: T, at: T, n: u8) -> T {
        self.put(Node::Load(mem, at, n))
    }

    /// The operation on other operands.
    pub(crate) fn again(&mut self, op: Op, [a, b, c]: [T; 3]) -> T {
        match op {
            Op::Add => self.add(a, b),
            Op::Mul => self.mul(a, b),
            Op::And => self.and(a, b),
            Op::Or => self.or(a, b),
            Op::Xor => self.xor(a, b),
            Op::Shl => self.shl(a, b),
            Op::ShrU => self.shr_u(a, b),
            Op::ShrS => self.shr_s(a, b),
            Op::Rotate => self.rotate(a, b),
            Op::Signed(n) => self.signed(a, n.into()),
            Op::HighS | Op::HighU => self.high(a, b, op == Op::HighS),
            Op::Div => self.div(a, b),
            Op::Zeros | Op::ZerosOr => self.zeros(a, op == Op::ZerosOr),
            Op::Less | Op::Below => self.less(a, b, op == Op::Less),
            Op::Equal | Op::LessF | Op::LessOrEqualF => self.asks_float(op, a, b),
            Op::Choose => self.choose(a, b, c),
            Op::Real(RealK(op)) => self.real(op, a, b),
            Op::One(OneK(op)) => self.one(op, a),
            Op::FromInt => self.float_of(a),
            Op::ToInt => self.int_of(a),
            Op::Short => self.short(a),
            Op::Long => self.long(a),
            Op::Pair => self.pair(a, b),
            Op::Word(k) => self.word(a, k),
            Op::Fits(WholeK(op)) => self.fits(op, a, b),
            Op::DivWide | Op::Lanes(..) => self.op(op, [a, b, c]),
        }
    }

    // -----------------------------------------------------------------------------------
    // Sums

    /// `t` without its constant, and that.
    pub(crate) fn split(&self, t: T) -> (T, u64) {
        match self.node(t) {
            Node::Const(k) => (ZERO, k),
            Node::Off(base, k) => (base, k),
            _ => (t, 0),
        }
    }

    /// Adds `t * by`. `false`: there are too many parts.
    #[must_use]
    fn count_in(&self, s: &mut Sum, t: T, by: u64) -> bool {
        let (mut t, k) = self.split(t);
        s.k = s.k.wrapping_add(k.wrapping_mul(by));
        while let Node::Plus(rest, x, f) = self.node(t) {
            if !s.add(x, f.wrapping_mul(by)) {
                return false;
            }
            t = rest;
        }
        t == ZERO || s.add(t, by)
    }

    pub(crate) fn sum_of(&self, t: T) -> Sum {
        let mut s = Sum::of(0);
        if !self.count_in(&mut s, t, 1) {
            // As one part it is right, too.
            s = Sum::of(0);
            _ = s.add(t, 1);
        }
        s
    }

    /// `t + k`
    pub(crate) fn plus(&mut self, t: T, k: u64) -> T {
        let (base, old) = self.split(t);
        match old.wrapping_add(k) {
            k if base == ZERO => self.constant(k),
            0 => base,
            k => self.put(Node::Off(base, k)),
        }
    }

    /// The term of a sum, as it is.
    fn plain(&mut self, s: &Sum) -> T {
        let mut t = ZERO;
        for (x, by) in s.parts() {
            t = match (t, *by) {
                (ZERO, 1) => *x,
                (ZERO, by) => self.put(Node::Plus(ZERO, *x, by)),
                (rest, by) => {
                    let rest = self.whole(rest);
                    self.put(Node::Plus(rest, *x, by))
                }
            };
        }
        self.plus(t, s.k)
    }

    /// As the rest of a sum.
    fn whole(&mut self, t: T) -> T {
        match self.node(t) {
            Node::Plus(..) => t,
            _ => self.put(Node::Plus(ZERO, t, 1)),
        }
    }

    /// The term of a sum.
    fn make(&mut self, mut s: Sum) -> T {
        // Each of them takes away or moves a part. They stop, as none brings back what another one took.
        for _ in 0..PARTS {
            if !(self.parts_of_a_word(&mut s) || self.quotient_with_sign(&mut s)) {
                break;
            }
        }
        self.plain(&s)
    }

    /// `(x >> k) * 2^k` is `x` without its lowest `k` bits.
    fn parts_of_a_word(&mut self, s: &mut Sum) -> bool {
        let found = s.parts().iter().find_map(|&(t, by)| match self.node(t) {
            Node::Op(Op::ShrU | Op::ShrS, [x, k, _]) if by & 1 == 0 => {
                self.is_constant(k).filter(|k| by.trailing_zeros() >= *k as u32).map(|k| (t, by, x, k))
            }
            _ => None,
        });
        let Some((t, by, x, k)) = found.or_else(|| self.lower_part(s)) else { return false };
        let lowest = self.and_const(x, low(k as u32));
        let mut new = *s;
        // Of the factor the sign can be kept: what is left out are multiples of 2^64.
        let factor = (by as i64 >> k) as u64;
        if !(new.add(t, by.wrapping_neg()) && self.count_in(&mut new, x, factor) && self.count_in(&mut new, lowest, factor.wrapping_neg()))
        {
            return false;
        }
        *s = new;
        rule!(true)
    }

    /// The same if `x` is shifted itself: `(y >> i + k) * 2^k`, where `y >> i` is in the sum, too.
    fn lower_part(&self, s: &Sum) -> Option<(T, u64, T, u64)> {
        let shifted = |me: &Terms, t: T| match me.node(t) {
            Node::Op(Op::ShrU, [y, k, _]) => Some((y, me.is_constant(k)?)),
            _ => None,
        };
        s.parts().iter().find_map(|&(t, by)| {
            let (y, far) = shifted(self, t)?;
            let near = |(x, _): &(T, u64)| {
                let (z, i) = shifted(self, *x)?;
                (z == y && i < far && u64::from(by.trailing_zeros()) >= far - i).then(|| rule!((t, by, *x, far - i)))
            };
            s.parts().iter().find_map(near)
        })
    }

    /// `q + (q >> 63)` is `n / d`, where `q` is `n / d` rounded down, but 1 less for a negative one (`docs/internals/validate.md`).
    fn quotient_with_sign(&mut self, s: &mut Sum) -> bool {
        for at in 0..s.n {
            // The sign is 1 less the question whether it is none.
            let (t, by) = s.parts[at];
            let Node::In(q, 0, HALF) = self.node(t) else { continue };
            let Some((n, m, p)) = self.product(q) else { continue };
            let Some(d) = divisor(m, p) else { continue };
            // As in [`Terms::div`], the quotient by the opposite.
            let negative = d < 0 && d != i64::MIN;
            let d = self.constant(if negative { d.wrapping_neg() } else { d } as u64);
            let c = by.wrapping_neg();
            let mut new = *s;
            new.k = new.k.wrapping_sub(c);
            if !(new.add(t, c) && self.count_in(&mut new, q, by)) || new.n >= s.n {
                continue;
            }
            let quotient = self.op(Op::Div, [n, d, ZERO]);
            if new.add(quotient, if negative { by } else { c }) {
                *s = new;
                return rule!(true);
            }
        }
        false
    }

    /// `n`, `m` and `p`, if `q` is computed as `n * m / 2^p` rounded down, with a sign: the upper half of a product, or that and `n` or `-n`, and
    /// a shift.
    fn product(&mut self, q: T) -> Option<(T, i128, u32)> {
        let (q, shift) = match self.node(q) {
            Node::Op(Op::ShrS, [q, k, _]) => (q, self.is_constant(k)? as u32),
            _ => (q, 0),
        };
        let mut rest = self.sum_of(q);
        let (t, n, m) = rest.parts().iter().find_map(|&(t, by)| match self.node(t) {
            Node::Op(Op::HighS, [n, m, _]) if by == 1 => self.is_constant(m).map(|m| (t, n, m)),
            _ => None,
        })?;
        if !rest.add(t, u64::MAX) {
            return None;
        }
        let m = i128::from(m as i64);
        let m = match self.plain(&rest) {
            ZERO => rule!(m),
            // The upper half has the sign that `m` gives it, and only if `n` has the other one the sum has 64 bits, whatever `n` is.
            more if more == n && m < 0 => rule!(m + (1 << 64)),
            more if more == self.scale(n, u64::MAX) && m > 0 => rule!(m - (1 << 64)),
            _ => return None,
        };
        Some((n, m, 64 + shift))
    }

    /// `q` as `n / d`, if it is a product that is that for all `n` from 0 to `most`.
    pub(crate) fn unsigned_quotient(&mut self, q: T, most: &dyn Fn(&Terms, T) -> u64) -> Option<T> {
        if let Node::Op(Op::ShrU, [product, k, _]) = self.node(q) {
            let k = self.is_constant(k)? as u32;
            // All of it is `m` times something.
            let s = self.sum_of(product);
            let size = |f: u64| (f as i64).unsigned_abs();
            let m = s.parts().iter().fold(size(s.k), |g, (_, f)| gcd(g, size(*f)));
            // In `m * (n - n / d * d)` it is the one of the quotient, whatever `n` is.
            let of_rest = s.parts().iter().find_map(|(q, f)| match self.node(*q) {
                Node::Op(Op::Div, [_, d, _]) => {
                    let d = size(self.is_constant(d)?);
                    size(*f).checked_div(d).filter(|m| m.checked_mul(d) == Some(size(*f)))
                }
                _ => None,
            });
            for m in [of_rest.filter(|o| *o != m), Some(m)].into_iter().flatten().filter(|m| *m > 1 && *m < HALF) {
                let Some((n, up_to)) = self.parted(&s, m, most) else { continue };
                // Then it is that as whole numbers, too.
                if up_to.checked_mul(m).is_some() {
                    // Some of its factors may belong to what is divided: those of 2, and a small one.
                    let powers = (0..=m.trailing_zeros()).map(|j| 1 << j);
                    let small = (3..SMALL_FACTOR).filter(|j| !j.is_power_of_two() && m % j == 0);
                    let found = powers.chain(small).find_map(|j| {
                        let n = self.scale(n, j);
                        self.for_most(n, (m / j).into(), k, up_to * j, most)
                    });
                    if found.is_some() {
                        return found;
                    }
                }
            }
            // One of a number without a sign is made with either shift.
            let by = self.constant(k.into());
            let signed = self.op(Op::ShrS, [product, by, ZERO]);
            let (n, m, p) = self.product(signed)?;
            let up_to = most(self, n);
            // It has no sign.
            return rule!(if up_to < HALF { self.for_most(n, u128::try_from(m).ok()?, p, up_to, most) } else { None });
        }
        let (n, m, p) = self.product(q)?;
        let up_to = most(self, n);
        if up_to < HALF {
            return rule!(self.for_most(n, u128::try_from(m).ok()?, p, up_to, most));
        }
        None
    }

    /// What `m` times is this sum, modulo 2^64, and the most that it is.
    fn parted(&mut self, s: &Sum, m: u64, most: &dyn Fn(&Terms, T) -> u64) -> Option<(T, u64)> {
        // An odd number has an inverse, and each step has twice as many bits of it.
        let inverse = (0..6).fold(m, |x, _| x.wrapping_mul(2u64.wrapping_sub(m.wrapping_mul(x))));
        let part = |f: u64| if m & 1 == 1 { f.wrapping_mul(inverse) } else { (f as i64 / m as i64) as u64 };
        if !s.parts().iter().map(|(_, f)| *f).chain([s.k]).all(|f| part(f).wrapping_mul(m) == f) {
            return None;
        }
        let mut n = Sum::of(part(s.k));
        if !s.parts().iter().all(|(t, f)| n.add(*t, part(*f))) {
            return None;
        }
        let n = self.plain(&n);
        let most = most(self, n);
        rule!(Some((n, most)))
    }

    /// `n / d` without a factor that both have, for an `n` without a sign.
    pub(crate) fn shortened(&mut self, n: T, d: u64, most: &dyn Fn(&Terms, T) -> u64) -> Option<T> {
        let s = self.sum_of(n);
        let g = s.parts().iter().fold(gcd((s.k as i64).unsigned_abs(), d), |g, (_, f)| gcd(g, (*f as i64).unsigned_abs()));
        if g <= 1 || d >= HALF {
            return None;
        }
        let (n, most) = self.parted(&s, g, most)?;
        // Without the factor it is `n` as whole numbers, too.
        if most.checked_mul(g)? >= HALF {
            return None;
        }
        if g == d {
            return rule!(Some(n));
        }
        let d = self.constant(d / g);
        rule!(Some(self.op(Op::Div, [n, d, ZERO])))
    }

    /// `n * m / 2^p` is `n / d` for `n` from 0 to `most` if `m * d` is `2^p + e` and `most * e < 2^p`: it is `n / d + n * e / (d * 2^p)`, and `n / d` is at
    /// least `1 / d` below the next whole number.
    fn for_most(&mut self, n: T, m: u128, p: u32, most: u64, facts: &dyn Fn(&Terms, T) -> u64) -> Option<T> {
        if m == 0 || p > 126 || most >= HALF {
            return None;
        }
        let most = u128::from(most);
        let d = (1u128 << p).div_ceil(m);
        let e = m.checked_mul(d)? - (1 << p);
        if most.checked_mul(e)? >= 1 << p || d < 2 || d > i64::MAX as u128 {
            return None;
        }
        if let Some(q) = self.shortened(n, d as u64, facts) {
            return rule!(Some(q));
        }
        let d = self.constant(d as u64);
        rule!(Some(self.op(Op::Div, [n, d, ZERO])))
    }

    /// `a + b * by`
    pub(crate) fn add_times(&mut self, a: T, b: T, by: u64) -> T {
        if let Some(k) = self.is_constant(b) {
            return rule!(self.plus(a, k.wrapping_mul(by)));
        }
        let mut s = Sum::of(0);
        if self.count_in(&mut s, a, 1) && self.count_in(&mut s, b, by) {
            return self.make(s);
        }
        // The constants stay outside.
        let ((a, j), (b, k)) = (self.split(a), self.split(b));
        let b = self.scale(b, by);
        let (a, b) = (a.min(b), a.max(b));
        let sum = self.op(Op::Add, [a, b, ZERO]);
        self.plus(sum, j.wrapping_add(k.wrapping_mul(by)))
    }

    pub(crate) fn add(&mut self, a: T, b: T) -> T {
        if let Some(t) = self.turned_by_some(a, b) {
            return t;
        }
        self.add_times(a, b, 1)
    }

    pub(crate) fn sub(&mut self, a: T, b: T) -> T {
        self.add_times(a, b, u64::MAX)
    }

    /// `a * by`
    pub(crate) fn scale(&mut self, a: T, by: u64) -> T {
        if by == 1 {
            return rule!(a);
        }
        self.add_times(ZERO, a, by)
    }

    // -----------------------------------------------------------------------------------
    // Products and bits

    pub(crate) fn mul(&mut self, a: T, b: T) -> T {
        if let Some(k) = self.is_constant(b) {
            return rule!(self.scale(a, k));
        }
        if let Some(k) = self.is_constant(a) {
            return rule!(self.scale(b, k));
        }
        // Constant factors stay outside.
        if let Node::Plus(ZERO, x, k) = self.node(a) {
            let rest = self.mul(x, b);
            return rule!(self.scale(rest, k));
        }
        if let Node::Plus(ZERO, x, k) = self.node(b) {
            let rest = self.mul(a, x);
            return rule!(self.scale(rest, k));
        }
        self.op(Op::Mul, [a.min(b), a.max(b), ZERO])
    }

    pub(crate) fn high(&mut self, a: T, b: T, signed: bool) -> T {
        let (a, b) = if self.is_constant(a).is_some() { (b, a) } else { (a, b) };
        if let (Some(x), Some(y)) = (self.is_constant(a), self.is_constant(b)) {
            let both = if signed { (i128::from(x as i64) * i128::from(y as i64)) as u128 } else { u128::from(x) * u128::from(y) };
            return rule!(self.constant((both >> 64) as u64));
        }
        if b == ZERO || b == ONE && !signed {
            return rule!(ZERO);
        }
        let (a, b) = if self.is_constant(b).is_some() { (a, b) } else { (a.min(b), a.max(b)) };
        self.op(if signed { Op::HighS } else { Op::HighU }, [a, b, ZERO])
    }

    /// The value with the same lowest `n` bits, before others were cut off.
    fn lowest(&self, mut t: T, n: u32) -> T {
        loop {
            t = match self.node(t) {
                Node::Op(Op::And, [x, m, _]) if self.is_constant(m).is_some_and(|m| m & low(n) == low(n)) => rule!(x),
                Node::Op(Op::Signed(w), [x, _, _]) if u32::from(w) >= n => rule!(x),
                _ => return t,
            }
        }
    }

    /// `x & mask`
    pub(crate) fn and_const(&mut self, x: T, mask: u64) -> T {
        let ones = self.ones(x);
        if let Some(k) = self.is_constant(x) {
            return rule!(self.constant(k & mask));
        }
        if ones & mask == 0 {
            return rule!(ZERO);
        }
        if ones & !mask == 0 {
            return rule!(x);
        }
        // The highest bits: what is left without the others.
        if mask.leading_ones() + mask.trailing_zeros() == 64 {
            let rest = self.and_const(x, !mask);
            return rule!(self.sub(x, rest));
        }
        let mask = mask & ones;
        if (mask & mask.wrapping_add(1)) == 0 {
            let y = self.lowest(x, mask.trailing_ones());
            if y != x {
                return rule!(self.and_const(y, mask));
            }
            if let Some(t) = self.rest_of_biased(x, mask) {
                return t;
            }
        }
        match self.node(x) {
            Node::Op(Op::And, [y, m, _]) => {
                if let Some(m) = self.is_constant(m) {
                    return rule!(self.and_const(y, m & mask));
                }
            }
            Node::Plus(ZERO, y, by) if by.is_power_of_two() => {
                let k = by.trailing_zeros();
                let y = self.and_const(y, mask >> k);
                return rule!(self.scale(y, by));
            }
            Node::Plus(..) | Node::Off(..) => {
                if let Some((a, b)) = self.disjoint(x) {
                    let (a, b) = (self.and_const(a, mask), self.and_const(b, mask));
                    return rule!(self.add(a, b));
                }
            }
            _ => {}
        }
        let mask = self.constant(mask);
        self.op(Op::And, [x, mask, ZERO])
    }

    /// Two parts of a sum that have no bit in common, so that nothing is carried.
    fn disjoint(&mut self, t: T) -> Option<(T, T)> {
        let (a, b) = match self.node(t) {
            Node::Off(base, k) => (base, self.constant(k)),
            Node::Plus(rest, x, by) if rest != ZERO => {
                // As a term of its own.
                let rest = match self.node(rest) {
                    Node::Plus(ZERO, y, 1) => y,
                    _ => rest,
                };
                let last = if by == 1 { x } else { self.put(Node::Plus(ZERO, x, by)) };
                (rest, last)
            }
            _ => return None,
        };
        if self.ones(a) & self.ones(b) == 0 {
            return rule!(Some((a, b)));
        }
        None
    }

    /// `x` as `n + (2^k - 1) * (n < 0)`: gives `n`. This is what is shifted for a quotient by `2^k` that is rounded towards 0.
    fn biased(&mut self, x: T, k: u32) -> Option<T> {
        let more = low(k);
        if k == 0 || k > 62 {
            return None;
        }
        let s = self.sum_of(x);
        for (t, by) in s.parts() {
            let Node::In(_, _, HALF) = self.node(*t) else { continue };
            // The question is `n >= 0`, or for another half of the numbers it is `n < 0`.
            let (sign, holds) = if *by == more.wrapping_neg() {
                (more, true)
            } else if *by == more {
                (0, false)
            } else {
                continue;
            };
            let mut n = s;
            n.k = n.k.wrapping_sub(sign);
            if !n.add(*t, by.wrapping_neg()) {
                continue;
            }
            let n = self.plain(&n);
            let not_negative = self.inside(n, 0, HALF);
            let one = if holds { *t } else { self.sub(ONE, *t) };
            if not_negative == one {
                return rule!(Some(n));
            }
        }
        None
    }

    /// `x & (2^k - 1)` for such an `x`: what is over the quotient.
    fn rest_of_biased(&mut self, x: T, mask: u64) -> Option<T> {
        let k = mask.trailing_ones();
        let n = self.biased(x, k)?;
        let d = self.constant(1 << k);
        let q = self.op(Op::Div, [n, d, ZERO]);
        rule!(Some(self.add_times(x, q, (1u64 << k).wrapping_neg())))
    }

    pub(crate) fn and(&mut self, a: T, b: T) -> T {
        if let Some(k) = self.is_constant(b) {
            return rule!(self.and_const(a, k));
        }
        if let Some(k) = self.is_constant(a) {
            return rule!(self.and_const(b, k));
        }
        if a == b {
            return rule!(a);
        }
        if self.ones(a) & self.ones(b) == 0 {
            return rule!(ZERO);
        }
        self.op(Op::And, [a.min(b), a.max(b), ZERO])
    }

    fn or_xor(&mut self, op: Op, a: T, b: T) -> T {
        let (a, b) = if self.is_constant(a).is_some() { (b, a) } else { (a, b) };
        if self.ones(a) & self.ones(b) == 0 {
            return rule!(self.add(a, b));
        }
        match (op, self.is_constant(b)) {
            (Op::Or, Some(u64::MAX)) => return rule!(self.constant(u64::MAX)),
            // `!x` is `-1 - x`
            (Op::Xor, Some(u64::MAX)) => {
                let k = self.constant(u64::MAX);
                return rule!(self.sub(k, a));
            }
            (_, Some(k)) => {
                if let Some(x) = self.is_constant(a) {
                    return rule!(self.constant(if op == Op::Or { x | k } else { x ^ k }));
                }
                // Of what is 1 or 0 the opposite.
                if op == Op::Xor && k == 1 && self.ones(a) == 1 {
                    return rule!(self.sub(b, a));
                }
            }
            _ => {}
        }
        if a == b {
            return rule!(if op == Op::Or { a } else { ZERO });
        }
        if op == Op::Or {
            if let Some(t) = self.turned_by_some(a, b).or_else(|| self.turned(a, b)) {
                return t;
            }
        }
        self.op(op, [a.min(b), a.max(b), ZERO])
    }

    pub(crate) fn or(&mut self, a: T, b: T) -> T {
        self.or_xor(Op::Or, a, b)
    }

    pub(crate) fn xor(&mut self, a: T, b: T) -> T {
        self.or_xor(Op::Xor, a, b)
    }

    fn has_parts(&self, x: T) -> bool {
        let sum = self.sum_of(x);
        sum.parts().len() + usize::from(sum.k != 0) > 1
    }

    /// How far to shift: only the number modulo 64 counts.
    fn count(&mut self, by: T) -> T {
        if let Some(k) = self.is_constant(by) {
            return rule!(self.constant(k & 63));
        }
        let by = self.lowest(by, 6);
        let parts = self.sum_of(by);
        let mut s = Sum::of(parts.k);
        for (t, f) in parts.parts() {
            let t = self.lowest(*t, 6);
            if !self.count_in(&mut s, t, *f) {
                return by;
            }
        }
        let mut short = Sum::of(s.k & 63);
        for (t, f) in s.parts() {
            if !short.add(*t, f & 63) {
                return by;
            }
        }
        rule!(self.plain(&short))
    }

    /// A shift to the left and one to the right that together are a rotation, by a constant that is not 0.
    fn turned_by_some(&mut self, a: T, b: T) -> Option<T> {
        for (down, up) in [(a, b), (b, a)] {
            if let Node::Op(Op::ShrU, [x, k, _]) = self.node(down) {
                if let Some(k) = self.is_constant(k).filter(|k| (1..64).contains(k) && self.has_parts(x)) {
                    if self.scale(x, 1 << (64 - k)) == up {
                        let by = self.constant(64 - k);
                        return rule!(Some(self.rotate(x, by)));
                    }
                }
            }
        }
        None
    }

    /// The same by any number. By 0 both are all of `x`, so that this holds for what is 1 in one of them, and not for their sum.
    fn turned(&mut self, a: T, b: T) -> Option<T> {
        let (x, up, y, down) = match (self.node(a), self.node(b)) {
            (Node::Op(Op::Shl, [x, up, _]), Node::Op(Op::ShrU, [y, down, _]))
            | (Node::Op(Op::ShrU, [y, down, _]), Node::Op(Op::Shl, [x, up, _])) => (x, up, y, down),
            _ => return None,
        };
        if x != y {
            return None;
        }
        let sum = self.add(up, down);
        (self.count(sum) == ZERO).then(|| rule!(self.rotate(x, up)))
    }

    pub(crate) fn shl(&mut self, a: T, by: T) -> T {
        let by = self.count(by);
        match self.is_constant(by) {
            Some(k) => rule!(self.scale(a, 1 << (k & 63))),
            None if a == ZERO => rule!(ZERO),
            None => self.op(Op::Shl, [a, by, ZERO]),
        }
    }

    pub(crate) fn shr_u(&mut self, a: T, by: T) -> T {
        let by = self.count(by);
        let Some(k) = self.is_constant(by) else {
            return rule!(if a == ZERO { ZERO } else { self.op(Op::ShrU, [a, by, ZERO]) });
        };
        self.shr_const(a, (k & 63) as u32)
    }

    /// `a >> k` without a sign.
    pub(crate) fn shr_const(&mut self, a: T, k: u32) -> T {
        if k == 0 {
            return rule!(a);
        }
        if let Some(x) = self.is_constant(a) {
            return rule!(self.constant(x >> k));
        }
        if self.ones(a) >> k == 0 {
            return rule!(ZERO);
        }
        if k == 63 {
            let not = self.inside(a, 0, HALF);
            return rule!(self.sub(ONE, not));
        }
        match self.node(a) {
            Node::Op(Op::ShrU, [x, j, _]) => {
                if let Some(j) = self.is_constant(j) {
                    return rule!(if j as u32 + k < 64 { self.shr_const(x, j as u32 + k) } else { ZERO });
                }
            }
            Node::Op(Op::And, [x, m, _]) => {
                if let Some(m) = self.is_constant(m) {
                    let x = self.shr_const(x, k);
                    return rule!(self.and_const(x, m >> k));
                }
            }
            Node::Plus(ZERO, x, by) if by.is_power_of_two() => {
                let j = by.trailing_zeros();
                let x = self.and_const(x, low(64 - j));
                return rule!(if j >= k { self.scale(x, 1 << (j - k)) } else { self.shr_const(x, k - j) });
            }
            Node::Plus(ZERO, x, u64::MAX) if self.ones(x) == 1 => return rule!(self.scale(x, u64::MAX >> k)),
            // -1 where `x` is 0: so the sign of a number becomes what is added to it before a quotient by a power of two.
            Node::Off(x, u64::MAX) if self.ones(x) == 1 => {
                let more = low(64 - k);
                let part = self.scale(x, more.wrapping_neg());
                return rule!(self.plus(part, more));
            }
            Node::Plus(..) | Node::Off(..) => {
                if let Some((a, b)) = self.disjoint(a) {
                    let (a, b) = (self.shr_const(a, k), self.shr_const(b, k));
                    return rule!(self.add(a, b));
                }
            }
            _ => {}
        }
        let by = self.constant(k.into());
        self.op(Op::ShrU, [a, by, ZERO])
    }

    pub(crate) fn shr_s(&mut self, a: T, by: T) -> T {
        if self.ones(a) & HALF == 0 {
            return rule!(self.shr_u(a, by));
        }
        let by = self.count(by);
        let Some(k) = self.is_constant(by) else { return self.op(Op::ShrS, [a, by, ZERO]) };
        let k = (k & 63) as u32;
        if k == 0 {
            return rule!(a);
        }
        if let Some(x) = self.is_constant(a) {
            return rule!(self.constant((x as i64 >> k) as u64));
        }
        if k == 63 {
            // -1 for a negative number, else 0.
            let not = self.inside(a, 0, HALF);
            return rule!(self.plus(not, u64::MAX));
        }
        match self.node(a) {
            Node::Op(Op::ShrS, [x, j, _]) => {
                if let Some(j) = self.is_constant(j) {
                    let by = self.constant((j + u64::from(k)).min(63));
                    return rule!(self.shr_s(x, by));
                }
            }
            Node::Plus(ZERO, x, by) if by.is_power_of_two() && by.trailing_zeros() <= k => {
                let j = by.trailing_zeros();
                let x = self.signed(x, 64 - j);
                let by = self.constant((k - j).into());
                return rule!(self.shr_s(x, by));
            }
            _ => {}
        }
        if let Some(n) = self.biased(a, k) {
            let d = self.constant(1 << k);
            return rule!(self.op(Op::Div, [n, d, ZERO]));
        }
        let by = self.constant(k.into());
        self.op(Op::ShrS, [a, by, ZERO])
    }

    /// The lowest `n` bits of `x` as a number with a sign.
    pub(crate) fn signed(&mut self, x: T, n: u32) -> T {
        if n >= 64 {
            return rule!(x);
        }
        if let Some(k) = self.is_constant(x) {
            return rule!(self.constant(((k << (64 - n)) as i64 >> (64 - n)) as u64));
        }
        if self.ones(x) >> (n - 1) == 0 {
            return rule!(x);
        }
        let y = self.lowest(x, n);
        match self.node(y) {
            Node::Op(Op::Signed(w), _) if u32::from(w) <= n => rule!(y),
            _ => self.op(Op::Signed(n as u8), [y, ZERO, ZERO]),
        }
    }

    pub(crate) fn rotate(&mut self, a: T, by: T) -> T {
        let by = self.count(by);
        match self.is_constant(by).map(|k| k & 63) {
            Some(0) => a,
            // The parts of a sum lose bits when they are shifted, each on its own.
            Some(k) if self.has_parts(a) => {
                let k = self.constant(k);
                self.op(Op::Rotate, [a, k, ZERO])
            }
            Some(k) => {
                let (up, down) = (self.scale(a, 1 << k), self.shr_const(a, 64 - k as u32));
                rule!(self.add(up, down))
            }
            None => self.op(Op::Rotate, [a, by, ZERO]),
        }
    }

    pub(crate) fn rotate32(&mut self, a: T, by: T) -> T {
        let a = self.and_const(a, LOW32);
        match self.is_constant(by).map(|k| k & 31) {
            Some(0) => a,
            Some(k) => {
                let up = self.scale(a, 1 << k);
                let (up, down) = (self.and_const(up, LOW32), self.shr_const(a, 32 - k as u32));
                rule!(self.add(up, down))
            }
            // The low half of a number that is there twice.
            None => {
                let twice = self.scale(a, 1 + (1 << 32));
                let turned = self.rotate(twice, by);
                rule!(self.and_const(turned, LOW32))
            }
        }
    }

    pub(crate) fn div(&mut self, a: T, b: T) -> T {
        match (self.is_constant(a), self.is_constant(b)) {
            (_, Some(1)) => return rule!(a),
            (_, Some(u64::MAX)) => return rule!(self.scale(a, u64::MAX)),
            (Some(x), Some(y)) if y != 0 => return rule!(self.constant((x as i64).wrapping_div(y as i64) as u64)),
            // `n / -d` is `-(n / d)`, as both are cut off towards 0.
            (_, Some(d)) if d > HALF => {
                let d = self.constant(d.wrapping_neg());
                let q = self.op(Op::Div, [a, d, ZERO]);
                return rule!(self.scale(q, u64::MAX));
            }
            _ => {}
        }
        self.op(Op::Div, [a, b, ZERO])
    }

    pub(crate) fn rem(&mut self, a: T, b: T) -> T {
        let q = self.div(a, b);
        let whole = self.mul(q, b);
        self.sub(a, whole)
    }

    pub(crate) fn zeros(&mut self, a: T, any: bool) -> T {
        match self.is_constant(a) {
            Some(k) => rule!(self.constant(k.trailing_zeros().into())),
            None => self.op(if any { Op::ZerosOr } else { Op::Zeros }, [a, ZERO, ZERO]),
        }
    }

    // -----------------------------------------------------------------------------------
    // Questions

    /// The opposite of what is 1 or 0.
    pub(crate) fn not(&mut self, t: T) -> T {
        self.sub(ONE, t)
    }

    /// Whether `x - lo`, without a sign, is below `len`. `len` 0 stands for no number.
    pub(crate) fn inside(&mut self, x: T, lo: u64, len: u64) -> T {
        if len == 0 {
            return rule!(ZERO);
        }
        if let Some(k) = self.is_constant(x) {
            return rule!(if k.wrapping_sub(lo) < len { ONE } else { ZERO });
        }
        let (mut x, k) = self.split(x);
        let mut lo = lo.wrapping_sub(k);
        // Of `x` and `-x` the one whose first part is not negative.
        let (mut at, mut first) = (x, 1);
        while let Node::Plus(rest, _, by) = self.node(at) {
            (at, first) = (rest, if rest == ZERO { by } else { 1 });
        }
        if first > HALF {
            x = self.scale(x, u64::MAX);
            lo = 1u64.wrapping_sub(lo).wrapping_sub(len);
        }
        // The rest of a division by a power of two is 0 where its lowest bits are.
        if (lo, len) == (0, 1) {
            if let Some(low) = self.rest_by_a_power(x) {
                return rule!(self.inside(low, 0, 1));
            }
        }
        let end = lo.wrapping_add(len);
        if end < lo {
            let not = self.within(x, end, lo - end);
            return rule!(self.sub(ONE, not));
        }
        self.within(x, lo, len)
    }

    /// The same, where the numbers do not go around the end.
    fn within(&mut self, x: T, lo: u64, len: u64) -> T {
        let most = self.ones(x);
        if lo > most {
            return rule!(ZERO);
        }
        if lo == 0 && len > most {
            return rule!(ONE);
        }
        if most == 1 {
            return rule!(if lo == 1 { x } else { self.sub(ONE, x) });
        }
        self.put(Node::In(x, lo, len))
    }

    /// `x & (2^k - 1)`, if `t` is `x - 2^k * (x / 2^k)`.
    fn rest_by_a_power(&mut self, t: T) -> Option<T> {
        let s = self.sum_of(t);
        for (q, by) in s.parts() {
            let Node::Op(Op::Div, [n, d, _]) = self.node(*q) else { continue };
            let Some(d) = self.is_constant(d) else { continue };
            let size = (d as i64).unsigned_abs();
            if !size.is_power_of_two() || d.wrapping_neg() != *by && d != *by {
                continue;
            }
            let rest = self.add_times(n, *q, d.wrapping_neg());
            let negative = self.scale(rest, u64::MAX);
            if rest == t || negative == t {
                return rule!(Some(self.and_const(n, size - 1)));
            }
        }
        None
    }

    pub(crate) fn same(&mut self, a: T, b: T) -> T {
        let d = self.sub(a, b);
        self.inside(d, 0, 1)
    }

    /// `a < b`, with a sign or without.
    pub(crate) fn less(&mut self, a: T, b: T, signed: bool) -> T {
        if a == b {
            return rule!(ZERO);
        }
        let start = if signed { HALF } else { 0 };
        if let Some(k) = self.is_constant(b) {
            return rule!(self.inside(a, start, k.wrapping_sub(start)));
        }
        if let Some(k) = self.is_constant(a) {
            // All above `k`: up to the last one before the start.
            return rule!(self.inside(b, k.wrapping_add(1), start.wrapping_sub(1).wrapping_sub(k)));
        }
        let ((x, j), (y, k)) = (self.split(a), self.split(b));
        if x == y && signed {
            // `b + d < b`: for a `d` above 0 where it wraps, and for one below where it does not.
            let d = j.wrapping_sub(k);
            return rule!(self.inside(b, HALF.wrapping_sub(d), d));
        }
        // Neither has a sign.
        let signed = signed && (self.ones(a) | self.ones(b)) & HALF != 0;
        self.op(if signed { Op::Less } else { Op::Below }, [a, b, ZERO])
    }

    /// Whether `a op b` is a number of 64 bits with a sign.
    pub(crate) fn fits(&mut self, op: Whole, a: T, b: T) -> T {
        let (a, b) = if op != Whole::Sub && self.is_constant(a).is_some() { (b, a) } else { (a, b) };
        if let Some(k) = self.is_constant(b) {
            let k = i128::from(k as i64);
            let (least, most) = (i128::from(i64::MIN), i128::from(i64::MAX));
            // The least and the most that `a` may be.
            let (lo, hi) = match op {
                Whole::Add => rule!((least - k, most - k)),
                Whole::Sub => rule!((least + k, most + k)),
                _ if k == 0 => return rule!(ONE),
                _ if k > 0 => rule!((least.div_euclid(k) + i128::from(least % k != 0), most / k)),
                _ => rule!((most / k, least / k)),
            };
            let (lo, hi) = (lo.max(least), hi.min(most));
            if (lo, hi) == (least, most) {
                return rule!(ONE);
            }
            return rule!(self.inside(a, lo as i64 as u64, (hi - lo + 1) as u64));
        }
        let (a, b) = if op == Whole::Sub { (a, b) } else { (a.min(b), a.max(b)) };
        self.op(Op::Fits(WholeK(op)), [a, b, ZERO])
    }

    pub(crate) fn choose(&mut self, c: T, a: T, b: T) -> T {
        match self.is_constant(c) {
            Some(0) => return rule!(b),
            Some(_) => return rule!(a),
            None if a == b => return rule!(a),
            None => {}
        }
        // The question and not its opposite.
        if let Node::Off(rest, 1) = self.node(c) {
            if let Node::Plus(ZERO, q, u64::MAX) = self.node(rest) {
                return rule!(self.choose(q, b, a));
            }
        }
        if let (Some(x), Some(y)) = (self.is_constant(a), self.is_constant(b)) {
            let k = self.scale(c, x.wrapping_sub(y));
            return rule!(self.plus(k, y));
        }
        // 64 for 0, and else how many zeros are below the lowest 1.
        for (n, other, for_0) in [(a, b, false), (b, a, true)] {
            if let (Node::Op(Op::ZerosOr, [x, ..]), Some(64)) = (self.node(n), self.is_constant(other)) {
                let zero = self.inside(x, 0, 1);
                if !for_0 && self.not(zero) == c || for_0 && zero == c {
                    return rule!(self.zeros(x, false));
                }
            }
        }
        // What both have in common is no part of the choice.
        let (x, y) = (self.sum_of(a), self.sum_of(b));
        let mut common = Sum::of(if x.k == y.k { x.k } else { 0 });
        for (t, by) in x.parts() {
            if y.factor(*t) == *by && !common.add(*t, *by) {
                return self.op(Op::Choose, [c, a, b]);
            }
        }
        if common.n == 0 && common.k == 0 {
            return self.op(Op::Choose, [c, a, b]);
        }
        let common = self.plain(&common);
        let (a, b) = (self.sub(a, common), self.sub(b, common));
        let part = self.choose(c, a, b);
        rule!(self.add(part, common))
    }

    /// A question about floats. `x <= y` for the same two is `x == x`.
    pub(crate) fn asks_float(&mut self, op: Op, a: T, b: T) -> T {
        let real = |t: T, me: &Terms| me.is_constant(t).map(f64::from_bits);
        if let (Some(x), Some(y)) = (real(a, self), real(b, self)) {
            let holds = match op {
                Op::Equal => rule!(x == y),
                Op::LessF => rule!(x < y),
                _ => rule!(x <= y),
            };
            return rule!(if holds { ONE } else { ZERO });
        }
        if [a, b].iter().any(|t| real(*t, self).is_some_and(f64::is_nan)) {
            return rule!(ZERO);
        }
        match op {
            Op::LessF if a == b => rule!(ZERO),
            Op::Equal | Op::LessOrEqualF if a == b && self.number(a, 8) => rule!(ONE),
            Op::LessOrEqualF if a == b => rule!(self.op(Op::Equal, [a, b, ZERO])),
            Op::Equal => rule!(self.op(op, [a.min(b), a.max(b), ZERO])),
            _ => self.op(op, [a, b, ZERO]),
        }
    }

    /// It is a number, from how it is computed.
    fn number(&self, t: T, fuel: u32) -> bool {
        match self.node(t) {
            Node::Const(k) => !f64::from_bits(k).is_nan(),
            Node::Op(Op::FromInt, _) => true,
            Node::Op(Op::One(OneK(op)), [a, ..]) => op != RealOne::Root && fuel > 0 && self.number(a, fuel - 1),
            Node::Op(Op::Long, [a, ..]) => match self.node(a) {
                Node::Const(k) => !f32::from_bits(k as u32).is_nan(),
                Node::Op(Op::Short, [a, ..]) => fuel > 0 && self.number(a, fuel - 1),
                _ => false,
            },
            _ => false,
        }
    }

    // -----------------------------------------------------------------------------------
    // Floats

    fn float(&mut self, bits: u64) -> T {
        self.constant(if f64::from_bits(bits).is_nan() { NAN } else { bits })
    }

    fn negated(&self, t: T) -> Option<T> {
        match self.node(t) {
            Node::Op(Op::One(OneK(RealOne::Neg)), [a, ..]) => Some(a),
            _ => None,
        }
    }

    pub(crate) fn real(&mut self, op: Real, a: T, b: T) -> T {
        if let (Some(x), Some(y)) = (self.is_constant(a), self.is_constant(b)) {
            return rule!(self.float(crate::meaning::double(op, x, y)));
        }
        let commutes = !matches!(op, Real::Sub | Real::Div);
        let (a, b) = if commutes && (self.is_constant(a).is_some() || self.is_constant(b).is_none() && a > b) { (b, a) } else { (a, b) };
        let known = self.is_constant(b).map(f64::from_bits);
        match (op, known) {
            // With a sign it is the sum.
            (Real::Sub, _) => {
                let b = self.one(RealOne::Neg, b);
                return rule!(self.real(Real::Add, a, b));
            }
            (Real::Add, Some(k)) if k.to_bits() == HALF => return rule!(a),
            (Real::Mul | Real::Div, Some(1.0)) => return rule!(a),
            (Real::Mul, Some(2.0)) => return rule!(self.real(Real::Add, a, a)),
            // Of a power of two whose reciprocal is one as well.
            (Real::Div, Some(k)) if k.to_bits() << 12 == 0 && k.is_normal() && (1.0 / k).is_normal() => {
                let k = self.constant((1.0 / k).to_bits());
                return rule!(self.real(Real::Mul, a, k));
            }
            (Real::Min | Real::Max, _) if a == b => return rule!(a),
            // With a constant that is a number and no zero one comparison decides.
            (Real::Min, Some(k)) if k != 0.0 && !k.is_nan() => {
                let c = self.asks_float(Op::LessF, b, a);
                return rule!(self.choose(c, b, a));
            }
            (Real::Max, Some(k)) if k != 0.0 && !k.is_nan() => {
                let c = self.asks_float(Op::LessF, a, b);
                return rule!(self.choose(c, b, a));
            }
            _ => {}
        }
        // The sign of a product or a quotient is made of those of its parts.
        if matches!(op, Real::Mul | Real::Div) {
            let ((x, less), (y, too)) = (self.positive(a), self.positive(b));
            if less || too {
                let whole = self.real(op, x, y);
                return rule!(if less == too { whole } else { self.one(RealOne::Neg, whole) });
            }
        }
        self.op(Op::Real(RealK(op)), [a, b, ZERO])
    }

    /// `t` without its sign, if it is a negative one, and whether it is.
    fn positive(&mut self, t: T) -> (T, bool) {
        if let Some(x) = self.negated(t) {
            return rule!((x, true));
        }
        match self.is_constant(t) {
            Some(k) if k & HALF != 0 && !f64::from_bits(k).is_nan() => (self.constant(k ^ HALF), true),
            _ => (t, false),
        }
    }

    pub(crate) fn one(&mut self, op: RealOne, a: T) -> T {
        if let Some(x) = self.is_constant(a) {
            return match op {
                // Only the sign is another one: vectors of integers are written in this way, too.
                RealOne::Neg => rule!(self.constant(x ^ HALF)),
                RealOne::Abs => rule!(self.constant(x & !HALF)),
                _ => rule!(self.float(crate::meaning::double_one(op, x))),
            };
        }
        let rounds = |op: RealOne| matches!(op, RealOne::Down | RealOne::Up | RealOne::Cut | RealOne::Nearest);
        match (op, self.node(a)) {
            (RealOne::Neg, Node::Op(Op::One(OneK(RealOne::Neg)), [x, ..])) => rule!(x),
            (RealOne::Abs, Node::Op(Op::One(OneK(RealOne::Abs)), _)) => rule!(a),
            (RealOne::Abs, Node::Op(Op::One(OneK(RealOne::Neg)), [x, ..])) => rule!(self.one(op, x)),
            (_, Node::Op(Op::One(OneK(inner)), _)) if rounds(op) && rounds(inner) => rule!(a),
            (_, Node::Op(Op::FromInt, _)) if rounds(op) => rule!(a),
            (RealOne::Single, _) => {
                let s = self.short(a);
                rule!(self.long(s))
            }
            _ => self.op(Op::One(OneK(op)), [a, ZERO, ZERO]),
        }
    }

    /// The bits of the nearest `f32`.
    pub(crate) fn short(&mut self, a: T) -> T {
        match self.node(a) {
            Node::Const(k) => {
                let s = f64::from_bits(k) as f32;
                rule!(self.constant(if s.is_nan() { 0x7fc0_0000 } else { s.to_bits() }.into()))
            }
            Node::Op(Op::Long, [x, ..]) => rule!(x),
            // Of a choice it is the choice.
            Node::Op(Op::Choose, [asks, x, y]) if self.choices(a, CHOICES) => {
                let (x, y) = (self.short(x), self.short(y));
                rule!(self.choose(asks, x, y))
            }
            _ => self.op(Op::Short, [a, ZERO, ZERO]),
        }
    }

    /// The `f64` with the value of the `f32` in the lowest 32 bits.
    pub(crate) fn long(&mut self, a: T) -> T {
        let a = self.and_const(a, LOW32);
        match self.node(a) {
            Node::Op(Op::Short, [x, ..]) if self.single(x, 8) => rule!(x),
            Node::Const(k) => rule!(self.float(f64::from(f32::from_bits(k as u32)).to_bits())),
            Node::Op(Op::Choose, [asks, x, y]) if self.choices(a, CHOICES) => {
                let (x, y) = (self.long(x), self.long(y));
                rule!(self.choose(asks, x, y))
            }
            _ => self.op(Op::Long, [a, ZERO, ZERO]),
        }
    }

    /// No more choices than that are within each other. Each of them has two sides, which may be made of the same one.
    fn choices(&self, t: T, most: u32) -> bool {
        match self.node(t) {
            Node::Op(Op::Choose, [_, a, b]) => most > 0 && self.choices(a, most - 1) && self.choices(b, most - 1),
            _ => true,
        }
    }

    /// This leaf is a float with no more than 32 bits.
    pub(crate) fn has_single(&mut self, leaf: T) {
        debug_assert!(matches!(self.node(leaf), Node::Leaf(_)));
        self.singles.insert(leaf, ());
    }

    pub(crate) fn is_single(&self, t: T) -> bool {
        self.single(t, 8)
    }

    /// The value is one that has 32 bits.
    fn single(&self, t: T, fuel: u32) -> bool {
        match self.node(t) {
            Node::Op(Op::Long, _) => true,
            Node::Leaf(_) => self.singles.contains_key(&t),
            Node::Const(k) => {
                let x = f64::from_bits(k);
                x.is_nan() || f64::from(x as f32).to_bits() == k
            }
            Node::Op(Op::One(OneK(op)), [a, ..]) => op != RealOne::Root && fuel > 0 && self.single(a, fuel - 1),
            Node::Op(Op::Real(RealK(Real::Min | Real::Max)), [a, b, _]) | Node::Op(Op::Choose, [_, a, b]) => {
                fuel > 0 && self.single(a, fuel - 1) && self.single(b, fuel - 1)
            }
            _ => false,
        }
    }

    pub(crate) fn float_of(&mut self, a: T) -> T {
        match self.is_constant(a) {
            Some(k) => rule!(self.constant((k as i64 as f64).to_bits())),
            None => self.op(Op::FromInt, [a, ZERO, ZERO]),
        }
    }

    pub(crate) fn int_of(&mut self, a: T) -> T {
        match self.is_constant(a) {
            Some(k) => rule!(self.constant(f64::from_bits(k) as i64 as u64)),
            None => self.op(Op::ToInt, [a, ZERO, ZERO]),
        }
    }

    // -----------------------------------------------------------------------------------
    // More than one word

    pub(crate) fn pair(&mut self, a: T, b: T) -> T {
        if let (Node::Op(Op::Word(0), [x, ..]), Node::Op(Op::Word(1), [y, ..])) = (self.node(a), self.node(b)) {
            if x == y {
                return rule!(x);
            }
        }
        self.op(Op::Pair, [a, b, ZERO])
    }

    pub(crate) fn word(&mut self, v: T, k: u8) -> T {
        match self.node(v) {
            Node::Op(Op::Pair, args) => rule!(args[usize::from(k)]),
            _ => self.op(Op::Word(k), [v, ZERO, ZERO]),
        }
    }

    // -----------------------------------------------------------------------------------
    // Memory

    /// How far `b` is behind `a`, if that is known.
    fn distance(&self, a: T, b: T) -> Option<u64> {
        let ((x, j), (y, k)) = (self.split(a), self.split(b));
        (x == y).then(|| k.wrapping_sub(j))
    }

    /// Whether `n` bytes at `a` and `m` at `b` have none in common.
    pub(crate) fn apart(&self, (a, n): (T, u8), (b, m): (T, u8)) -> bool {
        self.distance(a, b).is_some_and(|d| d >= n.into() && d.wrapping_neg() >= m.into())
    }

    /// The word of `n` bytes at `at`, with zeros above. `far` knows more of what is apart.
    pub(crate) fn load(&mut self, mem: T, at: T, n: u8, far: &Apart) -> T {
        let mut from = mem;
        for _ in 0..STORES {
            let Node::Store(before, to, m, val) = self.node(from) else { break };
            if to == at && m == n {
                return rule!(val);
            }
            if !self.apart((at, n), (to, m)) && !far(self, (at, n), (to, m)) {
                // Two halves that were stored by themselves.
                if n == 8 && m == 4 {
                    let next = self.plus(at, 4);
                    let halves = [self.load(mem, at, 4, far), self.load(mem, next, 4, far)];
                    if !halves.iter().any(|x| matches!(self.node(*x), Node::Load(..))) {
                        return rule!(self.two(halves[0], halves[1]));
                    }
                }
                break;
            }
            from = rule!(before);
        }
        self.put(Node::Load(from, at, n))
    }

    /// The lowest 32 bits of both, those of `b` above those of `a`.
    pub(crate) fn two(&mut self, a: T, b: T) -> T {
        let a = self.and_const(a, LOW32);
        rule!(self.add_times(a, b, 1 << 32))
    }

    /// The lowest 32 bits of a word, or the highest ones. Of one that is loaded they are loaded.
    pub(crate) fn half(&mut self, x: T, k: u8) -> T {
        match self.node(x) {
            Node::Load(mem, at, 8) => {
                let at = self.plus(at, 4 * u64::from(k));
                rule!(self.load(mem, at, 4, &|_, _, _| false))
            }
            // The same one twice.
            Node::Plus(ZERO, y, TWICE) if self.ones(y) & !LOW32 == 0 => rule!(y),
            _ if k == 0 => self.and_const(x, LOW32),
            _ => self.shr_const(x, 32),
        }
    }

    /// Both halves, if they are floats of 32 bits or were loaded by themselves.
    pub(crate) fn floats(&mut self, x: T) -> Option<[T; 2]> {
        if !matches!(self.node(x), Node::Plus(..)) {
            return None;
        }
        let halves = [self.half(x, 0), self.half(x, 1)];
        let is = |x: &T| matches!(self.node(*x), Node::Op(Op::Short, _) | Node::Load(_, _, 4) | Node::Const(_));
        halves.iter().all(is).then_some(halves)
    }

    /// The memory after `n` bytes of `val` were stored at `at`.
    pub(crate) fn store(&mut self, mem: T, at: T, n: u8, val: T) -> T {
        let val = self.and_const(val, low(8 * u32::from(n)));
        // It is there already.
        if self.load(mem, at, n, &|_, _, _| false) == val {
            return rule!(mem);
        }
        // Stores to places next to each other, those with a higher address last.
        let mut above: Vec<(T, u8, T)> = Vec::new();
        let mut from = mem;
        let mut found = false;
        for _ in 0..EARLIER {
            let Node::Store(before, to, m, v) = self.node(from) else { break };
            let d = self.distance(at, to);
            if d.is_some_and(|d| d < n.into() && d + u64::from(m) <= n.into()) {
                // All of it is written again.
                rule!();
                (from, found) = (before, true);
                break;
            }
            above.push((to, m, v));
            from = before;
        }
        if !found {
            (from, above) = (mem, Vec::new());
        }
        let mut mem = from;
        for (to, m, v) in above.into_iter().rev() {
            mem = self.behind(mem, to, m, v);
        }
        if found {
            // There may be another one.
            return rule!(self.store(mem, at, n, val));
        }
        self.behind(mem, at, n, val)
    }

    /// Puts a store behind those of `mem`, or before some that are apart from it and have a higher address.
    fn behind(&mut self, mem: T, at: T, n: u8, val: T) -> T {
        let (mut from, mut above) = (mem, Vec::new());
        while let Node::Store(before, to, m, v) = self.node(from) {
            let ((_, j), (_, k)) = (self.split(at), self.split(to));
            if j as i64 >= k as i64 || !self.apart((at, n), (to, m)) || above.len() == STORES {
                break;
            }
            rule!();
            above.push((to, m, v));
            from = before;
        }
        let mem = self.put(Node::Store(from, at, n, val));
        above.into_iter().rev().fold(mem, |mem, (to, m, v)| self.put(Node::Store(mem, to, m, v)))
    }
}

impl Terms {
    /// For messages: down to so many levels.
    /// Where two terms differ first, as text: what it is in `new`, and what it was in `old`.
    pub(crate) fn unlike(&self, old: T, new: T) -> String {
        let parts = |x: T| -> Vec<T> {
            match self.node(x) {
                Node::Const(_) | Node::Leaf(_) => Vec::new(),
                Node::Op(_, args) => args.to_vec(),
                Node::Off(x, _) | Node::In(x, ..) => vec![x],
                Node::Load(m, at, _) => vec![m, at],
                Node::Store(m, at, _, x) => vec![at, x, m],
                Node::Plus(..) => self.sum_of(x).parts().iter().map(|p| p.0).collect(),
            }
        };
        let (mut a, mut b) = (old, new);
        loop {
            let (x, y) = (parts(a), parts(b));
            if std::mem::discriminant(&self.node(a)) != std::mem::discriminant(&self.node(b)) || x.len() != y.len() {
                break;
            }
            let mut other = x.into_iter().zip(y).filter(|(x, y)| x != y);
            // Where more than one part is another one, it is more than that.
            let (Some(first), None) = (other.next(), other.next()) else { break };
            (a, b) = first;
        }
        format!("{} and not {}", self.shown(b, 4), self.shown(a, 4))
    }

    pub(crate) fn shown(&self, x: T, deep: u32) -> String {
        if x == NONE {
            return "nothing".into();
        }
        if deep == 0 {
            return format!("t{}", x.0);
        }
        let of = |x: T| self.shown(x, deep - 1);
        match self.node(x) {
            Node::Const(k) if (k as i64).unsigned_abs() < 1 << 20 => format!("{}", k as i64),
            Node::Const(k) => format!("{k:#x}"),
            Node::Leaf(n) => format!("x{n}"),
            Node::Off(x, k) => format!("({} + {})", of(x), k as i64),
            Node::Plus(ZERO, x, k) => format!("{} * {}", of(x), k as i64),
            Node::Plus(rest, x, k) => format!("({} + {} * {})", of(rest), of(x), k as i64),
            Node::In(x, lo, len) => format!("[{} in {} for {}]", of(x), lo as i64, len as i64),
            Node::Load(m, at, n) => format!("m{}[{}; {n}]", m.0, of(at)),
            Node::Store(m, at, n, v) => format!("{{{}, {}; {n} = {}}}", of(m), of(at), of(v)),
            Node::Op(op, args) => {
                let args: Vec<String> = args.iter().filter(|a| **a != NONE).map(|a| of(*a)).collect();
                format!("{op:?}({})", args.join(", "))
            }
        }
    }

    pub(crate) fn show(&self, x: T) -> String {
        self.shown(x, 6)
    }

    pub(crate) fn show_all(&self, all: &[T]) -> String {
        all.iter().map(|x| self.show(*x)).collect::<Vec<_>>().join(", ")
    }
}

fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

/// The `d` for which `n * m / 2^p`, rounded down, is `n / d`, or one less if it is below 0, for all numbers `n` with a sign. If `m * |d|` is `2^p + e` with a
/// positive `e`, then `n * m / 2^p` is `n / |d|` and `n * e / (|d| * 2^p)` more. For `|n| <= 2^63` and `e <= 2^(p - 63)` that is at most `1 / |d|`, so
/// that it does not get to the next whole number, and for a negative `n` that `d` divides it is below `n / |d|`. For a negative `d` both ends
/// change places, and `e` has to be less than that, as `2^63` is one of the numbers then.
fn divisor(m: i128, p: u32) -> Option<i64> {
    if !(64..127).contains(&p) || m == 0 {
        return None;
    }
    let size = m.unsigned_abs();
    let d = (1u128 << p) / size + 1;
    let e = size.checked_mul(d)?.checked_sub(1 << p)?;
    let most = 1u128 << (p - 63);
    let holds = e > 0 && if m > 0 { e <= most } else { e < most };
    let d = i64::try_from(d).ok().filter(|d| *d > 1 && holds)?;
    Some(if m > 0 { d } else { -d })
}
