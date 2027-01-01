//! Every rule of `terms.rs`, `facts.rs` and `bits.rs`, each on many numbers.
//!
//! A rule is marked in the source (`rule!`). Here values are built one from the other, by random operations and in the ways in which the passes
//! write quotients, rotations and the like, and each is known for several choices of the numbers that come in. What the checker says of them
//! has to hold for all of these. In the end each mark must have been met often, and nothing may look like a rule and have none.

use super::bits::Bits;
use super::facts::Facts;
use super::numbers::{long, short, tidy, tidy_all, Bytes, Numbers};
use super::rules::{step, Dice};
use super::sem::{Around, Fixed, Sem, What};
use super::terms::{Map, Op, Terms, NONE, T, ZERO};
use crate::meaning::{Asks, Gives, Lane, LaneOp, Like, Meaning, Other, Real, RealOne, Whole};
use crate::{Arg, Does, Function, Is, Test};
use std::cell::RefCell;

const SOURCES: [(&str, &str); 3] =
    [("terms.rs", include_str!("terms.rs")), ("facts.rs", include_str!("facts.rs")), ("bits.rs", include_str!("bits.rs"))];

thread_local! {
    static USED: RefCell<[Vec<u32>; 3]> = RefCell::new(SOURCES.map(|(_, text)| vec![0; text.lines().count() + 1]));
}

/// The rule in this line was used.
pub(super) fn used(file: &str, line: u32) {
    let Some(k) = SOURCES.iter().position(|(name, _)| file.ends_with(name)) else { panic!("{file} has rules, and nobody looks for them") };
    USED.with(|used| used.borrow_mut()[k][line as usize] += 1);
}

/// For how many choices of the numbers each value is known.
const TRIES: usize = 20;
/// How often each rule has to be used at least. Each time all the numbers are tried.
const LEAST: u32 = 500;

/// A value with what it is for each choice, by what the operations mean.
#[derive(Clone)]
struct Known {
    t: T,
    v: Vec<u64>,
}

struct World {
    t: Terms,
    facts: Facts,
    d: Dice,
    ints: Vec<Known>,
    reals: Vec<Known>,
    memories: Vec<(T, Vec<Bytes>)>,
    numbers: Vec<Numbers>,
    /// The choices for which all holds that was assumed.
    here: Vec<usize>,
    seed: u64,
}

impl World {
    fn new(seed: u64) -> World {
        let mut w = World {
            t: Terms::new(),
            facts: Facts::default(),
            d: Dice(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15)),
            ints: Vec::new(),
            reals: Vec::new(),
            memories: Vec::new(),
            numbers: vec![Numbers::default(); TRIES],
            here: (0..TRIES).collect(),
            seed,
        };
        for k in 0..6 {
            let t = w.t.leaf();
            let small = 1 << (4 + w.d.below(30));
            let v: Vec<u64> = (0..TRIES)
                .map(|_| match k {
                    0 | 1 => w.d.number(),
                    // Two that are small, so that facts of them say something.
                    2 | 3 => w.d.next() % small,
                    4 => w.d.float(),
                    _ => tidy(f64::from(f64::from_bits(w.d.float()) as f32).to_bits()),
                })
                .collect();
            if k == 5 {
                w.t.has_single(t);
            }
            v.iter().zip(&mut w.numbers).for_each(|(x, n)| n.set(t, [*x, 0, 0, 0]));
            if k < 4 { &mut w.ints } else { &mut w.reals }.push(Known { t, v });
        }
        let memory = w.t.leaf();
        w.numbers.iter_mut().for_each(|n| n.set_memory(memory, Bytes::default()));
        w.memories.push((memory, vec![Bytes::default(); TRIES]));
        w
    }

    fn of<X: Copy>(&mut self, all: &[X]) -> X {
        all[self.d.below(all.len())]
    }

    /// One of the last ones.
    fn int(&mut self) -> Known {
        let n = self.ints.len();
        self.ints[n - 1 - self.d.below(n.min(10))].clone()
    }

    fn constant(&mut self, k: u64) -> Known {
        Known { t: self.t.constant(k), v: vec![k; TRIES] }
    }

    fn whole(&mut self, op: Whole, a: &Known, b: &Known) -> Known {
        let t = match op {
            Whole::Add => self.t.add(a.t, b.t),
            Whole::Sub => self.t.sub(a.t, b.t),
            Whole::Mul => self.t.mul(a.t, b.t),
            Whole::And => self.t.and(a.t, b.t),
            Whole::Or => self.t.or(a.t, b.t),
            Whole::Xor => self.t.xor(a.t, b.t),
            Whole::Shl => self.t.shl(a.t, b.t),
            Whole::ShrU => self.t.shr_u(a.t, b.t),
            Whole::ShrS => self.t.shr_s(a.t, b.t),
            Whole::Rotate => self.t.rotate(a.t, b.t),
            Whole::Rotate32 => self.t.rotate32(a.t, b.t),
        };
        let v = (0..TRIES).map(|k| word(Meaning::Whole(op), [a.v[k], b.v[k], 0, 0])).collect();
        Known { t, v }
    }

    fn by(&mut self, op: Whole, a: &Known, k: u64) -> Known {
        let k = self.constant(k);
        self.whole(op, a, &k)
    }

    fn high(&mut self, a: &Known, m: u64, signed: bool) -> Known {
        let v = a.v.iter().map(|a| word(Meaning::High { signed }, [*a, m, 0, 0])).collect();
        let m = self.t.constant(m);
        Known { t: self.t.high(a.t, m, signed), v }
    }

    fn div(&mut self, a: &Known, d: u64) -> Known {
        let by = self.t.constant(d);
        let v = a.v.iter().map(|a| (*a as i64).wrapping_div(d as i64) as u64).collect();
        Known { t: self.t.div(a.t, by), v }
    }

    fn question(&mut self) -> Known {
        let skip = self.d.below(3);
        match self.ints.iter().rev().skip(skip).find(|x| x.v.iter().all(|x| *x < 2)) {
            Some(q) => q.clone(),
            None => {
                let (a, b) = (self.int(), self.int());
                Known { t: self.t.less(a.t, b.t, true), v: (0..TRIES).map(|k| ((a.v[k] as i64) < b.v[k] as i64).into()).collect() }
            }
        }
    }

    fn choose(&mut self, q: &Known, a: &Known, b: &Known) -> Known {
        Known { t: self.t.choose(q.t, a.t, b.t), v: (0..TRIES).map(|k| if q.v[k] != 0 { a.v[k] } else { b.v[k] }).collect() }
    }

    /// Something as the passes write it, where more than one step belongs together.
    fn shape(&mut self) -> Known {
        let a = self.int();
        let d = self.of(&[3, 5, 6, 7, 9, 10, 12, 60, 100, 1000, 86400, 1_000_000_007, 641, 2, 4, 64]);
        match self.d.below(22) {
            // `n / d` with a sign: the multiplier is the next one above `2^p / d`, or one that is too large or too small.
            0..=2 => {
                let s = self.d.below(24) as u32;
                let m = ((1u128 << (64 + s)) / u128::from(d) + 1) as i128 + self.of(&[0, 0, 0, 0, 1, -1]);
                let (m, negative) = if self.d.below(4) == 0 { (-m, true) } else { (m, false) };
                let mut q = self.high(&a, m as u64, true);
                // As the multiplier has 64 bits with a sign, `a` is added as often as it takes.
                let more = m.wrapping_sub(i128::from(m as i64)) >> 64;
                if more == 1 || more == -1 || self.d.below(8) == 0 {
                    let op = if negative { Whole::Sub } else { Whole::Add };
                    q = self.whole(op, &q, &a);
                }
                let q = self.by(Whole::ShrS, &q, s.into());
                let sign = self.by(Whole::ShrU, &q, 63);
                self.whole(Whole::Add, &q, &sign)
            }
            // Of a small number, with one product.
            3..=5 => {
                let bits = 4 + self.d.below(26) as u32;
                let n = self.by(Whole::And, &a, (1 << bits) - 1);
                let n = if self.d.below(3) == 0 { self.by(Whole::Add, &n, d) } else { n };
                let p = (bits + 64 - d.leading_zeros() + self.d.below(4) as u32).min(62);
                let m = ((1u128 << p).div_ceil(u128::from(d)) as u64).wrapping_add(self.of(&[0, 0, 0, 1, u64::MAX]));
                let product = self.by(Whole::Mul, &n, m);
                let op = if self.d.below(4) == 0 { Whole::ShrS } else { Whole::ShrU };
                self.by(op, &product, p.into())
            }
            // The upper half of a product as a quotient of a number without a sign.
            6 => {
                let k = 1 + self.d.below(40) as u64;
                let n = self.by(Whole::ShrU, &a, k);
                let s = self.d.below(20) as u32;
                let m = (1u128 << (64 + s)).div_ceil(u128::from(d));
                let q = self.high(&n, m as u64, true);
                let q = if m >> 63 == 1 { self.whole(Whole::Add, &q, &n) } else { q };
                self.by(Whole::ShrS, &q, s.into())
            }
            // By a power of two, rounded towards 0, and its rest.
            7 | 8 => {
                let k = 1 + self.d.below(62) as u64;
                let sign = self.by(Whole::ShrS, &a, 63);
                let more =
                    if self.d.below(2) == 0 { self.by(Whole::ShrU, &sign, 64 - k) } else { self.by(Whole::And, &sign, (1 << k) - 1) };
                let n = self.whole(Whole::Add, &a, &more);
                match self.d.below(4) {
                    0 => self.by(Whole::And, &n, (1 << k) - 1),
                    1 => self.by(Whole::And, &n, u64::MAX << k),
                    _ => self.by(Whole::ShrS, &n, k),
                }
            }
            // A rest, also of a rest, and one that is mended.
            9..=11 => {
                let q = self.div(&a, d);
                let whole = self.by(Whole::Mul, &q, d);
                let r = self.whole(Whole::Sub, &a, &whole);
                match self.d.below(6) {
                    0 | 1 => r,
                    2 => {
                        let zero = self.constant(0);
                        let q = self.ask(&r, &zero, Is::Same);
                        self.ints.push(q.clone());
                        q
                    }
                    3 => {
                        let zero = self.constant(0);
                        let (q, more) = (self.ask(&r, &zero, Is::Less), self.by(Whole::Add, &r, d));
                        self.choose(&q, &more, &r)
                    }
                    4 => {
                        let zero = self.constant(0);
                        let less = self.ask(&r, &zero, Is::Less);
                        let more = self.by(Whole::Mul, &less, d);
                        self.whole(Whole::Add, &r, &more)
                    }
                    _ => {
                        let e = self.of(&[2, 3, 5, 10]);
                        let q = self.div(&r, e);
                        let whole = self.by(Whole::Mul, &q, e);
                        self.whole(Whole::Sub, &r, &whole)
                    }
                }
            }
            // By a variable, which is not 0.
            12 => {
                let b = self.int();
                let b = self.by(Whole::Or, &b, 1);
                let v = (0..TRIES).map(|k| (a.v[k] as i64).wrapping_div(b.v[k] as i64) as u64).collect();
                let q = Known { t: self.t.div(a.t, b.t), v };
                if self.d.below(2) == 0 {
                    return q;
                }
                let whole = self.whole(Whole::Mul, &q, &b);
                self.whole(Whole::Sub, &a, &whole)
            }
            // Two shifts that are a rotation, by a constant or by a variable.
            13 | 14 => {
                let k = self.d.below(64) as u64;
                let a = if self.d.below(3) == 0 { self.by(Whole::Add, &a, d) } else { a };
                let (up, down) = if self.d.below(2) == 0 {
                    (self.by(Whole::Shl, &a, k), self.by(Whole::ShrU, &a, (64 - k) & 63))
                } else {
                    let by = self.int();
                    let (zero, by) = (self.constant(0), if self.d.below(2) == 0 { self.by(Whole::And, &by, 63) } else { by });
                    let back = self.whole(Whole::Sub, &zero, &by);
                    (self.whole(Whole::Shl, &a, &by), self.whole(Whole::ShrU, &a, &back))
                };
                let op = self.of(&[Whole::Or, Whole::Add, Whole::Xor]);
                if self.d.below(2) == 0 {
                    self.whole(op, &up, &down)
                } else {
                    self.whole(op, &down, &up)
                }
            }
            // Zeros below the lowest 1.
            15 => {
                let (zero, most) = (self.constant(0), self.constant(64));
                let n = Known { t: self.t.zeros(a.t, true), v: a.v.iter().map(|a| a.trailing_zeros().into()).collect() };
                let is = self.of(&[Is::Same, Is::Different]);
                let q = self.ask(&a, &zero, is);
                let first = q.v.iter().zip(&a.v).all(|(q, a)| (*q != 0) == (*a == 0));
                if first {
                    self.choose(&q, &most, &n)
                } else {
                    self.choose(&q, &n, &most)
                }
            }
            // Parts of a word next to each other, and the sign of some bits.
            16 | 17 => {
                let (b, k) = (self.int(), 1 + self.d.below(62) as u64);
                let low = self.by(Whole::And, &b, (1 << k) - 1);
                match self.d.below(5) {
                    0 => {
                        let up = self.by(Whole::Shl, &a, k);
                        self.whole(Whole::Or, &low, &up)
                    }
                    1 => {
                        let down = self.by(Whole::ShrU, &a, k);
                        self.by(Whole::Shl, &down, k)
                    }
                    2 => {
                        let (near, far) = (self.by(Whole::ShrU, &a, k / 2), self.by(Whole::ShrU, &a, k));
                        let far = self.by(Whole::Mul, &far, (1u64 << (k - k / 2)).wrapping_neg());
                        self.whole(Whole::Add, &near, &far)
                    }
                    3 => {
                        let n = self.of(&[8, 16, 32]);
                        let t = self.t.signed(a.t, n);
                        let s = Known { t, v: a.v.iter().map(|a| ((a << (64 - n)) as i64 >> (64 - n)) as u64).collect() };
                        self.by(Whole::And, &s, (1 << n) - 1)
                    }
                    _ => {
                        let n = self.by(Whole::Shl, &a, k);
                        let k = k + self.d.below(3) as u64;
                        self.by(Whole::ShrS, &n, k)
                    }
                }
            }
            // Bits, in two of the ways in which they are written.
            18 | 19 => {
                let (b, c) = (self.int(), self.int());
                match self.d.below(4) {
                    0 => {
                        let (x, y) = (self.whole(Whole::Xor, &a, &b), self.whole(Whole::And, &a, &b));
                        self.whole(Whole::Or, &x, &y)
                    }
                    1 => {
                        let x = self.whole(Whole::Xor, &b, &c);
                        let x = self.whole(Whole::And, &a, &x);
                        self.whole(Whole::Xor, &x, &c)
                    }
                    2 => {
                        let not = self.by(Whole::Xor, &a, u64::MAX);
                        let (x, y) = (self.whole(Whole::And, &a, &b), self.whole(Whole::And, &not, &c));
                        let op = self.of(&[Whole::Or, Whole::Add, Whole::Xor]);
                        self.whole(op, &x, &y)
                    }
                    _ => {
                        let both = self.whole(Whole::And, &a, &b);
                        self.whole(Whole::Sub, &a, &both)
                    }
                }
            }
            // A choice between two that have something in common, and between questions.
            20 => {
                let (q, b) = (self.question(), self.int());
                let (x, y) = (self.by(Whole::Add, &a, d), self.whole(Whole::Add, &a, &b));
                self.choose(&q, &x, &y)
            }
            _ => {
                let (q, x, y) = (self.question(), self.question(), self.question());
                match self.d.below(4) {
                    0 => self.choose(&q, &x, &y),
                    1 => self.whole(Whole::And, &x, &y),
                    2 => self.whole(Whole::Or, &x, &y),
                    _ => self.by(Whole::Xor, &x, 1),
                }
            }
        }
    }

    /// Steps that one rule is about, and that the others hardly make.
    fn rare(&mut self) -> Known {
        let (a, b) = (self.int(), self.int());
        let k = 1 + self.d.below(62) as u64;
        let mask = self.of(&[0xff, 0xffff, 0x7fff_ffff]);
        let small = self.by(Whole::And, &a, mask);
        let (coin, few) = (self.d.below(2) == 0, self.d.below(20));
        let question = self.question();
        match self.d.below(30) {
            29 => {
                // A word without some of its bits, next to others, and written otherwise.
                let (up, mask) = (8 * (1 + few as u64 % 4), if coin { 0xff00 } else { 0xff_ffff });
                let some = self.by(Whole::And, &a, if few == 19 { mask << 1 } else { mask });
                let less = self.whole(Whole::Sub, &a, &some);
                let less = self.by(Whole::Shl, &less, up);
                // What was taken away stands again at another place, in front or behind.
                let low = match few % 3 {
                    0 => self.by(Whole::And, &b, (1 << up) - 1),
                    1 => self.by(Whole::ShrU, &a, 64 - up),
                    _ => {
                        let some = self.by(Whole::And, &a, (1 << up) - 1);
                        self.by(Whole::Shl, &some, 32)
                    }
                };
                let op = self.of(&[Whole::Add, Whole::Or, Whole::Xor]);
                self.whole(op, &less, &low)
            }
            26 | 27 => {
                // Two rests that are mended, each some times, and something else.
                let (one, two) = (self.of(&[3, 7, 60, 1440, 86400]), self.of(&[3, 24, 1440]));
                let mended = |me: &mut World, a: &Known, d: u64| {
                    let q = me.div(a, d);
                    let (whole, zero) = (me.by(Whole::Mul, &q, d), me.constant(0));
                    let r = me.whole(Whole::Sub, a, &whole);
                    let less = me.ask(&r, &zero, Is::Less);
                    // Not always what it takes.
                    let more = me.by(Whole::Mul, &less, if few == 0 { 2 * d } else { d });
                    me.whole(Whole::Add, &r, &more)
                };
                let (x, y) = (mended(self, &a, one), mended(self, &b, two));
                let y = self.by(Whole::Mul, &y, if coin { k } else { k.wrapping_neg() });
                let sum = self.whole(Whole::Add, &x, &y);
                let sum = self.by(Whole::Add, &sum, few as u64);
                if few < 10 {
                    sum
                } else {
                    self.whole(Whole::Add, &sum, &small)
                }
            }
            28 => {
                // The lowest bits of a quotient.
                let n = if few < 15 { small } else { a };
                let q = self.div(&n, [3, 7, 100, 12][few % 4]);
                self.by(Whole::And, &q, (1 << (k & 15)) - 1)
            }
            0..=2 => {
                // A factor that the number and what divides it have both.
                let (g, d) = (self.of(&[2, 3, 10, 64]), self.of(&[1, 3, 7, 10]));
                let more = self.of(&[0, g, 5 * g, 1]);
                let (n, q) = (self.by(Whole::Mul, &small, g), self.d.below(2) == 0);
                let n = self.by(Whole::Add, &n, more);
                if q {
                    return self.div(&n, g * d);
                }
                let p = 40;
                let m = (1u128 << p).div_ceil(u128::from(g * d)) as u64;
                let product = self.by(Whole::Mul, &n, m);
                self.by(Whole::ShrU, &product, p)
            }
            3 => {
                let x = self.by(Whole::Mul, &a, 3);
                let y = self.by(Whole::Mul, &b, if few < 10 { 1 } else { 5 });
                if coin {
                    self.whole(Whole::Mul, &x, &y)
                } else {
                    self.whole(Whole::Mul, &y, &x)
                }
            }
            4 => {
                let x = self.by(Whole::And, &a, 0xff00_ff00_ff00_ff00);
                self.by(Whole::And, &x, 0x00ff_ff00_0000_ffff << (few & 7))
            }
            5 => {
                let x = self.by(Whole::Mul, &a, 1 << (k & 31));
                self.by(Whole::And, &x, 0x0fff_ff00)
            }
            6 => {
                let y = self.by(Whole::And, &b, 0xff);
                let (x, y) = (self.by(Whole::And, &a, 0xff), self.by(Whole::Shl, &y, 8));
                self.whole(Whole::And, &x, &y)
            }
            7 => self.by(Whole::Or, &a, u64::MAX),
            8 => self.by(Whole::Xor, &question, 1),
            9 => {
                let zero = self.constant(0);
                let op = self.of(&[Whole::Shl, Whole::ShrU]);
                self.whole(op, &zero, &a)
            }
            10 => {
                let x = self.by(Whole::Mul, &question, u64::MAX);
                self.by(Whole::ShrU, &x, k)
            }
            11 | 12 => {
                let op = self.of(&[Whole::ShrS, Whole::Mul]);
                let x = self.by(op, &a, if op == Whole::Mul { 1 << (k & 15) } else { k & 15 });
                self.by(Whole::ShrS, &x, k)
            }
            13 | 14 => {
                let (n, m) = (self.of(&[8, 16, 32, 64]), self.of(&[16, 32, 64]));
                let of = |x: u64, n: u32| ((x << (64 - n)) as i64 >> (64 - n)) as u64;
                let t = self.t.signed(a.t, n);
                Known { t: self.t.signed(t, m), v: a.v.iter().map(|a| of(of(*a, n), m)).collect() }
            }
            15 | 16 => self.by(Whole::Rotate32, if coin { &small } else { &a }, k),
            17 => self.whole(Whole::Rotate32, &a, &b),
            18 => self.div(&a, u64::MAX),
            19 => {
                let d = 1 << (1 + self.d.below(20));
                let q = self.div(&a, d);
                let whole = self.by(Whole::Mul, &q, d);
                let (r, zero) = (self.whole(Whole::Sub, &a, &whole), self.constant(0));
                self.ask(&r, &zero, Is::Same)
            }
            20 => {
                let d = [3, u64::MAX, 7u64.wrapping_neg(), 1000u64.wrapping_neg(), 1 << 63][self.d.below(5)];
                let k = self.constant(d);
                Known {
                    t: self.t.fits(Whole::Mul, a.t, k.t),
                    v: a.v.iter().map(|a| super::numbers::fits(Whole::Mul, *a, d).into()).collect(),
                }
            }
            21 => {
                // A choice by a number that is a part of it.
                let most = self.constant(1 << few);
                let (q, x) = (self.ask(&a, &most, Is::Below), self.by(Whole::Mul, &a, 3));
                let x = self.by(Whole::Add, &x, 5);
                let other = self.constant(9);
                self.choose(&q, &x, &other)
            }
            // The sign of a quotient, and one that is divided again.
            22 | 23 => {
                let n = self.by(Whole::ShrU, &a, 2);
                let q = self.div(&n, [3, 7, 100][few % 3]);
                self.by(Whole::ShrU, &q, if coin { 63 } else { k & 31 })
            }
            24 => {
                // Something between two numbers, which is asked for its sign or its zeros.
                let (n, x) = (self.of(&[8, 16, 32]), self.ints[2 + few % 2].clone());
                let t = self.t.op(Op::Signed(n), [x.t, ZERO, ZERO]);
                Known { t, v: x.v.iter().map(|a| ((a << (64 - n)) as i64 >> (64 - n)) as u64).collect() }
            }
            _ => {
                let x = self.by(Whole::Or, &a, 1);
                Known { t: self.t.zeros(x.t, true), v: x.v.iter().map(|a| a.trailing_zeros().into()).collect() }
            }
        }
    }

    /// A float, mostly of one that is a constant or has just lost its sign or its fraction.
    fn float(&mut self) -> (Known, bool) {
        let n = self.reals.len();
        let pick = |me: &mut World| match me.d.below(4) {
            0 | 3 => {
                let k = me.of(&[1.0, 2.0, 2.0, 2.0, -0.0, -0.0, -0.0, 0.5, 0.25, 4.0, -1.0, 3.0, -7.25, f64::INFINITY, f64::NAN, 0.0]);
                let k = if me.d.below(4) == 0 { me.d.float() } else { tidy(k.to_bits()) };
                me.constant(k)
            }
            1 => me.reals[me.d.below(2)].clone(),
            _ => me.reals[n - 1 - me.d.below(n.min(4))].clone(),
        };
        let (a, b) = (pick(self), pick(self));
        let one = |me: &mut World, op, a: &Known| {
            let t = me.t.one(op, a.t);
            Known { t, v: a.v.iter().map(|a| tidy(word(Meaning::RealOne(op), [*a, 0, 0, 0]))).collect() }
        };
        let real = |me: &mut World, op, a: &Known, b: &Known| {
            let t = me.t.real(op, a.t, b.t);
            Known { t, v: (0..TRIES).map(|k| tidy(word(Meaning::Real(op), [a.v[k], b.v[k], 0, 0]))).collect() }
        };
        let signs = [RealOne::Neg, RealOne::Abs];
        let rounds = [RealOne::Down, RealOne::Up, RealOne::Cut, RealOne::Nearest];
        match self.d.below(16) {
            0 | 1 => {
                let (x, y) = (self.of(&signs), self.of(&signs));
                let a = one(self, x, &a);
                (one(self, y, &a), true)
            }
            2 => {
                let a = if self.d.below(2) == 0 {
                    let x = self.int();
                    Known { t: self.t.float_of(x.t), v: x.v.iter().map(|x| (*x as i64 as f64).to_bits()).collect() }
                } else {
                    let op = self.of(&rounds);
                    one(self, op, &a)
                };
                let op = self.of(&rounds);
                (one(self, op, &a), true)
            }
            3 => {
                let op = self.of(&super::rules::ONES);
                (one(self, op, &a), true)
            }
            4..=7 => {
                let op = self.of(&super::rules::REALS);
                let b = if self.d.below(8) == 0 { a.clone() } else { b };
                (real(self, op, &a, &b), true)
            }
            8 => {
                // The signs of both, which a product does without.
                let (x, y) = (one(self, RealOne::Neg, &a), one(self, RealOne::Neg, &b));
                let op = self.of(&[Real::Mul, Real::Div]);
                let y = if self.d.below(2) == 0 { y } else { b };
                (real(self, op, &x, &y), true)
            }
            9 | 10 => {
                let s = Known { t: self.t.short(a.t), v: a.v.iter().map(|a| short(*a)).collect() };
                if self.d.below(3) == 0 {
                    return (s, false);
                }
                let back = self.t.long(s.t);
                if self.d.below(2) == 0 {
                    return (Known { t: self.t.short(back), v: s.v }, false);
                }
                (Known { t: back, v: s.v.iter().map(|s| long(*s)).collect() }, true)
            }
            11 if self.d.below(3) > 0 => (one(self, RealOne::Single, &a), true),
            11 => {
                let v = a.v.iter().map(|a| f64::from_bits(*a) as i64 as u64).collect();
                (Known { t: self.t.int_of(a.t), v }, false)
            }
            _ => {
                let (op, is) = self.of(&[(Op::Equal, Is::Same), (Op::LessF, Is::Less), (Op::LessOrEqualF, Is::LessOrSame)]);
                let a = if self.d.below(4) == 0 {
                    let x = self.int();
                    Known { t: self.t.float_of(x.t), v: x.v.iter().map(|x| (*x as i64 as f64).to_bits()).collect() }
                } else {
                    a
                };
                let b = if self.d.below(3) == 0 { a.clone() } else { b };
                let v = (0..TRIES).map(|k| is.between(f64::from_bits(a.v[k]), f64::from_bits(b.v[k])).into()).collect();
                (Known { t: self.t.asks_float(op, a.t, b.t), v }, false)
            }
        }
    }

    /// A question about numbers of which something is known, or about two of these.
    fn asks(&mut self) -> Known {
        let small = |me: &mut World| {
            let x = me.int();
            match me.d.below(5) {
                0 => me.by(Whole::And, &x, 0xffff),
                1 => me.ints[2 + me.d.below(2)].clone(),
                2 => me.by(Whole::ShrU, &x, 20),
                _ => x,
            }
        };
        let (a, b) = (small(self), small(self));
        let b = if self.d.below(3) == 0 {
            let k = self.d.number();
            self.constant(k)
        } else {
            b
        };
        match self.d.below(24) {
            0..=3 => {
                let is = self.of(&[Is::Less, Is::Below, Is::Same, Is::Different]);
                self.ask(&a, &b, is)
            }
            4 | 5 => {
                let op = self.of(&[Whole::Add, Whole::Sub, Whole::Mul]);
                // Now and then the sum is known, and its parts are not.
                let b = if op == Whole::Add && self.d.below(2) == 0 {
                    let k = self.constant(self.seed % 1000);
                    self.whole(Whole::Sub, &k, &a)
                } else {
                    b
                };
                let v = (0..TRIES).map(|k| super::numbers::fits(op, a.v[k], b.v[k]).into()).collect();
                Known { t: self.t.fits(op, a.t, b.t), v }
            }
            // By how much one is over the other one.
            6 | 9 | 10 => {
                let a = if self.d.below(3) == 0 { self.constant(self.seed % 50) } else { a };
                let (k, is) = (self.d.below(20) as u64, self.of(&[Is::Less, Is::Below, Is::Same]));
                let c = self.by(Whole::Add, &a, k);
                let other = if self.d.below(2) == 0 { a } else { b };
                self.ask(&c, &other, is)
            }
            7 | 8 => {
                // Two that are as far from each other as these numbers say.
                let d = self.whole(Whole::Sub, &a, &b);
                let k = self.constant(d.v[self.here[0]]);
                self.ask(&d, &k, Is::Same)
            }
            _ => {
                let (x, y) = (self.question(), self.question());
                let q = self.question();
                match self.d.below(7) {
                    // What is known of one side says which one it is.
                    5 | 6 => {
                        let known = self.d.below(2) as u64;
                        let known = self.constant(known);
                        let (x, y) = if self.d.below(2) == 0 { (known, y) } else { (x, known) };
                        let t = self.t.op(Op::Choose, [q.t, x.t, y.t]);
                        Known { t, v: (0..TRIES).map(|k| if q.v[k] != 0 { x.v[k] } else { y.v[k] }).collect() }
                    }
                    0 | 1 => self.whole(Whole::And, &x, &y),
                    2 | 3 => self.whole(Whole::Or, &x, &y),
                    _ => self.choose(&q, &x, &y),
                }
            }
        }
    }

    fn ask(&mut self, a: &Known, b: &Known, is: Is) -> Known {
        let t = match is {
            Is::Less => self.t.less(a.t, b.t, true),
            Is::Below => self.t.less(a.t, b.t, false),
            Is::Same => self.t.same(a.t, b.t),
            _ => {
                let same = self.t.same(a.t, b.t);
                self.t.not(same)
            }
        };
        let is = if matches!(is, Is::Less | Is::Below | Is::Same) { is } else { Is::Different };
        Known { t, v: (0..TRIES).map(|k| is.holds(a.v[k], b.v[k]).into()).collect() }
    }

    /// A word is written, or read. The addresses are near each other, and some of them only for those who know of them.
    fn memory(&mut self) -> Option<Known> {
        let n = self.of(&[8, 8, 4, 2, 1]);
        let (a, k) = (self.int(), self.of(&[0, 8, 4, 16, 1, 8u64.wrapping_neg()]));
        let a = if self.d.below(3) == 0 { self.by(Whole::And, &a, 0xf8) } else { self.ints[self.d.below(2)].clone() };
        // One of many records in a row, some 16 bytes long and some 24.
        let a = if self.d.below(3) == 0 {
            let (i, size) = (self.int(), self.of(&[16, 24, 32]));
            let far = self.by(Whole::Mul, &i, size);
            self.whole(Whole::Add, &a, &far)
        } else {
            a
        };
        let at = self.by(Whole::Add, &a, k);
        let (m, was) = self.memories[self.memories.len() - 1].clone();
        if self.d.below(2) == 0 {
            let x = if self.d.below(8) == 0 {
                // What is there already.
                Known { t: self.t.load(m, at.t, n, &|_, _, _| false), v: (0..TRIES).map(|k| was[k].read(at.v[k], n)).collect() }
            } else {
                self.int()
            };
            let new = self.t.store(m, at.t, n, x.t);
            let mut is = was;
            is.iter_mut().enumerate().for_each(|(k, m)| m.write(at.v[k], n, x.v[k]));
            for k in self.here.clone() {
                let made = self.numbers[k].memory(&self.t, new);
                assert_eq!(*made, is[k], "seed {}: what is left by {}", self.seed, self.t.shown(new, 4));
            }
            self.memories.push((new, is));
            return None;
        }
        let facts = &self.facts;
        let t = self.t.load(m, at.t, n, &|t, a, b| facts.apart(t, a, b));
        // What is known only holds for some of them.
        let v = (0..TRIES).map(|k| was[k].read(at.v[k], n)).collect();
        Some(Known { t, v })
    }

    /// Whatever the checker says of `x` has to be so.
    fn look(&mut self, x: &Known, real: bool, what: &str) {
        let alike = |a: u64, b: u64| a == b || real && tidy(a) == tidy(b);
        for k in self.here.clone() {
            let is = self.numbers[k].word(&self.t, x.t);
            let t = &self.t;
            assert!(alike(is, x.v[k]), "seed {}: {what} {} is {is:#x} and not {:#x}", self.seed, t.shown(x.t, 6), x.v[k]);
            assert_eq!(is & !t.ones(x.t), 0, "seed {}: the bits of {what} {}", self.seed, t.shown(x.t, 6));
        }
    }

    fn all_of(&mut self, x: &Known, real: bool) {
        self.look(x, real, "the term");
        if self.ints.len() < 12 && self.d.below(3) > 0 {
            return;
        }
        if !real {
            let s = self.facts.span(&self.t, x.t);
            for k in &self.here {
                assert!(s.has(x.v[*k]), "seed {}: {} is {:#x}, which is not in {s:?}", self.seed, self.t.shown(x.t, 6), x.v[*k]);
            }
            if x.v.iter().all(|x| *x < 2) && self.t.ones(x.t) == 1 {
                if let Some(holds) = self.facts.decide(&self.t, x.t) {
                    for k in &self.here {
                        assert_eq!(u64::from(holds), x.v[*k], "seed {}: {} is decided", self.seed, self.t.shown(x.t, 6));
                    }
                }
            }
            let t = self.facts.quotient(&mut self.t, x.t);
            self.look(&Known { t, v: x.v.clone() }, real, "as a quotient");
        }
        let t = self.facts.reduce(&mut self.t, x.t, &mut Map::default());
        self.look(&Known { t, v: x.v.clone() }, real, "with what is known");
        if real {
            return;
        }
        // Two that are the same bit by bit are the same number.
        let y = self.int();
        let (z, w) = (self.by(Whole::Xor, &y, 0), self.int());
        for y in [z, w] {
            for facts in [None, Some(&self.facts)] {
                let mut bits = facts.map_or_else(Bits::default, Bits::with);
                if bits.same(&mut self.t, x.t, y.t) {
                    for k in &self.here {
                        assert_eq!(x.v[*k], y.v[*k], "seed {}: {} and {}", self.seed, self.t.shown(x.t, 6), self.t.shown(y.t, 6));
                    }
                }
            }
        }
    }

    /// Some question has the answer that it has for one of the choices that are left.
    fn assume(&mut self, q: &Known) {
        // As often one answer as the other one, if there are both.
        let first = self.d.below(2) as u64;
        let is = if self.here.iter().any(|k| q.v[*k] == first) { first } else { 1 - first } != 0;
        assert!(self.facts.assume(&mut self.t, q.t, is), "seed {}: {} is {is} for some", self.seed, self.t.shown(q.t, 6));
        self.here.retain(|k| (q.v[*k] != 0) == is);
        if self.d.below(8) == 0 {
            assert!(self.facts.renew(&mut self.t), "seed {}: what is known does not hold", self.seed);
        }
    }
}

/// What an instruction gives that has one word and no stop.
fn word(m: Meaning, x: [u64; 4]) -> u64 {
    match m.gives(&x.map(|x| [x, 0, 0, 0]), false) {
        Gives::Value(x) => x[0],
        other => panic!("{m:?} gives {other:?}"),
    }
}

/// The worlds with these numbers, each about something else.
fn try_all(seeds: impl Iterator<Item = u64>) {
    for seed in seeds {
        let about = [0, 1, 1, 1, 2, 3, 3, 4][seed as usize % 8];
        let mut w = World::new(seed);
        for at in 0..40 {
            if at % 11 == 10 && w.here.len() > 1 {
                let q = w.question();
                w.assume(&q);
            }
            let (x, real) = match w.d.below(10) {
                _ if about == 0 => w.float(),
                0..=7 if about == 1 => {
                    let q = w.asks();
                    if w.d.below(3) == 0 && w.here.len() > 1 {
                        w.assume(&q);
                    }
                    (q, false)
                }
                5..=8 if about == 3 => (w.rare(), false),
                0..=3 if about == 2 => match w.memory() {
                    Some(x) => (x, false),
                    None => continue,
                },
                0..=3 => {
                    let of = |all: &[Known]| all.iter().map(|x| (x.t, x.v.clone())).collect::<Vec<_>>();
                    let (ints, reals) = (of(&w.ints), of(&w.reals));
                    let (t, v, real) = step(&mut w.t, &mut w.d, &ints, &reals);
                    (Known { t, v }, real)
                }
                4 => match w.memory() {
                    Some(x) => (x, false),
                    None => continue,
                },
                _ => (w.shape(), false),
            };
            w.all_of(&x, real);
            if real { &mut w.reals } else { &mut w.ints }.push(x);
        }
    }
}

/// `VOW_RULES=100` tries a hundred times as many numbers.
#[test]
fn each_rule_is_tried_on_numbers() {
    const PART: u64 = 1000;
    let often: u64 = std::env::var("VOW_RULES").ok().and_then(|n| n.parse().ok()).unwrap_or(1);
    let take = || USED.with(|used| std::mem::replace(&mut *used.borrow_mut(), SOURCES.map(|(_, text)| vec![0; text.lines().count() + 1])));
    floats_in_halves();
    let mut sum = take();
    let is_rule = |line: &str| line.contains("rule!(");
    // So many worlds, and more until each rule was used as often as it has to be.
    for round in 0..often * 40 {
        let parts = vow_core::workers::each(4, (0..4).collect(), |k: u64| {
            let from = 1 + (4 * round + k) * PART;
            try_all(from..from + PART);
            take()
        });
        for part in parts.expect("the numbers are as they should be, or it is written above") {
            sum.iter_mut().zip(part).for_each(|(sum, part)| sum.iter_mut().zip(part).for_each(|(sum, n)| *sum += n));
        }
        let mut lines = SOURCES.iter().zip(&sum).flat_map(|((_, text), used)| text.lines().zip(&used[1..]));
        if round >= often * 2 && lines.all(|(line, n)| !is_rule(line) || *n >= LEAST) {
            break;
        }
    }
    let (mut missing, mut without) = (Vec::new(), Vec::new());
    for ((name, text), used) in SOURCES.iter().zip(&sum) {
        for (line, n) in text.lines().zip(1..) {
            if is_rule(line) {
                if used[n] < LEAST {
                    missing.push(format!("{name}:{n}: {} times: {}", used[n], line.trim()));
                }
            } else if gives_something_else(line) {
                without.push(format!("{name}:{n}: {}", line.trim()));
            }
        }
    }
    assert!(without.is_empty(), "these look like rules and have no mark:\n{}", without.join("\n"));
    assert!(missing.is_empty(), "these rules were hardly tried:\n{}", missing.join("\n"));
}

/// Floats of 32 bits, alone and two in a word, and values of two words.
fn floats_in_halves() {
    for seed in 1..3000u64 {
        let mut w = World::new(seed);
        for _ in 0..3 {
            let x = w.int();
            let k = w.d.below(w.ints.len());
            let y = w.ints[k].clone();
            let q = w.question();
            let [a, b] = [0, 1].map(|k| w.reals[k].clone());
            let t = &mut w.t;
            let all = |f: &dyn Fn(usize) -> u64| (0..TRIES).map(f).collect::<Vec<u64>>();
            let some = |c: bool, x: u64, y: u64| if c { x } else { y };
            let (s, r) = (t.short(a.t), t.short(b.t));
            let (of_a, of_b) = (all(&|k| short(a.v[k])), all(&|k| short(b.v[k])));
            let choice = t.choose(q.t, a.t, b.t);
            let shorts = t.choose(q.t, s, r);
            let mut found = vec![
                (t.short(choice), all(&|k| some(q.v[k] != 0, of_a[k], of_b[k]))),
                (t.long(shorts), all(&|k| long(some(q.v[k] != 0, of_a[k], of_b[k])))),
                (t.long(r), all(&|k| b.v[k])),
            ];
            let (two, twice) = (t.two(s, r), t.scale(s, (1 << 32) + 1));
            found.push((two, all(&|k| of_a[k] | of_b[k] << 32)));
            found.push((twice, all(&|k| of_a[k] | of_a[k] << 32)));
            for k in [0, 1] {
                found.push((t.half(two, k), if k == 0 { of_a.clone() } else { of_b.clone() }));
                found.push((t.half(twice, k), of_a.clone()));
            }
            // Of a word that is loaded each half is loaded, and two that are stored next to each other are loaded as one.
            let (m, was) = w.memories[0].clone();
            let loaded = t.load(m, x.t, 8, &|_, _, _| false);
            found.extend([0, 1].map(|h| (t.half(loaded, h), all(&|k| was[k].read(x.v[k].wrapping_add(4 * u64::from(h)), 4)))));
            let next = t.plus(x.t, 4);
            let m = t.store(m, x.t, 4, s);
            let m = t.store(m, next, 4, r);
            found.push((t.load(m, x.t, 8, &|_, _, _| false), all(&|k| of_a[k] | of_b[k] << 32)));
            let pair = t.leaf();
            w.numbers.iter_mut().enumerate().for_each(|(k, n)| n.set_wide(pair, 2, [x.v[k], y.v[k], 0, 0]));
            let (low, high) = (t.word(pair, 0), t.word(pair, 1));
            let again = t.pair(low, high);
            let other = t.pair(high, x.t);
            found.extend([(t.word(again, 1), y.v.clone()), (t.word(other, 1), x.v.clone()), (t.word(other, 0), y.v.clone())]);
            for (t, v) in found {
                w.look(&Known { t, v }, false, "the float");
            }
        }
    }
}

/// A line that returns something that is no plain answer. These are known to be none of a rule: what is there already, or the operation as it is.
fn gives_something_else(line: &str) -> bool {
    const PLAIN: [&str; 34] = [
        "None",
        "None }",
        "false",
        "false }",
        "ones }",
        "true",
        "ALL",
        "ones",
        "*t",
        "a | b",
        "found",
        "self.make(s)",
        "t",
        "by",
        "self.op(Op::ShrS, [a, by, ZERO]) }",
        "self.op(Op::Choose, [c, a, b])",
        "match op {",
        "\"nothing\".into()",
        "format!(\"t{}\", x.0)",
        "Span { lo: s.hi().wrapping_neg(), more: s.more }",
        "Some(self)",
        "Some(other)",
        "other",
        "self",
        "Span::one(k)",
        "best",
        "is == holds",
        "self.assume(t, q, !holds)",
        "x",
        "*y",
        "*ones",
        "*x",
        "self.itself(t, x)",
        "f.clone()",
    ];
    let Some((_, what)) = line.split_once("return ") else { return false };
    if line.trim_start().starts_with("//") {
        return false;
    }
    let what = what.trim_end_matches([';', ',']);
    !PLAIN.contains(&what)
}

const LANES: [Lane; 6] = [Lane::U8, Lane::I16, Lane::I32, Lane::I64, Lane::F32, Lane::F64];
pub(super) const ALL_IS: [Is; 10] =
    [Is::Same, Is::Different, Is::Less, Is::LessOrSame, Is::More, Is::MoreOrSame, Is::Below, Is::BelowOrSame, Is::Above, Is::AboveOrSame];

/// The operations on lanes, with how many words each operand has in a vector of two words, and the result: 0 is none.
const LANE_OPS: [(LaneOp, [usize; 3], usize); 37] = {
    use LaneOp::*;
    [
        (Splat, [1, 0, 0], 2),
        (Add, [2, 2, 0], 2),
        (Sub, [2, 2, 0], 2),
        (AddSat, [2, 2, 0], 2),
        (SubSat, [2, 2, 0], 2),
        (Mul, [2, 2, 0], 2),
        (Div, [2, 2, 0], 2),
        (Min, [2, 2, 0], 2),
        (Max, [2, 2, 0], 2),
        (Same, [2, 2, 0], 2),
        (Less, [2, 2, 0], 2),
        (LessOrSame, [2, 2, 0], 2),
        (And, [2, 2, 0], 2),
        (Or, [2, 2, 0], 2),
        (Xor, [2, 2, 0], 2),
        (AndNot, [2, 2, 0], 2),
        (Shl, [2, 1, 0], 2),
        (ShrU, [2, 1, 0], 2),
        (ShrS, [2, 1, 0], 2),
        (Root, [2, 0, 0], 2),
        (Neg, [2, 0, 0], 2),
        (Abs, [2, 0, 0], 2),
        (Bits, [2, 0, 0], 1),
        (Shuffle, [2, 2, 0], 2),
        (Table, [2, 2, 0], 2),
        (Narrow, [2, 2, 0], 2),
        (WidenLow, [2, 0, 0], 2),
        (WidenHigh, [2, 0, 0], 2),
        (OfInt, [2, 0, 0], 2),
        (Low, [4, 0, 0], 2),
        (High, [4, 0, 0], 2),
        (Join, [2, 2, 0], 4),
        (Spread, [2, 0, 0], 2),
        (Blend, [2, 2, 2], 2),
        (Repeat, [1, 1, 0], 4),
        (Total, [2, 0, 0], 1),
        (TotalOfBoth, [2, 2, 0], 1),
    ]
};

/// Every meaning that an instruction may have, with the words of its operands and of its result.
pub(super) fn meanings() -> Vec<(Meaning, Vec<usize>, usize)> {
    use Meaning::{
        Ask, Choose, Divide, DivideWide, Extract, FromInt, High, HighOf, Insert, Lanes, Lengthen, PairOne, PairReal, PairShift, PairWhole,
        Pick, Product, Same, Shifted, Short, ShortOne, ShortPick, Shorten, ToInt, ZerosBelow, Zip,
    };
    let wholes = [
        Whole::Add,
        Whole::Sub,
        Whole::Mul,
        Whole::And,
        Whole::Or,
        Whole::Xor,
        Whole::Shl,
        Whole::ShrU,
        Whole::ShrS,
        Whole::Rotate,
        Whole::Rotate32,
    ];
    let mut all = Vec::new();
    for op in wholes {
        all.push((Meaning::Whole(op), vec![1, 1], 1));
        all.push((PairWhole(op), vec![2, 2], 2));
        all.push((PairShift(op, 9), vec![2], 2));
        for shift in [Whole::Shl, Whole::ShrU, Whole::ShrS, Whole::Rotate] {
            all.extend([1, 7, 63].map(|by| (Shifted { op, not: by == 7, shift, by }, vec![1, 1], 1)));
        }
    }
    for op in super::rules::REALS {
        all.extend([(Meaning::Real(op), vec![1, 1], 1), (Short(op), vec![1, 1], 1), (PairReal(op), vec![2, 2], 2)]);
    }
    for op in super::rules::ONES {
        all.extend([(Meaning::RealOne(op), vec![1], 1), (PairOne(op), vec![2], 2)]);
        if op != RealOne::Single {
            all.push((ShortOne(op), vec![1], 1));
        }
    }
    for (rest, zero) in [(false, false), (false, true), (true, false), (true, true)] {
        all.push((Divide { rest, small: false, zero }, vec![1, 1], 1));
    }
    all.extend([
        (DivideWide, vec![1, 1, 1], 1),
        (High { signed: true }, vec![1, 1], 1),
        (High { signed: false }, vec![1, 1], 1),
        (HighOf(0x5555_5555_5555_5556), vec![1], 1),
        (HighOf(-7), vec![1], 1),
        (ZerosBelow { zero: true }, vec![1], 1),
        (ZerosBelow { zero: false }, vec![1], 1),
        (Product { less: false }, vec![1, 1, 1], 1),
        (Product { less: true }, vec![1, 1, 1], 1),
        (FromInt, vec![1], 1),
        (ToInt, vec![1], 1),
        (Same, vec![1], 1),
        (Shorten, vec![1], 1),
        (Lengthen, vec![1], 1),
        (Zip, vec![1, 1], 1),
    ]);
    for more in [false, true] {
        all.extend([(Pick { more }, vec![1, 1], 1), (ShortPick { more }, vec![1, 1], 1)]);
    }
    for (from, width) in [(0, 8), (3, 5), (16, 16), (0, 32), (32, 32), (63, 1), (1, 63)] {
        for signed in [false, true] {
            all.push((Extract { signed, from, width }, vec![1], 1));
            all.push((Insert { signed, to: from, width }, vec![1], 1));
        }
    }
    let real = |is, not| Asks::Real { is, not };
    let mut asks: Vec<Asks> = [Is::Same, Is::Less, Is::LessOrSame].into_iter().flat_map(|is| [real(is, false), real(is, true)]).collect();
    asks.extend(ALL_IS.into_iter().flat_map(|is| [false, true].map(|and| Asks::Whole(Test { and, is, made: false }))));
    for asks in asks {
        all.push((Ask(asks), vec![1, 1], 1));
        all.extend([Other::Same, Other::Inc, Other::Inv, Other::Neg].map(|o| (Choose(asks, o), vec![1; 4], 1)));
    }
    for (op, args, words) in LANE_OPS {
        for lane in LANES {
            let real = matches!(lane, Lane::F32 | Lane::F64);
            let fits = match op {
                LaneOp::Div | LaneOp::Root => real,
                LaneOp::Neg | LaneOp::Abs => real,
                LaneOp::AddSat | LaneOp::SubSat => matches!(lane, Lane::U8 | Lane::I16),
                LaneOp::Shuffle | LaneOp::Table => lane == Lane::U8,
                LaneOp::Narrow => !matches!(lane, Lane::I64 | Lane::F64),
                LaneOp::WidenLow | LaneOp::WidenHigh => !matches!(lane, Lane::U8 | Lane::F32),
                LaneOp::OfInt => lane == Lane::F32,
                LaneOp::Low | LaneOp::High | LaneOp::Join | LaneOp::Repeat => lane == Lane::I64,
                LaneOp::Shl | LaneOp::ShrU | LaneOp::ShrS | LaneOp::Total | LaneOp::TotalOfBoth | LaneOp::Spread | LaneOp::Bits => !real,
                _ => true,
            };
            if !fits {
                continue;
            }
            let args: Vec<usize> = args.into_iter().filter(|n| *n > 0).collect();
            match op {
                LaneOp::Low | LaneOp::High | LaneOp::Join | LaneOp::Repeat => all.push((Lanes { op, lane, wide: true }, args, words)),
                _ => {
                    all.push((Lanes { op, lane, wide: false }, args.clone(), words));
                    if !matches!(op, LaneOp::Total | LaneOp::TotalOfBoth) {
                        let twice = |n: usize| if n == 2 { 4 } else { n };
                        all.push((Lanes { op, lane, wide: true }, args.into_iter().map(twice).collect(), twice(words)));
                    }
                }
            }
        }
    }
    all
}

/// What `sem.rs` makes of an instruction has the value that `meaning.rs` says, on which the machine code is tried, too.
#[test]
fn each_instruction_is_the_term_of_its_meaning() {
    let mut d = Dice(0x1357_9bdf_0246_8ace);
    for (meaning, sizes, words) in meanings() {
        let (mut had, mut ended) = (0, 0);
        for round in 0..400 {
            let mut t = Terms::new();
            let mut numbers = Numbers::default();
            let fixed = Fixed { secret: std::array::from_fn(|_| t.leaf()), held: t.leaf() };
            let around = Around { memory: t.leaf(), size: t.leaf(), own: t.leaf() };
            let float = matches!(
                meaning,
                Meaning::Real(_)
                    | Meaning::RealOne(_)
                    | Meaning::ToInt
                    | Meaning::Shorten
                    | Meaning::PairReal(_)
                    | Meaning::PairOne(_)
                    | Meaning::Pick { .. }
            ) || matches!(meaning, Meaning::Ask(Asks::Real { .. }) | Meaning::Choose(Asks::Real { .. }, _))
                || matches!(meaning, Meaning::Lanes { lane: Lane::F64, .. } | Meaning::Lanes { op: LaneOp::Splat, lane: Lane::F32, .. });
            let halves = meaning.short() && meaning != Meaning::Shorten
                || meaning == Meaning::Lengthen
                || matches!(meaning, Meaning::Lanes { op, lane: Lane::F32, .. } if op != LaneOp::Splat);
            let mut x = [[0u64; 4]; 4];
            let (mut args, mut values, mut wide) = (Vec::new(), Vec::new(), Vec::new());
            for (x, n) in x.iter_mut().zip(&sizes) {
                for w in &mut x[..*n] {
                    *w = match () {
                        () if float => d.float(),
                        () if halves => short(d.float()) | short(d.float()) << 32,
                        () if matches!(meaning, Meaning::Zip) => d.number() & 0xffff_ffff,
                        () => d.number(),
                    };
                }
                if meaning.short() && meaning != Meaning::Shorten || meaning == Meaning::Lengthen {
                    x[0] &= 0xffff_ffff;
                }
                // A constant has one word.
                if *n == 1 && (round + args.len()) % 3 == 0 {
                    args.push(Arg::Const(x[0]));
                    continue;
                }
                args.push(Arg::Value(values.len() as u32));
                // A vector may be one of constants, which for operations on bits are often those of the sign.
                if *n > 1 && (round + args.len()) % 3 == 0 {
                    if round % 2 == 0 && !halves {
                        *x = x.map(|_| if round % 4 == 0 { 1 << 63 } else { u64::MAX >> 1 });
                        x[*n..].fill(0);
                    }
                    let parts = x.map(|k| t.constant(k));
                    let two = [t.pair(parts[0], parts[1]), t.pair(parts[2], parts[3])];
                    values.push(if *n == 2 { two[0] } else { t.pair(two[0], two[1]) });
                } else {
                    let leaf = t.leaf();
                    numbers.set_wide(leaf, *n, *x);
                    values.push(leaf);
                }
                wide.push(*n as u8);
            }
            // Where a vector may have two words or a number one: an operand of one word is the number in both.
            let to = values.len() as u32;
            wide.push(words as u8);
            values.push(NONE);
            let f = Function { name: String::new(), words: wide.clone(), params: Vec::new(), blocks: Vec::new() };
            let i = super::graphs::inst(Does::Compute, meaning, &args, &[to]);
            let mut sem = Sem { t: &mut t, wide: &wide, fixed: &fixed, around, apart: &|_, _, _| false };
            let did = sem.run(&f, &i, &values).unwrap_or_else(|e| panic!("{meaning:?}: {e}"));
            let gives = meaning.gives(&x, false);
            if let Some(e) = &did.event {
                assert_eq!(e.what, What::Unless, "{meaning:?}");
                let goes_on = numbers.word(&t, e.args[0]) != 0;
                assert_eq!(goes_on, gives != Gives::End, "{meaning:?} of {x:x?}");
            }
            let Gives::Value(right) = gives else {
                ended += 1;
                continue;
            };
            had += 1;
            let like = meaning.like();
            let is = numbers.words(&t, did.results[0]);
            let (is, right) = if matches!(like, Like::Bits) { (is, right) } else { (tidy_all(like, is), tidy_all(like, right)) };
            assert_eq!(is[..words], right[..words], "{meaning:?} of {x:x?}: {}", t.shown(did.results[0], 6));
        }
        assert!(had >= 100, "{meaning:?} had a value {had} times and none {ended} times");
    }
}
