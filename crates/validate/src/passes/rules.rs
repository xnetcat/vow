//! Tries the rules of `terms.rs` on numbers: whatever is built of random operations has the value that they give one after the other.

use super::bits::Bits;
use super::facts::{Facts, Span};
use super::terms::{Map, Node, OneK, Op, RealK, Terms, WholeK, HALF, T};
use crate::meaning::{double, double_one, Real, RealOne, Whole};

pub(super) struct Dice(pub(super) u64);

impl Dice {
    pub(super) fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }
    pub(super) fn below(&mut self, n: usize) -> usize {
        (self.next() >> 33) as usize % n
    }
    /// Mostly numbers near those where something changes.
    pub(super) fn number(&mut self) -> u64 {
        let n = self.next();
        match self.below(8) {
            0 => n % 5,
            1 => (n % 5).wrapping_neg(),
            2 => (1u64 << (n & 63)).wrapping_add(n >> 60).wrapping_sub(4),
            3 => HALF.wrapping_add(n >> 61).wrapping_sub(4),
            4 => n >> (n & 63),
            5 => (n as i64 >> (n & 63)) as u64,
            6 => n % 1000,
            _ => n,
        }
    }
    fn float(&mut self) -> u64 {
        const SOME: [f64; 14] =
            [0.0, -0.0, 1.0, -1.0, 2.0, 0.5, 3.0, 1e300, 1e-310, f64::INFINITY, f64::NEG_INFINITY, f64::NAN, 1.5, -7.25];
        match self.below(3) {
            0 => ((self.number() as i64) as f64).to_bits(),
            _ => tidy(SOME[self.below(SOME.len())].to_bits()),
        }
    }
}

fn tidy(bits: u64) -> u64 {
    if f64::from_bits(bits).is_nan() {
        0x7ff8 << 48
    } else {
        bits
    }
}

fn long(bits: u64) -> u64 {
    tidy(f64::from(f32::from_bits(bits as u32)).to_bits())
}

fn short(bits: u64) -> u64 {
    let s = f64::from_bits(bits) as f32;
    if s.is_nan() { 0x7fc0_0000 } else { s.to_bits() }.into()
}

/// The value of `t`, if these are those of the leaves.
pub(super) fn value(terms: &Terms, t: T, leaves: &Map<T, u64>) -> u64 {
    let of = |t: T| value(terms, t, leaves);
    let f = f64::from_bits;
    match terms.node(t) {
        Node::Const(k) => k,
        Node::Leaf(_) => leaves[&t],
        Node::Off(x, k) => of(x).wrapping_add(k),
        Node::Plus(rest, x, by) => of(rest).wrapping_add(of(x).wrapping_mul(by)),
        Node::In(x, lo, len) => (of(x).wrapping_sub(lo) < len).into(),
        Node::Load(..) | Node::Store(..) => unreachable!("no memory here"),
        Node::Op(op, [x, y, z]) => {
            let (a, b) = (of(x), of(y));
            let signed = |a: u64, b: u64| i128::from(a as i64) * i128::from(b as i64);
            match op {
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
                Op::Div if b == 0 => 0,
                Op::Div => (a as i64).wrapping_div(b as i64) as u64,
                Op::Zeros | Op::ZerosOr => a.trailing_zeros().into(),
                Op::Less => ((a as i64) < b as i64).into(),
                Op::Below => (a < b).into(),
                Op::Equal => (f(a) == f(b)).into(),
                Op::LessF => (f(a) < f(b)).into(),
                Op::LessOrEqualF => (f(a) <= f(b)).into(),
                Op::Choose => {
                    if a == 0 {
                        of(z)
                    } else {
                        b
                    }
                }
                Op::Real(RealK(op)) => tidy(double(op, a, b)),
                Op::One(OneK(op)) => tidy(double_one(op, a)),
                Op::FromInt => (a as i64 as f64).to_bits(),
                Op::ToInt => f(a) as i64 as u64,
                Op::Short => short(a),
                Op::Long => long(a),
                Op::Fits(WholeK(op)) => fits(op, a, b).into(),
                Op::DivWide | Op::Pair | Op::Word(_) | Op::Lanes(..) => unreachable!("not made here"),
            }
        }
    }
}

fn fits(op: Whole, a: u64, b: u64) -> bool {
    let (a, b) = (i128::from(a as i64), i128::from(b as i64));
    let exact = match op {
        Whole::Add => a + b,
        Whole::Sub => a - b,
        _ => a * b,
    };
    i64::try_from(exact).is_ok()
}

const REALS: [Real; 6] = [Real::Add, Real::Sub, Real::Mul, Real::Div, Real::Min, Real::Max];
const ONES: [RealOne; 8] =
    [RealOne::Root, RealOne::Abs, RealOne::Neg, RealOne::Down, RealOne::Up, RealOne::Cut, RealOne::Nearest, RealOne::Single];

/// One operation on some of the values, each of which is there for several choices of the numbers that come in.
fn step(t: &mut Terms, d: &mut Dice, all: &[(T, Vec<u64>)], reals: &[(T, Vec<u64>)]) -> (T, Vec<u64>, bool) {
    let n = all[0].1.len();
    let pick = |d: &mut Dice| all[all.len() - 1 - d.below(all.len().min(10))].clone();
    let (a, b) = (pick(d), pick(d));
    // A constant is what most rules are about.
    let b = if d.below(3) > 0 {
        let k = d.number();
        (t.constant(k), vec![k; n])
    } else {
        b
    };
    let two = |f: &dyn Fn(u64, u64) -> u64| (0..n).map(|k| f(a.1[k], b.1[k])).collect::<Vec<u64>>();
    let small = b.1[0] & 63;
    let of = |x: &(T, Vec<u64>), f: &dyn Fn(u64) -> u64| x.1.iter().map(|x| f(*x)).collect::<Vec<u64>>();
    let signed = |a: u64, b: u64| i128::from(a as i64) * i128::from(b as i64);
    let f = f64::from_bits;
    let whole = |(t, v)| (t, v, false);
    match d.below(38) {
        0 | 1 => whole((t.add(a.0, b.0), two(&|a, b| a.wrapping_add(b)))),
        2 | 3 => whole((t.sub(a.0, b.0), two(&|a, b| a.wrapping_sub(b)))),
        4 | 5 => whole((t.mul(a.0, b.0), two(&|a, b| a.wrapping_mul(b)))),
        6 => whole((t.and(a.0, b.0), two(&|a, b| a & b))),
        7 => {
            let mask = [1, 7, 0xff, 0xffff_ffff, !7, !0xffff, 0xff00][d.below(7)];
            whole((t.and_const(a.0, mask), of(&a, &|a| a & mask)))
        }
        8 => whole((t.or(a.0, b.0), two(&|a, b| a | b))),
        9 => whole((t.xor(a.0, b.0), two(&|a, b| a ^ b))),
        10 => whole((t.shl(a.0, b.0), two(&|a, b| a << (b & 63)))),
        11 | 12 => whole((t.shr_u(a.0, b.0), two(&|a, b| a >> (b & 63)))),
        13 | 14 => whole((t.shr_s(a.0, b.0), two(&|a, b| (a as i64 >> (b & 63)) as u64))),
        15 => {
            let w = [8, 16, 32, 1, 5, 63][d.below(6)];
            whole((t.signed(a.0, w), of(&a, &|a| ((a << (64 - w)) as i64 >> (64 - w)) as u64)))
        }
        16 => whole((t.rotate(a.0, b.0), two(&|a, b| a.rotate_left((b & 63) as u32)))),
        17 => whole((t.rotate32(a.0, b.0), two(&|a, b| (a as u32).rotate_left((b & 31) as u32).into()))),
        18 => whole((t.high(a.0, b.0, true), two(&|a, b| (signed(a, b) >> 64) as u64))),
        19 => whole((t.high(a.0, b.0, false), two(&|a, b| ((u128::from(a) * u128::from(b)) >> 64) as u64))),
        20 if b.1.iter().all(|b| *b != 0) => {
            if small < 32 {
                whole((t.div(a.0, b.0), two(&|a, b| (a as i64).wrapping_div(b as i64) as u64)))
            } else {
                whole((t.rem(a.0, b.0), two(&|a, b| (a as i64).wrapping_rem(b as i64) as u64)))
            }
        }
        21 => whole((t.zeros(a.0, false), of(&a, &|a| a.trailing_zeros().into()))),
        22 => whole((t.same(a.0, b.0), two(&|a, b| (a == b).into()))),
        23 => whole((t.less(a.0, b.0, true), two(&|a, b| ((a as i64) < b as i64).into()))),
        24 => whole((t.less(a.0, b.0, false), two(&|a, b| (a < b).into()))),
        25 => whole((t.less(b.0, a.0, true), two(&|a, b| ((a as i64) > b as i64).into()))),
        26 => whole((t.less(b.0, a.0, false), two(&|a, b| (a > b).into()))),
        27 | 28 => {
            // Between two of them, by a question that is among the last ones.
            let (q, c) = match all.iter().rev().find(|x| x.1.iter().all(|x| *x < 2)) {
                Some(q) => q.clone(),
                None => (t.same(a.0, b.0), two(&|a, b| (a == b).into())),
            };
            let not = t.not(q);
            let (q, turned) = if d.below(2) == 0 { (q, false) } else { (not, true) };
            let v = (0..n).map(|k| if (c[k] != 0) != turned { a.1[k] } else { b.1[k] }).collect();
            whole((t.choose(q, a.0, b.0), v))
        }
        34 | 35 => {
            let op = [Whole::Add, Whole::Sub, Whole::Mul][d.below(3)];
            whole((t.fits(op, a.0, b.0), two(&|a, b| fits(op, a, b).into())))
        }
        36 if small < 16 => whole((t.two(a.0, a.0), of(&a, &|a| a & 0xffff_ffff | a << 32))),
        36 => whole((t.two(a.0, b.0), two(&|a, b| a & 0xffff_ffff | b << 32))),
        37 => match t.floats(a.0) {
            Some([low, _]) if small < 32 => whole((low, of(&a, &|a| a & 0xffff_ffff))),
            Some([_, high]) => whole((high, of(&a, &|a| a >> 32))),
            None if small < 32 => whole((t.half(a.0, 0), of(&a, &|a| a & 0xffff_ffff))),
            None => whole((t.half(a.0, 1), of(&a, &|a| a >> 32))),
        },
        29 => (t.float_of(a.0), of(&a, &|a| (a as i64 as f64).to_bits()), true),
        // All that is no number is the same one here.
        30 if a.1.iter().all(|a| !f32::from_bits(*a as u32).is_nan()) => (t.long(a.0), of(&a, &long), true),
        _ => {
            let pick = |d: &mut Dice| reals[reals.len() - 1 - d.below(reals.len().min(8))].clone();
            let (a, mut b) = (pick(d), pick(d));
            if d.below(2) == 0 {
                let k = d.float();
                b = (t.constant(k), vec![k; n]);
            }
            let two = |f: &dyn Fn(u64, u64) -> u64| (0..n).map(|k| f(a.1[k], b.1[k])).collect::<Vec<u64>>();
            match d.below(9) {
                8 => {
                    let q = t.asks_float(Op::LessF, a.0, b.0);
                    let v = (0..n).map(|k| if f(a.1[k]) < f(b.1[k]) { b.1[k] } else { a.1[k] }).collect();
                    (t.choose(q, b.0, a.0), v, true)
                }
                0..=2 => {
                    let op = REALS[d.below(6)];
                    let (x, y) = if d.below(4) == 0 { (&b, &a) } else { (&a, &b) };
                    let v = (0..n).map(|k| tidy(double(op, x.1[k], y.1[k]))).collect();
                    (t.real(op, x.0, y.0), v, true)
                }
                3 | 4 => {
                    let op = ONES[d.below(8)];
                    (t.one(op, a.0), of(&a, &|x| tidy(double_one(op, x))), true)
                }
                5 => whole((t.short(a.0), of(&a, &short))),
                6 => whole((t.int_of(a.0), of(&a, &|a| f(a) as i64 as u64))),
                _ => match d.below(3) {
                    0 => whole((t.asks_float(Op::Equal, a.0, b.0), two(&|a, b| (f(a) == f(b)).into()))),
                    1 => whole((t.asks_float(Op::LessF, a.0, b.0), two(&|a, b| (f(a) < f(b)).into()))),
                    _ => whole((t.asks_float(Op::LessOrEqualF, a.0, b.0), two(&|a, b| (f(a) <= f(b)).into()))),
                },
            }
        }
    }
}

#[test]
fn terms_have_the_value_of_what_they_were_made_of() {
    const TRIES: usize = 12;
    for seed in 1..6000u64 {
        let mut d = Dice(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15));
        let mut t = Terms::new();
        let mut leaves: Vec<Map<T, u64>> = vec![Map::default(); TRIES];
        let (mut all, mut reals) = (Vec::new(), Vec::new());
        for k in 0..6 {
            let x = t.leaf();
            let mut v: Vec<u64> = (0..TRIES).map(|_| if k < 4 { d.number() } else { d.float() }).collect();
            if k == 5 {
                // One that has 32 bits, which is known.
                t.has_single(x);
                v.iter_mut().for_each(|v| *v = tidy(double_one(RealOne::Single, *v)));
            }
            v.iter().zip(&mut leaves).for_each(|(v, l)| {
                l.insert(x, *v);
            });
            if k < 4 { &mut all } else { &mut reals }.push((x, v));
        }
        for at in 0..40 {
            let (x, v, real) = step(&mut t, &mut d, &all, &reals);
            for (v, l) in v.iter().zip(&leaves) {
                let is = value(&t, x, l);
                assert_eq!(is, *v, "seed {seed}, step {at}: {:?} of {:?}", t.node(x), t.shown(x, 6));
                assert_eq!(is & !t.ones(x), 0, "seed {seed}, step {at}: the bits of {}", t.shown(x, 6));
            }
            if real { &mut reals } else { &mut all }.push((x, v));
        }
    }
}

/// What has one name in [`Bits`] has one value, and the ways to write something in bits that the passes choose from have one name.
#[test]
fn what_is_the_same_bit_by_bit_has_the_same_value() {
    const TRIES: usize = 8;
    let mut alike = 0;
    for seed in 1..4000u64 {
        let mut d = Dice(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15));
        let (mut t, mut bits) = (Terms::new(), Bits::default());
        let mut all: Vec<(T, Vec<u64>)> = Vec::new();
        for _ in 0..3 {
            all.push((t.leaf(), (0..TRIES).map(|_| d.number()).collect()));
        }
        let reals = [(t.leaf(), (0..TRIES).map(|_| d.float()).collect())];
        let mut leaves: Vec<Map<T, u64>> = vec![Map::default(); TRIES];
        for (x, v) in all.iter().chain(&reals) {
            v.iter().zip(&mut leaves).for_each(|(v, l)| {
                l.insert(*x, *v);
            });
        }
        for _ in 0..30 {
            // Mostly on bits.
            let next = if d.below(3) == 0 {
                step(&mut t, &mut d, &all, &reals)
            } else {
                let pick = |d: &mut Dice| all[all.len() - 1 - d.below(all.len().min(8))].clone();
                let (a, b) = (pick(&mut d), pick(&mut d));
                let two = |f: &dyn Fn(u64, u64) -> u64| (0..TRIES).map(|k| f(a.1[k], b.1[k])).collect::<Vec<u64>>();
                let k = d.below(64) as u64;
                let by = t.constant(k);
                let (x, v) = match d.below(7) {
                    0 | 1 => (t.xor(a.0, b.0), two(&|a, b| a ^ b)),
                    2 => (t.and(a.0, b.0), two(&|a, b| a & b)),
                    3 => (t.or(a.0, b.0), two(&|a, b| a | b)),
                    4 => (t.rotate(a.0, by), two(&|a, _| a.rotate_left(k as u32))),
                    5 => (t.shr_u(a.0, by), two(&|a, _| a >> k)),
                    _ => (t.shl(a.0, by), two(&|a, _| a << k)),
                };
                (x, v, false)
            };
            if !next.2 {
                all.push((next.0, next.1));
            }
        }
        let one: Vec<T> = all.iter().map(|(x, _)| bits.of(&mut t, *x)).collect();
        // The values of the names that were made.
        for (x, form) in bits.names() {
            for l in &mut leaves {
                let product = |all: &[(T, u32)], mask: u64| all.iter().fold(mask, |m, (x, k)| m & value(&t, *x, l).rotate_left(*k));
                let v = form.iter().fold(0, |sum, (all, mask)| sum ^ product(all, *mask));
                l.insert(x, v);
            }
        }
        for ((x, v), y) in all.iter().zip(&one) {
            alike += usize::from(x != y);
            for (v, l) in v.iter().zip(&leaves) {
                assert_eq!(value(&t, *y, l), *v, "seed {seed}: {} as {}", t.shown(*x, 6), t.shown(*y, 6));
            }
        }
    }
    assert!(alike > 10_000, "{alike}");
}

#[test]
fn bits_that_are_written_in_several_ways() {
    let (mut t, mut bits) = (Terms::new(), Bits::default());
    let [e, f, g] = [(); 3].map(|()| t.leaf());
    let rotate = |t: &mut Terms, x: T, k: u64| {
        let k = t.constant(k);
        t.rotate(x, k)
    };
    // The choice of SHA-2.
    let not = t.constant(u64::MAX);
    let not = t.xor(e, not);
    let (a, b, c) = (t.and(e, f), t.and(not, g), t.xor(f, g));
    let (one, other) = (t.xor(a, b), t.and(e, c));
    let other = t.xor(g, other);
    assert!(bits.same(&mut t, one, other));
    // Its majority.
    let (ab, ac, bc) = (t.and(e, f), t.and(e, g), t.and(f, g));
    let one = t.xor(ab, ac);
    let one = t.xor(one, bc);
    let (either, both) = (t.or(e, f), t.and(e, f));
    let other = t.and(either, g);
    let other = t.or(other, both);
    assert!(bits.same(&mut t, one, other));
    // Three rotations, one after the other.
    let all = [50, 46, 23].map(|k| rotate(&mut t, e, k));
    let one = t.xor(all[0], all[1]);
    let one = t.xor(one, all[2]);
    let x = rotate(&mut t, e, 41);
    let x = t.xor(x, e);
    let x = rotate(&mut t, x, 60);
    let x = t.xor(x, e);
    let other = rotate(&mut t, x, 50);
    assert!(bits.same(&mut t, one, other));
    let wrong = rotate(&mut t, x, 51);
    assert!(!bits.same(&mut t, one, wrong));
    // In a sum the rotated value is two parts.
    let (one, other) = (t.add(one, f), t.add(other, f));
    assert!(bits.same(&mut t, one, other));
}

/// All divisors up to some thousand and those around the powers of two, by the product that the passes make.
#[test]
fn quotients_by_a_constant_are_one_term() {
    let mut t = Terms::new();
    let n = t.leaf();
    let near = (13..63).flat_map(|k| (-3..=3).map(move |d| (1i64 << k) + d));
    let shift = |t: &mut Terms, q: T, k: u64| {
        let k = t.constant(k);
        t.shr_s(q, k)
    };
    for d in (3..5000i64).chain(near).flat_map(|d| [d, -d]).filter(|d| !d.unsigned_abs().is_power_of_two()) {
        let size = u128::from(d.unsigned_abs());
        // The least shift for which it is right (Hacker's Delight, 10-1).
        let (m, k) = (0..63)
            .find_map(|k| {
                let p = 1u128 << (64 + k);
                let m = p / size + 1;
                (m * size - p <= 1 << (k + 1) && (d > 0 || m * size - p < 1 << (k + 1))).then_some((m, k))
            })
            .expect("there is one");
        let m = if d > 0 { m as i128 } else { -(m as i128) };
        for wrong in [0, 1, -1] {
            let low = t.constant((m + wrong) as u64);
            let mut q = t.high(n, low, true);
            // Which has 65 bits.
            if i64::try_from(m + wrong).is_err() {
                q = if d > 0 { t.add(q, n) } else { t.sub(q, n) };
            }
            let q = shift(&mut t, q, k);
            let by = t.constant(63);
            let sign = t.shr_u(q, by);
            let made = t.add(q, sign);
            let divisor = t.constant(d as u64);
            let quotient = t.div(n, divisor);
            if wrong == 0 {
                assert_eq!(made, quotient, "n / {d}: {}", t.shown(made, 8));
            } else if made == quotient {
                // It may be right as well: then it is for the numbers at the ends and around the multiples of `d`.
                for x in [
                    i64::MIN,
                    i64::MAX,
                    i64::MIN / d * d,
                    i64::MAX / d * d,
                    i64::MAX / d * d - 1,
                    i64::MIN / d * d + 1,
                    d,
                    -d,
                    d - 1,
                    1 - d,
                ] {
                    let leaves = Map::from_iter([(n, x as u64)]);
                    let q = (i128::from(x) * (m + wrong)) >> (64 + k);
                    assert_eq!(q as i64 + i64::from(q < 0), x.wrapping_div(d), "{x} / {d} with {wrong} more");
                    assert_eq!(value(&t, made, &leaves), x.wrapping_div(d) as u64);
                }
            }
        }
    }
}

/// What is added for a negative number comes from its sign, by a choice or by a shift.
#[test]
fn quotients_by_a_power_of_two_are_one_term() {
    let mut t = Terms::new();
    let n = t.leaf();
    let last = t.constant(63);
    for k in 1..63u32 {
        let sign = t.shr_s(n, last);
        let by = t.constant(k.into());
        let divisor = t.constant(1 << k);
        let (quotient, rest) = (t.div(n, divisor), t.rem(n, divisor));
        for j in 1..64u32 {
            let shifted = t.shr_const(sign, j);
            for x in [0, 1, -1, i64::MIN, i64::MAX] {
                assert_eq!(value(&t, shifted, &Map::from_iter([(n, x as u64)])), (x >> 63) as u64 >> j, "{x}, {j}");
            }
            let sum = t.add(n, shifted);
            let made = t.shr_s(sum, by);
            assert_eq!(made == quotient, j == 64 - k, "n / 2^{k} with {j}: {}", t.shown(made, 8));
        }
        let (not_negative, more) = (t.inside(n, 0, 1 << 63), t.plus(n, (1 << k) - 1));
        let shifted = t.shr_const(sign, 64 - k);
        for sum in [t.choose(not_negative, n, more), t.add(n, shifted)] {
            assert_eq!(t.shr_s(sum, by), quotient, "n / 2^{k}");
            let q = t.shr_u(sum, by);
            let whole = t.shl(q, by);
            assert_eq!(t.sub(n, whole), rest, "n % 2^{k}");
        }
    }
}

/// Facts that hold for some numbers must not say anything of them that is not so.
#[test]
fn facts_hold_for_the_numbers_they_were_taken_from() {
    let mut decided = [0; 3];
    for seed in 1..4000u64 {
        let mut d = Dice(seed.wrapping_mul(0xd134_2543_de82_ef95));
        let mut t = Terms::new();
        let mut leaves = Map::default();
        let (mut all, mut reals) = (Vec::new(), Vec::new());
        for k in 0..5 {
            let (x, v) = (t.leaf(), if k == 4 { d.float() } else { d.number() });
            leaves.insert(x, v);
            if k == 4 { &mut reals } else { &mut all }.push((x, vec![v]));
        }
        let mut facts = Facts::default();
        let mut marks = Vec::new();
        for at in 0..60 {
            // Mostly comparisons with what is near.
            if at % 3 == 0 {
                let (a, b) = (all[d.below(all.len())].clone(), all[d.below(all.len())].clone());
                let j = d.number() % 9;
                let (x, y) = (t.plus(a.0, j.wrapping_sub(4)), if d.below(3) == 0 { t.constant(b.1[0]) } else { b.0 });
                let q = match d.below(3) {
                    0 => t.same(x, y),
                    k => t.less(x, y, k == 1),
                };
                let v = value(&t, q, &leaves);
                all.push((q, vec![v]));
            }
            let (x, v, real) = step(&mut t, &mut d, &all, &reals);
            let v = v[0];
            for x in [x, all[all.len() - 1].0] {
                let v = value(&t, x, &leaves);
                assert!(facts.span(&t, x).has(v), "seed {seed}, step {at}: {:?} for {v:#x}: {}", facts.span(&t, x), t.shown(x, 6));
                let y = facts.reduce(&mut t, x, &mut Map::default());
                // `ZerosOr` is not asked for 0.
                assert_eq!(value(&t, y, &leaves), v, "seed {seed}, step {at}: {}\nis {}", t.shown(x, 6), t.shown(y, 6));
                if t.ones(x) == 1 {
                    let is = facts.decide(&t, x);
                    decided[is.map_or(0, |b| 1 + usize::from(b))] += 1;
                    assert!(is.is_none_or(|b| b == (v != 0)), "seed {seed}, step {at}: {} is {v}", t.shown(x, 6));
                }
            }
            if t.ones(x) == 1 && d.below(2) == 0 {
                marks.push(facts.mark());
                assert!(facts.assume(&mut t, x, v != 0), "seed {seed}, step {at}: {} is {v}", t.shown(x, 6));
            }
            let q = all[all.len() - 1].clone();
            if t.ones(q.0) == 1 && d.below(2) == 0 {
                assert!(facts.assume(&mut t, q.0, q.1[0] != 0), "seed {seed}, step {at}: {} is {:?}", t.shown(q.0, 6), q.1);
            }
            if real { &mut reals } else { &mut all }.push((x, vec![v]));
            let other = d.number();
            if d.below(12) == 0 && !marks.is_empty() {
                // Back to an earlier point: what holds there holds for the same numbers.
                facts.undo(marks[other as usize % marks.len()]);
                marks.clear();
            }
        }
    }
    assert!(decided.iter().all(|n| *n > 1000), "{decided:?}");
}

/// `((x % d) + d + c) / d` by a product that is right for the few numbers that this can be, multiplied out: the factor of `x` may wrap or have
/// parts of its own.
#[test]
fn a_quotient_of_what_a_division_left() {
    let mut other = 0;
    for seed in 1..3000u64 {
        let mut dice = Dice(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15));
        let (mut t, facts) = (Terms::new(), Facts::default());
        let x = t.leaf();
        let (by, more) = (dice.number() | 1, dice.number());
        let n = t.scale(x, by);
        let n = t.plus(n, more);
        let d = 3 + dice.below(9000) as u64;
        if d.is_power_of_two() {
            continue;
        }
        let divisor = t.constant(d);
        let rest = t.rem(n, divisor);
        let n = t.plus(rest, d + dice.below(3) as u64);
        // `m * d = 2^p + e` with `e < d` is right for numbers up to `3 * d` if `3 * d * e < 2^p`.
        let p = 2 * (64 - d.leading_zeros()) + 2;
        let m = (1u64 << p) / d + 1;
        // The least one, as the passes have it.
        let (m, p) = (m >> m.trailing_zeros(), p - m.trailing_zeros());
        for wrong in [0, 1, u64::MAX] {
            let product = t.scale(n, m.wrapping_add(wrong));
            let q = t.shr_const(product, p);
            let made = facts.quotient(&mut t, q);
            let quotient = t.div(n, divisor);
            let quotient = facts.quotient(&mut t, quotient);
            assert!(wrong != 0 || made == quotient, "seed {seed}, / {d}: {}", t.shown(made, 8));
            other += usize::from(made != quotient);
            for _ in 0..20 {
                let leaves = Map::from_iter([(x, dice.number())]);
                assert_eq!(value(&t, made, &leaves), value(&t, q, &leaves), "seed {seed}, / {d} with {wrong} more");
            }
        }
    }
    assert!(other > 1000, "{other}");
}

/// `(n - n / 3 * 3) * 2^32 + y`, where a part of `n` has the factor 2^32 and is gone: `y` counts for itself, not as that part.
#[test]
fn a_part_that_wraps_away_is_none() {
    let (mut t, facts) = (Terms::new(), Facts::default());
    let [x, y, z] = [(); 3].map(|()| t.leaf()).map(|x| t.and_const(x, 0xffff_ffff));
    let n = t.add_times(x, z, 1 << 32);
    let d = t.constant(3);
    let q = t.div(n, d);
    let three = t.scale(q, 3);
    let rest = t.sub(n, three);
    let both = t.scale(rest, 1 << 32);
    let both = t.add(both, y);
    assert!(facts.span(&t, both).has((2 << 32) + 0xffff_ffff));
}

/// The state of a generator of numbers, `s = (1366 * s + 150889) % 714025`, and digits of it. The passes divide by products that are right for
/// numbers below 714025 only, and keep `1366 * s` instead of `s`.
#[test]
fn a_row_of_divisions() {
    let mut t = Terms::new();
    let mut facts = Facts::default();
    let x = t.leaf();
    let state = t.scale(x, 1366);
    assert!(facts.is_in(&mut t, state, Span { lo: 0, more: 975_356_784 }));
    let rest = |t: &mut Terms, n: T, d: u64| {
        let by = t.constant(d);
        let q = t.div(n, by);
        t.add_times(n, q, d.wrapping_neg())
    };
    let n = t.plus(state, 150_889);
    let next = rest(&mut t, n, 714_025);
    assert_eq!(facts.span(&t, next), Span { lo: 0, more: 714_024 });
    let next = t.scale(next, 1366);
    assert_eq!(facts.span(&t, next), Span { lo: 0, more: 975_356_784 });
    let digits = rest(&mut t, n, 714_025);
    let digits = rest(&mut t, digits, 100);
    assert_eq!(facts.span(&t, digits), Span { lo: 0, more: 99 });
    let five = t.constant(5);
    let old = t.div(digits, five);
    let old = facts.reduce(&mut t, old, &mut Map::default());
    for (m, right) in [(103, true), (104, false), (102, false), (110, false)] {
        let (product, k) = (t.scale(digits, m), t.constant(9));
        let new = t.shr_u(product, k);
        let new = facts.reduce(&mut t, new, &mut Map::default());
        assert_eq!(old == new, right, "{m}: {}", t.shown(new, 9));
        assert_eq!((0..100).all(|n| (n * m) >> 9 == n / 5), right, "{m}");
    }
    // Of a negative number the rest is one, too.
    let y = t.leaf();
    let rest = rest(&mut t, y, 10);
    assert_eq!(facts.span(&t, rest), Span { lo: 9u64.wrapping_neg(), more: 18 });
}

#[test]
fn the_lowest_bits_of_a_shifted_number() {
    let mut t = Terms::new();
    let mut dice = Dice(7);
    let y = t.leaf();
    let shifted = |t: &mut Terms, k: u64| {
        let k = t.constant(k);
        t.shr_u(y, k)
    };
    for (i, k) in (0..63).flat_map(|i| (1..64 - i).map(move |k| (i, k))) {
        let (near, far) = (shifted(&mut t, i), shifted(&mut t, i + k));
        for times in [1, 5, 3u64.wrapping_neg()] {
            let all = t.scale(near, times);
            let made = t.add_times(all, far, (times << k).wrapping_neg());
            let low = t.and_const(near, u64::MAX >> (64 - k));
            let bits = t.scale(low, times);
            // The factor is still known, and the highest bit is a question.
            if i + k < 63 && (times << k) as i64 >> k == times as i64 {
                assert_eq!(made, bits, "{i} {k} {times}");
            }
            for number in [0, u64::MAX, dice.next(), dice.next()] {
                let of = |t: &Terms, x: T| value(t, x, &Map::from_iter([(y, number)]));
                let right = ((number >> i) & (u64::MAX >> (64 - k))).wrapping_mul(times);
                assert_eq!((of(&t, made), of(&t, bits)), (right, right), "{number:#x} {i} {k} {times}");
            }
        }
    }
}
