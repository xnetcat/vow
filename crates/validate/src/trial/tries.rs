//! The values on which the code of an instruction runs: such that another operation, another order of the operands, or a way
//! through the code that is missing gives something else. Numbers that mean nothing do for most; the others are at the ends of what there
//! is, equal, or no numbers.

use super::lanes::put;
use crate::meaning::{Asks, Lane, LaneOp, Meaning, Real, RealOne, Whole, Words};

/// The operands of a [`Meaning`], while values are chosen for them.
#[derive(Clone, Copy, Debug)]
pub(super) struct Operands {
    pub(super) all: [Words; super::MOST],
    /// Those that are constants, one bit each.
    pub(super) fixed: u8,
    /// The first one that is the same value.
    pub(super) same: [u8; super::MOST],
    /// Which of them the operands of the meaning are.
    pub(super) slots: [u8; 4],
}

impl Operands {
    /// The constant that operand `slot` is.
    fn known(&self, slot: usize) -> Option<u64> {
        let k = self.slots[slot];
        (self.fixed >> k & 1 == 1).then_some(self.all[usize::from(k)][0])
    }

    fn put(&mut self, slot: usize, words: Words) {
        let first = self.same[usize::from(self.slots[slot])];
        for k in (0..super::MOST).filter(|k| self.same[*k] == first && self.fixed >> k & 1 == 0) {
            self.all[k] = words;
        }
    }

    fn number(&mut self, slot: usize, n: u64) {
        self.put(slot, [n; 4]);
    }

    fn two(&mut self, (a, b): (u64, u64)) {
        // If they are the same one, it is the first.
        self.number(1, b);
        self.number(0, a);
    }
}

/// A number without a meaning, the same each time.
pub(super) const fn noise(n: u64) -> u64 {
    let x = (n + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    let x = (x ^ x >> 30).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    let x = (x ^ x >> 27).wrapping_mul(0x94D0_49BB_1331_11EB);
    x ^ x >> 31
}

/// The first ones, for the rounds: 32 for each two.
static NOISE: [u64; 128] = {
    let mut all = [0; 128];
    let mut k = 0;
    while k < all.len() {
        all[k] = noise(k as u64);
        k += 1;
    }
    all
};

const MIN: u64 = 1 << 63;
const MAX: u64 = MIN - 1;
const NAN: f64 = f64::NAN;
const INF: f64 = f64::INFINITY;

/// Two floats: less, more, equal, one or both no number, and the two zeros.
const PAIRS: [(f64, f64); 8] = [(1.5, 2.5), (2.5, 1.5), (NAN, 1.5), (1.5, NAN), (-3.25, -3.25), (0.0, -0.0), (-0.0, 0.0), (-INF, 3.0)];

/// Two that tell the four operations and the order of their operands apart.
const PLAIN: [(f64, f64); 2] = [(1.7, -2.3), (-7.125, 0.1)];

/// With and without a fraction, half way between two, too large to have one, and those that no integer of 64 bits is.
const FRACTIONS: [f64; 14] = [
    1.5,
    -1.5,
    2.5,
    0.3,
    -0.3,
    -0.0,
    0.499_999_999_999_999_94,
    -7.0,
    4_503_599_627_370_497.5,
    -4_503_599_627_370_498.5,
    1e19,
    -1e19,
    NAN,
    -INF,
];

const TO_INT: [f64; 11] = [1.9, -1.9, 1e19, -1e19, NAN, INF, -INF, 9_223_372_036_854_775_808.0, -9_223_372_036_854_775_808.0, 4.0e18, -0.5];

const FROM_INT: [u64; 5] = [5, 7u64.wrapping_neg(), (1 << 53) + 1, MAX, MIN];

const SINGLES: [f64; 5] = [0.1, 1e300, NAN, -1e-46, -2.5];

/// The same for 32 bits, and two whose result is too large for them, or has less than 24 digits.
const SHORT: [(f64, f64); 4] = [PLAIN[0], PLAIN[1], (3e38, 1.5e38), (1.3e-30, 3.7e-12)];

/// The float of 32 bits next to `x`. Whoever works on 64 bits, or on the upper half, finds a number there that has nothing to do with it.
fn short(x: f64, round: usize) -> u64 {
    NOISE[round % NOISE.len()] << 32 | u64::from((x as f32).to_bits())
}

fn negative(n: u64) -> u64 {
    n.wrapping_neg()
}

/// For a sum or a product that may not fit.
fn large(op: Whole, round: usize, known: Option<u64>) -> Option<(u64, u64)> {
    const ALL: [(u64, u64); 6] = [(5, 3), (MAX, MAX), (MIN, MIN), (MAX, MIN), (MIN, MAX), (1 << 32, 1 << 31)];
    let near = |more: u64| match (op, known.map(|k| (k as i64).unsigned_abs())) {
        // The first product that does not fit, whose upper half is 0, and the last one that does.
        (Whole::Mul, Some(k)) if k > 0 => MAX / k + more,
        _ => (1 << 32) - 1 + more,
    };
    match round {
        0..=5 => Some(ALL[round]),
        6 | 7 => Some((near(round as u64 - 6), if known.is_some() { near(round as u64 - 6) } else { 1 << 31 })),
        _ => None,
    }
}

impl Real {
    fn pairs(self) -> &'static [(f64, f64)] {
        if matches!(self, Real::Min | Real::Max) {
            &PAIRS
        } else {
            &PLAIN
        }
    }
}

impl RealOne {
    fn values(self) -> &'static [f64] {
        match self {
            RealOne::Root => &[2.25, -4.0, -0.0],
            RealOne::Abs | RealOne::Neg => &[-2.5, 3.5, -0.0],
            RealOne::Single => &SINGLES,
            _ => &FRACTIONS,
        }
    }
}

impl Asks {
    /// Two operands for which the answers differ, near to each other or to the constant that one of them is.
    fn operands(self, round: usize, v: &Operands) -> Option<(u64, u64)> {
        let known = v.known(1).or(v.known(0));
        match self {
            Asks::Whole(t) if t.and => {
                let all = known.unwrap_or(noise(7));
                let lowest = all & negative(all);
                Some(match round {
                    0 => (all, all),
                    1 => {
                        if known.is_some() {
                            (!all, !all)
                        } else {
                            (!all, all)
                        }
                    }
                    2 => (lowest, lowest),
                    3 => {
                        if known.is_some() {
                            (all ^ lowest, all ^ lowest)
                        } else {
                            (all ^ lowest, lowest)
                        }
                    }
                    _ => return None,
                })
            }
            Asks::Whole(_) => {
                let k = known.unwrap_or(noise(8) >> 40);
                let other = *[k, k.wrapping_add(1), k.wrapping_sub(1), k ^ MIN, !k].get(round)?;
                Some(if known.is_some() { (other, other) } else { (other, k) })
            }
            Asks::Real { .. } => {
                let bits = |(a, b): (f64, f64)| (a.to_bits(), b.to_bits());
                let Some(k) = known.map(f64::from_bits) else { return PAIRS.get(round).copied().map(bits) };
                let by = if k + 1.0 == k { k.abs() / 4.0 } else { 1.0 };
                let other = *[k, k + by, k - by, NAN, -k].get(round)?;
                Some(bits((other, other)))
            }
        }
    }
}

impl Meaning {
    /// Chooses other operands for each round. `false`: there are no more. `stops`: the result may not fit.
    pub(super) fn tries(self, round: usize, stops: bool, v: &mut Operands) -> bool {
        // Each second time all bits are the others.
        let turned = if round % 2 == 1 { u64::MAX } else { 0 };
        for k in (0..super::MOST).filter(|k| v.fixed >> k & 1 == 0) {
            let first = round / 2 * 32 + usize::from(v.same[k]) * 4;
            v.all[k] = std::array::from_fn(|w| NOISE[(first + w) % NOISE.len()] ^ turned);
        }
        let reals = |all: &[(f64, f64)], k: usize| {
            let (a, b) = all[k % all.len()];
            (a.to_bits(), b.to_bits())
        };
        match self {
            Meaning::Elsewhere => false,
            Meaning::Whole(op) if stops => {
                let known = v.known(0).or(v.known(1));
                large(op, round, known).map(|two| v.two(two)).is_some()
            }
            Meaning::Divide { small, .. } => {
                let (r, s) = (noise(1), noise(2));
                let all: &[(u64, u64)] = match small {
                    true => &[(r >> 32, s >> 45), (s >> 45, r >> 32), (12, 0)],
                    false => &[
                        (r, s >> 33),
                        (negative(r >> 1), s >> 20),
                        (r >> 1, negative(s >> 40)),
                        (r >> 1, u64::MAX),
                        (MIN, u64::MAX),
                        (r >> 40, s >> 50),
                        (negative(7), 2),
                        (7, 1 << 32),
                        (5 << 32 | 1, 3),
                        (12, 0),
                    ],
                };
                all.get(round).map(|two| v.two(*two)).is_some()
            }
            Meaning::DivideWide => {
                let (r, s, t) = (noise(1), noise(2), noise(3));
                let all = [
                    (r >> 3, s, t | MIN),
                    (s >> 12, t, r >> 9),
                    (0, r | MIN, 10),
                    (6, u64::MAX, 7),
                    (u64::MAX - 1, u64::MAX, u64::MAX),
                    (MIN - 1, t, MIN),
                    (0, 5, 9),
                ];
                all.get(round).map(|&(high, low, by)| [(2, by), (1, low), (0, high)].map(|(k, n)| v.number(k, n))).is_some()
            }
            Meaning::ZerosBelow { .. } => [noise(3) << 5 | 32, MIN, 1, 0].get(round).map(|n| v.number(0, *n)).is_some(),
            Meaning::Ask(asks) | Meaning::Choose(asks, _) => asks.operands(round, v).map(|two| v.two(two)).is_some(),
            Meaning::Pick { .. } => {
                v.two(reals(&PAIRS, round));
                round < PAIRS.len()
            }
            Meaning::Real(op) => {
                v.two(reals(op.pairs(), round));
                // One that is a constant is no reason to try the other one with less.
                round < op.pairs().len()
            }
            Meaning::PairReal(op) => {
                let ((a, b), (c, d)) = (reals(op.pairs(), round), reals(op.pairs(), round + 1));
                v.put(1, [b, d, 0, 0]);
                v.put(0, [a, c, 0, 0]);
                round < op.pairs().len()
            }
            Meaning::RealOne(op) | Meaning::PairOne(op) => {
                let all = op.values();
                let of = |k: usize| all[k % all.len()].to_bits();
                v.put(0, [of(round), of(round + 1), 0, 0]);
                round < all.len()
            }
            Meaning::FromInt => FROM_INT.get(round).map(|n| v.number(0, *n)).is_some(),
            Meaning::ToInt => TO_INT.get(round).map(|n| v.number(0, n.to_bits())).is_some(),
            Meaning::LoadSingle => SINGLES.get(round).map(|n| v.number(2, (*n as f32).to_bits().into())).is_some(),
            Meaning::StoreSingle => SINGLES.get(round).map(|n| v.number(2, n.to_bits())).is_some(),
            Meaning::Short(Real::Min | Real::Max) | Meaning::ShortPick { .. } => {
                PAIRS.get(round).map(|(a, b)| v.two((short(*a, round), short(*b, round + 1)))).is_some()
            }
            Meaning::Short(_) => SHORT.get(round).map(|(a, b)| v.two((short(*a, round), short(*b, round + 1)))).is_some(),
            Meaning::ShortOne(op) => op.values().get(round).map(|n| v.number(0, short(*n, round))).is_some(),
            Meaning::Lengthen => SINGLES.get(round).map(|n| v.number(0, short(*n, round))).is_some(),
            Meaning::Shorten => SINGLES.get(round).map(|n| v.number(0, n.to_bits())).is_some(),
            Meaning::LoadShort => SINGLES.get(round).map(|n| v.number(2, (*n as f32).to_bits().into())).is_some(),
            Meaning::Lanes { op, lane, .. } => op.tries(lane, round, v),
            _ => round < 2,
        }
    }
}

impl LaneOp {
    fn tries(self, lane: Lane, round: usize, v: &mut Operands) -> bool {
        use LaneOp::*;
        let (bits, real) = match lane {
            Lane::U8 => (8, false),
            Lane::I16 => (16, false),
            Lane::I32 => (32, false),
            Lane::I64 => (64, false),
            Lane::F32 => (32, true),
            Lane::F64 => (64, true),
        };
        let n = 256 / bits;
        let of = |f: &dyn Fn(usize) -> u64| {
            let mut words = [0; 4];
            (0..n).for_each(|k| put(&mut words, bits, k, f(k)));
            words
        };
        let float = |x: f64| if bits == 32 { u64::from((x as f32).to_bits()) } else { x.to_bits() };
        // Half of what a vector of two words has, so that the shorter ones see all of them, too.
        let some = 128 / bits;
        match self {
            Splat if real => SINGLES.get(round).map(|x| v.number(0, x.to_bits())).is_some(),
            Add | Sub | Mul | Div | Min | Max | Same | Less | LessOrSame if real => {
                let all: &[(f64, f64)] = if matches!(self, Add | Sub | Mul | Div) { &PLAIN } else { &PAIRS };
                let at = |k: usize| all[(round * some + k % some + k / some) % all.len()];
                v.put(1, of(&|k| float(at(k).1)));
                v.put(0, of(&|k| float(at(k).0)));
                round * some < all.len().max(2 * some)
            }
            Root | Neg | Abs => {
                let all = [2.25, -4.0, -0.0, 7.0];
                v.put(0, of(&|k| float(all[(round + k) % 4])));
                round < 2
            }
            Narrow if real => {
                let at = |k: usize| SINGLES[(2 * round + k) % 5].to_bits();
                v.put(1, [at(2), at(3), at(4), at(5)]);
                v.put(0, [at(0), at(1), at(3), at(4)]);
                round < 3
            }
            // Numbers around the ends of what fits.
            Narrow if round == 2 => {
                let near = |k: u64| {
                    let mut words = [0; 4];
                    let end = 1i64 << (bits - 1);
                    (0..128 / bits).for_each(|j| {
                        let n = noise(k + j as u64) as i64 % (2 * end);
                        put(&mut words, 2 * bits, j, n as u64);
                    });
                    words
                };
                v.put(1, near(40));
                v.put(0, near(80));
                true
            }
            Same | Less | Min | Max if round == 2 || round == 3 => {
                // Equal, or only a bit apart; with 64 bits only in the lower half.
                let x: Words = std::array::from_fn(|w| noise(90 + w as u64));
                let by = if round == 2 { 1 } else { 1 << (bits / 2 - 1) | 1 };
                let mut y = x;
                (0..n).filter(|k| k % 2 == round % 2).for_each(|k| {
                    let old = super::lanes::get(&x, bits, k);
                    put(&mut y, bits, k, old ^ by);
                });
                v.put(1, y);
                v.put(0, x);
                true
            }
            Same | Less | Min | Max | Narrow => round < 4,
            Shl | ShrU | ShrS => [1, bits as u64 - 1, bits as u64 / 2 + 1, 0].get(round).map(|by| v.number(1, *by)).is_some(),
            Shuffle | Table => {
                let mask = [0x0F0F_0F0F_0F0F_0F0F, 0x1F1F_1F1F_1F1F_1F1F, 0x8F8F_8F8F_8F8F_8F8F].get(round);
                mask.map(|mask| v.put(1, std::array::from_fn(|w| noise((round * 4 + w) as u64) & mask))).is_some()
            }
            // Each byte of the first one is all ones or none.
            Blend => {
                let turned = if round == 0 { 0 } else { u64::MAX };
                v.put(
                    0,
                    std::array::from_fn(|w| {
                        super::lanes::each(8, 8, |k| super::lanes::all(noise(60 + w as u64) >> k & 1 == 1))[0] ^ turned
                    }),
                );
                round < 2
            }
            _ => round < 2,
        }
    }
}
