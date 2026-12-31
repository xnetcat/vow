//! The instructions for operations on vectors against `simd/meaning.rs`. What each instruction does is said here once
//! more, from the fields in the manual; that these are the bits `clang` gives is checked in `a64/tests.rs`.

use super::*;
use crate::a64::V0;
use crate::float;
use crate::simd::meaning::{self, Half, Num};
use vow_ir::Simd;

#[derive(Clone)]
struct Regs {
    x: [u64; 32],
    v: [u128; 32],
}

fn low(w: u32) -> u128 {
    u128::MAX >> (128 - w)
}

/// Lane `k` of `w` bits.
fn lane(x: u128, w: u32, k: u32) -> u64 {
    (x >> (w * k) & low(w)) as u64
}

fn signed(x: u64, w: u32) -> i128 {
    i128::from((x << (64 - w)) as i64 >> (64 - w))
}

fn each(w: u32, f: impl Fn(u32) -> u64) -> u128 {
    (0..128 / w).fold(0, |x, k| x | (u128::from(f(k)) & low(w)) << (w * k))
}

fn number(x: u64, w: u32) -> f64 {
    if w == 32 {
        f32::from_bits(x as u32).into()
    } else {
        f64::from_bits(x)
    }
}

fn format(x: f64, w: u32) -> u64 {
    if w == 32 {
        (x as f32).to_bits().into()
    } else {
        x.to_bits()
    }
}

fn mask(yes: bool) -> u64 {
    if yes {
        u64::MAX
    } else {
        0
    }
}

/// Does what `i` says, of the instructions that [`lanes`] writes.
fn step(r: &mut Regs, i: u32) {
    let field = |from: u32, bits: u32| i >> from & ((1 << bits) - 1);
    let (d, n, m) = (field(0, 5) as usize, field(5, 5) as usize, field(16, 5) as usize);
    let (upper, u, size) = (field(30, 1) == 1, field(29, 1) == 1, field(22, 2));
    let (a, b, old) = (r.v[n], r.v[m], r.v[d]);
    let w = 8 << size;
    let sign = |x: u64, w: u32| if u { i128::from(x) } else { signed(x, w) };
    // sub x, xzr, x
    if i & 0xFFE0_FC00 == 0xCB00_0000 {
        assert_eq!(n, 31);
        r.x[d] = 0u64.wrapping_sub(r.x[m]);
        return;
    }
    // umov and fmov to a general register
    if i & 0xBFE0_FC00 == 0x0E00_3C00 {
        let by = m.trailing_zeros();
        r.x[d] = lane(a, 8 << by, m as u32 >> (by + 1));
        return;
    }
    if i & 0xFFFF_FC00 == 0x9E66_0000 {
        r.x[d] = a as u64;
        return;
    }
    r.v[d] = match i {
        // fcvt s, d
        _ if i & 0xFFFF_FC00 == 0x1E62_4000 => format(f64::from_bits(a as u64), 32).into(),
        // tbl of one register
        _ if i & 0xFFE0_FC00 == 0x4E00_0000 => each(8, |k| lane(b, 8, k))
            .to_le_bytes()
            .map(|k| if k < 16 { a.to_le_bytes()[k as usize] } else { 0 })
            .into_iter()
            .rev()
            .fold(0, |x, y| x << 8 | u128::from(y)),
        // dup from a lane, and from a general register
        _ if i & 0xFFE0_FC00 == 0x4E00_0400 => {
            let by = m.trailing_zeros();
            each(8 << by, |_| lane(a, 8 << by, m as u32 >> (by + 1)))
        }
        _ if i & 0xFFE0_FC00 == 0x4E00_0C00 => each(8 << m.trailing_zeros(), |_| r.x[n]),
        // three registers with the same lanes, by the code
        _ if i & 0x9F20_0400 == 0x0E20_0400 => {
            assert!(upper);
            let code = field(11, 5);
            match (code, u) {
                (0b00011, false) => [a & b, a & !b, a | b, a | !b][size as usize],
                (0b00011, true) => [a ^ b, a & old | b & !old, a & b | old & !b, a & !b | old & b][size as usize],
                (0b11000.., _) => {
                    let (w, other) = (32 << (size & 1), size >> 1 == 1);
                    each(w, |k| {
                        let (x, y) = (number(lane(a, w, k), w), number(lane(b, w, k), w));
                        match (code, u, other) {
                            (0b11010, false, false) => format(x + y, w),
                            (0b11010, false, true) => format(x - y, w),
                            (0b11011, true, false) => format(x * y, w),
                            (0b11111, true, false) => format(x / y, w),
                            (0b11110, false, false) => format(float::max(x, y), w),
                            (0b11110, false, true) => format(float::min(x, y), w),
                            (0b11100, false, false) => mask(x == y),
                            (0b11100, true, false) => mask(x >= y),
                            (0b11100, true, true) => mask(x > y),
                            _ => panic!("{i:08x}"),
                        }
                    })
                }
                (0b10111, false) => each(w, |k| {
                    let (of, k) = if k < 64 / w { (a, k) } else { (b, k - 64 / w) };
                    lane(of, w, 2 * k).wrapping_add(lane(of, w, 2 * k + 1))
                }),
                _ => each(w, |k| {
                    let (x, y) = (lane(a, w, k), lane(b, w, k));
                    let (sx, sy) = (sign(x, w), sign(y, w));
                    let near = |x: i128| if u { x.clamp(0, low(w) as i128) } else { x.clamp(-(1 << (w - 1)), (1 << (w - 1)) - 1) } as u64;
                    match (code, u) {
                        (0b10000, false) => x.wrapping_add(y),
                        (0b10000, true) => x.wrapping_sub(y),
                        (0b10011, false) => x.wrapping_mul(y),
                        (0b10001, true) => mask(x == y),
                        (0b00110, _) => mask(sx > sy),
                        (0b01100, _) => {
                            if sx > sy {
                                x
                            } else {
                                y
                            }
                        }
                        (0b01101, _) => {
                            if sx < sy {
                                x
                            } else {
                                y
                            }
                        }
                        (0b00001, _) => near(sx + sy),
                        (0b00101, _) => near(sx - sy),
                        (0b01000, _) => match i32::from(y as u8 as i8) {
                            by @ 0.. => {
                                if by < 64 {
                                    x << by
                                } else {
                                    0
                                }
                            }
                            by => (sx >> (-by).min(127)) as u64,
                        },
                        _ => panic!("{i:08x}"),
                    }
                }),
            }
        }
        // shifts by a constant, whose size and amount are in one number
        _ if i & 0x9F80_0400 == 0x0F00_0400 && field(19, 4) != 0 => {
            let n = field(16, 7);
            let w = 8 << (31 - (n >> 3).leading_zeros());
            let down = |x: u64| (sign(x, w) >> (2 * w - n)) as u64;
            match (field(11, 5), u) {
                (0b00000, _) if upper => each(w, |k| down(lane(a, w, k))),
                (0b01010, false) if upper => each(w, |k| lane(a, w, k) << (n - w)),
                (0b10100, _) => each(2 * w, |k| ((sign(lane(a, w, k + if upper { 64 / w } else { 0 }), w)) << (n - w)) as u64),
                _ => panic!("{i:08x}"),
            }
        }
        // two registers
        _ if i & 0x9F3E_0C00 == 0x0E20_0800 => {
            let half = |f: &dyn Fn(u32) -> u64, w: u32| {
                let new = (0..64 / w).fold(0u128, |x, k| x | (u128::from(f(k)) & low(w)) << (w * k));
                if upper {
                    old & low(64) | new << 64
                } else {
                    new
                }
            };
            let one = |f: &dyn Fn(f64) -> f64| {
                let w = 32 << (size & 1);
                each(w, |k| format(f(number(lane(a, w, k), w)), w))
            };
            match (field(12, 5), u, size) {
                (0b10100, false, 0..3) => half(&|k| signed(lane(a, 2 * w, k), 2 * w).clamp(-(1 << (w - 1)), (1 << (w - 1)) - 1) as u64, w),
                (0b10010, true, 0..3) => half(&|k| signed(lane(a, 2 * w, k), 2 * w).clamp(0, low(w) as i128) as u64, w),
                (0b10110, false, 1) => half(&|k| format(number(lane(a, 64, k), 64), 32), 32),
                (0b10111, false, 1) => each(64, |k| format(number(lane(a, 32, k + if upper { 2 } else { 0 }), 32), 64)),
                (0b01111, false, 2 | 3) => one(&f64::abs),
                (0b01111, true, 2 | 3) => one(&|x| -x),
                (0b11111, true, 2 | 3) => one(&f64::sqrt),
                (0b11101, false, 0) => each(32, |k| (lane(a, 32, k) as i32 as f32).to_bits().into()),
                _ => panic!("{i:08x}"),
            }
        }
        _ => panic!("{i:08x}"),
    };
}

/// What `simd/lanewise.rs` says that `what` gives.
fn meant(what: Lanewise, x: Half, y: Half, z: Half, count: i64) -> Half {
    let Lanewise { act, lanes, .. } = what;
    let word = |x: Half, y: Half, f: fn(u8, u8) -> u8| std::array::from_fn(|k| f(x[k], y[k]));
    match act {
        Act::Spread => meaning::select(lanes, &x, &[255; 16], &[0; 16]),
        Act::Blend => std::array::from_fn(|k| x[k] & y[k] | !x[k] & z[k]),
        Act::AndNot => word(x, y, |x, y| !x & y),
        Act::Ir(op @ (SimdOp::Shl | SimdOp::ShrU | SimdOp::ShrS)) => meaning::shift(op, lanes, &x, count).unwrap(),
        Act::Ir(op) => meaning::unary(op, lanes, &x).or_else(|| meaning::binary(op, lanes, &x, &y)).unwrap(),
        _ => unreachable!("{what:?}"),
    }
}

/// Lanes at the edges of their numbers.
fn operand(seed: &mut u64, lanes: Lanes) -> Half {
    let ints = [
        0i64,
        1,
        2,
        15,
        16,
        127,
        128,
        255,
        256,
        32767,
        32768,
        65535,
        0x7FFF_FFFF,
        0x8000_0000,
        -1,
        -2,
        -128,
        -129,
        -32768,
        i64::MIN,
        i64::MAX,
    ];
    let floats = [0.0, -0.0, 1.5, -2.25, f64::INFINITY, f64::NEG_INFINITY, f64::NAN, 1.0e39, 1.0e-40, 0.1, 16777217.0];
    let mut out = [0; 16];
    for k in 0..lanes.count() as usize {
        *seed = seed.wrapping_mul(0x5851_F42D_4C95_7F2D).wrapping_add(0x1405_7B7E_F767_814F);
        let r = (*seed >> 33) as usize;
        let n = match (r % 4, lanes.float()) {
            (0, false) => *seed as i64 >> (r % 60),
            (_, false) => ints[r / 4 % ints.len()],
            _ => floats[r / 4 % floats.len()].to_bits() as i64,
        };
        meaning::set(lanes, &mut out, k, if lanes.float() { Num::Float(n as u64) } else { Num::Int(n) });
    }
    out
}

/// Every operation, with its operands and its result in all registers that may be the same or not.
#[test]
fn every_operation_does_what_it_should_in_any_registers() {
    use SimdOp::{And, Bits, Get, High, Join, Load, Low, Not, Or, Select, Set, Store, Xor};
    let made_of_others = |s: &Simd| {
        matches!(s.op, Load | Store | Get | Set | Not | Select | Bits | Low | High | Join)
            || matches!(s.op, And | Or | Xor) && s.lanes != Lanes::I64
    };
    let mut all: Vec<Lanewise> =
        Simd::all().filter(|s| !s.wide && !made_of_others(s)).map(|s| Lanewise::ir(s.op, s.lanes, false)).collect();
    all.extend([Lanes::U8, Lanes::I16, Lanes::I32, Lanes::I64].map(|lanes| Lanewise { act: Act::Spread, lanes, wide: false }));
    all.extend([Act::Blend, Act::AndNot].map(|act| Lanewise { act, lanes: Lanes::I64, wide: false }));
    let mut seed = 1;
    let mut checked = 0;
    for what in all {
        let Lanewise { act, lanes, .. } = what;
        let of = match act {
            Act::Ir(SimdOp::Narrow) => lanes.double().unwrap(),
            Act::Ir(SimdOp::WidenLow | SimdOp::WidenHigh) => lanes.half().unwrap(),
            Act::Ir(SimdOp::OfInt) => Lanes::I32,
            _ => lanes,
        };
        let shift = matches!(act, Act::Ir(SimdOp::Shl | SimdOp::ShrU | SimdOp::ShrS));
        let splat = act == Act::Ir(SimdOp::Splat);
        for (d, a, b, c) in [(1, 2, 3, 4), (1, 1, 3, 4), (1, 2, 1, 4), (1, 2, 3, 1), (1, 1, 1, 1), (1, 2, 2, 2), (30, 9, 25, 9)] {
            for k in 0..120 {
                let mut x = [(); 3].map(|()| operand(&mut seed, of));
                let count = k % i64::from(lanes.bits());
                let mut r = Regs { x: [0x5555; 32], v: [0x1111_2222; 32] };
                let regs = [a, b, c].map(usize::from);
                (0..3).for_each(|k| r.v[regs[k]] = u128::from_le_bytes(x[k]));
                // If they are the same register, all have what came last.
                x = regs.map(|k| r.v[k].to_le_bytes());
                let mut args = [Arg::R(a + V0), Arg::R(b + V0), Arg::R(c + V0)];
                let want = if shift {
                    r.x[8] = count as u64;
                    args[1] = if k % 2 == 0 { Arg::Count(count) } else { Arg::R(8) };
                    meant(what, x[0], x[1], x[2], count)
                } else if splat && lanes.float() {
                    // A number of 64 bits.
                    let n = u128::from_le_bytes(operand(&mut seed, Lanes::F64)) as u64;
                    r.v[regs[0]] = n.into();
                    meaning::splat(lanes, Num::Float(n))
                } else if splat {
                    r.x[8] = u128::from_le_bytes(x[0]) as u64;
                    args[0] = Arg::R(8);
                    meaning::splat(lanes, Num::Int(r.x[8] as i64))
                } else {
                    meant(what, x[0], x[1], x[2], count)
                };
                let before = r.clone();
                let code = super::lanes(what, d + V0, args);
                assert!(code.len() <= 4);
                code.iter().for_each(|i| step(&mut r, *i));
                let got = r.v[d as usize].to_le_bytes();
                let compares = matches!(act, Act::Ir(SimdOp::Eq | SimdOp::Lt | SimdOp::Le));
                // Which bits a NaN has is not specified.
                let same = if lanes.float() && !compares {
                    (0..lanes.count() as usize).all(|k| meaning::get(lanes, &got, k) == meaning::get(lanes, &want, k))
                } else {
                    got == want
                };
                assert!(same, "{what:?} d{d} a{a} b{b} c{c}, by {count}: {x:x?} give {got:x?} and not {want:x?}");
                for n in (0..32).filter(|n| *n != d as usize && *n != usize::from(FTEMP - V0)) {
                    assert!(r.v[n] == before.v[n], "{what:?} changes vector register {n}");
                }
                for n in (0..32).filter(|n| *n != usize::from(X16)) {
                    assert!(r.x[n] == before.x[n], "{what:?} changes register {n}");
                }
                checked += 1;
            }
        }
    }
    assert!(checked > 50_000, "{checked}");
}

/// `lanewise.rs` keeps one bit of each lane and takes their sum.
#[test]
fn the_highest_bits_of_all_lanes_come_together() {
    let mut seed = 7;
    for l in [Lanes::U8, Lanes::I16, Lanes::I32, Lanes::I64] {
        for (d, a) in [(1, 2), (2, 2), (0, 31)] {
            for _ in 0..500 {
                let x = operand(&mut seed, l);
                let mut r = Regs { x: [0; 32], v: [0; 32] };
                let n = l.bytes() as usize;
                let kept: Half = std::array::from_fn(|i| {
                    let k = i / n % if l == Lanes::U8 { 8 } else { 16 };
                    if x[i / n * n + n - 1] >> 7 == 1 && i % n == 0 {
                        1 << k
                    } else {
                        0
                    }
                });
                r.v[a as usize] = u128::from_le_bytes(kept);
                let code =
                    super::lanes(Lanewise { act: Act::Sum, lanes: l, wide: false }, d, [Arg::R(a + V0), Arg::Count(0), Arg::Count(0)]);
                code.iter().for_each(|i| step(&mut r, *i));
                assert_eq!(r.x[d as usize] as i64, meaning::bits(l, &x), "{l:?}");
            }
        }
    }
}

#[test]
fn the_highest_bits_of_32_bytes_come_together_at_once() {
    let mut seed = 9;
    for (d, a, b) in [(1, 2, 3), (2, 2, 2), (0, 31, 1)] {
        for _ in 0..500 {
            let x = [operand(&mut seed, Lanes::U8), operand(&mut seed, Lanes::U8)];
            let mut r = Regs { x: [0; 32], v: [0; 32] };
            for (to, x) in [(b, &x[1]), (a, &x[0])] {
                r.v[to as usize] = u128::from_le_bytes(std::array::from_fn(|k| if x[k] >> 7 == 1 { 1 << (k % 8) } else { 0 }));
            }
            let what = Lanewise { act: Act::SumBoth, lanes: Lanes::U8, wide: false };
            let code = super::lanes(what, d, [Arg::R(a + V0), Arg::R(b + V0), Arg::Count(0)]);
            code.iter().for_each(|i| step(&mut r, *i));
            let second = &x[usize::from(a != b)];
            assert_eq!(r.x[d as usize] as i64, meaning::bits(Lanes::U8, &x[0]) | meaning::bits(Lanes::U8, second) << 16);
        }
    }
}
