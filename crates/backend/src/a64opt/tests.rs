//! The instructions for pairs against the meaning of `WideOp`. What each instruction does is said here once
//! more, by the bits in the manual; that these are the bits `clang` gives is checked in `a64/tests.rs`.

use super::*;
use crate::a64::V0;

/// The registers: those for floats with their upper halves.
#[derive(Clone)]
struct Regs {
    x: [u64; 32],
    v: [[u64; 2]; 32],
}

/// Does what the instruction `i` says. Only those that [`wide`] uses are known.
fn step(r: &mut Regs, i: u32) {
    let field = |from: u32, bits: u32| (i >> from & ((1 << bits) - 1)) as usize;
    let (d, n, m, imm5) = (field(0, 5), field(5, 5), field(16, 5), field(16, 5) as u64);
    let (a, b) = (r.v[n], r.v[m]);
    let floats = |f: fn(f64, f64) -> f64| [0, 1].map(|k| f(f64::from_bits(a[k]), f64::from_bits(b[k])).to_bits());
    let both = |f: fn(u64, u64) -> u64| [0, 1].map(|k| f(a[k], b[k]));
    let single = |f: fn(f64) -> f64| [0, 1].map(|k| f(f64::from_bits(a[k])).to_bits());
    let three = |code: u32| i & 0xFFE0_FC00 == code;
    let two = |code: u32| i & 0xFFFF_FC00 == code;
    r.v[d] = match () {
        _ if three(0x4E60_D400) => floats(|x, y| x + y),
        _ if three(0x4EE0_D400) => floats(|x, y| x - y),
        _ if three(0x6E60_DC00) => floats(|x, y| x * y),
        _ if three(0x6E60_FC00) => floats(|x, y| x / y),
        _ if three(0x4E60_F400) => floats(crate::float::max),
        _ if three(0x4EE0_F400) => floats(crate::float::min),
        _ if two(0x6EE1_F800) => single(f64::sqrt),
        _ if two(0x4EE0_F800) => a.map(|x| x & !(1 << 63)),
        _ if two(0x6EE0_F800) => a.map(|x| x ^ 1 << 63),
        _ if three(0x4EE0_8400) => both(u64::wrapping_add),
        _ if three(0x6EE0_8400) => both(u64::wrapping_sub),
        _ if three(0x4E20_1C00) => both(|x, y| x & y),
        _ if three(0x4EA0_1C00) => both(|x, y| x | y),
        _ if three(0x6E20_1C00) => both(|x, y| x ^ y),
        // The amount is in bits 16 to 21, for a shift down 64 less it, and bit 22 says that lanes have 64 bits.
        _ if i & 0xFFC0_FC00 == 0x4F40_5400 => a.map(|x| x << field(16, 6)),
        _ if i & 0xFFC0_FC00 == 0x6F40_0400 => a.map(|x| if field(16, 6) == 0 { 0 } else { x >> (64 - field(16, 6)) }),
        // uzp1, uzp2, ext #8
        _ if three(0x4EC0_1800) => [a[0], b[0]],
        _ if three(0x4EC0_5800) => [a[1], b[1]],
        _ if three(0x6E00_4000) => [a[1], b[0]],
        // dup from a general register, and ins
        _ if two(0x4E08_0C00) => [r.x[n]; 2],
        _ if two(0x4E08_1C00) => [r.x[n], r.v[d][1]],
        _ if two(0x4E18_1C00) => [r.v[d][0], r.x[n]],
        // ins from a lane: the lane of `d` is bit 4 of imm5, that of `n` bit 14.
        _ if i & 0xFFEF_BC00 == 0x6E08_0400 => {
            let mut to = r.v[d];
            to[(imm5 >> 4) as usize] = a[field(14, 1)];
            to
        }
        // mov d, v.d[1] and fmov d, x: the rest is cleared
        _ if two(0x5E18_0400) => [a[1], 0],
        _ if two(0x9E67_0000) => [r.x[n], 0],
        // fmov x, d and mov x, v.d[1]
        _ if two(0x9E66_0000) || two(0x4E18_3C00) => {
            r.x[d] = a[usize::from(two(0x4E18_3C00))];
            return;
        }
        _ => panic!("{i:08x}"),
    };
}

/// What `mir.rs` says that `op` gives: a pair, or a number twice.
fn meant(op: WideOp, a: [u64; 2], b: [u64; 2]) -> [u64; 2] {
    let float = |op: FBinOp, x: u64, y: u64| {
        let (x, y) = (f64::from_bits(x), f64::from_bits(y));
        match op {
            FBinOp::Add => x + y,
            FBinOp::Sub => x - y,
            FBinOp::Mul => x * y,
            FBinOp::Div => x / y,
            FBinOp::Min => crate::float::min(x, y),
            FBinOp::Max => crate::float::max(x, y),
        }
        .to_bits()
    };
    match op {
        WideOp::Float(op) => [0, 1].map(|k| float(op, a[k], b[k])),
        WideOp::Unary(FUnOp::Sqrt) => a.map(|x| f64::from_bits(x).sqrt().to_bits()),
        WideOp::Unary(FUnOp::Abs) => a.map(|x| f64::from_bits(x).abs().to_bits()),
        WideOp::Unary(_) => a.map(|x| (-f64::from_bits(x)).to_bits()),
        WideOp::Int(op) => [0, 1].map(|k| op.eval(a[k] as i64, b[k] as i64) as u64),
        WideOp::Shift(op, by) => a.map(|x| op.eval(x as i64, by.into()) as u64),
        WideOp::Splat(_) => [a[0]; 2],
        WideOp::Join(_) => [a[0], b[0]],
        WideOp::Lane(_, k) => [a[k as usize]; 2],
        WideOp::Shuffle(x, y) => [a[x as usize], b[y as usize]],
        WideOp::Const(..) => unreachable!("not from registers"),
    }
}

/// Every operation, with its operands and its result in all registers that may be the same or not.
#[test]
fn operations_on_pairs_do_what_they_should_in_any_registers() {
    const FLOATS: [f64; 10] = [0.0, -0.0, 1.5, -2.25, f64::INFINITY, f64::NEG_INFINITY, f64::NAN, f64::MAX, 5.0e-324, 0.1];
    let mut ops: Vec<WideOp> = [FBinOp::Add, FBinOp::Sub, FBinOp::Mul, FBinOp::Div, FBinOp::Min, FBinOp::Max].map(WideOp::Float).to_vec();
    ops.extend([FUnOp::Sqrt, FUnOp::Abs, FUnOp::Neg].map(WideOp::Unary));
    ops.extend([BinOp::Add, BinOp::Sub, BinOp::And, BinOp::Or, BinOp::Xor].map(WideOp::Int));
    ops.extend([0, 1, 31, 32, 63].into_iter().flat_map(|by| [WideOp::Shift(BinOp::Shl, by), WideOp::Shift(BinOp::ShrU, by)]));
    for c in [Class::Int, Class::Float] {
        ops.extend([WideOp::Splat(c), WideOp::Join(c), WideOp::Lane(c, 0), WideOp::Lane(c, 1)]);
    }
    ops.extend([(0, 0), (0, 1), (1, 0), (1, 1)].map(|(x, y)| WideOp::Shuffle(x, y)));
    let mut most = 0;
    for op in ops {
        // Which of the registers are general ones.
        let (from, to) = match op {
            WideOp::Splat(Class::Int) | WideOp::Join(Class::Int) => (0, V0),
            WideOp::Lane(Class::Int, _) => (V0, 0),
            _ => (V0, V0),
        };
        for (d, a, b) in [(1, 2, 3), (1, 1, 3), (1, 2, 1), (1, 2, 2), (1, 1, 1), (30, 9, 25)] {
            let code = wide(op, d + to, a + from, b + from);
            most = most.max(code.len());
            for k in 0..100usize {
                let numbers = [k % 10, k / 10, (k * 7 + 3) % 10, (k * 3 + k / 10) % 10].map(|k| FLOATS[k].to_bits());
                let mut r = Regs { x: [0x5555; 32], v: [[0x1111, 0x2222]; 32] };
                (r.v[a as usize], r.v[b as usize]) = ([numbers[0], numbers[1]], [numbers[2], numbers[3]]);
                (r.x[a as usize], r.x[b as usize]) = (numbers[0], numbers[2]);
                // If they are the same register, both have what came last.
                let (pa, pb) = if from == 0 { ([r.x[a as usize]; 2], [r.x[b as usize]; 2]) } else { (r.v[a as usize], r.v[b as usize]) };
                let before = r.clone();
                code.iter().for_each(|i| step(&mut r, *i));
                let want = meant(op, pa, pb);
                let got = match op {
                    WideOp::Lane(Class::Int, _) => [r.x[d as usize]; 2],
                    WideOp::Lane(..) => [r.v[d as usize][0]; 2],
                    _ => r.v[d as usize],
                };
                // Which bits a NaN has is not specified, and says nothing.
                let nan = |x: u64| f64::from_bits(x).is_nan();
                let floats = matches!(op, WideOp::Float(_) | WideOp::Unary(_));
                assert!(
                    (0..2).all(|k| got[k] == want[k] || floats && nan(got[k]) && nan(want[k])),
                    "{op:?} v{d}, v{a}, v{b}: {got:x?} and not {want:x?}"
                );
                // Nothing else changes.
                for n in (0..32).filter(|n| *n != d as usize) {
                    assert!(r.x[n] == before.x[n] && r.v[n] == before.v[n], "{op:?} changes register {n}");
                }
            }
        }
    }
    assert_eq!(most, 2);
    assert!(wide(WideOp::Lane(Class::Float, 0), V0 + 4, V0 + 4, ZR).is_empty());
}

/// On Windows `v8` is saved with `v9`, `x20` with `x19`. Whoever calls the function has to know of both, since a load of the lower half
/// clears the upper one.
#[test]
fn a_register_is_saved_with_the_one_beside_it() {
    let (v8, v9, x19, x20) = (1 << (V0 + 8), 1 << (V0 + 9), 1 << 19, 1 << 20);
    for (saved, windows, restored) in
        [(v8, true, v8 | v9), (v9, true, v8 | v9), (x20 | v9, true, x19 | x20 | v8 | v9), (v9, false, v9), (1 << LR, true, 1 << LR)]
    {
        let frame = Frame::new(saved, 0, 0, 0, windows);
        let stored = frame.saved.iter().flat_map(|(r, other)| [Some(*r), *other]).flatten().fold(0, |all, r| all | 1 << r);
        assert_eq!((frame.restored, stored), (restored, restored), "{saved:x}");
    }
}

/// Slots for pairs are at multiples of 16 from `sp`, whatever else is in the frame.
#[test]
fn pairs_on_the_stack_are_aligned() {
    let sets = [0, 1 << LR, 1 << LR | 7 << 19, 1 << LR | 1 << (V0 + 8)];
    for (saved, windows) in sets.into_iter().flat_map(|s| [(s, false), (s, true)]) {
        for out in 0..5 {
            for others in 0..5 {
                for pairs in 0..3 {
                    let frame = Frame::new(saved, out, others + 2 * pairs, others, windows);
                    for k in 0..pairs {
                        let at = frame.slot(others + 2 * k);
                        assert!(at % 16 == 0 && at >= 8 * out as i64 && at + 16 <= frame.size(), "{saved:x} {out} {others} {pairs}: {at}");
                    }
                    let slots: Vec<i64> = (0..others + 2 * pairs).map(|s| frame.slot(s)).collect();
                    assert!(slots.windows(2).all(|w| w[1] == w[0] + 8));
                    // Those that are saved are elsewhere.
                    if frame.at_once() {
                        assert!(slots.iter().all(|s| *s >= frame.save_area()));
                    } else {
                        assert!(slots.iter().all(|s| s + 8 <= frame.slots));
                    }
                }
            }
        }
    }
}
