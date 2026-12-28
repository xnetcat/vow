//! Lanes of a register, for the two processors.

use crate::meaning::Words;

/// `bits` bits from lane `k` on.
pub(super) fn get(x: &Words, bits: usize, k: usize) -> u64 {
    let at = k * bits;
    x[at / 64] >> (at % 64) & (u64::MAX >> (64 - bits))
}

/// The same as a number with a sign.
pub(super) fn signed(x: &Words, bits: usize, k: usize) -> i64 {
    sign(get(x, bits, k), bits)
}

/// The lowest `bits` bits of `n` as a number with a sign.
pub(super) fn sign(n: u64, bits: usize) -> i64 {
    (n << (64 - bits)) as i64 >> (64 - bits)
}

pub(super) fn put(x: &mut Words, bits: usize, k: usize, n: u64) {
    let (at, mask) = (k * bits % 64, u64::MAX >> (64 - bits));
    let w = &mut x[k * bits / 64];
    *w = *w & !(mask << at) | (n & mask) << at;
}

/// `bytes` bytes of lanes with `bits` bits, and 0 behind them.
pub(super) fn each(bits: usize, bytes: usize, mut f: impl FnMut(usize) -> u64) -> Words {
    let mut out = [0; 4];
    (0..8 * bytes / bits).for_each(|k| put(&mut out, bits, k, f(k)));
    out
}

/// The nearest number to `n` that has `bits` bits, with a sign or without.
pub(super) fn near(n: i64, bits: usize, sign: bool) -> u64 {
    let (least, most) = if sign { (-1 << (bits - 1), (1 << (bits - 1)) - 1) } else { (0, (1 << bits) - 1) };
    n.clamp(least, most) as u64
}

/// All bits, or none.
pub(super) fn all(holds: bool) -> u64 {
    if holds {
        u64::MAX
    } else {
        0
    }
}

/// A float with so many bits.
pub(super) fn float(n: u64, bits: usize) -> f64 {
    if bits == 32 {
        f32::from_bits(n as u32).into()
    } else {
        f64::from_bits(n)
    }
}

/// An operation on floats of so many bits, rounded once.
pub(super) fn real(bits: usize, a: u64, b: u64, single: fn(f32, f32) -> f32, double: fn(f64, f64) -> f64) -> u64 {
    match bits {
        32 => single(f32::from_bits(a as u32), f32::from_bits(b as u32)).to_bits().into(),
        _ => double(f64::from_bits(a), f64::from_bits(b)).to_bits(),
    }
}

/// To a whole number: 0 to the nearest one, 1 down, 2 up, 3 without the fraction.
pub(super) fn round(bits: usize, a: u64, mode: u8) -> u64 {
    // Each float of 32 bits that is rounded is one of those again.
    let x = float(a, bits);
    let r = match mode & 3 {
        0 => x.round_ties_even(),
        1 => x.floor(),
        2 => x.ceil(),
        _ => x.trunc(),
    };
    if bits == 32 {
        (r as f32).to_bits().into()
    } else {
        r.to_bits()
    }
}
