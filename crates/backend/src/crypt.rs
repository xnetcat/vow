//! The seven rows of `SYS_TABLE` that are no system calls: the instructions a processor has for AES, for multiplying without carries and for
//! SHA-1, SHA-256 and SHA-512. `std/crypto/hard.vow` uses the first three, and `crates/lower/src/quick.rs` says what runs as the others.
//!
//! - `Processor` says which the processor has: a sum of the bits of `vow_ir::processor`. The program asks once, before `main`, and keeps the answer.
//! - `Cipher(keys, rounds, counter, data, len)` adds the key stream of AES in counter mode to the whole blocks of `data`. `keys` has 16 bytes for
//!   each round and 16 more. The last four bytes of `counter`, the highest first, count the blocks; `counter` itself stays as it is.
//!   The result is 0, or -22 when `rounds` is not from 1 to 14.
//! - `Multiply(sum, powers, data, len)` goes on with a POLYVAL (RFC 8452) of the whole blocks of `data`, each with its bytes turned around, which
//!   makes it GHASH. `powers` has the first eight powers of the key.
//! - `Digest(state, data, len)` goes on with a SHA-256 of the whole blocks of 64 bytes. `state` has its eight words of 32 bits.
//!   `Digest1` is the same for SHA-1 with five words, and `Digest512` for SHA-512 with eight words of 64 bits and blocks of 128 bytes.
//! - `Fold(crc, data, len, kind)` gives the remainder of a CRC after `data`, from the remainder `crc` before it: of CRC-32 for the `kind` 0,
//!   of CRC-32C for 1 and of CRC-64 (that of xz) for 2. -22 when `len` is below 16 or `kind` is another number.
//!
//! Where the processor does not have their instructions all but the first give -38 and do nothing. The time they take depends on `rounds`, `len` and
//! `kind` only. They destroy no register but those that a call may destroy.
//!
//! The interpreter has them written out below, but says that its processor has none of them, so that what a program does there is what it
//! does on the simplest processor. In WebAssembly nobody has them ([`without`]).

pub(crate) mod a64;
pub(crate) mod x86;

use crate::opt::for_each_child_mut;
use vow_ir::processor::{AES, FOLD, SHA1, SHA256, SHA512, SHUFFLE};
use vow_ir::{Expr, PrimOp, Program, SysOp};

/// The bit that `op` needs.
fn needs(op: SysOp) -> i64 {
    match op {
        SysOp::Digest => SHA256,
        SysOp::Digest1 => SHA1,
        SysOp::Digest512 => SHA512,
        SysOp::Fold => FOLD,
        _ => AES,
    }
}

/// The rounds of AES with a key of 32 bytes.
const MOST_ROUNDS: i64 = 14;

/// Whether the operation is one of these.
pub(crate) fn is(op: SysOp) -> bool {
    op >= SysOp::Processor
}

/// What all but the first give where there are no such instructions.
pub(crate) const ENOSYS: i64 = 38;

/// The program for a target that has none of this but, with vectors, `shuffle`.
pub(crate) fn without(program: &Program, vectors: bool) -> Program {
    fn change(e: &mut Expr, has: i64) {
        for_each_child_mut(e, |e| change(e, has));
        let Expr::Prim { op: PrimOp::Sys(op), args } = e else { return };
        if !is(*op) {
            return;
        }
        // The operands are still evaluated, and count for nothing.
        let two = |op, a, b| Expr::Prim { op, args: vec![a, b] };
        let sum = std::mem::take(args).into_iter().reduce(|a, b| two(PrimOp::Add, a, b));
        *e = match sum {
            None => Expr::Int(has),
            Some(sum) => two(PrimOp::Or, two(PrimOp::And, sum, Expr::Int(0)), Expr::Int(-ENOSYS)),
        };
    }
    let mut program = program.clone();
    let has = if vectors { SHUFFLE } else { 0 };
    program.funcs.iter_mut().for_each(|f| change(&mut f.body, has));
    program
}

/// The constants of the rounds of SHA-256.
pub(crate) const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be,
    0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa,
    0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85,
    0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
    0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f,
    0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

/// The constants of the four times twenty rounds of SHA-1.
pub(crate) const K1: [u32; 4] = [0x5A827999, 0x6ED9EBA1, 0x8F1BBCDC, 0xCA62C1D6];

/// The constants of the rounds of SHA-512.
pub(crate) const K512: [u64; 80] = [
    0x428A2F98D728AE22,
    0x7137449123EF65CD,
    0xB5C0FBCFEC4D3B2F,
    0xE9B5DBA58189DBBC,
    0x3956C25BF348B538,
    0x59F111F1B605D019,
    0x923F82A4AF194F9B,
    0xAB1C5ED5DA6D8118,
    0xD807AA98A3030242,
    0x12835B0145706FBE,
    0x243185BE4EE4B28C,
    0x550C7DC3D5FFB4E2,
    0x72BE5D74F27B896F,
    0x80DEB1FE3B1696B1,
    0x9BDC06A725C71235,
    0xC19BF174CF692694,
    0xE49B69C19EF14AD2,
    0xEFBE4786384F25E3,
    0x0FC19DC68B8CD5B5,
    0x240CA1CC77AC9C65,
    0x2DE92C6F592B0275,
    0x4A7484AA6EA6E483,
    0x5CB0A9DCBD41FBD4,
    0x76F988DA831153B5,
    0x983E5152EE66DFAB,
    0xA831C66D2DB43210,
    0xB00327C898FB213F,
    0xBF597FC7BEEF0EE4,
    0xC6E00BF33DA88FC2,
    0xD5A79147930AA725,
    0x06CA6351E003826F,
    0x142929670A0E6E70,
    0x27B70A8546D22FFC,
    0x2E1B21385C26C926,
    0x4D2C6DFC5AC42AED,
    0x53380D139D95B3DF,
    0x650A73548BAF63DE,
    0x766A0ABB3C77B2A8,
    0x81C2C92E47EDAEE6,
    0x92722C851482353B,
    0xA2BFE8A14CF10364,
    0xA81A664BBC423001,
    0xC24B8B70D0F89791,
    0xC76C51A30654BE30,
    0xD192E819D6EF5218,
    0xD69906245565A910,
    0xF40E35855771202A,
    0x106AA07032BBD1B8,
    0x19A4C116B8D2D0C8,
    0x1E376C085141AB53,
    0x2748774CDF8EEB99,
    0x34B0BCB5E19B48A8,
    0x391C0CB3C5C95A63,
    0x4ED8AA4AE3418ACB,
    0x5B9CCA4F7763E373,
    0x682E6FF3D6B2B8A3,
    0x748F82EE5DEFB2FC,
    0x78A5636F43172F60,
    0x84C87814A1F0AB72,
    0x8CC702081A6439EC,
    0x90BEFFFA23631E28,
    0xA4506CEBDE82BDE9,
    0xBEF9A3F7B2C67915,
    0xC67178F2E372532B,
    0xCA273ECEEA26619C,
    0xD186B8C721C0C207,
    0xEADA7DD6CDE0EB1E,
    0xF57D4F7FEE6ED178,
    0x06F067AA72176FBA,
    0x0A637DC5A2C898A6,
    0x113F9804BEF90DAE,
    0x1B710B35131C471B,
    0x28DB77F523047D84,
    0x32CAAB7B40C72493,
    0x3C9EBE0A15C9BEBC,
    0x431D67C49C100D4C,
    0x4CC5D4BECB3E42B6,
    0x597F299CFC657E2A,
    0x5FCB6FAB3AD6FAEC,
    0x6C44198C4A475817,
];

/// What [`SysOp::Fold`] multiplies with. The numbers have the coefficient of the highest power in the lowest bit, as the CRCs do. A CRC of 32 bits is
/// one of 64 bits whose polynomial is x^32 times its own: then the remainder is the same in the lower half, and 0 in the upper one. So
/// one way of computing does for all.
///
/// Two halves of a block that stands `n` bits further on are replaced by their products with x^(n + 63) and x^(n - 1); a product of two
/// such numbers is x times too large. At the end 64 bits become 0 by adding a multiple of the polynomial.
pub(crate) struct Folding {
    /// For 512 and for 128 bits.
    pub(crate) far: [u64; 2],
    pub(crate) near: [u64; 2],
    /// What the polynomial has to be multiplied with to be 1 in the lowest 64 bits.
    pub(crate) inverse: u64,
    /// The lowest 64 of its 65 bits, and the last one in all 64.
    pub(crate) poly: u64,
    pub(crate) last: u64,
}

pub(crate) const FOLDING: [Folding; 3] = [folding(0xEDB8_8320), folding(0x82F6_3B78), folding(0xC96C_5795_D787_0F42)];

const fn folding(poly: u64) -> Folding {
    // The lowest 64 bits of the product.
    const fn product(a: u64, b: u64) -> u64 {
        let (mut sum, mut i) = (0, 0);
        while i < 64 {
            if b >> i & 1 != 0 {
                sum ^= a << i;
            }
            i += 1;
        }
        sum
    }
    const fn power(poly: u64, n: u32) -> u64 {
        // 1 has its bit on top.
        let (mut x, mut i) = (1 << 63, 0);
        while i < n {
            x = x >> 1 ^ if x & 1 != 0 { poly } else { 0 };
            i += 1;
        }
        x
    }
    let whole = poly << 1 | 1;
    // Each time twice as many bits are right.
    let (mut inverse, mut i) = (1, 0);
    while i < 6 {
        inverse = product(product(inverse, inverse), whole);
        i += 1;
    }
    Folding {
        far: [power(poly, 575), power(poly, 511)],
        near: [power(poly, 191), power(poly, 127)],
        inverse,
        poly: whole,
        last: if poly >> 63 != 0 { u64::MAX } else { 0 },
    }
}

/// The constant of POLYVAL without its lowest bit: x^127 + x^126 + x^121, the upper half.
pub(crate) const POLY: u64 = 0xC200_0000_0000_0000;

fn times_x(b: u8) -> u8 {
    b << 1 ^ if b & 0x80 != 0 { 0x1b } else { 0 }
}

fn substitute(b: u8) -> u8 {
    // The inverse is the 254th power.
    let times = |a: u8, b: u8| (0..8).fold((0, a), |(sum, a), i| (sum ^ if b >> i & 1 != 0 { a } else { 0 }, times_x(a))).0;
    let mut inverse = 1;
    for _ in 0..254 {
        inverse = times(inverse, b);
    }
    (0..5).fold(0x63, |sum, k| sum ^ inverse.rotate_left(k))
}

/// `Cipher` in the interpreter.
pub(crate) fn cipher(keys: &[u8], rounds: i64, counter: &[u8], data: &mut [u8]) -> i64 {
    if !(1..=MOST_ROUNDS).contains(&rounds) {
        return -22;
    }
    let table: Vec<u8> = (0..=255).map(substitute).collect();
    let mut block: [u8; 16] = counter.try_into().expect("16 bytes");
    for piece in data.as_chunks_mut::<16>().0 {
        let mut s = block;
        let add = |s: &mut [u8; 16], round: usize| s.iter_mut().zip(&keys[16 * round..]).for_each(|(a, k)| *a ^= k);
        add(&mut s, 0);
        for round in 1..=rounds as usize {
            let old = s;
            for (i, b) in s.iter_mut().enumerate() {
                *b = table[usize::from(old[(i + 4 * (i % 4)) % 16])];
            }
            if round < rounds as usize {
                for c in s.as_chunks_mut::<4>().0 {
                    let all = c.iter().fold(0, |a, b| a ^ b);
                    let first = c[0];
                    for i in 0..4 {
                        let next = if i == 3 { first } else { c[i + 1] };
                        c[i] ^= all ^ times_x(c[i] ^ next);
                    }
                }
            }
            add(&mut s, round);
        }
        piece.iter_mut().zip(s).for_each(|(a, k)| *a ^= k);
        let next = u32::from_be_bytes(block[12..].try_into().expect("four")).wrapping_add(1);
        block[12..].copy_from_slice(&next.to_be_bytes());
    }
    0
}

/// `Multiply` in the interpreter.
pub(crate) fn multiply(sum: &mut [u8], powers: &[u8], data: &[u8]) {
    let number = |b: &[u8]| u128::from_le_bytes(b.try_into().expect("16 bytes"));
    let mut s = number(sum);
    let h = number(&powers[..16]);
    // With one power after the other the sum is the same as with eight at once.
    for block in data.as_chunks::<16>().0 {
        s ^= u128::from_be_bytes(*block);
        // s * h / x^128: from the lowest bit of `s` on, dividing by x each time.
        let mut r = 0_u128;
        for i in 0..128 {
            if s >> i & 1 != 0 {
                r ^= h;
            }
            let odd = r & 1 != 0;
            r >>= 1;
            if odd {
                r ^= 1 << 127 | u128::from(POLY) << 64 >> 1;
            }
        }
        s = r;
    }
    sum.copy_from_slice(&s.to_le_bytes());
}

/// `Digest` in the interpreter.
pub(crate) fn digest(state: &mut [u8], data: &[u8]) {
    let mut s: [u32; 8] = std::array::from_fn(|i| u32::from_le_bytes(state[4 * i..][..4].try_into().expect("four")));
    for block in data.as_chunks::<64>().0 {
        let mut w: Vec<u32> = block.as_chunks::<4>().0.iter().map(|b| u32::from_be_bytes(*b)).collect();
        for t in 16..64 {
            let (a, b) = (w[t - 15], w[t - 2]);
            let first = a.rotate_right(7) ^ a.rotate_right(18) ^ a >> 3;
            let second = b.rotate_right(17) ^ b.rotate_right(19) ^ b >> 10;
            w.push(w[t - 16].wrapping_add(first).wrapping_add(w[t - 7]).wrapping_add(second));
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = s;
        for t in 0..64 {
            let one = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let x = h.wrapping_add(one).wrapping_add(g ^ e & (f ^ g)).wrapping_add(K[t]).wrapping_add(w[t]);
            let zero = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let y = zero.wrapping_add(a & b ^ a & c ^ b & c);
            (h, g, f, e, d, c, b, a) = (g, f, e, d.wrapping_add(x), c, b, a, x.wrapping_add(y));
        }
        s.iter_mut().zip([a, b, c, d, e, f, g, h]).for_each(|(s, x)| *s = s.wrapping_add(x));
    }
    for (i, x) in s.iter().enumerate() {
        state[4 * i..][..4].copy_from_slice(&x.to_le_bytes());
    }
}

/// `Digest1` in the interpreter.
pub(crate) fn digest1(state: &mut [u8], data: &[u8]) {
    let mut s: [u32; 5] = std::array::from_fn(|i| u32::from_le_bytes(state[4 * i..][..4].try_into().expect("four")));
    for block in data.as_chunks::<64>().0 {
        let mut w: Vec<u32> = block.as_chunks::<4>().0.iter().map(|b| u32::from_be_bytes(*b)).collect();
        for t in 16..80 {
            w.push((w[t - 3] ^ w[t - 8] ^ w[t - 14] ^ w[t - 16]).rotate_left(1));
        }
        let [mut a, mut b, mut c, mut d, mut e] = s;
        for t in 0..80 {
            let mixed = match t / 20 {
                0 => d ^ b & (c ^ d),
                2 => b & c ^ b & d ^ c & d,
                _ => b ^ c ^ d,
            };
            let x = a.rotate_left(5).wrapping_add(mixed).wrapping_add(e).wrapping_add(K1[t / 20]).wrapping_add(w[t]);
            (e, d, c, b, a) = (d, c, b.rotate_left(30), a, x);
        }
        s.iter_mut().zip([a, b, c, d, e]).for_each(|(s, x)| *s = s.wrapping_add(x));
    }
    for (i, x) in s.iter().enumerate() {
        state[4 * i..][..4].copy_from_slice(&x.to_le_bytes());
    }
}

/// `Digest512` in the interpreter.
pub(crate) fn digest512(state: &mut [u8], data: &[u8]) {
    let mut s: [u64; 8] = std::array::from_fn(|i| u64::from_le_bytes(state[8 * i..][..8].try_into().expect("eight")));
    for block in data.as_chunks::<128>().0 {
        let mut w: Vec<u64> = block.as_chunks::<8>().0.iter().map(|b| u64::from_be_bytes(*b)).collect();
        for t in 16..80 {
            let (a, b) = (w[t - 15], w[t - 2]);
            let first = a.rotate_right(1) ^ a.rotate_right(8) ^ a >> 7;
            let second = b.rotate_right(19) ^ b.rotate_right(61) ^ b >> 6;
            w.push(w[t - 16].wrapping_add(first).wrapping_add(w[t - 7]).wrapping_add(second));
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = s;
        for t in 0..80 {
            let one = e.rotate_right(14) ^ e.rotate_right(18) ^ e.rotate_right(41);
            let x = h.wrapping_add(one).wrapping_add(g ^ e & (f ^ g)).wrapping_add(K512[t]).wrapping_add(w[t]);
            let zero = a.rotate_right(28) ^ a.rotate_right(34) ^ a.rotate_right(39);
            let y = zero.wrapping_add(a & b ^ a & c ^ b & c);
            (h, g, f, e, d, c, b, a) = (g, f, e, d.wrapping_add(x), c, b, a, x.wrapping_add(y));
        }
        s.iter_mut().zip([a, b, c, d, e, f, g, h]).for_each(|(s, x)| *s = s.wrapping_add(x));
    }
    for (i, x) in s.iter().enumerate() {
        state[8 * i..][..8].copy_from_slice(&x.to_le_bytes());
    }
}

/// `Fold` in the interpreter: bit by bit.
pub(crate) fn fold(crc: i64, data: &[u8], kind: i64) -> i64 {
    let poly: u64 = match kind {
        _ if data.len() < 16 => return -22,
        0 => 0xEDB8_8320,
        1 => 0x82F6_3B78,
        2 => 0xC96C_5795_D787_0F42,
        _ => return -22,
    };
    data.iter().fold(crc as u64, |crc, b| (0..8).fold(crc ^ u64::from(*b), |x, _| x >> 1 ^ if x & 1 != 0 { poly } else { 0 })) as i64
}
