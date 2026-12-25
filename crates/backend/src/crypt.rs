//! The four rows of `SYS_TABLE` that are no system calls: the instructions a processor has for AES, for multiplying without carries and for
//! SHA-256. `std/crypto/hard.vow` is what uses them.
//!
//! - `Processor` says which the processor has: [`AES`] and [`SHA256`]. The program asks once, before `main`, and keeps the answer.
//! - `Cipher(keys, rounds, counter, data, len)` adds the key stream of AES in counter mode to the whole blocks of `data`. `keys` has 16 bytes for
//!   each round and 16 more. The last four bytes of `counter`, the highest first, count the blocks; `counter` itself stays as it is.
//!   The result is 0, or -22 when `rounds` is not from 1 to 14.
//! - `Multiply(sum, powers, data, len)` goes on with a POLYVAL (RFC 8452) of the whole blocks of `data`, each with its bytes turned around, which
//!   makes it GHASH. `powers` has the first eight powers of the key.
//! - `Digest(state, data, len)` goes on with a SHA-256 of the whole blocks of 64 bytes. `state` has its eight words of 32 bits.
//!
//! Where the processor does not have their instructions the last three give -38 and do nothing. The time they take depends on `rounds` and `len`
//! only. They destroy no register but those that a call may destroy.
//!
//! The interpreter has them written out below, but says that its processor has none of them, so that what a program does there is what it
//! does on the simplest processor. In WebAssembly nobody has them ([`without`]).

pub(crate) mod a64;
pub(crate) mod x86;

use crate::opt::for_each_child_mut;
use vow_ir::{Expr, PrimOp, Program, SysOp};

/// Bits of the result of `Processor`.
pub(crate) const AES: i64 = 1;
pub(crate) const SHA256: i64 = 2;

/// The rounds of AES with a key of 32 bytes.
const MOST_ROUNDS: i64 = 14;

/// Whether the operation is one of these.
pub(crate) fn is(op: SysOp) -> bool {
    matches!(op, SysOp::Processor | SysOp::Cipher | SysOp::Multiply | SysOp::Digest)
}

/// What the last three give where there are no such instructions.
pub(crate) const ENOSYS: i64 = 38;

/// The program for a target without any of this, if it asks for it.
pub(crate) fn without(program: &Program) -> Program {
    fn change(e: &mut Expr) {
        for_each_child_mut(e, change);
        let Expr::Prim { op: PrimOp::Sys(op), args } = e else { return };
        if !is(*op) {
            return;
        }
        // The operands are still evaluated, and count for nothing.
        let two = |op, a, b| Expr::Prim { op, args: vec![a, b] };
        let sum = std::mem::take(args).into_iter().reduce(|a, b| two(PrimOp::Add, a, b));
        *e = match sum {
            None => Expr::Int(0),
            Some(sum) => two(PrimOp::Or, two(PrimOp::And, sum, Expr::Int(0)), Expr::Int(-ENOSYS)),
        };
    }
    let mut program = program.clone();
    program.funcs.iter_mut().for_each(|f| change(&mut f.body));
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
