//! The operations of `crypt.rs` on ARM64: `aese`, `pmull` and the instructions for SHA-1, SHA-256 and SHA-512.
//!
//! The operands are in `x0`-`x4`, addresses already turned into pointers. `x0`-`x15`, `v0`-`v7` and `v16`-`v31` are free.

use super::{Folding, ENOSYS, FOLDING, K, K1, K512, MOST_ROUNDS, POLY};
use crate::a64::neon::{self, Bits, V3};
use crate::a64::{self, Asm, Cc, Else, Logic, Mem, Shift, Step, V0};
use crate::a64rt::Runtime;
use crate::x86win::arm64;
use vow_ir::processor::{AES, FOLD, SHA1, SHA256, SHA512, SHUFFLE};
use vow_ir::SysOp;

/// Where the state has what `Processor` gives, for the whole run.
const HAS: u64 = 32;

const SP: u8 = a64::SP;

/// The number of an instruction with two or three registers, which are the vectors `d`, `n` and `m`.
fn crypto(word: u32, d: u8, n: u8, m: u8) -> u32 {
    let r = |r: u8| u32::from(r - V0);
    word | r(m) << 16 | r(n) << 5 | r(d)
}

const fn v(n: u8) -> u8 {
    V0 + n
}

fn aese(d: u8, n: u8) -> u32 {
    crypto(0x4E28_4800, d, n, V0)
}
fn aesmc(d: u8, n: u8) -> u32 {
    crypto(0x4E28_6800, d, n, V0)
}
/// The product without carries of the lower halves, or of the upper ones.
fn pmull(high: bool, d: u8, n: u8, m: u8) -> u32 {
    crypto(if high { 0x4EE0_E000 } else { 0x0EE0_E000 }, d, n, m)
}
fn sha256h(second: bool, d: u8, n: u8, m: u8) -> u32 {
    crypto(if second { 0x5E00_5000 } else { 0x5E00_4000 }, d, n, m)
}
fn sha256su0(d: u8, n: u8) -> u32 {
    crypto(0x5E28_2800, d, n, V0)
}
fn sha256su1(d: u8, n: u8, m: u8) -> u32 {
    crypto(0x5E00_6000, d, n, m)
}
/// Four rounds of SHA-1, of the kind 0, 1 or 2.
fn sha1rounds(kind: u8, d: u8, n: u8, m: u8) -> u32 {
    crypto(0x5E00_0000 | u32::from(kind) << 12, d, n, m)
}
fn sha1h(d: u8, n: u8) -> u32 {
    crypto(0x5E28_0800, d, n, V0)
}
fn sha1su0(d: u8, n: u8, m: u8) -> u32 {
    crypto(0x5E00_3000, d, n, m)
}
fn sha1su1(d: u8, n: u8) -> u32 {
    crypto(0x5E28_1800, d, n, V0)
}
fn sha512h(second: bool, d: u8, n: u8, m: u8) -> u32 {
    crypto(if second { 0xCE60_8400 } else { 0xCE60_8000 }, d, n, m)
}
fn sha512su0(d: u8, n: u8) -> u32 {
    crypto(0xCEC0_8000, d, n, V0)
}
fn sha512su1(d: u8, n: u8, m: u8) -> u32 {
    crypto(0xCE60_8800, d, n, m)
}
/// Turns the bytes around in every word of 4, or of 8.
fn turned(wide: bool, d: u8, n: u8) -> u32 {
    crypto(if wide { 0x4E20_0800 } else { 0x6E20_0800 }, d, n, V0)
}
fn xor(d: u8, n: u8, m: u8) -> u32 {
    neon::bits(Bits::Xor, d, n, m)
}
fn add(d: u8, n: u8, m: u8) -> u32 {
    neon::three(V3::Add, 2, d, n, m)
}
fn add64(d: u8, n: u8, m: u8) -> u32 {
    neon::three(V3::Add, 3, d, n, m)
}
fn load(t: u8, n: u8, i: i64) -> u32 {
    neon::access(true, 4, t, n, 16 * i)
}
fn store(t: u8, n: u8, i: i64) -> u32 {
    neon::access(false, 4, t, n, 16 * i)
}

/// First of all in a program, while the stack is as the system made it, and for a library in its `setup`. Every Mac with an ARM64 processor has all of these.
pub(crate) fn detect(rt: &mut Runtime, asm: &mut Asm) {
    const AT_HWCAP: u64 = 16;
    if rt.mac() {
        asm.mov_imm(9, AES | SHA256 | SHA1 | SHA512 | FOLD | if rt.way.shuffle { SHUFFLE } else { 0 });
    } else {
        if rt.windows() {
            arm64::features(rt, asm);
        } else if rt.way.library {
            // The stack is that of whoever calls the library.
            asm.mov_imm(0, AT_HWCAP as i64);
            rt.libc(asm, "getauxval");
            asm.put(a64::mov(11, 0));
        } else {
            above_the_stack(asm, AT_HWCAP);
        }
        // AES and PMULL are the bits 3 and 4, SHA1 is 5, SHA2 6 and SHA512 21.
        asm.put(a64::extract(false, 9, 11, 3, 1));
        asm.put(a64::extract(false, 12, 11, 4, 1));
        asm.put(a64::logic(Logic::And, false, 9, 9, 12, Shift::Lsl, 0));
        for (from, bit) in [(4, FOLD), (5, SHA1), (6, SHA256), (21, SHA512)] {
            asm.put(a64::extract(false, 12, 11, from, 1));
            asm.put(a64::logic(Logic::Orr, false, 9, 9, 12, Shift::Lsl, bit.trailing_zeros() as u8));
        }
        // Each one has `tbl`, but not every program.
        if rt.way.shuffle {
            asm.put(a64::logic_imm(Logic::Orr, 9, 9, SHUFFLE as u64));
        }
    }
    rt.state(asm, 10, HAS);
    asm.put(a64::store(Mem::X, 9, 10, 0));
}

/// `x11` = what the kernel says of `what`, or 0.
fn above_the_stack(asm: &mut Asm, what: u64) {
    // The number of arguments, these, a zero, the environment, a zero, and then pairs: what it is, and the value. A 0 is the end.
    let (skip, pairs, found) = (asm.label(), asm.label(), asm.label());
    asm.put(a64::load(Mem::X, 9, SP, 0));
    asm.add_imm(10, SP, 16);
    asm.put(a64::insert_zero(false, 9, 9, 3, 32));
    asm.put(a64::add(10, 10, 9));
    asm.bind(skip);
    asm.put(a64::load(Mem::X, 9, 10, 0));
    asm.add_imm(10, 10, 8);
    asm.jump_not_zero(9, skip);
    asm.bind(pairs);
    asm.put(a64::pair(true, 9, 11, 10, 0, Step::None));
    asm.add_imm(10, 10, 16);
    asm.put(a64::cmp_imm(9, what));
    asm.jump_if(Cc::Eq, found);
    asm.jump_not_zero(9, pairs);
    asm.put(a64::mov(11, a64::ZR));
    asm.bind(found);
}

/// The whole of an operation but its return: result in `x0`.
pub(crate) fn operation(rt: &Runtime, asm: &mut Asm, op: SysOp) {
    let (missing, end) = (asm.label(), asm.label());
    rt.state(asm, 9, HAS);
    asm.put(a64::load(Mem::X, 9, 9, 0));
    if op == SysOp::Processor {
        asm.put(a64::mov(0, 9));
        return;
    }
    asm.jump_bit(false, 9, op.needs().trailing_zeros() as u8, missing);
    match op {
        SysOp::Cipher => cipher(asm),
        SysOp::Multiply => multiply(asm),
        SysOp::Digest => digest(asm),
        SysOp::Digest1 => digest1(asm),
        SysOp::Digest512 => digest512(asm),
        SysOp::Fold => fold(asm),
        _ => unreachable!("a system call"),
    }
    asm.jump(end);
    asm.bind(missing);
    asm.mov_imm(0, -ENOSYS);
    asm.bind(end);
}

/// `v0`-`v7`: blocks. `v16`: a key. `v17`: what is needed for a moment. `v18`: the counter, with each word turned around. `v19`: 1 in the last
/// word.
fn cipher(asm: &mut Asm) {
    const KEY: u8 = v(16);
    const T: u8 = v(17);
    const NUMBER: u8 = v(18);
    const ONE: u8 = v(19);
    let (bad, wide, single, done, end) = (asm.label(), asm.label(), asm.label(), asm.label(), asm.label());
    asm.add_imm(9, 1, -1);
    asm.put(a64::cmp_imm(9, MOST_ROUNDS as u64 - 1));
    asm.jump_if(Cc::Hi, bad);
    asm.put(load(NUMBER, 2, 0));
    asm.put(turned(false, NUMBER, NUMBER));
    asm.constants(ONE, [0, 1 << 32]);
    asm.put(a64::shift_imm(Shift::Lsr, 4, 4, 4));
    for (first, blocks, after) in [(wide, 8, single), (single, 1, done)] {
        asm.bind(first);
        asm.put(a64::cmp_imm(4, blocks as u64));
        asm.jump_if(Cc::Lo, after);
        for i in 0..blocks as u8 {
            asm.put(turned(false, v(i), NUMBER));
            asm.put(add(NUMBER, NUMBER, ONE));
        }
        let (again, last) = (asm.label(), asm.label());
        asm.put(a64::mov(9, 0));
        asm.add_imm(10, 1, -1);
        asm.jump_zero(10, last);
        asm.bind(again);
        asm.put(load(KEY, 9, 0));
        for i in 0..blocks as u8 {
            asm.put(aese(v(i), KEY));
            asm.put(aesmc(v(i), v(i)));
        }
        asm.add_imm(9, 9, 16);
        asm.add_imm(10, 10, -1);
        asm.jump_not_zero(10, again);
        asm.bind(last);
        asm.put(load(KEY, 9, 0));
        for i in 0..blocks as u8 {
            asm.put(aese(v(i), KEY));
        }
        asm.put(load(KEY, 9, 1));
        for i in 0..blocks as u8 {
            asm.put(load(T, 3, i.into()));
            asm.put(xor(v(i), v(i), KEY));
            asm.put(xor(v(i), v(i), T));
            asm.put(store(v(i), 3, i.into()));
        }
        asm.add_imm(3, 3, 16 * blocks);
        asm.add_imm(4, 4, -blocks);
        asm.jump(first);
    }
    asm.bind(done);
    asm.mov_imm(0, 0);
    asm.jump(end);
    asm.bind(bad);
    asm.mov_imm(0, -22);
    asm.bind(end);
}

/// As on x86-64.
fn multiply(asm: &mut Asm) {
    const SUM: u8 = v(0);
    const LOW: u8 = v(1);
    const MIDDLE: u8 = v(2);
    const HIGH: u8 = v(3);
    const BLOCK: u8 = v(4);
    const POWER: u8 = v(5);
    const T: u8 = v(6);
    const OTHER: u8 = v(7);
    const REST: u8 = v(16);
    const ZERO: u8 = v(17);
    let (blocks, done, again) = (asm.label(), asm.label(), asm.label());
    asm.constants(REST, [POLY, POLY]);
    asm.put(xor(ZERO, ZERO, ZERO));
    asm.put(load(SUM, 0, 0));
    asm.put(a64::shift_imm(Shift::Lsr, 3, 3, 4));
    asm.bind(blocks);
    asm.jump_zero(3, done);
    asm.mov_imm(9, 8);
    asm.put(a64::cmp(3, 9));
    asm.put(a64::select(Else::Same, 9, 3, 9, Cc::Lo));
    asm.put(a64::sub(3, 3, 9));
    // The place of the power for the first of them.
    asm.put(a64::insert_zero(false, 10, 9, 4, 8));
    asm.put(a64::add(10, 10, 1));
    asm.add_imm(10, 10, -16);
    for r in [LOW, MIDDLE, HIGH] {
        asm.put(neon::mov(r, ZERO));
    }
    asm.bind(again);
    asm.put(load(BLOCK, 2, 0));
    asm.put(turned(true, BLOCK, BLOCK));
    asm.put(neon::ext(BLOCK, BLOCK, BLOCK, 8));
    asm.put(xor(BLOCK, BLOCK, SUM));
    asm.put(neon::mov(SUM, ZERO));
    asm.put(load(POWER, 10, 0));
    asm.put(neon::ext(OTHER, POWER, POWER, 8));
    for (high, by, sum) in [(false, POWER, LOW), (true, POWER, HIGH), (false, OTHER, MIDDLE), (true, OTHER, MIDDLE)] {
        asm.put(pmull(high, T, BLOCK, by));
        asm.put(xor(sum, sum, T));
    }
    asm.add_imm(2, 2, 16);
    asm.add_imm(10, 10, -16);
    asm.add_imm(9, 9, -1);
    asm.jump_not_zero(9, again);
    asm.put(neon::ext(T, ZERO, MIDDLE, 8));
    asm.put(neon::ext(MIDDLE, MIDDLE, ZERO, 8));
    asm.put(xor(LOW, LOW, T));
    asm.put(xor(HIGH, HIGH, MIDDLE));
    for _ in 0..2 {
        asm.put(pmull(false, T, LOW, REST));
        asm.put(neon::ext(LOW, LOW, LOW, 8));
        asm.put(xor(LOW, LOW, T));
    }
    asm.put(xor(SUM, LOW, HIGH));
    asm.jump(blocks);
    asm.bind(done);
    asm.put(store(SUM, 0, 0));
    asm.mov_imm(0, 0);
}

/// `v0` and `v1`: the state. `v2` and `v3`: as it was. `v4`-`v7`: words of the message.
fn digest(asm: &mut Asm) {
    const FIRST: u8 = v(0);
    const SECOND: u8 = v(1);
    const MESSAGE: u8 = v(4);
    const MIX: u8 = v(16);
    const T: u8 = v(17);
    let (block, done) = (asm.label(), asm.label());
    asm.put(load(FIRST, 0, 0));
    asm.put(load(SECOND, 0, 1));
    asm.bind(block);
    asm.put(a64::cmp_imm(2, 64));
    asm.jump_if(Cc::Lo, done);
    asm.put(neon::mov(v(2), FIRST));
    asm.put(neon::mov(v(3), SECOND));
    // All of the block first: the first round already mixes its four parts.
    for i in 0..4_u8 {
        asm.put(load(MESSAGE + i, 1, i.into()));
        asm.put(turned(false, MESSAGE + i, MESSAGE + i));
    }
    for i in 0..16_u8 {
        let m = |k: u8| MESSAGE + (i + k) % 4;
        let k = |j: usize| u64::from(K[4 * usize::from(i) + j]) | u64::from(K[4 * usize::from(i) + j + 1]) << 32;
        asm.constants(MIX, [k(0), k(2)]);
        asm.put(add(MIX, MIX, m(0)));
        if i < 12 {
            asm.put(sha256su0(m(0), m(1)));
            asm.put(sha256su1(m(0), m(2), m(3)));
        }
        asm.put(neon::mov(T, FIRST));
        asm.put(sha256h(false, FIRST, SECOND, MIX));
        asm.put(sha256h(true, SECOND, T, MIX));
    }
    asm.put(add(FIRST, FIRST, v(2)));
    asm.put(add(SECOND, SECOND, v(3)));
    asm.add_imm(1, 1, 64);
    asm.add_imm(2, 2, -64);
    asm.jump(block);
    asm.bind(done);
    asm.put(store(FIRST, 0, 0));
    asm.put(store(SECOND, 0, 1));
    asm.mov_imm(0, 0);
}

/// `v0`: four of the words. `v1`: the fifth. `v2` and `v3`: as they were. `v4`-`v7`: words of the message.
fn digest1(asm: &mut Asm) {
    const STATE: u8 = v(0);
    const FIFTH: u8 = v(1);
    const MESSAGE: u8 = v(4);
    const MIX: u8 = v(16);
    const T: u8 = v(17);
    let (block, done) = (asm.label(), asm.label());
    asm.put(load(STATE, 0, 0));
    asm.put(a64::load(Mem::S, FIFTH, 0, 16));
    asm.bind(block);
    asm.put(a64::cmp_imm(2, 64));
    asm.jump_if(Cc::Lo, done);
    asm.put(neon::mov(v(2), STATE));
    asm.put(neon::mov(v(3), FIFTH));
    for i in 0..4_u8 {
        asm.put(load(MESSAGE + i, 1, i.into()));
        asm.put(turned(false, MESSAGE + i, MESSAGE + i));
    }
    for i in 0..20_u8 {
        let m = |k: u8| MESSAGE + (i + k) % 4;
        if i % 5 == 0 {
            let k = u64::from(K1[usize::from(i / 5)]);
            asm.constants(T, [k | k << 32; 2]);
        }
        asm.put(add(MIX, m(0), T));
        if i < 16 {
            asm.put(sha1su0(m(0), m(1), m(2)));
            asm.put(sha1su1(m(0), m(3)));
        }
        asm.put(sha1h(v(18), STATE));
        asm.put(sha1rounds([0, 1, 2, 1][usize::from(i / 5)], STATE, FIFTH, MIX));
        asm.put(neon::mov(FIFTH, v(18)));
    }
    asm.put(add(STATE, STATE, v(2)));
    asm.put(add(FIFTH, FIFTH, v(3)));
    asm.add_imm(1, 1, 64);
    asm.add_imm(2, 2, -64);
    asm.jump(block);
    asm.bind(done);
    asm.put(store(STATE, 0, 0));
    asm.put(a64::store(Mem::S, FIFTH, 0, 16));
    asm.mov_imm(0, 0);
}

/// `v0`-`v4`: the state, two words in each, and one that is free. `v24`-`v27`: as it was. `v16`-`v23`: words of the message.
fn digest512(asm: &mut Asm) {
    const MESSAGE: u8 = v(16);
    const MIX: u8 = v(5);
    const T: u8 = v(6);
    const U: u8 = v(7);
    let (block, done) = (asm.label(), asm.label());
    for i in 0..4_u8 {
        asm.put(load(v(i), 0, i.into()));
    }
    asm.bind(block);
    asm.put(a64::cmp_imm(2, 128));
    asm.jump_if(Cc::Lo, done);
    for i in 0..4_u8 {
        asm.put(neon::mov(v(24 + i), v(i)));
    }
    for i in 0..8_u8 {
        asm.put(load(MESSAGE + i, 1, i.into()));
        asm.put(turned(true, MESSAGE + i, MESSAGE + i));
    }
    // Where the first two words are, the second two and so on, and what is free. Two rounds move them on.
    let mut s = [v(0), v(1), v(2), v(3), v(4)];
    for i in 0..40_u8 {
        let m = |k: u8| MESSAGE + (i + k) % 8;
        let [ab, cd, ef, gh, free] = s;
        asm.constants(MIX, [K512[2 * usize::from(i)], K512[2 * usize::from(i) + 1]]);
        asm.put(add64(MIX, MIX, m(0)));
        asm.put(neon::ext(MIX, MIX, MIX, 8));
        asm.put(neon::ext(T, ef, gh, 8));
        asm.put(neon::ext(U, cd, ef, 8));
        asm.put(add64(gh, gh, MIX));
        if i < 32 {
            asm.put(neon::ext(MIX, m(4), m(5), 8));
            asm.put(sha512su0(m(0), m(1)));
            asm.put(sha512su1(m(0), m(7), MIX));
        }
        asm.put(sha512h(false, gh, T, U));
        asm.put(add64(free, cd, gh));
        asm.put(sha512h(true, gh, cd, ab));
        s = [gh, ab, free, ef, cd];
    }
    for i in 0..4_u8 {
        asm.put(add64(v(i), s[usize::from(i)], v(24 + i)));
    }
    asm.add_imm(1, 1, 128);
    asm.add_imm(2, 2, -128);
    asm.jump(block);
    asm.bind(done);
    for i in 0..4_u8 {
        asm.put(store(v(i), 0, i.into()));
    }
    asm.mov_imm(0, 0);
}

/// As on x86-64. The remainder so far is in `x0`, and the kind in `x3`.
fn fold(asm: &mut Asm) {
    const SUM: u8 = v(0); // to v3
    const NEW: u8 = v(4);
    const T: u8 = v(5);
    const FAR: u8 = v(6);
    const NEAR: u8 = v(7);
    const LAST: u8 = v(16);
    const PLACES: u8 = v(17);
    /// `INVERSE` and the polynomial.
    const INVERSE: u8 = v(18);
    fn step(asm: &mut Asm, x: u8, by: u8) {
        asm.put(pmull(false, T, x, by));
        asm.put(pmull(true, x, x, by));
        asm.put(xor(x, x, T));
        asm.put(xor(x, x, NEW));
    }
    let (ready, bad, over) = (asm.label(), asm.label(), asm.label());
    let (fours, together, one, ones, rest, end) = (asm.label(), asm.label(), asm.label(), asm.label(), asm.label(), asm.label());
    asm.put(a64::cmp_imm(2, 16));
    asm.jump_if(Cc::Lo, bad);
    for (kind, Folding { far, near, inverse, poly, last }) in FOLDING.into_iter().enumerate() {
        let other = asm.label();
        asm.put(a64::cmp_imm(3, kind as u64));
        asm.jump_if(Cc::Ne, other);
        asm.constants(FAR, far);
        asm.constants(NEAR, near);
        asm.constants(INVERSE, [inverse, poly]);
        asm.constants(LAST, [last, 0]);
        asm.jump(ready);
        asm.bind(other);
    }
    asm.jump(bad);
    asm.bind(ready);
    asm.put(a64::from_bits(T, 0));
    asm.put(load(SUM, 1, 0));
    asm.put(xor(SUM, SUM, T));
    asm.put(a64::cmp_imm(2, 64));
    asm.jump_if(Cc::Lo, one);
    for i in 1..4 {
        asm.put(load(SUM + i, 1, i.into()));
    }
    asm.bind(fours);
    asm.add_imm(1, 1, 64);
    asm.add_imm(2, 2, -64);
    asm.put(a64::cmp_imm(2, 64));
    asm.jump_if(Cc::Lo, together);
    for i in 0..4 {
        asm.put(load(NEW, 1, i.into()));
        step(asm, SUM + i, FAR);
    }
    asm.jump(fours);
    asm.bind(together);
    for i in 1..4 {
        asm.put(neon::mov(NEW, SUM + i));
        step(asm, SUM, NEAR);
    }
    asm.jump(ones);
    asm.bind(one);
    asm.add_imm(1, 1, 16);
    asm.add_imm(2, 2, -16);
    asm.bind(ones);
    asm.put(a64::cmp_imm(2, 16));
    asm.jump_if(Cc::Lo, rest);
    asm.put(load(NEW, 1, 0));
    step(asm, SUM, NEAR);
    asm.jump(one);
    asm.bind(rest);
    asm.jump_zero(2, end);
    // A place from 16 on stands for no byte.
    asm.put(a64::add(1, 1, 2));
    asm.add_imm(1, 1, -16);
    asm.put(load(NEW, 1, 0));
    asm.constants(PLACES, [0x0706_0504_0302_0100, 0x0F0E_0D0C_0B0A_0908]);
    asm.put(neon::dup(0, T, 2));
    asm.put(neon::three(V3::Add, 0, PLACES, PLACES, T));
    asm.put(neon::table(T, SUM, PLACES));
    // Those from 16 on have the bit 4.
    asm.put(neon::shl(0, v(1), PLACES, 3));
    asm.put(neon::shr(true, 0, v(1), v(1), 7));
    asm.put(neon::bits(Bits::And, NEW, NEW, v(1)));
    asm.put(neon::bits(Bits::Or, NEW, NEW, T));
    asm.constants(T, [0x1010_1010_1010_1010; 2]);
    asm.put(neon::three(V3::Sub, 0, PLACES, PLACES, T));
    asm.put(neon::table(SUM, SUM, PLACES));
    step(asm, SUM, NEAR);
    asm.bind(end);
    asm.put(xor(v(1), v(1), v(1)));
    asm.put(neon::ext(NEAR, NEAR, NEAR, 8));
    asm.put(pmull(false, T, SUM, NEAR));
    asm.put(neon::ext(SUM, SUM, v(1), 8));
    asm.put(xor(SUM, SUM, T));
    asm.put(pmull(false, T, SUM, INVERSE));
    asm.put(neon::bits(Bits::And, LAST, LAST, T));
    asm.put(neon::ext(INVERSE, INVERSE, INVERSE, 8));
    asm.put(pmull(false, T, T, INVERSE));
    asm.put(xor(T, T, SUM));
    asm.put(neon::ext(T, T, T, 8));
    asm.put(xor(T, T, LAST));
    asm.put(neon::first(false, 3, 0, T));
    asm.jump(over);
    asm.bind(bad);
    asm.mov_imm(0, -22);
    asm.bind(over);
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What an assembler (LLVM 18) makes of them.
    #[test]
    fn the_words_are_those_of_an_assembler() {
        let (d, n, m) = (v(1), v(18), v(31));
        let got = [
            aese(d, n),
            aesmc(d, n),
            pmull(false, d, n, m),
            pmull(true, d, n, m),
            sha256h(false, d, n, m),
            sha256h(true, d, n, m),
            sha256su0(d, n),
            sha256su1(d, n, m),
            turned(false, d, n),
            turned(true, d, n),
            sha1rounds(0, d, n, m),
            sha1rounds(1, d, n, m),
            sha1rounds(2, d, n, m),
            sha1h(d, n),
            sha1su0(d, n, m),
            sha1su1(d, n),
            sha512h(false, d, n, m),
            sha512h(true, d, n, m),
            sha512su0(d, n),
            sha512su1(d, n, m),
        ];
        assert_eq!(got, WORDS);
    }
    const WORDS: [u32; 20] = [
        0x4E28_4A41,
        0x4E28_6A41,
        0x0EFF_E241,
        0x4EFF_E241,
        0x5E1F_4241,
        0x5E1F_5241,
        0x5E28_2A41,
        0x5E1F_6241,
        0x6E20_0A41,
        0x4E20_0A41,
        0x5E1F_0241,
        0x5E1F_1241,
        0x5E1F_2241,
        0x5E28_0A41,
        0x5E1F_3241,
        0x5E28_1A41,
        0xCE7F_8241,
        0xCE7F_8641,
        0xCEC0_8241,
        0xCE7F_8A41,
    ];
}
