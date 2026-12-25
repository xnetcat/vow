//! The operations of `crypt.rs` on ARM64: `aese`, `pmull` and the instructions for SHA-256.
//!
//! The operands are in `x0`-`x4`, addresses already turned into pointers. `x0`-`x15`, `v0`-`v7` and `v16`-`v31` are free.

use super::{AES, ENOSYS, K, MOST_ROUNDS, POLY, SHA256};
use crate::a64::neon::{self, Bits, V3};
use crate::a64::{self, Asm, Cc, Else, Logic, Mem, Shift, Step, V0};
use crate::a64rt::Runtime;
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
fn load(t: u8, n: u8, i: i64) -> u32 {
    neon::access(true, 4, t, n, 16 * i)
}
fn store(t: u8, n: u8, i: i64) -> u32 {
    neon::access(false, 4, t, n, 16 * i)
}

/// First of all in a program, while the stack is as the system made it, and for a library in its `setup`. Every Mac with an ARM64 processor has all of these.
pub(crate) fn detect(rt: &mut Runtime, asm: &mut Asm) {
    const AT_HWCAP: u64 = 16;
    if !rt.linux() {
        asm.mov_imm(9, AES | SHA256);
    } else {
        if rt.way.library {
            // The stack is that of whoever calls the library.
            asm.mov_imm(0, AT_HWCAP as i64);
            rt.libc(asm, "getauxval");
            asm.put(a64::mov(11, 0));
        } else {
            above_the_stack(asm, AT_HWCAP);
        }
        // AES and PMULL are bits 3 and 4, SHA2 is bit 6.
        asm.put(a64::extract(false, 9, 11, 3, 1));
        asm.put(a64::extract(false, 12, 11, 4, 1));
        asm.put(a64::logic(Logic::And, false, 9, 9, 12, Shift::Lsl, 0));
        asm.put(a64::extract(false, 12, 11, 6, 1));
        asm.put(a64::logic(Logic::Orr, false, 9, 9, 12, Shift::Lsl, 1));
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
    asm.jump_bit(false, 9, if op == SysOp::Digest { 1 } else { 0 }, missing);
    match op {
        SysOp::Cipher => cipher(asm),
        SysOp::Multiply => multiply(asm),
        SysOp::Digest => digest(asm),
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
        ];
        assert_eq!(got, WORDS);
    }
    const WORDS: [u32; 10] =
        [0x4E28_4A41, 0x4E28_6A41, 0x0EFF_E241, 0x4EFF_E241, 0x5E1F_4241, 0x5E1F_5241, 0x5E28_2A41, 0x5E1F_6241, 0x6E20_0A41, 0x4E20_0A41];
}
