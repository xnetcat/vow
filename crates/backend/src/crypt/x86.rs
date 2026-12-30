//! The operations of `crypt.rs` on x86-64: AES-NI, `pclmulqdq` and the instructions for SHA-1 and SHA-256, with registers of 16 bytes and without VEX
//! prefixes, so that every processor that has them can run this. SHA-512 takes AVX2 and BMI2, since few of these processors have more for it.
//!
//! The operands are where [`emit_operation`] says, addresses already turned into pointers. `r8`-`r11`, `rax`, `rcx` and all `xmm` are free.

use super::{Folding, ENOSYS, FOLDING, K, K512, MOST_ROUNDS, POLY};
use crate::ra::*;
use crate::state::x86::PROCESSOR;
use crate::x86::{Asm, Label};
use crate::x86opt::{alu_imm, based, enc, mov_r_imm, mov_r_rm, mov_rm_r, vex, Form, Rm, LEA};
use crate::x86rt::{pop, push};
use vow_ir::processor::{FOLD, SHA1, SHA256, SHA512, SHUFFLE};

use crate::vector::x86::AVX2;
use vow_ir::SysOp;

const HAS: Rm = Rm::Abs(PROCESSOR);

const CC_B: u8 = 0x2;
const CC_AE: u8 = 0x3;
const CC_E: u8 = 0x4;
const CC_NE: u8 = 0x5;
const CC_A: u8 = 0x7;
const CC_L: u8 = 0xC;
const RET: u8 = 0xC3;

/// An instruction on `xmm` registers: its prefix (0 for none), and its bytes from `0F` on.
type Op = (u8, &'static [u8]);

const LOAD: Op = (0, &[0x0F, 0x10]); // movups
const STORE: Op = (0, &[0x0F, 0x11]);
const MOVE: Op = (0x66, &[0x0F, 0x6F]); // movdqa
const XOR: Op = (0x66, &[0x0F, 0xEF]);
const ADD: Op = (0x66, &[0x0F, 0xFE]); // paddd
const BYTES: Op = (0x66, &[0x0F, 0x38, 0x00]); // pshufb
const WORDS: Op = (0x66, &[0x0F, 0x70]); // pshufd
const HALVES: Op = (0x66, &[0x0F, 0x6C]); // punpcklqdq
const ALIGN: Op = (0x66, &[0x0F, 0x3A, 0x0F]); // palignr
const BLEND: Op = (0x66, &[0x0F, 0x3A, 0x0E]); // pblendw
const CLMUL: Op = (0x66, &[0x0F, 0x3A, 0x44]); // pclmulqdq
const ROUND: Op = (0x66, &[0x0F, 0x38, 0xDC]); // aesenc
const LAST_ROUND: Op = (0x66, &[0x0F, 0x38, 0xDD]); // aesenclast
const ROUNDS2: Op = (0, &[0x0F, 0x38, 0xCB]); // sha256rnds2, with xmm0
const MESSAGE1: Op = (0, &[0x0F, 0x38, 0xCC]); // sha256msg1
const MESSAGE2: Op = (0, &[0x0F, 0x38, 0xCD]); // sha256msg2

const BYTES_BY: Op = (0x66, &[0x0F, 0x38, 0x10]); // pblendvb, with xmm0
const ROUNDS4: Op = (0, &[0x0F, 0x3A, 0xCC]); // sha1rnds4
const NEXT: Op = (0, &[0x0F, 0x38, 0xC8]); // sha1nexte
const FIRST1: Op = (0, &[0x0F, 0x38, 0xC9]); // sha1msg1
const SECOND1: Op = (0, &[0x0F, 0x38, 0xCA]); // sha1msg2

/// `op xmm<d>, from`
fn sse(asm: &mut Asm, op: Op, d: u8, from: Rm) {
    if op.0 != 0 {
        asm.bytes(&[op.0]);
    }
    enc(asm, false, false, op.1, d, from);
}

fn both(asm: &mut Asm, op: Op, d: u8, s: u8) {
    sse(asm, op, d, Rm::R(s));
}

fn with(asm: &mut Asm, op: Op, d: u8, s: u8, k: u8) {
    both(asm, op, d, s);
    asm.bytes(&[k]);
}

/// Shifts the whole of `xmm<d>` by eight bytes.
fn half(asm: &mut Asm, up: bool, d: u8) {
    sse(asm, (0x66, &[0x0F, 0x73]), if up { 7 } else { 3 }, Rm::R(d)); // pslldq, psrldq
    asm.bytes(&[8]);
}

/// Both halves of `xmm<d>`. Destroys `rax` and `xmm<t>`.
fn constant(asm: &mut Asm, d: u8, t: u8, low: u64, high: u64) {
    for (r, k) in [(d, low), (t, high)] {
        mov_r_imm(asm, RAX, k as i64, false);
        asm.bytes(&[0x66]);
        enc(asm, true, false, &[0x0F, 0x6E], r, Rm::R(RAX)); // movq
    }
    both(asm, HALVES, d, t);
}

/// The address `xmm`s are at: `base + 16 * i`.
fn at(base: u8, i: i32) -> Rm {
    based(base, 16 * i)
}

/// `reg op= k` for the operations of `81`.
fn number(asm: &mut Asm, op: u8, reg: u8, k: i32) {
    alu_imm(asm, op, Rm::R(reg), k);
}

const PLUS: u8 = 0;
const MINUS: u8 = 5;
const COMPARE: u8 = 7;

fn halve(asm: &mut Asm, reg: u8, by: u8) {
    enc(asm, true, false, &[0xC1], 5, Rm::R(reg)); // shr
    asm.bytes(&[by]);
}

/// Before `main` and any other thread. `cpuid` writes `rbx`, where `x86.rs` has how far the memory can grow.
pub(crate) fn emit_detect(asm: &mut Asm) {
    detect(asm, &|asm| asm.bytes(&[0x0F, 0xA2]));
}

/// `cpuid`: the instruction, or what a test has in its place.
fn detect(asm: &mut Asm, cpuid: &dyn Fn(&mut Asm)) {
    let no = asm.label();
    mov_r_rm(asm, R9, Rm::R(RBX));
    asm.bytes(&[0x45, 0x31, 0xC0]); // xor r8d, r8d: the answer
    asm.bytes(&[0xB8, 1, 0, 0, 0]); // mov eax, 1
    cpuid(asm);
    asm.bytes(&[0x89, 0xC8]); // mov eax, ecx
    let need = 1 << 1 | 1 << 9 | 1 << 19; // PCLMULQDQ, SSSE3 and SSE4.1
    asm.bytes(&[0x25]); // and eax, need
    asm.bytes(&i32::to_le_bytes(need));
    asm.bytes(&[0x3D]); // cmp eax, need
    asm.bytes(&i32::to_le_bytes(need));
    asm.jcc(CC_NE, no);
    asm.bytes(&[0xC1, 0xE9, 25, 0x83, 0xE1, 1]); // shr ecx, 25 ; and ecx, 1: AES
    asm.bytes(&[0x44, 0x8D, 0x41, FOLD as u8]); // lea r8d, [rcx + FOLD]
    asm.bytes(&[0x31, 0xC0]); // xor eax, eax: the highest leaf
    cpuid(asm);
    asm.bytes(&[0x83, 0xF8, 7]); // cmp eax, 7
    asm.jcc(CC_L, no);
    asm.bytes(&[0xB8, 7, 0, 0, 0, 0x31, 0xC9]); // mov eax, 7 ; xor ecx, ecx
    cpuid(asm);
    asm.bytes(&[0x89, 0xD8]); // mov eax, ebx
    asm.bytes(&[0xC1, 0xE8, 29, 0x83, 0xE0, 1]); // shr eax, 29 ; and eax, 1: SHA
    asm.bytes(&[0x6B, 0xC0, (SHA1 | SHA256) as u8]); // imul eax, eax, ..
    asm.bytes(&[0x41, 0x09, 0xC0]); // or r8d, eax
    let both: i32 = 1 << 5 | 1 << 8; // AVX2 and BMI2
    asm.bytes(&[0x81, 0xE3]); // and ebx, both
    asm.bytes(&both.to_le_bytes());
    asm.bytes(&[0x81, 0xFB]); // cmp ebx, both
    asm.bytes(&both.to_le_bytes());
    asm.jcc(CC_NE, no);
    asm.bytes(&[0xB8, 1, 0, 0, 0]); // mov eax, 1
    cpuid(asm);
    asm.bytes(&[0x0F, 0xBA, 0xE1, 27]); // bt ecx, 27: OSXSAVE
    asm.jcc(CC_AE, no);
    asm.bytes(&[0x31, 0xC9, 0x0F, 0x01, 0xD0]); // xor ecx, ecx ; xgetbv
    asm.bytes(&[0x83, 0xE0, 6, 0x83, 0xF8, 6]); // and eax, 6 ; cmp eax, 6: xmm and ymm are saved
    asm.jcc(CC_NE, no);
    asm.bytes(&[0x41, 0x83, 0xC8, SHA512 as u8]); // or r8d, ..
    asm.bind(no);
    enc(asm, true, false, &[0x89], R8, HAS);
    mov_r_rm(asm, RBX, Rm::R(R9));
}

/// The whole of an operation, with its return: operands in `rdi`, `rsi`, `rdx`, `r10` and `r8`, result in `rax`.
pub(crate) fn emit_operation(asm: &mut Asm, op: SysOp) {
    if op == SysOp::Processor {
        // `shuffle` is one instruction where the vectors are those of AVX2, which another test has found.
        enc(asm, false, false, &[0x0F, 0xB6], RAX, AVX2); // movzx eax, byte [AVX2]
        asm.bytes(&[0xC1, 0xE0, SHUFFLE.trailing_zeros() as u8]); // shl eax, ..
        enc(asm, true, false, &[0x0B], RAX, HAS); // or rax, [HAS]
        asm.bytes(&[RET]);
        return;
    }
    let there = asm.label();
    enc(asm, false, false, &[0xF6], 0, HAS); // test byte [HAS], ..
    asm.bytes(&[op.needs() as u8]);
    asm.jcc(CC_NE, there);
    mov_r_imm(asm, RAX, -ENOSYS, false);
    asm.bytes(&[RET]);
    asm.bind(there);
    match op {
        SysOp::Cipher => return cipher(asm),
        SysOp::Multiply => multiply(asm),
        SysOp::Digest => digest(asm),
        SysOp::Digest1 => digest1(asm),
        SysOp::Digest512 => digest512(asm),
        SysOp::Fold => fold(asm),
        _ => unreachable!("a system call"),
    }
    asm.bytes(&[RET]);
}

/// `xmm0`: the first key. `xmm1`-`xmm8`: blocks. `xmm9`: what is needed for a moment. `xmm13`: one. `xmm14`: turns the bytes around.
/// `xmm15`: the counter, turned around.
fn cipher(asm: &mut Asm) {
    const NUMBER: u8 = 15;
    const TURN: u8 = 14;
    const ONE: u8 = 13;
    const T: u8 = 9;
    let (bad, single, done, wide) = (asm.label(), asm.label(), asm.label(), asm.label());
    enc(asm, true, false, &[LEA], RAX, based(RSI, -1));
    number(asm, COMPARE, RAX, MOST_ROUNDS as i32 - 1);
    asm.jcc(CC_A, bad);
    constant(asm, TURN, T, 0x0809_0A0B_0C0D_0E0F, 0x0001_0203_0405_0607);
    constant(asm, ONE, T, 1, 0);
    sse(asm, LOAD, NUMBER, at(RDX, 0));
    both(asm, BYTES, NUMBER, TURN);
    sse(asm, LOAD, 0, at(RDI, 0));
    halve(asm, R8, 4);
    for (first, blocks, after) in [(wide, 8, single), (single, 1, done)] {
        asm.bind(first);
        number(asm, COMPARE, R8, blocks);
        asm.jcc(CC_B, after);
        for i in 1..=blocks as u8 {
            both(asm, MOVE, i, NUMBER);
            both(asm, ADD, NUMBER, ONE);
            both(asm, BYTES, i, TURN);
            both(asm, XOR, i, 0);
        }
        let (again, last) = (asm.label(), asm.label());
        enc(asm, true, false, &[LEA], RAX, at(RDI, 1));
        enc(asm, true, false, &[LEA], RCX, based(RSI, -1));
        number(asm, COMPARE, RCX, 0);
        asm.jcc(CC_E, last);
        asm.bind(again);
        sse(asm, LOAD, T, at(RAX, 0));
        for i in 1..=blocks as u8 {
            both(asm, ROUND, i, T);
        }
        number(asm, PLUS, RAX, 16);
        number(asm, MINUS, RCX, 1);
        asm.jcc(CC_NE, again);
        asm.bind(last);
        sse(asm, LOAD, T, at(RAX, 0));
        for i in 1..=blocks as u8 {
            both(asm, LAST_ROUND, i, T);
        }
        for i in 1..=blocks as u8 {
            let place = at(R10, i32::from(i) - 1);
            sse(asm, LOAD, T, place);
            both(asm, XOR, i, T);
            sse(asm, STORE, i, place);
        }
        number(asm, PLUS, R10, 16 * blocks);
        number(asm, MINUS, R8, blocks);
        asm.jmp(first);
    }
    asm.bind(done);
    mov_r_imm(asm, RAX, 0, false);
    asm.bytes(&[RET]);
    asm.bind(bad);
    mov_r_imm(asm, RAX, -22, false);
    asm.bytes(&[RET]);
}

/// Up to eight blocks are multiplied, the first by the highest power, and only their sum is reduced.
fn multiply(asm: &mut Asm) {
    const SUM: u8 = 0;
    const LOW: u8 = 1;
    const MIDDLE: u8 = 2;
    const HIGH: u8 = 3;
    const BLOCK: u8 = 4;
    const POWER: u8 = 5;
    const T: u8 = 6;
    const TURN: u8 = 14;
    const REST: u8 = 15;
    let (blocks, some, done, again): (Label, Label, Label, Label) = (asm.label(), asm.label(), asm.label(), asm.label());
    constant(asm, TURN, T, 0x0809_0A0B_0C0D_0E0F, 0x0001_0203_0405_0607);
    constant(asm, REST, T, 1, POLY);
    sse(asm, LOAD, SUM, at(RDI, 0));
    halve(asm, R10, 4);
    asm.bind(blocks);
    number(asm, COMPARE, R10, 0);
    asm.jcc(CC_E, done);
    mov_r_imm(asm, R8, 8, false);
    number(asm, COMPARE, R10, 8);
    asm.jcc(CC_A, some);
    mov_r_rm(asm, R8, Rm::R(R10));
    asm.bind(some);
    enc(asm, true, false, &[0x29], R8, Rm::R(R10)); // sub r10, r8
                                                    // The place of the power for the first of them.
    mov_r_rm(asm, R9, Rm::R(R8));
    enc(asm, true, false, &[0xC1], 4, Rm::R(R9)); // shl r9, 4
    asm.bytes(&[4]);
    enc(asm, true, false, &[LEA], R9, Rm::M { base: Some(RSI), index: Some((R9, 0)), disp: -16 });
    for r in [LOW, MIDDLE, HIGH] {
        both(asm, XOR, r, r);
    }
    asm.bind(again);
    sse(asm, LOAD, BLOCK, at(RDX, 0));
    both(asm, BYTES, BLOCK, TURN);
    both(asm, XOR, BLOCK, SUM);
    both(asm, XOR, SUM, SUM);
    sse(asm, LOAD, POWER, at(R9, 0));
    for (halves, sum) in [(0x00, LOW), (0x11, HIGH), (0x01, MIDDLE), (0x10, MIDDLE)] {
        both(asm, MOVE, T, BLOCK);
        with(asm, CLMUL, T, POWER, halves);
        both(asm, XOR, sum, T);
    }
    number(asm, PLUS, RDX, 16);
    number(asm, MINUS, R9, 16);
    number(asm, MINUS, R8, 1);
    asm.jcc(CC_NE, again);
    both(asm, MOVE, T, MIDDLE);
    half(asm, true, T);
    half(asm, false, MIDDLE);
    both(asm, XOR, LOW, T);
    both(asm, XOR, HIGH, MIDDLE);
    // Twice: the lowest 64 bits become 0 by adding a multiple of the polynomial, and are left out.
    for _ in 0..2 {
        both(asm, MOVE, T, LOW);
        with(asm, CLMUL, T, REST, 0x10);
        with(asm, WORDS, LOW, LOW, 0x4E);
        both(asm, XOR, LOW, T);
    }
    both(asm, MOVE, SUM, LOW);
    both(asm, XOR, SUM, HIGH);
    asm.jmp(blocks);
    asm.bind(done);
    sse(asm, STORE, SUM, at(RDI, 0));
    mov_r_imm(asm, RAX, 0, false);
}

/// The instructions want the words of the state as `f e b a` and `h g d c`, from the lowest on.
fn digest(asm: &mut Asm) {
    const MIX: u8 = 0;
    const FIRST: u8 = 1;
    const SECOND: u8 = 2;
    const MESSAGE: u8 = 3;
    const T: u8 = 7;
    const TURN: u8 = 8;
    const OLD1: u8 = 9;
    const OLD2: u8 = 10;
    let (block, done, table, code) = (asm.label(), asm.label(), asm.label(), asm.label());
    asm.jmp(code);
    asm.bind(table);
    for k in K {
        asm.bytes(&k.to_le_bytes());
    }
    asm.bind(code);
    asm.address(RCX, table);
    constant(asm, TURN, T, 0x0405_0607_0001_0203, 0x0C0D_0E0F_0809_0A0B);
    sse(asm, LOAD, FIRST, at(RDI, 0));
    sse(asm, LOAD, SECOND, at(RDI, 1));
    with(asm, WORDS, FIRST, FIRST, 0xB1);
    with(asm, WORDS, SECOND, SECOND, 0x1B);
    both(asm, MOVE, T, FIRST);
    with(asm, ALIGN, FIRST, SECOND, 8);
    with(asm, BLEND, SECOND, T, 0xF0);
    asm.bind(block);
    number(asm, COMPARE, RDX, 64);
    asm.jcc(CC_B, done);
    both(asm, MOVE, OLD1, FIRST);
    both(asm, MOVE, OLD2, SECOND);
    for i in 0..16_u8 {
        let m = |k: u8| MESSAGE + (i + k) % 4;
        if i < 4 {
            sse(asm, LOAD, m(0), at(RSI, i.into()));
            both(asm, BYTES, m(0), TURN);
        }
        sse(asm, LOAD, MIX, at(RCX, i.into()));
        both(asm, ADD, MIX, m(0));
        both(asm, ROUNDS2, SECOND, FIRST);
        if (3..15).contains(&i) {
            both(asm, MOVE, T, m(0));
            with(asm, ALIGN, T, m(3), 4);
            both(asm, ADD, m(1), T);
            both(asm, MESSAGE2, m(1), m(0));
        }
        with(asm, WORDS, MIX, MIX, 0x0E);
        both(asm, ROUNDS2, FIRST, SECOND);
        if (1..13).contains(&i) {
            both(asm, MESSAGE1, m(3), m(0));
        }
    }
    both(asm, ADD, FIRST, OLD1);
    both(asm, ADD, SECOND, OLD2);
    number(asm, PLUS, RSI, 64);
    number(asm, MINUS, RDX, 64);
    asm.jmp(block);
    asm.bind(done);
    with(asm, WORDS, FIRST, FIRST, 0x1B);
    with(asm, WORDS, SECOND, SECOND, 0xB1);
    both(asm, MOVE, T, FIRST);
    with(asm, BLEND, FIRST, SECOND, 0xF0);
    with(asm, ALIGN, SECOND, T, 8);
    sse(asm, STORE, FIRST, at(RDI, 0));
    sse(asm, STORE, SECOND, at(RDI, 1));
    mov_r_imm(asm, RAX, 0, false);
}

/// The first of the five words is on top of its register, and the fifth on top of another.
fn digest1(asm: &mut Asm) {
    const STATE: u8 = 0;
    const FIFTH: u8 = 1; // and 2, in turn
    const MESSAGE: u8 = 3;
    const TURN: u8 = 7;
    const OLD: u8 = 8;
    const OLD_FIFTH: u8 = 9;
    let (block, done) = (asm.label(), asm.label());
    constant(asm, TURN, MESSAGE, 0x0809_0A0B_0C0D_0E0F, 0x0001_0203_0405_0607);
    sse(asm, LOAD, STATE, at(RDI, 0));
    with(asm, WORDS, STATE, STATE, 0x1B);
    sse(asm, (0x66, &[0x0F, 0x6E]), FIFTH, at(RDI, 1)); // movd
    with(asm, WORDS, FIFTH, FIFTH, 0x15);
    asm.bind(block);
    number(asm, COMPARE, RDX, 64);
    asm.jcc(CC_B, done);
    both(asm, MOVE, OLD, STATE);
    both(asm, MOVE, OLD_FIFTH, FIFTH);
    for i in 0..4_u8 {
        sse(asm, LOAD, MESSAGE + i, at(RSI, i.into()));
        both(asm, BYTES, MESSAGE + i, TURN);
    }
    for i in 0..20_u8 {
        let m = |k: u8| MESSAGE + (i + k) % 4;
        let (now, next) = (FIFTH + i % 2, FIFTH + (i + 1) % 2);
        both(asm, if i == 0 { ADD } else { NEXT }, now, m(0));
        both(asm, MOVE, next, STATE);
        with(asm, ROUNDS4, STATE, now, i / 5);
        if i < 16 {
            both(asm, FIRST1, m(0), m(1));
            both(asm, XOR, m(0), m(2));
            both(asm, SECOND1, m(0), m(3));
        }
    }
    both(asm, NEXT, FIFTH, OLD_FIFTH);
    both(asm, ADD, STATE, OLD);
    number(asm, PLUS, RSI, 64);
    number(asm, MINUS, RDX, 64);
    asm.jmp(block);
    asm.bind(done);
    with(asm, WORDS, STATE, STATE, 0x1B);
    with(asm, WORDS, FIFTH, FIFTH, 0xFF);
    sse(asm, STORE, STATE, at(RDI, 0));
    sse(asm, (0x66, &[0x0F, 0x7E]), FIFTH, at(RDI, 1));
    mov_r_imm(asm, RAX, 0, false);
}

/// `op ymm<d>, ymm<v>, from`, or without `v` if that is 0. Only [`digest512`] has these, and it leaves the upper halves empty.
fn avx(asm: &mut Asm, f: Form, d: u8, v: u8, from: Rm) {
    vex(asm, true, false, f, d, v, from);
}

const VLOAD: Form = Form(2, 1, 0x6F); // vmovdqu
const VSTORE: Form = Form(2, 1, 0x7F);
const VXOR: Form = Form(1, 1, 0xEF);
const VADD: Form = Form(1, 1, 0xD4); // vpaddq
const VBYTES: Form = Form(1, 2, 0x00); // vpshufb
const VBOTH: Form = Form(1, 2, 0x5A); // vbroadcasti128

/// The stack that [`digest512`] takes besides six registers: the words of two blocks with their constants, three numbers, and what it takes to begin at a
/// multiple of 64.
const WORDS512: i32 = 1280;
const FRAME512: i32 = WORDS512 + 64;
const _: () = assert!(FRAME512 as u64 + 64 + 56 + 256 < crate::stack::PUSHED);

/// First the words of the rounds of two blocks at once, one in each half of the registers, and then the rounds of one and of the other. A
/// block that is alone is taken twice, and has its rounds once.
fn digest512(asm: &mut Asm) {
    const SAVED: [u8; 6] = [RBX, RBP, R12, R13, R14, R15];
    const T: u8 = 8;
    const U: u8 = 9;
    const X: u8 = 10;
    const TURN: u8 = 14;
    const TURN8: u8 = 15;
    let stack = |at: i32| based(RSP, WORDS512 + at);
    let (code, table, turns) = (asm.label(), asm.label(), asm.label());
    let (blocks, alone, schedule, done, wipe) = (asm.label(), asm.label(), asm.label(), asm.label(), asm.label());
    asm.jmp(code);
    asm.bind(table);
    for k in K512 {
        asm.bytes(&k.to_le_bytes());
    }
    // The bytes of a word turned around, and the word turned right by 8 bits.
    asm.bind(turns);
    for k in [0x0001_0203_0405_0607_u64, 0x0809_0A0B_0C0D_0E0F, 0x0007_0605_0403_0201, 0x080F_0E0D_0C0B_0A09] {
        asm.bytes(&k.to_le_bytes());
    }
    asm.bind(code);
    for r in SAVED {
        push(asm, r);
    }
    mov_r_rm(asm, RAX, Rm::R(RSP));
    number(asm, MINUS, RSP, FRAME512);
    number(asm, AND, RSP, -64);
    mov_rm_r(asm, stack(0), RAX);
    asm.address(RAX, turns);
    avx(asm, VBOTH, TURN, 0, at(RAX, 0));
    avx(asm, VBOTH, TURN8, 0, at(RAX, 1));
    asm.bind(blocks);
    number(asm, COMPARE, RDX, 128);
    asm.jcc(CC_B, done);
    mov_r_rm(asm, RAX, Rm::R(RSI));
    number(asm, COMPARE, RDX, 256);
    asm.jcc(CC_B, alone);
    number(asm, PLUS, RAX, 128);
    asm.bind(alone);
    asm.address(RCX, table);
    mov_r_rm(asm, R8, Rm::R(RSP));
    let keep = |asm: &mut Asm, i: u8| {
        avx(asm, VBOTH, T, 0, at(RCX, i.into()));
        avx(asm, VADD, T, T, Rm::R(i));
        avx(asm, VSTORE, T, 0, at(R8, 2 * i32::from(i)));
    };
    for i in 0..8_u8 {
        vex(asm, false, false, VLOAD, i, 0, at(RSI, i.into()));
        avx(asm, Form(1, 3, 0x38), i, i, at(RAX, i.into())); // vinserti128
        asm.bytes(&[1]);
        avx(asm, VBYTES, i, i, Rm::R(TURN));
        keep(asm, i);
    }
    mov_r_imm(asm, RAX, 4, false);
    asm.bind(schedule);
    number(asm, PLUS, RCX, 128);
    number(asm, PLUS, R8, 256);
    for i in 0..8_u8 {
        let m = |k: u8| (i + k) % 8;
        // `x ^= from >> by`, or `<<`.
        let shifted = |asm: &mut Asm, up: bool, x: u8, from: u8, by: u8| {
            avx(asm, Form(1, 1, 0x73), if up { 6 } else { 2 }, U, Rm::R(from));
            asm.bytes(&[by]);
            avx(asm, VXOR, x, x, Rm::R(U));
        };
        let between = |asm: &mut Asm, d: u8, low: u8, high: u8| {
            avx(asm, Form(1, 3, 0x0F), d, high, Rm::R(low)); // vpalignr
            asm.bytes(&[8]);
        };
        between(asm, X, m(0), m(1));
        avx(asm, VBYTES, T, X, Rm::R(TURN8));
        for (up, by) in [(false, 1), (true, 63), (false, 7)] {
            shifted(asm, up, T, X, by);
        }
        avx(asm, VADD, m(0), m(0), Rm::R(T));
        between(asm, X, m(4), m(5));
        avx(asm, VADD, m(0), m(0), Rm::R(X));
        avx(asm, Form(1, 1, 0x73), 2, T, Rm::R(m(7)));
        asm.bytes(&[6]);
        for (up, by) in [(false, 19), (true, 45), (false, 61), (true, 3)] {
            shifted(asm, up, T, m(7), by);
        }
        avx(asm, VADD, m(0), m(0), Rm::R(T));
        keep(asm, i);
    }
    number(asm, MINUS, RAX, 1);
    asm.jcc(CC_NE, schedule);
    mov_rm_r(asm, stack(8), RSI);
    mov_rm_r(asm, stack(16), RDX);
    // ----- The rounds -----
    const WORDS: u8 = RSI;
    const END: u8 = RDX;
    const V: u8 = R8;
    const W: u8 = R9;
    /// `b ^ c` of the round, and `a ^ b`, which is that of the next one.
    const OLD: u8 = R10;
    const NEW: u8 = R11;
    const S: [u8; 8] = [RAX, RBX, RCX, RBP, R12, R13, R14, R15];
    let wide = |asm: &mut Asm, op: u8, d: u8, from: Rm| enc(asm, true, false, &[op], d, from);
    for (k, r) in (0..).zip(S) {
        mov_r_rm(asm, r, based(RDI, 8 * k));
    }
    mov_r_rm(asm, WORDS, Rm::R(RSP));
    let (rounds, again, last) = (asm.label(), asm.label(), asm.label());
    asm.bind(again);
    enc(asm, true, false, &[LEA], END, based(WORDS, WORDS512));
    mov_r_rm(asm, OLD, Rm::R(S[1]));
    wide(asm, XOR_R, OLD, Rm::R(S[2]));
    asm.bind(rounds);
    for i in 0..16_usize {
        let r = |k: usize| S[(k + 16 - i) % 8];
        let [a, b, d, e, f, g, h] = [r(0), r(1), r(3), r(4), r(5), r(6), r(7)];
        // The sum of `x` turned by three numbers of bits, in `V`.
        let turned = |asm: &mut Asm, x: u8, by: [u8; 3]| {
            for (i, by) in by.into_iter().enumerate() {
                let to = if i == 0 { V } else { W };
                vex(asm, false, true, Form(3, 3, 0xF0), to, 0, Rm::R(x)); // rorx
                asm.bytes(&[by]);
                if i > 0 {
                    wide(asm, XOR_R, V, Rm::R(W));
                }
            }
        };
        wide(asm, ADD_R, h, based(WORDS, 32 * (i as i32 / 2) + 8 * (i as i32 % 2)));
        // This one is added first, since it is ready first: each round waits for the `h` of the one before.
        mov_r_rm(asm, W, Rm::R(f));
        wide(asm, XOR_R, W, Rm::R(g));
        wide(asm, 0x23, W, Rm::R(e)); // and
        wide(asm, XOR_R, W, Rm::R(g));
        wide(asm, ADD_R, h, Rm::R(W));
        turned(asm, e, [14, 18, 41]);
        wide(asm, ADD_R, h, Rm::R(V));
        wide(asm, ADD_R, d, Rm::R(h));
        turned(asm, a, [28, 34, 39]);
        wide(asm, ADD_R, h, Rm::R(V));
        let (old, new) = if i % 2 == 0 { (OLD, NEW) } else { (NEW, OLD) };
        mov_r_rm(asm, new, Rm::R(a));
        wide(asm, XOR_R, new, Rm::R(b));
        wide(asm, 0x23, old, Rm::R(new));
        wide(asm, XOR_R, old, Rm::R(b));
        wide(asm, ADD_R, h, Rm::R(old));
    }
    number(asm, PLUS, WORDS, 256);
    enc(asm, true, false, &[0x3B], WORDS, Rm::R(END)); // cmp
    asm.jcc(CC_B, rounds);
    for (k, r) in (0..).zip(S) {
        wide(asm, ADD_R, r, based(RDI, 8 * k));
        mov_rm_r(asm, based(RDI, 8 * k), r);
    }
    alu_imm(asm, PLUS, stack(8), 128);
    alu_imm(asm, MINUS, stack(16), 128);
    // The words of the second block are 16 bytes further on.
    enc(asm, true, false, &[LEA], V, based(RSP, WORDS512));
    enc(asm, true, false, &[0x3B], V, Rm::R(END));
    asm.jcc(CC_NE, last);
    alu_imm(asm, COMPARE, stack(16), 128);
    asm.jcc(CC_B, last);
    enc(asm, true, false, &[LEA], WORDS, based(RSP, 16));
    asm.jmp(again);
    asm.bind(last);
    mov_r_rm(asm, RSI, stack(8));
    mov_r_rm(asm, RDX, stack(16));
    asm.jmp(blocks);
    asm.bind(done);
    // Whoever knows the words knows the message.
    avx(asm, VXOR, T, T, Rm::R(T));
    enc(asm, true, false, &[LEA], RAX, based(RSP, WORDS512));
    asm.bind(wipe);
    number(asm, MINUS, RAX, 64);
    avx(asm, VSTORE, T, 0, based(RAX, 0));
    avx(asm, VSTORE, T, 0, based(RAX, 32));
    enc(asm, true, false, &[0x3B], RAX, Rm::R(RSP));
    asm.jcc(CC_NE, wipe);
    asm.bytes(&[0xC5, 0xFC, 0x77]); // vzeroall
    mov_r_rm(asm, RSP, stack(0));
    for r in SAVED.into_iter().rev() {
        pop(asm, r);
    }
    mov_r_imm(asm, RAX, 0, false);
}

const XOR_R: u8 = 0x33;
const ADD_R: u8 = 0x03;
const AND: u8 = 4;

/// The remainder so far is in `rdi`, and the kind in `r10`.
fn fold(asm: &mut Asm) {
    const MASK: u8 = 0; // where `pblendvb` wants it
    const SUM: u8 = 1; // and 2 to 4
    const NEW: u8 = 5;
    const T: u8 = 6;
    const FAR: u8 = 7;
    const NEAR: u8 = 8;
    /// `x` = what stands for it `by` further on, and `NEW`.
    fn step(asm: &mut Asm, x: u8, by: u8) {
        both(asm, MOVE, T, x);
        with(asm, CLMUL, T, by, 0x00);
        with(asm, CLMUL, x, by, 0x11);
        both(asm, XOR, x, T);
        both(asm, XOR, x, NEW);
    }
    let (table, moves, code, bad) = (asm.label(), asm.label(), asm.label(), asm.label());
    let (four, fours, one, ones, rest, end) = (asm.label(), asm.label(), asm.label(), asm.label(), asm.label(), asm.label());
    asm.jmp(code);
    asm.bind(table);
    for Folding { far, near, inverse, poly, last } in FOLDING {
        for k in [far[0], far[1], near[0], near[1], inverse, poly, last, 0] {
            asm.bytes(&k.to_le_bytes());
        }
    }
    // The bytes from place 16 - n on: a block moved by n bytes to higher places; from 16 + n on: to lower ones. A 128 stands for no byte.
    asm.bind(moves);
    for i in 0..48_u8 {
        asm.bytes(&[if (16..32).contains(&i) { i - 16 } else { 128 }]);
    }
    asm.bind(code);
    number(asm, COMPARE, R10, 2);
    asm.jcc(CC_A, bad);
    number(asm, COMPARE, RDX, 16);
    asm.jcc(CC_B, bad);
    asm.address(RCX, table);
    enc(asm, true, false, &[0xC1], 4, Rm::R(R10)); // shl r10, 6
    asm.bytes(&[6]);
    enc(asm, true, false, &[0x01], R10, Rm::R(RCX)); // add rcx, r10
    sse(asm, LOAD, FAR, at(RCX, 0));
    sse(asm, LOAD, NEAR, at(RCX, 1));
    asm.bytes(&[0x66]);
    enc(asm, true, false, &[0x0F, 0x6E], T, Rm::R(RDI)); // movq
    sse(asm, LOAD, SUM, at(RSI, 0));
    both(asm, XOR, SUM, T);
    number(asm, COMPARE, RDX, 64);
    asm.jcc(CC_B, one);
    asm.bind(four);
    for i in 1..4 {
        sse(asm, LOAD, SUM + i, at(RSI, i.into()));
    }
    asm.bind(fours);
    number(asm, PLUS, RSI, 64);
    number(asm, MINUS, RDX, 64);
    let together = asm.label();
    number(asm, COMPARE, RDX, 64);
    asm.jcc(CC_B, together);
    for i in 0..4 {
        sse(asm, LOAD, NEW, at(RSI, i.into()));
        step(asm, SUM + i, FAR);
    }
    asm.jmp(fours);
    asm.bind(together);
    for i in 1..4 {
        both(asm, MOVE, NEW, SUM + i);
        step(asm, SUM, NEAR);
    }
    asm.jmp(ones);
    asm.bind(one);
    number(asm, PLUS, RSI, 16);
    number(asm, MINUS, RDX, 16);
    asm.bind(ones);
    number(asm, COMPARE, RDX, 16);
    asm.jcc(CC_B, rest);
    sse(asm, LOAD, NEW, at(RSI, 0));
    step(asm, SUM, NEAR);
    asm.jmp(one);
    // Fewer than 16 bytes: the last 16 of all, and in front of them what they leave of the block before.
    asm.bind(rest);
    number(asm, COMPARE, RDX, 0);
    asm.jcc(CC_E, end);
    sse(asm, LOAD, NEW, Rm::M { base: Some(RSI), index: Some((RDX, 0)), disp: -16 });
    asm.address(RAX, moves);
    sse(asm, LOAD, MASK, Rm::M { base: Some(RAX), index: Some((RDX, 0)), disp: 16 });
    both(asm, MOVE, T, SUM);
    both(asm, BYTES, T, MASK);
    both(asm, BYTES_BY, T, NEW);
    both(asm, MOVE, NEW, T);
    sse(asm, LOAD, T, Rm::M { base: Some(RAX), index: Some((RDX, 0)), disp: 0 });
    both(asm, BYTES, SUM, T);
    step(asm, SUM, NEAR);
    asm.bind(end);
    // The first 64 of the 128 bits that are left are 64 bits before the others, and the remainder is wanted 64 bits behind those.
    both(asm, MOVE, T, SUM);
    with(asm, CLMUL, T, NEAR, 0x10);
    half(asm, false, SUM);
    both(asm, XOR, SUM, T);
    sse(asm, LOAD, NEW, at(RCX, 2));
    sse(asm, LOAD, NEAR, at(RCX, 3));
    both(asm, MOVE, T, SUM);
    with(asm, CLMUL, T, NEW, 0x00);
    both(asm, (0x66, &[0x0F, 0xDB]), NEAR, T); // pand
    with(asm, CLMUL, T, NEW, 0x10);
    both(asm, XOR, T, SUM);
    half(asm, false, T);
    both(asm, XOR, T, NEAR);
    asm.bytes(&[0x66]);
    enc(asm, true, false, &[0x0F, 0x7E], T, Rm::R(RAX)); // movq
    asm.bytes(&[RET]);
    asm.bind(bad);
    mov_r_imm(asm, RAX, -22, false);
}

#[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
mod tests {
    use super::*;
    use crate::x86::elf_with_bss;
    use vow_ir::processor::AES;

    /// Ends the program with 0, or at `bad` with 1, and says which it was. `after`: how many bytes of memory there are behind the page of the runtime.
    fn passes(name: &str, mut asm: Asm, bad: Label, after: u64) -> bool {
        for status in [0, 1] {
            mov_r_imm(&mut asm, RDI, status, false);
            mov_r_imm(&mut asm, RAX, 60, false); // exit
            asm.bytes(&[0x0F, 0x05]);
            if status == 0 {
                asm.bind(bad);
            }
        }
        let page = PROCESSOR as u64 & !0xFFF;
        let file = std::env::temp_dir().join(format!("vow-{name}-{}", std::process::id()));
        std::fs::write(&file, elf_with_bss(&asm.finish().unwrap(), Some((page, 0x1000 + after)))).unwrap();
        std::fs::set_permissions(&file, std::os::unix::fs::PermissionsExt::from_mode(0o755)).unwrap();
        // Another test may start a process while the file is open for writing.
        let status = loop {
            match std::process::Command::new(&file).status() {
                Err(e) if e.kind() == std::io::ErrorKind::ExecutableFileBusy => std::thread::yield_now(),
                other => break other.unwrap(),
            }
        };
        std::fs::remove_file(&file).unwrap();
        match status.code() {
            Some(0) => true,
            Some(1) => false,
            _ => panic!("{name}: {status}"),
        }
    }

    /// Goes to `bad` when `reg` is another number.
    fn is(asm: &mut Asm, reg: Rm, want: i64, bad: Label) {
        mov_r_imm(asm, RAX, want, false);
        enc(asm, true, false, &[0x39], RAX, reg);
        asm.jcc(CC_NE, bad);
    }

    /// What `x86.rs` keeps in registers all the time is there after the question what the processor has.
    #[test]
    fn the_question_keeps_the_registers_of_the_memory() {
        const KEPT: [u8; 6] = [RBX, RBP, R12, R13, R14, R15];
        let mut asm = Asm::default();
        for (r, k) in KEPT.into_iter().zip(1..) {
            mov_r_imm(&mut asm, r, k << 40, false);
        }
        emit_detect(&mut asm);
        let bad = asm.label();
        for (r, k) in KEPT.into_iter().zip(1..) {
            is(&mut asm, Rm::R(r), k << 40, bad);
        }
        assert!(passes("question", asm, bad, 0));
    }

    /// The answer for every processor that has some of these and lacks others, which no single machine shows.
    #[test]
    fn what_is_missing_is_not_said_to_be_there() {
        if !std::is_x86_feature_detected!("avx2") {
            eprintln!("skipped: the processor has no AVX2, and `xgetbv` is asked for real");
            return;
        }
        // The bits of leaf 1 in ecx, and of leaf 7 in ebx.
        const FIRST: [u8; 5] = [1, 9, 19, 25, 27]; // PCLMULQDQ, SSSE3, SSE4.1, AES, OSXSAVE
        const SEVENTH: [u8; 3] = [5, 8, 29]; // AVX2, BMI2, SHA
        let mut asm = Asm::default();
        let bad = asm.label();
        for case in 0..512_u32 {
            let bit = |i: usize| case >> i & 1 != 0;
            let sum = |bits: &[u8], from: usize| bits.iter().enumerate().fold(0_i64, |s, (i, b)| s | i64::from(bit(from + i)) << b);
            let highest = if bit(8) { 7 } else { 1 };
            detect(&mut asm, &|asm| {
                let (other, zero, end) = (asm.label(), asm.label(), asm.label());
                number(asm, COMPARE, RAX, 1);
                asm.jcc(CC_NE, other);
                mov_r_imm(asm, RCX, sum(&FIRST, 0), false);
                mov_r_imm(asm, RBX, -1, false);
                asm.jmp(end);
                asm.bind(other);
                number(asm, COMPARE, RAX, 7);
                asm.jcc(CC_NE, zero);
                mov_r_imm(asm, RCX, -1, false);
                mov_r_imm(asm, RBX, sum(&SEVENTH, 5), false);
                asm.jmp(end);
                asm.bind(zero);
                mov_r_imm(asm, RAX, highest, false);
                asm.bind(end);
            });
            let [carries, bytes, blends, aes, saved, avx2, bmi2, sha] = std::array::from_fn(bit);
            let some = carries && bytes && blends;
            let more = some && highest == 7;
            let has = [(some, FOLD), (some && aes, AES), (more && sha, SHA1 | SHA256), (more && avx2 && bmi2 && saved, SHA512)];
            let want = has.iter().filter(|(there, _)| *there).fold(0, |all, (_, bit)| all | bit);
            is(&mut asm, HAS, want, bad);
        }
        assert!(passes("missing", asm, bad, 0));
    }

    /// The words of SHA-512 say what the message was. They stay neither on the stack nor in registers.
    #[test]
    fn nothing_of_a_message_stays() {
        if !(std::is_x86_feature_detected!("avx2") && std::is_x86_feature_detected!("bmi2")) {
            eprintln!("skipped: the processor has no instructions for this");
            return;
        }
        let memory = (PROCESSOR as i64 & !0xFFF) + 0x1000;
        // Three blocks: two at once, and one alone.
        let data: Vec<u8> = (0..384_u32).map(|i| (i * 7 + 3) as u8).collect();
        let mut state: Vec<u8> = (0..64_u32).map(|i| (i * 11 + 5) as u8).collect();
        let mut asm = Asm::default();
        let bad = asm.label();
        let word = |b: &[u8]| i64::from_le_bytes(b.try_into().unwrap());
        for (i, b) in state.chunks(8).chain(data.chunks(8)).enumerate() {
            mov_r_imm(&mut asm, RAX, word(b), false);
            mov_r_imm(&mut asm, RDI, memory + 8 * i as i64, false);
            mov_rm_r(&mut asm, based(RDI, 0), RAX);
        }
        mov_r_imm(&mut asm, RDI, memory, false);
        mov_r_imm(&mut asm, RSI, memory + 64, false);
        mov_r_imm(&mut asm, RDX, data.len() as i64, false);
        digest512(&mut asm);
        for i in 0..16 {
            avx(&mut asm, Form(1, 2, 0x17), i, 0, Rm::R(i)); // vptest
            asm.jcc(CC_NE, bad);
        }
        // Where the words were: the frame begins at a multiple of 64 below the six registers.
        mov_r_rm(&mut asm, R8, Rm::R(RSP));
        number(&mut asm, MINUS, R8, 48 + FRAME512);
        number(&mut asm, AND, R8, -64);
        for i in 0..WORDS512 / 8 {
            is(&mut asm, based(R8, 8 * i), 0, bad);
        }
        super::super::digest512(&mut state, &data);
        mov_r_imm(&mut asm, RDI, memory, false);
        for (i, b) in state.chunks(8).enumerate() {
            is(&mut asm, based(RDI, 8 * i as i32), word(b), bad);
        }
        assert!(passes("stays", asm, bad, 0x1000));
    }
}
