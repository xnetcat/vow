//! The operations of `crypt.rs` on x86-64: AES-NI, `pclmulqdq` and the instructions for SHA-256, with registers of 16 bytes and without VEX
//! prefixes, so that every processor that has them can run this.
//!
//! The operands are where [`emit_operation`] says, addresses already turned into pointers. `r8`-`r11`, `rax`, `rcx` and all `xmm` are free.

use super::{AES, ENOSYS, K, MOST_ROUNDS, POLY, SHA256};
use crate::ra::*;
use crate::state::x86::PROCESSOR;
use crate::x86::{Asm, Label};
use crate::x86opt::{alu_imm, based, enc, mov_r_imm, mov_r_rm, Rm, LEA};
use vow_ir::SysOp;

const HAS: Rm = Rm::Abs(PROCESSOR);

const CC_B: u8 = 0x2;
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
    let (no, store) = (asm.label(), asm.label());
    mov_r_rm(asm, R9, Rm::R(RBX));
    asm.bytes(&[0x45, 0x31, 0xC0]); // xor r8d, r8d: the answer
    asm.bytes(&[0xB8, 1, 0, 0, 0, 0x0F, 0xA2]); // mov eax, 1 ; cpuid
                                                // PCLMULQDQ, SSSE3, SSE4.1 and AES
    let need = 1 << 1 | 1 << 9 | 1 << 19 | 1 << 25;
    asm.bytes(&[0x81, 0xE1]); // and ecx, need
    asm.bytes(&i32::to_le_bytes(need));
    asm.bytes(&[0x81, 0xF9]); // cmp ecx, need
    asm.bytes(&i32::to_le_bytes(need));
    asm.jcc(CC_NE, store);
    asm.bytes(&[0x41, 0xB8, AES as u8, 0, 0, 0]); // mov r8d, AES
    asm.bytes(&[0x31, 0xC0, 0x0F, 0xA2]); // xor eax, eax ; cpuid: the highest leaf
    asm.bytes(&[0x83, 0xF8, 7]); // cmp eax, 7
    asm.jcc(CC_L, no);
    asm.bytes(&[0xB8, 7, 0, 0, 0, 0x31, 0xC9, 0x0F, 0xA2]); // mov eax, 7 ; xor ecx, ecx ; cpuid
    asm.bytes(&[0xC1, 0xEB, 29, 0x83, 0xE3, 1]); // shr ebx, 29 ; and ebx, 1: SHA
    asm.bytes(&[0xD1, 0xE3, 0x41, 0x09, 0xD8]); // shl ebx, 1 ; or r8d, ebx
    asm.bind(no);
    asm.bind(store);
    enc(asm, true, false, &[0x89], R8, HAS);
    mov_r_rm(asm, RBX, Rm::R(R9));
}

/// The whole of an operation, with its return: operands in `rdi`, `rsi`, `rdx`, `r10` and `r8`, result in `rax`.
pub(crate) fn emit_operation(asm: &mut Asm, op: SysOp) {
    if op == SysOp::Processor {
        mov_r_rm(asm, RAX, HAS);
        asm.bytes(&[RET]);
        return;
    }
    let there = asm.label();
    enc(asm, false, false, &[0xF6], 0, HAS); // test byte [HAS], ..
    asm.bytes(&[if op == SysOp::Digest { SHA256 } else { AES } as u8]);
    asm.jcc(CC_NE, there);
    mov_r_imm(asm, RAX, -ENOSYS, false);
    asm.bytes(&[RET]);
    asm.bind(there);
    match op {
        SysOp::Cipher => return cipher(asm),
        SysOp::Multiply => multiply(asm),
        SysOp::Digest => digest(asm),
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

#[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
mod tests {
    use super::*;
    use crate::x86::elf_with_bss;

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
            mov_r_imm(&mut asm, RAX, k << 40, false);
            enc(&mut asm, true, false, &[0x39], RAX, Rm::R(r));
            asm.jcc(CC_NE, bad);
        }
        for status in [0, 1] {
            mov_r_imm(&mut asm, RDI, status, false);
            mov_r_imm(&mut asm, RAX, 60, false); // exit
            asm.bytes(&[0x0F, 0x05]);
            if status == 0 {
                asm.bind(bad);
            }
        }
        let page = PROCESSOR as u64 & !0xFFF;
        let file = std::env::temp_dir().join(format!("vow-question-{}", std::process::id()));
        std::fs::write(&file, elf_with_bss(&asm.finish().unwrap(), Some((page, 0x1000)))).unwrap();
        std::fs::set_permissions(&file, std::os::unix::fs::PermissionsExt::from_mode(0o755)).unwrap();
        // Another test may start a process while the file is open for writing.
        let status = loop {
            match std::process::Command::new(&file).status() {
                Err(e) if e.kind() == std::io::ErrorKind::ExecutableFileBusy => std::thread::yield_now(),
                other => break other.unwrap(),
            }
        };
        std::fs::remove_file(&file).unwrap();
        assert_eq!(status.code(), Some(0));
    }
}
