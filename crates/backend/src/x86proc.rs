//! Starting programs and holding a terminal on x86-64: the operations of the IR's `SYS_TABLE` that are several system calls
//! (`Spawn`, `Pty`, `Hold`, `Release`, `Screen`).
//!
//! `Spawn` uses `vfork`: the child has the memory and the stack of the thread that started it, which waits until the other program
//! runs, so nothing is copied, however much memory the program has. The child makes only system calls and writes nothing but the
//! error it met. All signals wait meanwhile: a handler in the child would run in the parent's memory.
//!
//! `Hold` leaves a process behind that does nothing but wait for the end of a pipe, whose other end only this program has. The
//! system closes that when the program ends, whatever ended it. The process is in a session of its own, so that no signal for the
//! group of the program or its terminal reaches it, keeps no file but the terminal and the pipe, and gives the memory back. It gets
//! the way in which the terminal reads through the pipe, and changes it only if it still is that: a shell that was faster has set
//! its own.

use crate::ra::*;
use crate::state::x86 as state;
use crate::x86::{Asm, Label};
use crate::x86c;
use crate::x86opt::{alu_imm, based, enc, mov_r_imm, mov_r_rm, mov_rm_r, Rm, HEAP, LEA, SIZE};
use crate::x86rt::{pop, push, Place, SYSCALL};
use vow_ir::{hold, spawn, HOLD_TEXT, SPAWN_WORDS};

/// The process that waits for the end (0: none, -1: about to be there), and the end of its pipe plus one (0: none).
const WAITER: Rm = Rm::Abs(state::WAITER);
const PIPE: Rm = Rm::Abs(state::PIPE);

const CC_B: u8 = 0x2;
const CC_AE: u8 = 0x3;
const CC_E: u8 = 0x4;
const CC_NE: u8 = 0x5;
const CC_A: u8 = 0x7;
const CC_S: u8 = 0x8;
const CC_NS: u8 = 0x9;
const CC_L: u8 = 0xC;
const CC_G: u8 = 0xF;

const EINTR: i32 = 4;
const EAGAIN: i32 = 11;
const EBUSY: i64 = 16;
const EINVAL: i64 = 22;

const CLOEXEC: i64 = 0x80000;
const MOST_FILES: i32 = 1 << 20;
/// What [`every_file`] needs: the beginning of `/proc/self/status`, up to its `FDSize`.
const FILES_ROOM: i32 = 528;

/// What a system call gets in a register.
enum To {
    N(i64),
    R(u8),
    /// The word there.
    M(Rm),
    /// Its address.
    A(Rm),
}
use To::*;

/// A system call. Destroys `rax`, `rcx`, `r11` and the registers of its operands. The flags say what `rax` is against 0.
fn call(asm: &mut Asm, number: i64, args: &[To]) {
    for (to, arg) in [RDI, RSI, RDX, R10].into_iter().zip(args) {
        match arg {
            N(n) => mov_r_imm(asm, to, *n, false),
            R(r) => mov_r_rm(asm, to, Rm::R(*r)),
            M(m) => mov_r_rm(asm, to, *m),
            A(m) => enc(asm, true, false, &[LEA], to, *m),
        }
    }
    mov_r_imm(asm, RAX, number, false);
    asm.bytes(&SYSCALL);
    test(asm, RAX);
}

fn test(asm: &mut Asm, r: u8) {
    enc(asm, true, false, &[0x85], r, Rm::R(r));
}

fn cmp(asm: &mut Asm, a: u8, b: Rm) {
    enc(asm, true, false, &[0x3B], a, b);
}

/// `mov dword/qword [m], imm`
fn put(asm: &mut Asm, wide: bool, m: Rm, v: i32) {
    enc(asm, wide, false, &[0xC7], 0, m);
    asm.bytes(&v.to_le_bytes());
}

/// `mov r, dword [m]`, with zeros above.
fn half(asm: &mut Asm, r: u8, m: Rm) {
    enc(asm, false, false, &[0x8B], r, m);
}

/// `test r, bit`, for one of the lowest seven.
fn has(asm: &mut Asm, r: u8, bit: i64) {
    enc(asm, false, true, &[0xF6], 0, Rm::R(r));
    asm.bytes(&[bit as u8]);
}

fn stack(at: i32) -> Rm {
    based(RSP, at)
}

const SIG_SETMASK: i64 = 2;

/// `Spawn`: `rdi` = the description, `rsi` its size, `rdx`, `r10`, `r8` the files, `r9` = [`spawn`].
pub(crate) fn emit_spawn(asm: &mut Asm) {
    const KEPT: [u8; 6] = [RBX, RBP, R12, R13, R14, R15];
    /// All signals, those that waited before, the error of the child, its number, and 32 zeros.
    const ALL: i32 = 0;
    const OLD: i32 = 8;
    const ERROR: i32 = 16;
    const CHILD: i32 = 24;
    const ZEROS: i32 = 32;
    const FILES: i32 = 64;
    const FRAME: i32 = FILES + FILES_ROOM + 8;
    let [bad, next, done, child, out, fail] = std::array::from_fn(|_| asm.label());
    KEPT.iter().for_each(|r| push(asm, *r));
    alu_imm(asm, 5, Rm::R(RSP), FRAME);
    mov_r_rm(asm, RBX, Rm::R(RDI));
    mov_r_rm(asm, R12, Rm::R(RDX));
    mov_r_rm(asm, R13, Rm::R(R10));
    mov_r_rm(asm, R14, Rm::R(R8));
    mov_r_rm(asm, R15, Rm::R(R9));
    mov_r_imm(asm, RAX, -EINVAL, false);

    // The words lie inside, the arguments and the environment end with a 0, and all ends with a zero byte.
    let word = |k: i32| based(RDI, 8 * k);
    let indexed = |r: u8, disp: i32| Rm::M { base: Some(RDI), index: Some((r, 3)), disp };
    let least = SPAWN_WORDS as i32 + 2;
    alu_imm(asm, 7, Rm::R(RSI), 8 * least);
    asm.jcc(CC_B, bad);
    enc(asm, false, false, &[0x80], 7, Rm::M { base: Some(RDI), index: Some((RSI, 0)), disp: -1 });
    asm.bytes(&[0]);
    asm.jcc(CC_NE, bad);
    mov_r_rm(asm, RCX, word(0));
    mov_r_rm(asm, RDX, Rm::R(RSI));
    asm.bytes(&[0x48, 0xC1, 0xEA, 3]); // shr rdx, 3
    cmp(asm, RCX, Rm::R(RDX));
    asm.jcc(CC_A, bad);
    alu_imm(asm, 7, Rm::R(RCX), least);
    asm.jcc(CC_B, bad);
    mov_r_rm(asm, RBP, word(1));
    alu_imm(asm, 7, Rm::R(RBP), least - 1);
    asm.jcc(CC_B, bad);
    cmp(asm, RBP, Rm::R(RCX));
    asm.jcc(CC_AE, bad);
    for end in [RCX, RBP] {
        alu_imm(asm, 7, indexed(end, -8), 0);
        asm.jcc(CC_NE, bad);
    }
    alu_imm(asm, 7, word(2), 0);
    asm.jcc(CC_E, bad);
    // Distances become addresses.
    asm.bind(next);
    alu_imm(asm, 5, Rm::R(RCX), 1);
    alu_imm(asm, 7, Rm::R(RCX), 2);
    asm.jcc(CC_B, done);
    mov_r_rm(asm, RDX, indexed(RCX, 0));
    test(asm, RDX);
    asm.jcc(CC_E, next);
    cmp(asm, RDX, Rm::R(RSI));
    asm.jcc(CC_AE, bad);
    enc(asm, true, false, &[0x03], RDX, Rm::R(RDI)); // add rdx, rdi
    mov_rm_r(asm, indexed(RCX, 0), RDX);
    asm.jmp(next);
    asm.bind(done);
    enc(asm, true, false, &[LEA], RBP, indexed(RBP, 0));

    put(asm, true, stack(ALL), -1);
    put(asm, true, stack(ERROR), 0);
    (0..4).for_each(|k| put(asm, true, stack(ZEROS + 8 * k), 0));
    call(asm, 14, &[N(SIG_SETMASK), A(stack(ALL)), A(stack(OLD)), N(8)]);
    call(asm, 58, &[]); // vfork
    asm.jcc(CC_E, child);
    // The child runs the other program, or has ended.
    mov_rm_r(asm, stack(CHILD), RAX);
    call(asm, 14, &[N(SIG_SETMASK), A(stack(OLD)), N(0), N(8)]);
    mov_r_rm(asm, RAX, stack(CHILD));
    alu_imm(asm, 7, stack(ERROR), 0);
    asm.jcc(CC_E, out);
    emit_reap(asm, stack(CHILD));
    mov_r_rm(asm, RAX, stack(ERROR));
    asm.jmp(out);

    asm.bind(child);
    for (bit, number) in [(spawn::SESSION, 112), (spawn::GROUP, 109)] {
        let no = asm.label();
        has(asm, R15, bit);
        asm.jcc(CC_E, no);
        call(asm, number, &[N(0), N(0)]); // setsid, setpgid
        asm.jcc(CC_S, fail);
        asm.bind(no);
    }
    // What this program ignores, the other one is not to: rt_sigaction(SIGPIPE, &{ SIG_DFL, .. }, NULL, 8)
    call(asm, 13, &[N(13), A(stack(ZEROS)), N(0), N(8)]);
    for (file, to) in [(R12, 0), (R13, 1), (R14, 2)] {
        let same = asm.label();
        alu_imm(asm, 7, Rm::R(file), to);
        asm.jcc(CC_E, same);
        call(asm, 33, &[R(file), N(to.into())]); // dup2
        asm.jcc(CC_S, fail);
        asm.bind(same);
    }
    let no = asm.label();
    has(asm, R15, spawn::TERMINAL);
    asm.jcc(CC_E, no);
    call(asm, 16, &[N(0), N(0x540E), N(0)]); // TIOCSCTTY
    asm.jcc(CC_S, fail);
    asm.bind(no);
    let here = asm.label();
    alu_imm(asm, 7, based(RBX, 24), 0);
    asm.jcc(CC_E, here);
    call(asm, 80, &[M(based(RBX, 24))]); // chdir
    asm.jcc(CC_S, fail);
    asm.bind(here);
    // The other program gets no other file, also none that this one was started with.
    every_file(asm, 4, R12, FILES, |asm| {
        call(asm, 72, &[R(R12), N(2), N(1)]); // fcntl: F_SETFD, FD_CLOEXEC
    });
    call(asm, 14, &[N(SIG_SETMASK), A(stack(ZEROS)), N(0), N(8)]);
    call(asm, 59, &[M(based(RBX, 16)), A(based(RBX, 8 * SPAWN_WORDS as i32)), R(RBP)]); // execve
    asm.bind(fail);
    mov_rm_r(asm, stack(ERROR), RAX);
    call(asm, 231, &[N(127)]);

    asm.bind(bad);
    asm.bind(out);
    alu_imm(asm, 0, Rm::R(RSP), FRAME);
    KEPT.iter().rev().for_each(|r| pop(asm, *r));
    asm.bytes(&[0xC3]);
}

/// Has the kernel close all files from 3 on (`close_range` with these flags) or, where it is older than that, does `one` with each
/// number in `r` for which this process has room. The [`FILES_ROOM`] bytes at `room` are free.
fn every_file(asm: &mut Asm, flags: i64, r: u8, room: i32, one: impl FnOnce(&mut Asm)) {
    let [done, next, fits, name, find, digit, limit] = std::array::from_fn(|_| asm.label());
    call(asm, 436, &[N(3), N(0xFFFF_FFFF), N(flags)]);
    asm.jcc(CC_NS, done);
    // How large the table of the files is. The limit may be lower: it says what can be opened from now on.
    asm.address(RDI, name);
    mov_r_imm(asm, RSI, CLOEXEC, false);
    mov_r_imm(asm, RAX, 2, false); // open
    asm.bytes(&SYSCALL);
    test(asm, RAX);
    asm.jcc(CC_S, limit);
    mov_r_rm(asm, r, Rm::R(RAX));
    call(asm, 0, &[R(r), A(stack(room)), N((FILES_ROOM - 16).into())]); // read
    let size = stack(room + FILES_ROOM - 8);
    mov_rm_r(asm, size, RAX);
    call(asm, 3, &[R(r)]);
    let at = |disp: i32| Rm::M { base: Some(RSP), index: Some((RCX, 0)), disp: room + disp };
    mov_r_imm(asm, RDX, i64::from_le_bytes(*b"\nFDSize:"), false);
    mov_r_imm(asm, RCX, -1, false);
    asm.bind(find);
    alu_imm(asm, 0, Rm::R(RCX), 1);
    enc(asm, true, false, &[LEA], RAX, based(RCX, 16));
    cmp(asm, RAX, size);
    asm.jcc(CC_G, limit);
    cmp(asm, RDX, at(0));
    asm.jcc(CC_NE, find);
    mov_r_imm(asm, r, 0, false);
    asm.bind(digit);
    enc(asm, false, false, &[0x0F, 0xB6], RAX, at(9)); // movzx eax, byte [..]
    alu_imm(asm, 5, Rm::R(RAX), b'0'.into());
    alu_imm(asm, 7, Rm::R(RAX), 10);
    asm.jcc(CC_AE, next);
    enc(asm, true, false, &[0x6B], r, Rm::R(r)); // imul r, r, 10
    asm.bytes(&[10]);
    enc(asm, true, false, &[0x03], r, Rm::R(RAX));
    alu_imm(asm, 0, Rm::R(RCX), 1);
    asm.jmp(digit);
    asm.bind(name);
    asm.bytes(b"/proc/self/status\0");
    asm.bind(limit);
    call(asm, 97, &[N(7), A(stack(room))]); // getrlimit: RLIMIT_NOFILE
    mov_r_rm(asm, r, stack(room));
    // What a kernel allows if nobody has told it otherwise. A limit of a thousand million would take a minute.
    alu_imm(asm, 7, Rm::R(r), MOST_FILES);
    asm.jcc(CC_B, fits);
    mov_r_imm(asm, r, MOST_FILES.into(), false);
    asm.bind(fits);
    asm.bind(next);
    alu_imm(asm, 5, Rm::R(r), 1);
    alu_imm(asm, 7, Rm::R(r), 3);
    asm.jcc(CC_L, done);
    one(asm);
    asm.jmp(next);
    asm.bind(done);
}

/// Waits for the end of the child with this number.
fn emit_reap(asm: &mut Asm, child: Rm) {
    let again = asm.label();
    asm.bind(again);
    call(asm, 61, &[M(child), N(0), N(0), N(0)]); // wait4
    alu_imm(asm, 7, Rm::R(RAX), -EINTR);
    asm.jcc(CC_E, again);
}

/// `Pty`: `rdi` = where the two numbers go.
pub(crate) fn emit_pty(asm: &mut Asm) {
    let [name, bad, out] = std::array::from_fn(|_| asm.label());
    const FLAGS: i64 = 2 | 0o400 | CLOEXEC; // O_RDWR | O_NOCTTY | O_CLOEXEC
    [RBX, RBP, RDI].iter().for_each(|r| push(asm, *r));
    asm.address(RDI, name);
    mov_r_imm(asm, RSI, FLAGS, false);
    mov_r_imm(asm, RAX, 2, false); // open
    asm.bytes(&SYSCALL);
    test(asm, RAX);
    asm.jcc(CC_S, out);
    mov_r_rm(asm, RBX, Rm::R(RAX));
    push(asm, RBP);
    put(asm, true, stack(0), 0);
    call(asm, 16, &[R(RBX), N(0x4004_5431), A(stack(0))]); // TIOCSPTLCK
    pop(asm, RCX);
    asm.jcc(CC_S, bad);
    call(asm, 16, &[R(RBX), N(0x5441), N(FLAGS)]); // TIOCGPTPEER
    asm.jcc(CC_S, bad);
    mov_r_rm(asm, RCX, stack(0));
    enc(asm, false, false, &[0x89], RBX, based(RCX, 0));
    enc(asm, false, false, &[0x89], RAX, based(RCX, 4));
    mov_r_imm(asm, RAX, 0, false);
    asm.jmp(out);
    asm.bind(bad);
    mov_r_rm(asm, RBP, Rm::R(RAX));
    call(asm, 3, &[R(RBX)]);
    mov_r_rm(asm, RAX, Rm::R(RBP));
    asm.bind(out);
    [RCX, RBP, RBX].iter().for_each(|r| pop(asm, *r));
    asm.bytes(&[0xC3]);
    asm.bind(name);
    asm.bytes(b"/dev/ptmx\0");
}

/// `Screen`: `rdi` = the terminal, `rsi` = its `struct winsize`, `rdx` = whether to set it.
pub(crate) fn emit_screen(asm: &mut Asm) {
    asm.bytes(&[0x83, 0xE2, 1]); // and edx, 1
    enc(asm, true, false, &[LEA], RAX, based(RDX, 0x5413)); // TIOCGWINSZ, TIOCSWINSZ
    mov_r_rm(asm, RDX, Rm::R(RSI));
    mov_r_rm(asm, RSI, Rm::R(RAX));
    mov_r_imm(asm, RAX, 16, false);
    asm.bytes(&SYSCALL);
    asm.bytes(&[0xC3]);
}

/// `Hold`: `rdi` = the terminal, `rsi` = [`hold`], `rdx` and `r10` = the text and its length, `r8` = where it is written.
/// `release` is the label of [`emit_release`].
pub(crate) fn emit_hold(asm: &mut Asm, place: Place, release: Label) {
    const KEPT: [u8; 6] = [RBX, RBP, R12, R13, R14, R15];
    /// `struct termios` as it was (36 bytes), as this program has it, and as it is at the end.
    const WAS: i32 = 0;
    const NEW: i32 = 40;
    const NOW: i32 = 80;
    const SENT: i64 = 40;
    const PIPES: i32 = 120;
    const ALL: i32 = 128;
    const OLD: i32 = 136;
    const TEXT: i32 = 144;
    const FRAME: i32 = TEXT + HOLD_TEXT as i32 + 8;
    // Offsets in `struct termios`: what comes in, what goes out, the line, and the rest.
    let [input, output, line, local]: [i32; 4] = [0, 4, 8, 12];
    let [out, bad, free, child, failed] = std::array::from_fn(|_| asm.label());
    KEPT.iter().for_each(|r| push(asm, *r));
    alu_imm(asm, 5, Rm::R(RSP), FRAME);
    mov_r_rm(asm, RBX, Rm::R(RDI));
    mov_r_rm(asm, R12, Rm::R(RSI));
    mov_r_rm(asm, R13, Rm::R(RDX));
    mov_r_rm(asm, RBP, Rm::R(R10));
    push(asm, R8);
    pop(asm, R9); // no system call here has a sixth operand
    for handle in [RDI, R9] {
        alu_imm(asm, 7, Rm::R(handle), 3);
        asm.jcc(CC_B, bad);
    }
    alu_imm(asm, 7, Rm::R(R10), HOLD_TEXT as i32);
    asm.jcc(CC_A, bad);
    alu_imm(asm, 7, Rm::R(RSI), hold::SILENT as i32);
    asm.jcc(CC_A, bad);
    // One terminal at a time: lock cmpxchg [WAITER], -1
    mov_r_imm(asm, RAX, 0, false);
    mov_r_imm(asm, RCX, -1, false);
    asm.bytes(&[0xF0]);
    enc(asm, true, false, &[0x0F, 0xB1], RCX, WAITER);
    mov_r_imm(asm, RAX, -EBUSY, true);
    asm.jcc(CC_NE, out);
    call(asm, 16, &[R(RBX), N(0x5401), A(stack(WAS))]); // TCGETS
    asm.jcc(CC_S, free);
    call(asm, 293, &[A(stack(PIPES)), N(CLOEXEC)]); // pipe2
    asm.jcc(CC_S, free);
    // A program that was started without its standard files has the numbers 0 to 2 free, and what it prints would go into the pipe.
    for end in [PIPES, PIPES + 4] {
        let high = asm.label();
        half(asm, RDI, stack(end));
        alu_imm(asm, 7, Rm::R(RDI), 3);
        asm.jcc(CC_AE, high);
        call(asm, 72, &[R(RDI), N(1030), N(3)]); // fcntl: F_DUPFD_CLOEXEC
        asm.jcc(CC_S, high);
        half(asm, RDI, stack(end));
        enc(asm, false, false, &[0x89], RAX, stack(end));
        call(asm, 3, &[]);
        asm.bind(high);
    }
    // No signal ends the child before it is out of the way.
    put(asm, true, stack(ALL), -1);
    call(asm, 14, &[N(SIG_SETMASK), A(stack(ALL)), A(stack(OLD)), N(8)]);
    call(asm, 57, &[]); // fork
    asm.jcc(CC_E, child);
    mov_r_rm(asm, RBP, Rm::R(RAX));
    call(asm, 14, &[N(SIG_SETMASK), A(stack(OLD)), N(0), N(8)]);
    half(asm, RDI, stack(PIPES));
    call(asm, 3, &[]);
    test(asm, RBP);
    asm.jcc(CC_S, failed);
    mov_rm_r(asm, WAITER, RBP);
    (0..5).for_each(|k| {
        mov_r_rm(asm, RAX, stack(WAS + 8 * k));
        mov_rm_r(asm, stack(NEW + 8 * k), RAX);
    });
    let [raw, set, send, fine] = std::array::from_fn(|_| asm.label());
    test(asm, R12);
    asm.jcc(CC_E, send);
    let clear = |asm: &mut Asm, at: i32, bits: i32| {
        enc(asm, false, false, &[0x81], 4, stack(NEW + at)); // and dword [..], !bits
        asm.bytes(&(!bits).to_le_bytes());
    };
    alu_imm(asm, 7, Rm::R(R12), hold::RAW as i32);
    asm.jcc(CC_E, raw);
    clear(asm, local, 0o10); // ECHO
    asm.jmp(set);
    asm.bind(raw);
    clear(asm, input, 0o1 | 0o2 | 0o10 | 0o40 | 0o100 | 0o200 | 0o400 | 0o2000); // IGNBRK .. ICRNL, IXON
    clear(asm, output, 1); // OPOST
    clear(asm, line, 0o60 | 0o400); // CSIZE, PARENB
    enc(asm, false, false, &[0x81], 1, stack(NEW + line)); // or: CS8
    asm.bytes(&0o60i32.to_le_bytes());
    clear(asm, local, 0o1 | 0o2 | 0o10 | 0o100 | 0o100_000); // ISIG, ICANON, ECHO, ECHONL, IEXTEN
    enc(asm, false, false, &[0x66, 0xC7], 0, stack(NEW + 22)); // mov word: VTIME = 0, VMIN = 1
    asm.bytes(&0x100u16.to_le_bytes());
    asm.bind(set);
    call(asm, 16, &[R(RBX), N(0x5402), A(stack(NEW))]); // TCSETS
    mov_r_rm(asm, R12, Rm::R(RAX));
    call(asm, 16, &[R(RBX), N(0x5401), A(stack(NEW))]); // what the system made of it
    asm.bind(send);
    // Into an empty pipe that nobody else has: all at once.
    half(asm, RDI, stack(PIPES + 4));
    call(asm, 1, &[R(RDI), A(stack(NEW)), N(SENT)]);
    // From here on `Release` works. Before, one of another thread would have the process end that this terminal needs.
    half(asm, RAX, stack(PIPES + 4));
    alu_imm(asm, 0, Rm::R(RAX), 1);
    mov_rm_r(asm, PIPE, RAX);
    test(asm, R12);
    asm.jcc(CC_NS, fine);
    asm.call(release);
    mov_r_rm(asm, RAX, Rm::R(R12));
    asm.jmp(out);
    asm.bind(fine);
    mov_r_imm(asm, RAX, 0, false);
    asm.jmp(out);
    // No process.
    asm.bind(failed);
    half(asm, RDI, stack(PIPES + 4));
    call(asm, 3, &[]);
    mov_r_rm(asm, RAX, Rm::R(RBP));
    asm.bind(free);
    put(asm, true, WAITER, 0);
    asm.jmp(out);
    asm.bind(bad);
    mov_r_imm(asm, RAX, -EINVAL, false);
    asm.bind(out);
    alu_imm(asm, 0, Rm::R(RSP), FRAME);
    KEPT.iter().rev().for_each(|r| pop(asm, *r));
    asm.bytes(&[0xC3]);

    asm.bind(child);
    let [wait, over, restore, same, end] = std::array::from_fn(|_| asm.label());
    call(asm, 112, &[]); // setsid
                         // The files of the caller have numbers from 3 on, so none is lost here.
    half(asm, RDI, stack(PIPES));
    call(asm, 33, &[R(RDI), N(1)]); // dup2
    call(asm, 33, &[R(R9), N(2)]);
    call(asm, 33, &[R(RBX), N(0)]);
    every_file(asm, 0, RBX, TEXT, |asm| {
        call(asm, 3, &[R(RBX)]);
    });
    enc(asm, true, false, &[LEA], RDI, stack(TEXT));
    mov_r_rm(asm, RSI, Rm::R(R13));
    mov_r_rm(asm, RCX, Rm::R(RBP));
    asm.bytes(&[0xF3, 0xA4]); // rep movsb
    match place {
        Place::Fixed => {
            mov_r_imm(asm, RDI, HEAP.into(), false);
            x86c::moved(asm, RDI);
            mov_r_rm(asm, RSI, SIZE);
            call(asm, 11, &[]); // munmap
        }
        Place::Registers => call(asm, 11, &[R(R15), R(R14)]),
    }
    mov_r_imm(asm, R12, 0, false);
    asm.bind(wait);
    enc(asm, true, false, &[LEA], RSI, Rm::M { base: Some(RSP), index: Some((R12, 0)), disp: NEW });
    mov_r_imm(asm, RDX, SENT, false);
    enc(asm, true, false, &[0x2B], RDX, Rm::R(R12));
    asm.jcc(CC_NE, over);
    // All has come: what is read now is the end.
    enc(asm, true, false, &[LEA], RSI, stack(NOW));
    mov_r_imm(asm, RDX, 1, false);
    asm.bind(over);
    mov_r_imm(asm, RDI, 1, false);
    mov_r_imm(asm, RAX, 0, false); // read
    asm.bytes(&SYSCALL);
    alu_imm(asm, 7, Rm::R(RAX), -EINTR);
    asm.jcc(CC_E, wait);
    test(asm, RAX);
    asm.jcc(CC_E, restore);
    asm.jcc(CC_S, restore);
    enc(asm, true, false, &[0x03], R12, Rm::R(RAX));
    asm.jmp(wait);
    asm.bind(restore);
    // There may be no room now: up to five seconds. A write that waits for it would keep the terminal as it is, so it is asked first
    // each time, and one byte always has room then.
    let [again, full, written] = std::array::from_fn(|_| asm.label());
    mov_r_imm(asm, R13, 0, false);
    mov_r_imm(asm, RBX, 50, false);
    asm.bind(again);
    cmp(asm, R13, Rm::R(RBP));
    asm.jcc(CC_E, written);
    mov_r_imm(asm, RAX, 2 | 4 << 32, false); // { 2, POLLOUT }
    mov_rm_r(asm, stack(PIPES), RAX);
    call(asm, 7, &[A(stack(PIPES)), N(1), N(100)]); // poll
    asm.jcc(CC_E, full);
    enc(asm, true, false, &[LEA], RSI, Rm::M { base: Some(RSP), index: Some((R13, 0)), disp: TEXT });
    mov_r_imm(asm, RDI, 2, false);
    mov_r_imm(asm, RDX, 1, false);
    call(asm, 1, &[]); // write
    alu_imm(asm, 7, Rm::R(RAX), -EINTR);
    asm.jcc(CC_E, again);
    alu_imm(asm, 7, Rm::R(RAX), -EAGAIN);
    asm.jcc(CC_E, full);
    test(asm, RAX);
    asm.jcc(CC_E, written);
    asm.jcc(CC_S, written);
    enc(asm, true, false, &[0x03], R13, Rm::R(RAX));
    asm.jmp(again);
    asm.bind(full);
    alu_imm(asm, 5, Rm::R(RBX), 1);
    asm.jcc(CC_NE, again);
    asm.bind(written);
    // It ended before it sent anything: then nobody else can have set the terminal.
    alu_imm(asm, 7, Rm::R(R12), SENT as i32);
    asm.jcc(CC_NE, same);
    call(asm, 16, &[N(0), N(0x5401), A(stack(NOW))]);
    for at in (0..36).step_by(4) {
        half(asm, RAX, stack(NOW + at));
        enc(asm, false, false, &[0x3B], RAX, stack(NEW + at));
        asm.jcc(CC_NE, end);
    }
    asm.bind(same);
    call(asm, 16, &[N(0), N(0x5402), A(stack(WAS))]);
    asm.bind(end);
    call(asm, 231, &[N(0)]);
}

/// `Release`: closes the pipe and waits until the process has done its work. Uses little stack, for the end of a program whose
/// stack is full, and destroys only what a system call may.
pub(crate) fn emit_release(asm: &mut Asm) {
    let none = asm.label();
    mov_r_imm(asm, RDI, 0, false);
    enc(asm, true, false, &[0x87], RDI, PIPE); // xchg
    alu_imm(asm, 5, Rm::R(RDI), 1);
    asm.jcc(CC_B, none);
    call(asm, 3, &[]); // close
    emit_reap(asm, WAITER);
    put(asm, true, WAITER, 0);
    asm.bind(none);
    mov_r_imm(asm, RAX, 0, false);
    asm.bytes(&[0xC3]);
}
