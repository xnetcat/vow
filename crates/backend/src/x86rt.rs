//! What both x86-64 emitters put around a program that talks to the outside world: standard
//! output, which is held back in a buffer, and the operations of the IR's `SYS_TABLE`.
//!
//! # Standard output
//!
//! `print_i64` and `print_bytes` append to a buffer of [`BUFFER`] bytes in the zero-filled
//! segment, unless standard output is a terminal, which the first of them asks the kernel
//! once. The buffer is written out ([`emit_output`], `flush`)
//!
//! - when it is full (what does not fit in an empty buffer is written directly);
//! - before every operation that could wait for the outside or observe the output
//!   (`Row::quiet` says which cannot): a prompt is visible before the program waits for the
//!   answer, and output that reaches one file along two ways stays in order;
//! - at the end of the program, however it ends: a normal exit, `Abort`, no more memory, a
//!   failed bounds check (before the `ud2`), a full stack or any other `SIGSEGV` (in the
//!   signal handler). Only a signal from the outside can lose output.
//!
//! The number of bytes held back changes only after the bytes are in place, and `flush` uses
//! no stack once it was called, so the signal handler finds a buffer it can write whatever
//! instruction was interrupted.
//!
//! A write that fails ends the program with status 1, with a message on standard error
//! unless the reader has gone away (`EPIPE`). A standard output in non-blocking mode is
//! waited for.
//!
//! In a program with threads, one lock protects all of this (`x86par.rs`).
//!
//! # Operations
//!
//! Each operation the program uses has a stub, which a program calls with the operands in
//! [`SYS_REGS`]. It writes out what is held back, checks that every range the table names
//! lies inside the memory (failing as any bounds check does), turns those addresses into
//! pointers and makes the system call.
//!
//! `SIGPIPE` is ignored in every program that writes, so that a write to a closed pipe or
//! connection is an error: the program sees it if it made the write, and ends as above if
//! `flush` did.

use crate::check::Uses;
use crate::crypt;
use crate::ra::*;
use crate::state::x86 as state;
use crate::x86::{self, Asm, Label};
use crate::x86bsd;
use crate::x86c;
use crate::x86mac;
use crate::x86opt::{address, alu_imm, based, enc, mov_r_imm, mov_r_rm, mov_rm_r, Rm, HEAP, LEA, SIZE};
use crate::x86par::{self, Threads};
use crate::x86proc;
use crate::x86win;
use vow_ir::{Extent, Row, SysArg, SysOp, SYS_TABLE};

/// Bytes of output held back at most.
pub(crate) const BUFFER: i32 = 1 << 16;
/// Where they are: in front of the state page.
const BYTES: i32 = state::segment(BUFFER).0;
/// How many bytes are held back.
const HELD: Rm = Rm::Abs(state::HELD);
/// 0: not known yet; [`HOLD`] or [`DIRECT`].
const MODE: Rm = Rm::Abs(state::MODE);
const HOLD: i32 = 1;
const DIRECT: i32 = 2;
/// A `struct pollfd`.
const POLL: i32 = state::POLL;
/// Where the kernel describes a terminal (`struct termios`, 36 bytes).
const TERMINAL: i32 = state::TERMINAL;

pub(crate) const SECRET: i32 = state::SECRET;

/// Where word `k` of the secret is.
pub(crate) fn secret(k: u8) -> Rm {
    Rm::Abs(SECRET + 8 * i32::from(k))
}

/// Before `main` and any other thread: draws the secret, if the program uses it. It is not
/// written again.
pub(crate) fn emit_draw_secret(asm: &mut Asm, uses: &Uses) {
    if uses.secret == 0 {
        return;
    }
    let bytes = 8 * i32::from(vow_ir::SECRET_WORDS);
    let (again, drawn) = (asm.label(), asm.label());
    // getrandom(SECRET, bytes, 0): all of so few bytes, or an error.
    asm.bind(again);
    address(asm, RDI, SECRET.into());
    mov_r_imm(asm, RSI, bytes.into(), false);
    mov_r_imm(asm, RDX, 0, false);
    let number = SysOp::Getrandom.row().number;
    mov_r_imm(asm, RAX, number, false);
    x86mac::kernel(asm, number);
    alu_imm(asm, 7, Rm::R(RAX), bytes);
    asm.jcc(CC_E, drawn);
    alu_imm(asm, 7, Rm::R(RAX), -EINTR);
    asm.jcc(CC_E, again);
    // Going on with numbers that others know would be a silent loss of what they are for.
    crate::x86opt::emit_complain(asm, b"the system gives no random numbers\n");
    mov_r_imm(asm, RDI, 134, false);
    emit_exit(asm);
    asm.bind(drawn);
}

/// The registers that hold an operation's operands (`rcx` becomes `r10`).
pub(crate) const SYS_REGS: [u8; 6] = [RDI, RSI, RDX, RCX, R8, R9];

const CC_AE: u8 = 0x3;
const CC_B: u8 = 0x2;
const CC_E: u8 = 0x4;
const CC_NE: u8 = 0x5;
const CC_A: u8 = 0x7;
const CC_LE: u8 = 0xE;

const EPIPE: i32 = 32;
const EAGAIN: i32 = 11;
const EINTR: i32 = 4;

/// The writable segment of a program: its address and size, if it has one. `state`: it
/// needs the state page for something else than output.
pub(crate) fn segment(uses: &Uses, state: bool) -> Option<(u64, u64)> {
    let (at, size) = state::segment(if uses.prints() { BUFFER } else { 0 });
    (state || uses.holds() || uses.prints()).then_some((at as u64, size as u64))
}

/// Labels of the routines here.
#[derive(Clone, Copy)]
pub(crate) struct Labels {
    pub(crate) print_i64: Label,
    pub(crate) print_bytes: Label,
    /// Ends the program with the status in `rdi`; only in a program that prints, calls C or may hold a terminal.
    pub(crate) quit: Label,
    pub(crate) flush: Label,
    /// Appends `rdx > 0` bytes at `rsi` to the output.
    pub(crate) out: Label,
    /// The same two without a lock around them; in a program without threads, these are the
    /// others.
    pub(crate) raw_flush: Label,
    pub(crate) raw_out: Label,
    /// [`x86proc::emit_release`], in a program that has `Hold` or `Release`.
    pub(crate) release: Label,
    /// The first of the stubs, one label per row of the table.
    sys: Label,
}

impl Labels {
    pub(crate) fn new(asm: &mut Asm, threads: bool) -> Labels {
        let [print_i64, print_bytes, quit, flush, out, release] = std::array::from_fn(|_| asm.label());
        let sys = asm.labels(SYS_TABLE.len());
        let (raw_flush, raw_out) = if threads { (asm.label(), asm.label()) } else { (flush, out) };
        Labels { print_i64, print_bytes, quit, flush, out, raw_flush, raw_out, release, sys }
    }

    pub(crate) fn sys(&self, op: SysOp) -> Label {
        self.sys.after(op as usize)
    }
}

/// Where the linear memory is.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Place {
    /// At [`HEAP`], with its size at `SIZE` (`x86opt.rs`).
    Fixed,
    /// At `r15`, with its size in `r14` (`x86.rs`).
    Registers,
}

impl Place {
    /// `mov reg, size`
    fn size(self, asm: &mut Asm, reg: u8) {
        mov_r_rm(asm, reg, if self == Place::Fixed { SIZE } else { Rm::R(R14) });
    }

    /// Turns the address in `reg` into a pointer.
    pub(crate) fn pointer(self, asm: &mut Asm, reg: u8) {
        match self {
            Place::Fixed => {
                alu_imm(asm, 0, Rm::R(reg), HEAP);
                x86c::moved(asm, reg);
            }
            Place::Registers => enc(asm, true, false, &[0x03], reg, Rm::R(R15)),
        }
    }
}

pub(crate) const SYSCALL: [u8; 2] = [0x0F, 0x05];

fn cmp(asm: &mut Asm, a: u8, b: Rm) {
    enc(asm, true, false, &[0x3B], a, b);
}

fn test(asm: &mut Asm, r: u8) {
    enc(asm, true, false, &[0x85], r, Rm::R(r));
}

/// `exit_group(edi)`
pub(crate) fn emit_exit(asm: &mut Asm) {
    mov_r_imm(asm, RAX, 231, false);
    x86mac::kernel(asm, 231);
    asm.bytes(&[0x0F, 0x0B]); // ud2
}

/// Ends the process behind a check that failed. All checks jump to this one place, each with another stack, so nothing can find the callers from here.
/// Windows would look for them before it ends the process: a program has a handler that comes first, and a library says `int 29h`, for which nobody looks.
pub(crate) fn emit_stop(asm: &mut Asm) {
    if asm.windows.is_some() && x86c::is_library(asm) {
        mov_r_imm(asm, RCX, 7, false); // FAST_FAIL_FATAL_APP_EXIT, as `abort` of C
        asm.bytes(&[0xCD, 0x29]);
    } else {
        asm.bytes(&[0x0F, 0x0B]); // ud2
    }
}

/// Whether the program ends through a routine.
fn has_quit(asm: &Asm, uses: &Uses) -> bool {
    uses.prints() || uses.holds() || uses.foreign || x86mac::is_mac(asm) || asm.windows.is_some() || asm.bsd.is_some()
}

/// Ends the program with the status in `rdi`.
pub(crate) fn emit_quit(asm: &mut Asm, uses: &Uses, rt: &Labels) {
    if has_quit(asm, uses) {
        asm.jmp(rt.quit);
    } else {
        emit_exit(asm);
    }
}

/// Writes out what is held back, in a program that prints, and lets go of the terminal, in one that may hold it: for places that
/// end it. What they say then is on the screen that was there before.
pub(crate) fn emit_call_flush(asm: &mut Asm, uses: &Uses, rt: &Labels, threads: Option<&Threads>) {
    if uses.prints() {
        if let Some(t) = threads {
            x86par::emit_last_output(asm, t);
        }
        asm.call(rt.raw_flush);
    }
    if uses.holds() {
        asm.call(rt.release);
    }
}

/// The same where the program says why it ends, so that only one thread says it: a second one waits here for ever, also in a
/// program that prints nothing.
pub(crate) fn emit_call_flush_alone(asm: &mut Asm, uses: &Uses, rt: &Labels, threads: Option<&Threads>) {
    if let Some(t) = threads.filter(|_| !uses.prints()) {
        x86par::emit_last_output(asm, t);
    }
    emit_call_flush(asm, uses, rt, threads);
}

/// Ends the program with status 134 and the message at `rdi` (`PrimOp::AddOrStop`).
pub(crate) fn emit_overflow(asm: &mut Asm, uses: &Uses, rt: &Labels, place: Place, threads: Option<&Threads>) {
    mov_r_rm(asm, RBX, Rm::R(RDI)); // nothing runs after this
    emit_call_flush(asm, uses, rt, threads);
    place.pointer(asm, RBX);
    mov_r_rm(asm, RDX, Rm::M { base: Some(RBX), index: None, disp: 0 });
    mov_r_rm(asm, RSI, Rm::R(RBX));
    alu_imm(asm, 0, Rm::R(RSI), 16);
    mov_r_imm(asm, RDI, 2, false);
    mov_r_imm(asm, RAX, 1, false);
    x86mac::kernel(asm, 1); // write
    mov_r_imm(asm, RDI, 134, false);
    emit_exit(asm);
}

/// At the start of a program that can write to a pipe or connection, as every one that
/// prints: `SIGPIPE` is ignored. Every printing program has this, so it is short.
pub(crate) fn emit_ignore_sigpipe(asm: &mut Asm, uses: &Uses) {
    if x86mac::is_mac(asm) || asm.windows.is_some() || !uses.prints() && ![SysOp::Write, SysOp::Sendto].iter().any(|op| uses.has_sys(*op)) {
        return;
    }
    if asm.bsd.is_some() {
        return x86bsd::request(asm, "ignore_pipe");
    }
    // rt_sigaction(SIGPIPE, &{ SIG_IGN, 0, 0, no signals }, NULL, 8)
    asm.bytes(&[0x6A, 0x00, 0x6A, 0x00, 0x6A, 0x00, 0x6A, 0x01]); // push 0; push 0; push 0; push 1
    asm.bytes(&[0x6A, 0x08, 0x41, 0x5A]); // push 8; pop r10
    asm.bytes(&[0x6A, 0x0D, 0x5F]); // push 13; pop rdi
    mov_r_rm(asm, RSI, Rm::R(RSP));
    mov_r_imm(asm, RDX, 0, false);
    asm.bytes(&[0x89, 0xF8]); // mov eax, edi: rt_sigaction is number 13, too
    asm.bytes(&SYSCALL);
    alu_imm(asm, 0, Rm::R(RSP), 32);
}

/// The routines the program uses.
pub(crate) fn emit_runtime(asm: &mut Asm, uses: &Uses, rt: &Labels, place: Place, fault: Label, threads: Option<&Threads>) {
    x86win::end_of_start(asm);
    if has_quit(asm, uses) {
        asm.bind(rt.quit);
        mov_r_rm(asm, RBX, Rm::R(RDI)); // nothing runs after this
        emit_call_flush(asm, uses, rt, threads);
        mov_r_rm(asm, RDI, Rm::R(RBX));
        if uses.foreign && !x86c::is_library(asm) {
            // C may have output of its own. The host of a library may, too, but what it does at its end can wait for a thread that
            // waits for this one: that has the lock.
            alu_imm(asm, 4, Rm::R(RSP), -16);
            if asm.windows.is_some() {
                x86win::exit_of_c(asm, uses.holds());
            } else {
                x86c::libc(asm, "exit");
            }
        }
        emit_exit(asm);
    }
    if uses.prints() {
        if let Some(t) = threads {
            x86par::emit_output(asm, t, rt);
        }
        emit_output(asm, rt, uses.holds());
    }
    if uses.print_i64 {
        asm.bind(rt.print_i64);
        x86::emit_print_i64(asm, rt.out);
    }
    if uses.print_bytes {
        asm.bind(rt.print_bytes);
        emit_print_bytes(asm, rt, place, fault);
    }
    for row in SYS_TABLE.iter().filter(|r| uses.has_sys(r.op)) {
        asm.bind(rt.sys(row.op));
        emit_stub(asm, row, uses, rt, place, fault, threads.is_some());
    }
    if uses.holds() {
        if x86mac::is_mac(asm) {
            x86mac::release(asm, rt.release);
        } else if asm.windows.is_some() {
            asm.bind(rt.release);
            x86win::release(asm);
        } else if asm.bsd.is_some() {
            asm.bind(rt.release);
            x86bsd::release(asm);
        } else {
            asm.bind(rt.release);
            x86proc::emit_release(asm);
        }
    }
}

/// `flush` and `out`; see the module documentation. Both keep `rbx`, `rbp`, `rsp` and
/// `r12`-`r15`.
fn emit_output(asm: &mut Asm, rt: &Labels, holds: bool) {
    // write_all(rsi = bytes, rdx = how many > 0). Uses no stack.
    let write_all = asm.label();
    let (error, wait, gone) = (asm.label(), asm.label(), asm.label());

    asm.bind(rt.raw_flush);
    let nothing = asm.label();
    if x86mac::is_mac(asm) {
        // The function that writes needs some, and what is held back counts as written before it is called.
        x86mac::probe(asm);
    } else if asm.windows.is_some() {
        x86win::probe(asm);
    } else if asm.bsd.is_some() {
        x86bsd::probe(asm);
    }
    mov_r_rm(asm, RDX, HELD);
    address(asm, RSI, BYTES.into());
    test(asm, RDX);
    asm.jcc(CC_E, nothing);
    enc(asm, true, false, &[0x83], 4, HELD); // and qword [HELD], 0
    asm.bytes(&[0]);

    asm.bind(write_all);
    mov_r_imm(asm, RDI, 1, false);
    mov_r_imm(asm, RAX, 1, false);
    x86mac::kernel(asm, 1); // write, which preserves rsi and rdx
    test(asm, RAX);
    asm.jcc(CC_LE, error); // an error, or no progress
    enc(asm, true, false, &[0x03], RSI, Rm::R(RAX));
    enc(asm, true, false, &[0x2B], RDX, Rm::R(RAX));
    asm.jcc(CC_NE, write_all); // the rest of a short write
    asm.bind(nothing);
    asm.bytes(&[0xC3]); // ret

    asm.bind(error);
    alu_imm(asm, 7, Rm::R(RAX), -EINTR);
    asm.jcc(CC_E, write_all);
    alu_imm(asm, 7, Rm::R(RAX), -EAGAIN);
    asm.jcc(CC_E, wait);
    alu_imm(asm, 7, Rm::R(RAX), -EPIPE);
    asm.jcc(CC_E, gone);
    crate::x86opt::emit_complain(asm, b"cannot write to standard output\n");
    asm.bind(gone);
    if holds {
        asm.call(rt.release);
    }
    mov_r_imm(asm, RDI, 1, false);
    emit_exit(asm);

    // poll(&{ fd 1, POLLOUT }, 1, for ever)
    asm.bind(wait);
    mov_r_rm(asm, R8, Rm::R(RSI));
    mov_r_rm(asm, R9, Rm::R(RDX));
    mov_r_imm(asm, RAX, 0x4_0000_0001, false);
    mov_rm_r(asm, Rm::Abs(POLL), RAX);
    address(asm, RDI, POLL.into());
    mov_r_imm(asm, RSI, 1, false);
    mov_r_imm(asm, RDX, -1, false);
    mov_r_imm(asm, RAX, 7, false);
    x86mac::kernel(asm, 7);
    mov_r_rm(asm, RSI, Rm::R(R8));
    mov_r_rm(asm, RDX, Rm::R(R9));
    asm.jmp(write_all);

    // out(rsi = bytes, rdx = how many > 0)
    let (full, ask, copy, long, words, small, one, last, set) =
        (asm.label(), asm.label(), asm.label(), asm.label(), asm.label(), asm.label(), asm.label(), asm.label(), asm.label());
    asm.bind(rt.raw_out);
    alu_imm(asm, 7, MODE, HOLD);
    asm.jcc(CC_NE, ask);
    asm.bind(copy);
    mov_r_rm(asm, RDI, HELD);
    enc(asm, true, false, &[LEA], RAX, Rm::M { base: Some(RDI), index: Some((RDX, 0)), disp: 0 });
    alu_imm(asm, 7, Rm::R(RAX), BUFFER);
    asm.jcc(CC_A, full);
    alu_imm(asm, 0, Rm::R(RDI), BYTES);
    x86c::moved(asm, RDI);
    // rdi = to, rsi = from, rdx = count, rax = the new number held back. No byte outside the
    // source is read: the end of the memory may be the end of what is mapped.
    alu_imm(asm, 7, Rm::R(RDX), 16);
    asm.jcc(CC_B, small);
    alu_imm(asm, 7, Rm::R(RDX), 1024);
    asm.jcc(CC_AE, long);
    asm.bytes(&[0x0F, 0x10, 0x4C, 0x16, 0xF0]); // movups xmm1, [rsi + rdx - 16]
    asm.bytes(&[0x48, 0x8D, 0x4C, 0x17, 0xF0]); // lea rcx, [rdi + rdx - 16]
    asm.bind(words);
    asm.bytes(&[0x0F, 0x10, 0x06]); // movups xmm0, [rsi]
    asm.bytes(&[0x0F, 0x11, 0x07]); // movups [rdi], xmm0
    alu_imm(asm, 0, Rm::R(RSI), 16);
    alu_imm(asm, 0, Rm::R(RDI), 16);
    cmp(asm, RDI, Rm::R(RCX));
    asm.jcc(CC_B, words);
    asm.bytes(&[0x0F, 0x11, 0x09]); // movups [rcx], xmm1  (the last 16 bytes, some again)
    asm.jmp(last);
    asm.bind(long);
    mov_r_rm(asm, RCX, Rm::R(RDX));
    asm.bytes(&[0xF3, 0xA4]); // rep movsb
    asm.jmp(last);
    asm.bind(small);
    mov_r_rm(asm, RCX, Rm::R(RDX));
    asm.bind(one);
    asm.bytes(&[0x44, 0x0F, 0xB6, 0x44, 0x0E, 0xFF]); // movzx r8d, byte [rsi + rcx - 1]
    asm.bytes(&[0x44, 0x88, 0x44, 0x0F, 0xFF]); // mov [rdi + rcx - 1], r8b
    alu_imm(asm, 5, Rm::R(RCX), 1);
    asm.jcc(CC_NE, one);
    asm.bind(last);
    mov_rm_r(asm, HELD, RAX);
    asm.bytes(&[0xC3]);

    asm.bind(full);
    asm.bytes(&[0x56, 0x52]); // push rsi; push rdx
    asm.call(rt.raw_flush);
    asm.bytes(&[0x5A, 0x5E]); // pop rdx; pop rsi
    alu_imm(asm, 7, Rm::R(RDX), BUFFER);
    asm.jcc(CC_AE, write_all);
    asm.jmp(copy);

    asm.bind(ask);
    alu_imm(asm, 7, MODE, DIRECT);
    asm.jcc(CC_E, write_all);
    // ioctl(1, TCGETS, TERMINAL) works on terminals only.
    asm.bytes(&[0x56, 0x52]);
    mov_r_imm(asm, RDI, 1, false);
    mov_r_imm(asm, RSI, 0x5401, false);
    address(asm, RDX, TERMINAL.into());
    mov_r_imm(asm, RAX, 16, false);
    x86mac::kernel(asm, 16);
    asm.bytes(&[0x5A, 0x5E]);
    mov_r_imm(asm, RCX, i64::from(DIRECT), false);
    test(asm, RAX);
    asm.jcc(CC_E, set);
    mov_r_imm(asm, RCX, i64::from(HOLD), false);
    asm.bind(set);
    mov_rm_r(asm, MODE, RCX);
    asm.jmp(rt.raw_out);
}

/// Checks that the `rax` bytes at the address in `reg` lie inside the memory. Destroys `rcx`.
pub(crate) fn emit_check(asm: &mut Asm, reg: u8, place: Place, fault: Label) {
    place.size(asm, RCX);
    enc(asm, true, false, &[0x2B], RCX, Rm::R(RAX)); // sub rcx, rax
    asm.outside(CC_B, fault); // more than there is (unsigned: a negative count, too)
    cmp(asm, reg, Rm::R(RCX));
    asm.outside(CC_A, fault);
}

/// `print_bytes(rdi = addr, rsi = len)`
fn emit_print_bytes(asm: &mut Asm, rt: &Labels, place: Place, fault: Label) {
    let empty = asm.label();
    mov_r_rm(asm, RAX, Rm::R(RSI));
    emit_check(asm, RDI, place, fault);
    mov_r_rm(asm, RDX, Rm::R(RSI));
    test(asm, RDX);
    asm.jcc(CC_E, empty);
    place.pointer(asm, RDI);
    mov_r_rm(asm, RSI, Rm::R(RDI));
    asm.jmp(rt.out);
    asm.bind(empty);
    asm.bytes(&[0xC3]);
}

/// One operation: operands in [`SYS_REGS`], result in `rax`. Destroys only caller-saved
/// registers.
fn emit_stub(asm: &mut Asm, row: &Row, uses: &Uses, rt: &Labels, place: Place, fault: Label, threads: bool) {
    let n = row.args.len();
    if !row.quiet && uses.prints() {
        let nothing = asm.label();
        // What this thread printed may be on its way out in another one: then `flush` waits.
        if !threads {
            alu_imm(asm, 7, HELD, 0);
            asm.jcc(CC_E, nothing);
        }
        for r in &SYS_REGS[..n] {
            push(asm, *r);
        }
        asm.call(rt.flush);
        for r in SYS_REGS[..n].iter().rev() {
            pop(asm, *r);
        }
        asm.bind(nothing);
    }
    // The kernel wants the fourth operand in r10, and rcx is free from here on.
    let reg = |i: usize| if i == 3 { R10 } else { SYS_REGS[i] };
    if n > 3 {
        mov_r_rm(asm, R10, Rm::R(RCX));
    }
    let extent = |a: &SysArg| match a {
        SysArg::Reads(e) | SysArg::Writes(e) | SysArg::Updates(e) => Some(*e),
        // At least the first byte. The zero byte at the end is the caller's promise; the
        // kernel stops at the end of what is mapped, and only reads.
        SysArg::Text => Some(Extent::Bytes(1)),
        SysArg::Int | SysArg::Short | SysArg::Is(_) => None,
    };
    // A count that lies in memory is read once its own four bytes are known to be there.
    for in_memory in [false, true] {
        for (i, a) in row.args.iter().enumerate() {
            match extent(a) {
                Some(Extent::Bytes(k)) if !in_memory => mov_r_imm(asm, RAX, k, false),
                Some(Extent::Operand(j)) if !in_memory => mov_r_rm(asm, RAX, Rm::R(reg(j as usize))),
                Some(Extent::At(j)) if in_memory => {
                    mov_r_rm(asm, RAX, Rm::R(reg(j as usize)));
                    place.pointer(asm, RAX);
                    enc(asm, false, false, &[0x8B], RAX, based(RAX, 0)); // mov eax, [rax]
                }
                _ => continue,
            }
            emit_check(asm, reg(i), place, fault);
        }
    }
    for (i, a) in row.args.iter().enumerate() {
        if extent(a).is_some() {
            place.pointer(asm, reg(i));
        }
    }
    let long = asm.label();
    let short = || row.args.iter().enumerate().filter(|(_, a)| **a == SysArg::Short);
    for (i, _) in short() {
        enc(asm, true, false, &[0x63], RAX, Rm::R(reg(i))); // movsxd
        enc(asm, true, false, &[0x3B], RAX, Rm::R(reg(i)));
        asm.jcc(CC_NE, long);
    }
    perform(asm, row, rt, place, threads);
    if short().count() > 0 {
        asm.bind(long);
        mov_r_imm(asm, RAX, -22, false); // EINVAL
        asm.bytes(&[0xC3]);
    }
}

/// The operation itself, which returns.
fn perform(asm: &mut Asm, row: &Row, rt: &Labels, place: Place, threads: bool) {
    if crypt::is(row.op) {
        return crypt::x86::emit_operation(asm, row.op);
    }
    if x86mac::is_mac(asm) {
        return x86mac::perform(asm, row, threads);
    }
    if asm.windows.is_some() {
        return x86win::perform(asm, row);
    }
    if asm.bsd.is_some() {
        return x86bsd::perform(asm, row);
    }
    match row.op {
        SysOp::Spawn => x86proc::emit_spawn(asm),
        SysOp::Pty => x86proc::emit_pty(asm),
        SysOp::Screen => x86proc::emit_screen(asm),
        SysOp::Hold => x86proc::emit_hold(asm, place, rt.release),
        SysOp::Release => asm.jmp(rt.release),
        SysOp::CopyAccess => {
            mov_r_imm(asm, RAX, -38, false); // ENOSYS
            asm.bytes(&[0xC3]);
        }
        _ => {
            if row.op == SysOp::Watch {
                // The size of the entries becomes their number: shr rsi, 3.
                asm.bytes(&[0x48, 0xC1, 0xEE, 0x03]);
            }
            mov_r_imm(asm, RAX, row.number, false);
            asm.bytes(&SYSCALL);
            asm.bytes(&[0xC3]);
        }
    }
}

pub(crate) fn push(asm: &mut Asm, r: u8) {
    if r >= 8 {
        asm.bytes(&[0x41]);
    }
    asm.bytes(&[0x50 | (r & 7)]);
}

pub(crate) fn pop(asm: &mut Asm, r: u8) {
    if r >= 8 {
        asm.bytes(&[0x41]);
    }
    asm.bytes(&[0x58 | (r & 7)]);
}
