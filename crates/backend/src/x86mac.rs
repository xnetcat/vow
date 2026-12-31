//! macOS on Intel, for both emitters of x86-64.
//!
//! The code that `x86opt.rs` and `x86.rs` make for a program is the same as on Linux, and so is most of the runtime
//! (`x86rt.rs`, `x86par.rs`), which talks to the system with `syscall`. Only the functions of libSystem
//! are a stable interface on macOS. So where Linux has a `syscall`, the code calls a routine here
//! ([`kernel`]), which does with these functions what the kernel of Linux does, for exactly the uses that the
//! runtime makes of it: the operands are in the registers of the system call, all registers but `rax`,
//! `rcx`, `r11` and those for floats stay, and an error is minus the number that Linux has for it.
//!
//! The operations of `SYS_TABLE`, and how threads sleep, are the routines for macOS on ARM64, translated
//! (`x86mac/arm.rs`).
//!
//! # Addresses
//!
//! Everything has a fixed address, as on Linux (`macho.rs` has the segments). The linear memory is a segment of
//! [`SPACE`] bytes at [`HEAP`] that nobody may touch, and `mprotect` makes it usable as it grows. A
//! segment, as the loader puts its own things and the stack behind the last one. It cannot be larger: on
//! an ARM64 Mac, which runs such programs with Rosetta, the kernel has something of its own at 63 GiB.
//! `Place::Registers` of `x86.rs` has the memory at the same address.
//!
//! # Threads
//!
//! They are made with `pthread_create` on a stack of ours, and joined before the block and the stack are used
//! again, as on ARM64. The address of the block is in the word at `gs:[0x30]`: libSystem has `gs` for what belongs to a
//! thread, and leaves this word to others.

use crate::a64::{self, Step, LR, SP, ZR};
use crate::a64par::{self, CONDITION, STACK, TASK, THREAD};
use crate::a64rt::{self, ARGUMENTS, ENVIRONMENT, HANDLER_STACK};
use crate::check::Uses;
use crate::ra::{R10, R12, R13, R14, R15, R8, R9, RAX, RBP, RBX, RCX, RDI, RDX, RSI, RSP};
use crate::x86::{Asm, Label};
use crate::x86c::{self, POINTERS, ROOM};
use crate::x86opt::{alu_imm, based, emit_complain, enc, mov_r_imm, mov_r_rm, mov_rm_r, Rm, COMMITTED, HEAP, LEA, RESERVED, SIZE, SIZE_7};
use crate::x86par::{self, Around, Records, Threads};
use crate::x86rt::{self, pop, push, Labels, Place};
use crate::{a64mac, a64opt, a64proc, x86bsd, x86win, Options};
use vow_ir::{Row, SysOp};

pub(crate) mod arm;

/// The bytes that the linear memory can grow to.
pub(crate) const SPACE: u64 = 32 << 30;
/// The state that the translated routines use, behind that of `x86c.rs`, and its size: `a64rt.rs` has the output
/// buffer from there on, which nobody uses here.
pub(crate) const STATE: i32 = POINTERS + ROOM + (1 << 20);
pub(crate) const STATE_SIZE: u64 = 4096;
/// The stack for the handler of `SIGSEGV`, below the output buffer.
const HANDLER: i32 = LOWEST;
/// The lowest address of what the runtime writes in front of the memory.
pub(crate) const LOWEST: i32 = HEAP - 0x2_4000;

/// The word that belongs to a thread.
pub(crate) const BLOCK: i32 = 0x30;

const SIGBUS: i64 = 10;
const SIGSEGV: i64 = 11;
const SIGPIPE: i64 = 13;
/// How far from the stack pointer an access is taken to be one to the stack.
const NEAR_STACK: i32 = 64 << 10;
/// What [`probe`] makes sure of: more than the functions of libSystem that are called with a lock need.
pub(crate) const PROBE: i32 = 16 << 10;

const CC_E: u8 = 0x4;
const CC_NE: u8 = 0x5;
const CC_A: u8 = 0x7;
const CC_AE: u8 = 0x3;
const CC_B: u8 = 0x2;

/// How a program is made for macOS: what `a64opt::Way` says for ARM64.
#[derive(Clone, Copy)]
pub(crate) struct Settings {
    most_memory: Option<u64>,
    deletes_itself: bool,
}

impl Settings {
    pub(crate) fn new(options: &Options) -> Settings {
        Settings { most_memory: options.most_memory, deletes_itself: options.deletes_itself }
    }
}

/// What the runtime wants of the system.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
enum Call {
    Write,
    Poll,
    Exit,
    IsTerminal,
    Map,
    Protect,
    StackLimit,
    Random,
    Wait,
    Wake,
    Processors,
    Join,
    Condition,
    Launch,
}

const CALLS: [Call; 14] = [
    Call::Write,
    Call::Poll,
    Call::Exit,
    Call::IsTerminal,
    Call::Map,
    Call::Protect,
    Call::StackLimit,
    Call::Random,
    Call::Wait,
    Call::Wake,
    Call::Processors,
    Call::Join,
    Call::Condition,
    Call::Launch,
];

/// What a program for macOS has besides.
pub(crate) struct Mac {
    settings: Settings,
    /// The routines of [`CALLS`], and which of them are asked for, one bit for each.
    calls: Label,
    asked: u32,
    /// `rax` = minus the number Linux has for the error of the last function.
    error: Label,
    /// The operations that are asked for.
    operations: Vec<(SysOp, Label)>,
    /// `x86rt::Labels::release`, in a program that may hold a terminal.
    release: Option<Label>,
}

impl Mac {
    fn call(&mut self, c: Call) -> Label {
        self.asked |= 1 << c as u8;
        self.calls.after(c as usize)
    }
}

/// Whether the code is for macOS.
pub(crate) fn is_mac(asm: &Asm) -> bool {
    asm.mac.is_some()
}

fn used(asm: &mut Asm) -> &mut Mac {
    asm.mac.as_mut().expect("a program for macOS")
}

fn request(asm: &mut Asm, c: Call) {
    let l = used(asm).call(c);
    asm.call(l);
}

const SYSCALL: [u8; 2] = [0x0F, 0x05];

/// The system call whose number, which `rax` has, is `number`.
///
/// # Panics
///
/// On macOS for one that the runtime has no use for there.
pub(crate) fn kernel(asm: &mut Asm, number: i64) {
    if asm.windows.is_some() {
        return x86win::kernel(asm, number);
    }
    if asm.bsd.is_some() {
        return x86bsd::kernel(asm, number);
    }
    if !is_mac(asm) {
        return asm.bytes(&SYSCALL);
    }
    let c = match number {
        1 => Call::Write,
        7 => Call::Poll,
        9 => Call::Map,
        10 => Call::Protect,
        16 => Call::IsTerminal,
        97 => Call::StackLimit,
        231 => Call::Exit,
        318 => Call::Random,
        n => panic!("system call {n} has no counterpart on macOS"),
    };
    request(asm, c);
}

/// `futex`, which waits or wakes: `rdi` = the word, `edx` = its value or how many threads, and `r10` = where the time
/// limit is, or 0.
pub(crate) fn futex(asm: &mut Asm, wait: bool) {
    request(asm, if wait { Call::Wait } else { Call::Wake });
}

/// `test r, r`
fn test(asm: &mut Asm, r: u8) {
    enc(asm, true, false, &[0x85], r, Rm::R(r));
}

fn lea(asm: &mut Asm, r: u8, m: Rm) {
    enc(asm, true, false, &[LEA], r, m);
}

fn move_to(asm: &mut Asm, to: u8, from: u8) {
    mov_r_rm(asm, to, Rm::R(from));
}

fn imm(asm: &mut Asm, r: u8, k: i64) {
    mov_r_imm(asm, r, k, false);
}

/// `mov qword m, k`
fn put(asm: &mut Asm, m: Rm, k: i32) {
    enc(asm, true, false, &[0xC7], 0, m);
    asm.bytes(&k.to_le_bytes());
}

/// `movsxd rax, eax`
fn widen(asm: &mut Asm) {
    enc(asm, true, false, &[0x63], RAX, Rm::R(RAX));
}

fn sp(at: i32) -> Rm {
    based(RSP, at)
}

fn state(at: u64) -> Rm {
    Rm::Abs(STATE + at as i32)
}

/// `r` = the word of this thread at `gs:[0x30]`.
pub(crate) fn load_block(asm: &mut impl crate::x86opt::Code, r: u8) {
    asm.put(&[0x65]);
    enc(asm, true, false, &[0x8B], r, Rm::Abs(BLOCK));
}

fn store_block(asm: &mut Asm, r: u8) {
    asm.bytes(&[0x65]);
    enc(asm, true, false, &[0x89], r, Rm::Abs(BLOCK));
}

/// Before the runtime starts, for a program that C may call back: this thread is one of the program.
/// A thread of C has 0 there.
pub(crate) fn mark_thread(asm: &mut Asm) {
    imm(asm, RAX, 1);
    store_block(asm, RAX);
}

/// Goes to `stranger` on a thread that the program did not start.
pub(crate) fn if_stranger(asm: &mut Asm, stranger: Label) {
    load_block(asm, RAX);
    test(asm, RAX);
    asm.jcc(CC_E, stranger);
}

// ---------------------------------------------------------------------------------------
// The start

/// The first instructions of the program, which the loader calls as `main(argc, argv, envp, apple)`.
pub(crate) fn start(asm: &mut Asm, uses: &Uses, settings: Settings) {
    let (calls, error) = (asm.labels(CALLS.len()), asm.label());
    asm.mac = Some(Mac { settings, calls, asked: 0, error, operations: Vec::new(), release: None });
    // The code behind expects a multiple of 16.
    alu_imm(asm, 5, Rm::R(RSP), 8);
    mov_rm_r(asm, state(ARGUMENTS), RSI);
    mov_rm_r(asm, state(ENVIRONMENT), RDX);
    if settings.deletes_itself {
        delete_itself(asm);
    }
    if uses.prints() || [SysOp::Write, SysOp::Sendto].iter().any(|op| uses.has_sys(*op)) {
        // A write to a closed pipe or connection is an error, not the end.
        imm(asm, RAX, 1); // SIG_IGN
        on_signal(asm, SIGPIPE, 0);
    }
}

/// As `a64mac::delete_itself`.
fn delete_itself(asm: &mut Asm) {
    let (next, found, done) = (asm.label(), asm.label(), asm.label());
    mov_r_rm(asm, RDI, based(RCX, 0));
    test(asm, RDI);
    asm.jcc(CC_E, done);
    asm.bind(next);
    enc(asm, false, false, &[0x0F, 0xB6], RAX, based(RDI, 0)); // movzx eax, byte [rdi]
    test(asm, RAX);
    asm.jcc(CC_E, done);
    alu_imm(asm, 7, Rm::R(RAX), b'/'.into());
    asm.jcc(CC_E, found);
    alu_imm(asm, 0, Rm::R(RDI), 1);
    asm.jmp(next);
    asm.bind(found);
    x86c::system(asm, "_unlink");
    asm.bind(done);
}

/// `a64proc::let_go_on_signals`, as a function. The system calls the handler, so it is not one of the translated routines.
fn let_go_on_signals(asm: &mut Asm, release: Label) {
    let handler = asm.label();
    routine(asm, |asm| {
        alu_imm(asm, 5, Rm::R(RSP), 16);
        for signal in a64proc::SIGNALS {
            let other = asm.label();
            imm(asm, RDI, signal);
            imm(asm, RSI, 0);
            move_to(asm, RDX, RSP);
            x86c::system(asm, "_sigaction");
            alu_imm(asm, 7, sp(0), 0);
            asm.jcc(CC_NE, other);
            asm.address(RAX, handler);
            on_signal(asm, signal, 5); // SA_ONSTACK | SA_RESETHAND
            asm.bind(other);
        }
    });
    asm.bind(handler);
    push(asm, RBX);
    mov_r_rm(asm, RBX, Rm::R(RDI));
    asm.call(release);
    move_to(asm, RDI, RBX);
    // It waits until the handler returns.
    x86c::system(asm, "_raise");
    pop(asm, RBX);
    asm.bytes(&[0xC3]);
}

/// Has the system call the function in `rax` on a signal, with these flags. `rax` may be `SIG_DFL` or `SIG_IGN`.
fn on_signal(asm: &mut Asm, signal: i64, flags: i64) {
    // { handler, no signals (32 bits), flags (32 bits) }
    alu_imm(asm, 5, Rm::R(RSP), 16);
    mov_rm_r(asm, sp(0), RAX);
    imm(asm, RAX, flags << 32);
    mov_rm_r(asm, sp(8), RAX);
    imm(asm, RDI, signal);
    move_to(asm, RSI, RSP);
    imm(asm, RDX, 0);
    x86c::system(asm, "_sigaction");
    alu_imm(asm, 0, Rm::R(RSP), 16);
}

/// Signals of this thread are handled on the [`HANDLER_STACK`] bytes at `rax`.
fn signal_stack(asm: &mut Asm) {
    // { start, size, no flags }
    alu_imm(asm, 5, Rm::R(RSP), 32);
    mov_rm_r(asm, sp(0), RAX);
    put(asm, sp(8), HANDLER_STACK as i32);
    put(asm, sp(16), 0);
    move_to(asm, RDI, RSP);
    imm(asm, RSI, 0);
    x86c::system(asm, "_sigaltstack");
    alu_imm(asm, 0, Rm::R(RSP), 32);
}

/// `x86opt::emit_handle_faults`
pub(crate) fn handle_faults(asm: &mut Asm, handler: Label, threads: bool) {
    imm(asm, RAX, HANDLER.into());
    signal_stack(asm);
    // SA_SIGINFO | SA_ONSTACK, and SA_RESETHAND. `SIGBUS` is for a page that is there but may not be touched.
    let flags = 0x41 | i64::from(!threads) << 2;
    for signal in [SIGSEGV, SIGBUS] {
        asm.address(RAX, handler);
        on_signal(asm, signal, flags);
    }
}

/// `x86opt::emit_fault_handler`: `handler(rdi = signal, rsi = siginfo_t *, rdx = ucontext_t *)`. When it returns, the
/// signal comes once more, no longer handled, and ends the program: always as `SIGSEGV`.
pub(crate) fn fault_handler(asm: &mut Asm, handler: Label, uses: &Uses, io: &Labels, threads: Option<&Threads>) {
    let other = asm.label();
    asm.bind(handler);
    // The third one only makes the stack pointer a multiple of 16.
    let saved = [RBX, RBP, R12];
    saved.iter().for_each(|r| push(asm, *r));
    mov_r_rm(asm, RBX, based(RSI, 24)); // si_addr
    mov_r_rm(asm, RDX, based(RDX, 48)); // uc_mcontext
    enc(asm, true, false, &[0x2B], RBX, based(RDX, 72)); // __ss.__rsp
    x86rt::emit_call_flush_alone(asm, uses, io, threads);
    alu_imm(asm, 0, Rm::R(RBX), NEAR_STACK);
    alu_imm(asm, 7, Rm::R(RBX), 2 * NEAR_STACK);
    asm.jcc(CC_A, other);
    emit_complain(asm, b"stack overflow: the recursion is too deep\n");
    asm.bind(other);
    imm(asm, RAX, 0); // SIG_DFL
                      // With the flags of `handle_faults`, for another thread at the same place: `a64rt::Runtime::fault_handler`.
    on_signal(asm, SIGSEGV, 0x41);
    // It waits until the handler returns, unless that is one for `SIGBUS`.
    imm(asm, RDI, SIGSEGV);
    x86c::system(asm, "_raise");
    saved.iter().rev().for_each(|r| pop(asm, *r));
    asm.bytes(&[0xC3]);
}

/// Makes the first `initial` bytes of the memory usable, and fills in what each emitter has about it. It can grow to the
/// memory of the machine, since macOS grants everything and then ends some program.
pub(crate) fn memory_setup(asm: &mut Asm, place: Place, no_memory: Label, initial: i64) {
    let (name, after, fits) = (asm.label(), asm.label(), asm.label());
    let most = used(asm).settings.most_memory.unwrap_or(SPACE).min(SPACE) as i64 & !0xFFFF;
    // sysctlbyname("hw.memsize", where, &8, nothing, 0)
    alu_imm(asm, 5, Rm::R(RSP), 16);
    imm(asm, RAX, 1 << 34); // if it does not say
    mov_rm_r(asm, sp(0), RAX);
    put(asm, sp(8), 8);
    asm.address(RDI, name);
    move_to(asm, RSI, RSP);
    lea(asm, RDX, sp(8));
    imm(asm, RCX, 0);
    imm(asm, R8, 0);
    x86c::system(asm, "_sysctlbyname");
    mov_r_rm(asm, RBX, sp(0));
    alu_imm(asm, 0, Rm::R(RSP), 16);
    asm.jmp(after);
    asm.bind(name);
    asm.bytes(b"hw.memsize\0");
    asm.bind(after);
    alu_imm(asm, 4, Rm::R(RBX), -0x1_0000);
    imm(asm, RAX, most);
    enc(asm, true, false, &[0x3B], RBX, Rm::R(RAX));
    asm.jcc(CC_B, fits);
    move_to(asm, RBX, RAX);
    asm.bind(fits);
    alu_imm(asm, 7, Rm::R(RBX), initial as i32);
    asm.jcc(CC_B, no_memory);
    imm(asm, RDI, HEAP.into());
    imm(asm, RSI, initial);
    imm(asm, RDX, 3); // PROT_READ | PROT_WRITE
    kernel(asm, 10);
    test(asm, RAX);
    asm.jcc(CC_NE, no_memory);
    match place {
        Place::Fixed => {
            mov_rm_r(asm, RESERVED, RBX);
            put(asm, COMMITTED, initial as i32);
            put(asm, SIZE, initial as i32);
            put(asm, SIZE_7, initial as i32 - 7);
        }
        Place::Registers => {
            imm(asm, R15, HEAP.into());
            imm(asm, R12, initial);
            imm(asm, R14, initial);
            imm(asm, R13, initial - 7);
        }
    }
}

/// Makes the pages with these `bytes` at `rsi`, a part of the code, those at `rdi`, too. `rax` is 0 if it worked. They cannot be written to.
pub(crate) fn remap(asm: &mut Asm, bytes: u32) {
    // mach_vm_remap(this process, &to, bytes, 0, fixed and in place of what is there, this process, from, no copy, &now, &most, a copy for a child)
    alu_imm(asm, 5, Rm::R(RSP), 80);
    mov_rm_r(asm, sp(40), RDI);
    mov_rm_r(asm, sp(0), RSI);
    x86c::system(asm, "_mach_task_self");
    enc(asm, false, false, &[0x89], RAX, Rm::R(RDI)); // mov edi, eax
    enc(asm, false, false, &[0x89], RAX, Rm::R(R9));
    put(asm, sp(8), 0);
    lea(asm, RAX, sp(48));
    mov_rm_r(asm, sp(16), RAX);
    lea(asm, RAX, sp(56));
    mov_rm_r(asm, sp(24), RAX);
    put(asm, sp(32), if planted!(Refused) { 99 } else { 1 });
    lea(asm, RSI, sp(40));
    imm(asm, RDX, bytes.into());
    imm(asm, RCX, 0);
    imm(asm, R8, 0x4000);
    x86c::system(asm, "_mach_vm_remap");
    alu_imm(asm, 0, Rm::R(RSP), 80);
}

/// New pages at `rdi`, which may be without any after a [`remap`] that failed. `rdi` and `rsi` stay.
pub(crate) fn renew(asm: &mut Asm, bytes: u32) {
    push(asm, RDI);
    push(asm, RSI);
    imm(asm, RSI, bytes.into());
    imm(asm, RDX, 3); // PROT_READ | PROT_WRITE
    imm(asm, RCX, 0x1012); // MAP_FIXED | MAP_PRIVATE | MAP_ANON
    imm(asm, R8, -1);
    imm(asm, R9, 0);
    x86c::system(asm, "_mmap");
    pop(asm, RSI);
    pop(asm, RDI);
}

/// Nobody can write to the pages at `rdi` any more.
pub(crate) fn protect(asm: &mut Asm, bytes: u32) {
    imm(asm, RSI, bytes.into());
    imm(asm, RDX, 1); // PROT_READ
    x86c::system(asm, "_mprotect");
}

// ---------------------------------------------------------------------------------------
// Operations

/// One operation of the table, its operands checked, turned into pointers, and in the registers of a system call.
pub(crate) fn perform(asm: &mut Asm, row: &Row, threads: bool) {
    if threads {
        // The functions of libSystem take locks.
        probe(asm);
    }
    let l = asm.label();
    used(asm).operations.push((row.op, l));
    asm.jmp(l);
}

/// What lets go of the terminal, at this label: a routine that keeps `rbx`, `rbp` and `r12`-`r15`.
pub(crate) fn release(asm: &mut Asm, at: Label) {
    used(asm).release = Some(at);
}

/// Fails here, before a lock is taken, if the stack is nearly full.
pub(crate) fn probe(asm: &mut Asm) {
    for at in (1..=PROBE / 4096).map(|k| 4096 * k) {
        enc(asm, true, false, &[0x83], 1, based(RSP, -at)); // or qword [rsp - at], 0
        asm.bytes(&[0]);
    }
}

/// Runs a translated routine, with `args` in `x0` and so on, as a function: its result is in `rax`.
fn bridge(asm: &mut Asm, to: Label, args: &[u8], threads: bool) {
    let back = asm.label();
    push(asm, RBP);
    move_to(asm, RBP, RSP);
    alu_imm(asm, 5, Rm::R(RSP), arm::FRAME);
    alu_imm(asm, 4, Rm::R(RSP), -16);
    for (k, r) in (0..).zip(args) {
        mov_rm_r(asm, arm::word(k), *r);
    }
    if threads {
        load_block(asm, RAX);
        mov_rm_r(asm, arm::word(arm::BLOCK), RAX);
    }
    asm.address(RAX, back);
    mov_rm_r(asm, arm::word(LR), RAX);
    asm.jmp(to);
    asm.bind(back);
    mov_r_rm(asm, RAX, arm::word(0));
    move_to(asm, RSP, RBP);
    pop(asm, RBP);
}

// ---------------------------------------------------------------------------------------
// The routines

/// What a system call of Linux leaves as it is, of the registers that a function may change.
const KEPT: [u8; 6] = [RDI, RSI, RDX, R8, R9, R10];

/// A routine of [`CALLS`] around `body`, in which the stack pointer is a multiple of 16.
fn routine(asm: &mut Asm, body: impl FnOnce(&mut Asm)) {
    push(asm, RBP);
    move_to(asm, RBP, RSP);
    KEPT.iter().for_each(|r| push(asm, *r));
    alu_imm(asm, 4, Rm::R(RSP), -16);
    body(asm);
    lea(asm, RSP, based(RBP, -8 * KEPT.len() as i32));
    KEPT.iter().rev().for_each(|r| pop(asm, *r));
    pop(asm, RBP);
    asm.bytes(&[0xC3]);
}

/// Calls a function that returns -1 for an error, as 64 bits or as an `int`.
fn checked(asm: &mut Asm, name: &str, int: bool) {
    let (fine, error) = (asm.label(), used(asm).error);
    x86c::system(asm, name);
    if int {
        widen(asm);
    }
    alu_imm(asm, 7, Rm::R(RAX), -1);
    asm.jcc(CC_NE, fine);
    asm.call(error);
    asm.bind(fine);
}

/// What the code so far asks for. `uses`, `records` and `threads` are those of the program.
pub(crate) fn routines(asm: &mut Asm, uses: &Uses, records: &Records, threads: Option<(&Threads, &Around)>) {
    let mut done = 0;
    // The routines for threads ask for others.
    let sleep = threads.map(|_| (asm.label(), asm.label()));
    while let Some(c) = CALLS.iter().find(|c| used(asm).asked & !done & 1 << **c as u8 != 0) {
        done |= 1 << *c as u8;
        let l = used(asm).calls.after(*c as usize);
        asm.bind(l);
        write_call(asm, *c, sleep, threads);
    }
    let error = used(asm).error;
    asm.bind(error);
    let (unknown, table, say) = (asm.label(), asm.label(), asm.label());
    alu_imm(asm, 5, Rm::R(RSP), 8);
    x86c::system(asm, "___error");
    enc(asm, false, false, &[0x8B], RAX, based(RAX, 0));
    alu_imm(asm, 7, Rm::R(RAX), a64mac::ERRORS.len() as i32);
    asm.jcc(CC_AE, unknown);
    asm.address(RCX, table);
    enc(asm, false, false, &[0x0F, 0xB6], RAX, Rm::M { base: Some(RCX), index: Some((RAX, 0)), disp: 0 });
    asm.bind(say);
    enc(asm, true, false, &[0xF7], 3, Rm::R(RAX)); // neg
    alu_imm(asm, 0, Rm::R(RSP), 8);
    asm.bytes(&[0xC3]);
    asm.bind(unknown);
    imm(asm, RAX, 5); // EIO
    asm.jmp(say);
    asm.bind(table);
    asm.bytes(&a64mac::ERRORS);

    translated(asm, uses, records, threads.map(|t| t.0), sleep);
}

/// The routines for ARM64: the operations, and `wait` and `wake`.
fn translated(asm: &mut Asm, uses: &Uses, records: &Records, threads: Option<&Threads>, sleep: Option<(Label, Label)>) {
    let settings = used(asm).settings;
    let operations = std::mem::take(&mut used(asm).operations);
    let release = used(asm).release;
    if operations.is_empty() && sleep.is_none() && release.is_none() {
        return;
    }
    let mut code = arm::code();
    let way = a64opt::Way {
        os: a64rt::Os::Mac,
        reach: a64::Reach::FULL,
        most_memory: settings.most_memory,
        deletes_itself: settings.deletes_itself,
        library: false,
        // They are of the runtime, and no graph is behind them.
        validate: false,
        counts: None,
        workers: crate::Workers::default(),
        memory: Some((HEAP.into(), SPACE as i64)),
        shuffle: false,
    };
    let mut rt = a64rt::Runtime::new(&mut code, way, uses, false, records);
    for (op, _) in &operations {
        code.bind(rt.labels.sys(*op));
        // As in `a64rt::Runtime::operation`.
        code.put(a64::pair(false, LR, ZR, SP, -16, Step::Before));
        a64mac::operation(&mut rt, &mut code, *op);
        code.put(a64::pair(true, LR, ZR, SP, 16, Step::After));
        code.put(a64::RET);
    }
    if release.is_some() {
        code.bind(rt.labels.release);
        a64proc::emit_release(&mut rt, &mut code);
    }
    a64mac::shared(&mut rt, &mut code);
    if sleep.is_some() {
        a64par::parking(&mut rt, &mut code);
    }
    let first = asm.labels(code.label_count());
    arm::translate(asm, &code, first, &rt.imports.functions, STATE);

    let has_threads = threads.is_some();
    for (op, l) in operations {
        asm.bind(l);
        let n = op.row().args.len();
        if op == SysOp::Hold {
            let signals = asm.label();
            asm.call(signals);
            let after = asm.label();
            asm.jmp(after);
            asm.bind(signals);
            let_go_on_signals(asm, release.expect("a program that may hold a terminal"));
            asm.bind(after);
        }
        // The fourth operand of a system call is in r10.
        bridge(asm, arm::label(first, rt.labels.sys(op)), &[RDI, RSI, RDX, R10, R8, R9][..n], has_threads);
        asm.bytes(&[0xC3]);
    }
    if let Some(l) = release {
        asm.bind(l);
        bridge(asm, arm::label(first, rt.labels.release), &[], has_threads);
        asm.bytes(&[0xC3]);
    }
    if let (Some(t), Some((wait, wake))) = (threads, sleep) {
        let [their_wait, their_wake, lock, unlock] = rt.threads().sleeping().map(|l| arm::label(first, l));
        asm.bind(wait);
        bridge(asm, their_wait, &[RDI, RSI, RDX], true);
        asm.bytes(&[0xC3]);
        asm.bind(wake);
        bridge(asm, their_wake, &[RDI, RSI], true);
        asm.bytes(&[0xC3]);
        // The lock around the files that are made up is one of `x86par.rs`.
        for (here, there) in [(lock, t.lock), (unlock, t.unlock)] {
            asm.bind(here);
            mov_r_rm(asm, RDI, arm::word(0));
            asm.call(there);
            enc(asm, false, false, &[0xFF], 4, arm::word(LR)); // jmp
        }
    }
}

fn write_call(asm: &mut Asm, c: Call, sleep: Option<(Label, Label)>, threads: Option<(&Threads, &Around)>) {
    let block = |at: i64| based(RBX, at as i32);
    match c {
        Call::Write => routine(asm, |asm| {
            // Linux writes less than 2 GiB at once, and macOS nothing if it is more.
            let fits = asm.label();
            imm(asm, RAX, 0x7FFF_F000);
            enc(asm, true, false, &[0x3B], RDX, Rm::R(RAX));
            asm.jcc(CC_B, fits);
            move_to(asm, RDX, RAX);
            asm.bind(fits);
            checked(asm, "_write", false);
        }),
        Call::Poll => routine(asm, |asm| checked(asm, "_poll", true)),
        Call::Exit => {
            alu_imm(asm, 4, Rm::R(RSP), -16);
            x86c::system(asm, "__exit");
        }
        Call::IsTerminal => routine(asm, |asm| {
            // 0 for a terminal
            x86c::system(asm, "_isatty");
            enc(asm, false, false, &[0x83], 6, Rm::R(RAX)); // xor eax, 1
            asm.bytes(&[1]);
        }),
        Call::Map => routine(asm, |asm| {
            imm(asm, RCX, 0x1042); // MAP_PRIVATE | MAP_ANON | MAP_NORESERVE
            imm(asm, R8, -1);
            imm(asm, R9, 0);
            checked(asm, "_mmap", false);
        }),
        Call::Protect => routine(asm, |asm| checked(asm, "_mprotect", true)),
        // Both systems have the same number for the stack, and the same struct.
        Call::StackLimit => routine(asm, |asm| checked(asm, "_getrlimit", true)),
        Call::Random => routine(asm, |asm| {
            let failed = asm.label();
            push(asm, RSI);
            push(asm, RSI);
            checked(asm, "_getentropy", true);
            test(asm, RAX);
            asm.jcc(CC_NE, failed);
            mov_r_rm(asm, RAX, sp(0)); // all of them
            asm.bind(failed);
        }),
        Call::Wait => routine(asm, |asm| {
            let (forever, some) = (asm.label(), asm.label());
            move_to(asm, RSI, RDX);
            imm(asm, RDX, 0);
            test(asm, R10);
            asm.jcc(CC_E, forever);
            // The nanoseconds, where 0 is no limit.
            mov_r_rm(asm, RDX, based(R10, 0));
            imm(asm, RAX, 1_000_000_000);
            enc(asm, true, false, &[0x0F, 0xAF], RDX, Rm::R(RAX)); // imul
            enc(asm, true, false, &[0x03], RDX, based(R10, 8));
            asm.jcc(CC_NE, some);
            imm(asm, RDX, 1);
            asm.bind(some);
            asm.bind(forever);
            asm.call(sleep.expect("a program with threads").0);
        }),
        Call::Wake => routine(asm, |asm| {
            move_to(asm, RSI, RDX);
            asm.call(sleep.expect("a program with threads").1);
        }),
        Call::Processors => routine(asm, |asm| {
            imm(asm, RDI, 58); // _SC_NPROCESSORS_ONLN
            x86c::system(asm, "_sysconf");
        }),
        // Of the block at rdi: waits for the thread that used it before, if it is not known to be gone.
        Call::Join => routine(asm, |asm| {
            let gone = asm.label();
            push(asm, RBX);
            push(asm, RBX);
            move_to(asm, RBX, RDI);
            mov_r_rm(asm, RDI, block(THREAD));
            test(asm, RDI);
            asm.jcc(CC_E, gone);
            imm(asm, RSI, 0);
            x86c::system(asm, "_pthread_join");
            put(asm, block(THREAD), 0);
            asm.bind(gone);
            mov_r_rm(asm, RBX, sp(0));
        }),
        Call::Condition => routine(asm, |asm| {
            alu_imm(asm, 0, Rm::R(RDI), CONDITION as i32);
            imm(asm, RSI, 0);
            x86c::system(asm, "_pthread_cond_init");
        }),
        Call::Launch => {
            let (t, x) = threads.expect("a program with threads");
            launch(asm, t, x);
        }
    }
}

// ---------------------------------------------------------------------------------------
// Threads

/// `x86par::emit_start`, once the block of the first thread is in `rax`: its place, and what threads that sleep need.
pub(crate) fn first_block(asm: &mut Asm) {
    use a64par::{BUCKET, BUCKETS, BUCKET_COUNT, HEAD, TAIL};
    let bucket = asm.label();
    store_block(asm, RAX);
    move_to(asm, RDI, RAX);
    request(asm, Call::Condition);
    push(asm, RBX);
    push(asm, R12);
    imm(asm, RBX, i64::from(STATE) + BUCKETS as i64);
    imm(asm, R12, BUCKET_COUNT);
    asm.bind(bucket);
    lea(asm, RAX, based(RBX, HEAD as i32));
    mov_rm_r(asm, based(RBX, TAIL as i32), RAX);
    move_to(asm, RDI, RBX);
    imm(asm, RSI, 0);
    x86c::system(asm, "_pthread_mutex_init");
    alu_imm(asm, 0, Rm::R(RBX), BUCKET as i32);
    alu_imm(asm, 5, Rm::R(R12), 1);
    asm.jcc(CC_NE, bucket);
    pop(asm, R12);
    pop(asm, RBX);
}

/// Waits for the thread that used the block at `rdi` before.
pub(crate) fn join(asm: &mut Asm) {
    request(asm, Call::Join);
}

/// The block at `rdi` is new; `[rdi + STACK]` is where its stack starts, and how large it is.
pub(crate) fn new_block(asm: &mut Asm, start: u8, size: u8) {
    mov_rm_r(asm, based(RDI, STACK as i32), start);
    mov_rm_r(asm, based(RDI, STACK as i32 + 8), size);
    request(asm, Call::Condition);
}

/// `rax` = the processors that the system has.
pub(crate) fn processors(asm: &mut Asm) {
    request(asm, Call::Processors);
}

/// `x86par`'s `launch`: starts a thread on the block at `rdi` for the record at `rsi`, or for the pool. `rax` is not
/// negative if that worked.
pub(crate) fn launch_thread(asm: &mut Asm) {
    mov_rm_r(asm, based(RDI, TASK as i32), RSI);
    // The address of the memory does not change, and `x86.rs` has how far it can grow in rbx.
    mov_rm_r(asm, based(RDI, TASK as i32 + 8), RBX);
    request(asm, Call::Launch);
}

fn launch(asm: &mut Asm, t: &Threads, x: &Around) {
    const ATTRIBUTES: i32 = 64; // pthread_attr_t
    let child = asm.label();
    routine(asm, |asm| {
        push(asm, RBX);
        push(asm, RBX);
        move_to(asm, RBX, RDI);
        alu_imm(asm, 5, Rm::R(RSP), ATTRIBUTES + 16);
        move_to(asm, RDI, RSP);
        x86c::system(asm, "_pthread_attr_init");
        move_to(asm, RDI, RSP);
        mov_r_rm(asm, RSI, based(RBX, STACK as i32));
        mov_r_rm(asm, RDX, based(RBX, STACK as i32 + 8));
        x86c::system(asm, "_pthread_attr_setstack");
        lea(asm, RDI, sp(ATTRIBUTES));
        move_to(asm, RSI, RSP);
        asm.address(RDX, child);
        move_to(asm, RCX, RBX);
        x86c::system(asm, "_pthread_create");
        // The number of an error, and not -1.
        enc(asm, false, false, &[0xF7], 3, Rm::R(RAX)); // neg eax
        widen(asm);
        mov_r_rm(asm, RBX, sp(ATTRIBUTES + 16));
    });

    // The new thread: void *child(void *block)
    asm.bind(child);
    let saved = [RBX, RBP, R12, R13, R14, R15];
    saved.iter().for_each(|r| push(asm, *r));
    alu_imm(asm, 5, Rm::R(RSP), 8);
    x86c::usual_mode(asm);
    store_block(asm, RDI);
    move_to(asm, RBX, RDI);
    x86c::system(asm, "_pthread_self");
    mov_rm_r(asm, based(RBX, THREAD as i32), RAX);
    lea(asm, RAX, based(RBX, x86par::HANDLER));
    signal_stack(asm);
    mov_r_rm(asm, R9, based(RBX, TASK as i32));
    mov_r_rm(asm, RBX, based(RBX, TASK as i32 + 8));
    imm(asm, R15, HEAP.into());
    x86par::emit_child(asm, t, x, |asm| {
        alu_imm(asm, 0, Rm::R(RSP), 8);
        saved.iter().rev().for_each(|r| pop(asm, *r));
        imm(asm, RAX, 0);
        asm.bytes(&[0xC3]);
    });
}
