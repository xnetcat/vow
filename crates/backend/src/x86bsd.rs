//! FreeBSD on x86-64, for both emitters.
//!
//! The code that `x86opt.rs` and `x86.rs` make for a program is the same as on Linux, and so is most of the runtime (`x86rt.rs`, `x86par.rs`), which talks to
//! the system with `syscall`. FreeBSD keeps its system calls as they are, so a program calls them directly, without its C library. But they have other numbers,
//! structs, flags and errors, an error is told by the carry, and more registers change. So where Linux has a `syscall`, the code calls a routine here
//! ([`kernel`]) with the operands in the registers of the system call. It keeps all registers but `rax`, `rcx`, `r11` and those for floats, and an error is
//! minus the number that Linux has for it. What these routines do is in `x86bsd/system.rt`, a text in the small language of `x86win/lang.rs`, which translates
//! as much of it as the program needs.
//!
//! `docs/internals/freebsd.md` says which releases this is for and what is different there.
//!
//! # Addresses
//!
//! As on Linux: the code from 0x40_0000 on, the memory at [`HEAP`], and right below it what the runtime writes. The state of `system.rt` begins at [`STATE`].
//!
//! # The start
//!
//! FreeBSD gives the address of the arguments in `rdi`. Linux, which takes the file for one of its own, has 0 there: then the program says what it is for.

use crate::check::Uses;
use crate::ra::{R10, R12, R13, R14, R15, R8, R9, RAX, RBP, RBX, RCX, RDI, RDX, RSI, RSP};
use crate::stack;
use crate::x86::{Asm, Label};
use crate::x86opt::{self, alu_imm, based, enc, mov_r_imm, mov_r_rm, mov_rm_r, Rm, COMMITTED, HEAP, LEA, RESERVED, SIZE, SIZE_7};
use crate::x86par::{self, Around, Threads};
use crate::x86rt::{self, pop, push, Labels, Place};
use crate::x86win::lang::{self, Frames, Module};
use crate::Options;
use std::collections::{BTreeMap, BTreeSet};
use vow_ir::{Row, SysOp};

mod elf;
#[cfg(test)]
mod tests;

pub(crate) use elf::{executable, ORIGIN};

/// What the functions of this system are.
fn text() -> &'static str {
    include_str!("x86bsd/system.rt")
}

/// Where the state of `system.rt` begins. Behind it are the output that is held back and the page of `state.rs`.
const STATE: i32 = HEAP - 0x4_0000;
/// Where that has to end at the latest.
const STATE_END: i32 = HEAP - 0x1000 - x86rt::BUFFER;

/// What [`probe`] makes sure of: more than a routine takes that is called with a lock. It is less than a page of the space below a stack.
const PROBE: i32 = 4096;

const CC_E: u8 = 0x4;
const CC_NE: u8 = 0x5;

/// The numbers Linux has for the errors of FreeBSD, by their numbers there. 0 is no error, and what has no counterpart is `EIO` (5) or the nearest one.
const ERRORS: [u8; 98] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 35, 12, 13, 14, 15, // EDEADLK
    16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, //
    32, 33, 34, 11, 115, 114, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, // EAGAIN .. EAFNOSUPPORT
    98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 40, 36, // EADDRINUSE .. ENAMETOOLONG
    112, 113, 39, 11, 87, 122, 116, 66, 5, 5, 5, 5, 5, 37, 38, 22, // EHOSTDOWN .. EFTYPE
    13, 13, 43, 42, 75, 125, 84, 61, 5, 74, 72, 67, 71, 1, 1, 131, // EAUTH .. ENOTRECOVERABLE
    130, 5, // EOWNERDEAD, EINTEGRITY
];

/// What `system.rt` calls by its name and that is written here: tables, each a byte for a number, and [`LET_GO`].
pub(crate) const OWN: [&str; 4] = ["errors", "linux_signals", "own_signals", LET_GO];

/// The handler of a signal that gives the terminal back: the system has the signal in `rdi`, where a function of `system.rt` does not look for it.
const LET_GO: &str = "on_end";

fn table(name: &str) -> Option<&'static [u8]> {
    // The signals have the numbers of macOS.
    [&ERRORS[..], &crate::a64mac::LINUX_SIGNALS, &crate::a64mac::MAC_SIGNALS].into_iter().zip(OWN).find(|t| t.1 == name).map(|t| t.0)
}

/// How a program is made for FreeBSD.
#[derive(Clone, Copy)]
pub(crate) struct Settings {
    most_memory: Option<u64>,
}

impl Settings {
    pub(crate) fn new(options: &Options) -> Settings {
        Settings { most_memory: options.most_memory }
    }
}

/// What a program for FreeBSD has besides.
pub(crate) struct Bsd {
    settings: Settings,
    /// `system.rt`; taken out while it is translated.
    module: Option<Module>,
    /// Its functions and [`OWN`], and the label of the first; the others follow.
    names: Vec<String>,
    first: Label,
    asked: BTreeSet<usize>,
    /// A routine for each of these with the operands as [`bridge`] says.
    bridges: Vec<(String, Label)>,
    frames: Frames,
}

fn used(asm: &mut Asm) -> &mut Bsd {
    asm.bsd.as_mut().expect("a program for FreeBSD")
}

pub(crate) fn frames(asm: &mut Asm) -> &mut Frames {
    &mut used(asm).frames
}

/// The function `name` of `system.rt` or the table of [`OWN`].
pub(crate) fn routine(asm: &mut Asm, name: &str) -> Label {
    let w = used(asm);
    let k = w.names.iter().position(|n| n == name).unwrap_or_else(|| panic!("system.rt has no function {name}"));
    w.asked.insert(k);
    w.first.after(k)
}

/// `r` = the address of a byte of the state of `system.rt`.
pub(crate) fn state_at(asm: &mut Asm, r: u8, at: u64) {
    mov_r_imm(asm, r, i64::from(STATE) + at as i64, false);
}

/// `syscall`. Everything else goes through [`Asm::bytes`], which refuses one.
pub(crate) fn enter_kernel(asm: &mut Asm) {
    asm.code.extend(x86rt::SYSCALL);
}

fn test(asm: &mut Asm, r: u8) {
    enc(asm, true, false, &[0x85], r, Rm::R(r));
}

// ---------------------------------------------------------------------------------------
// The start

/// The first instructions of the program.
pub(crate) fn start(asm: &mut Asm, uses: &Uses, settings: Settings) {
    let has = lang::Has {
        arm64: false,
        sockets: uses.has_sys(SysOp::Socket),
        locks: uses.has_sys(SysOp::Lock),
        terminal: uses.holds(),
        terminals: uses.has_sys(SysOp::Pty),
        library: false,
    };
    let module = Module::read(text(), has);
    let names: Vec<String> = module.names().into_iter().chain(OWN.map(String::from)).collect();
    let first = asm.labels(names.len());
    asm.bsd =
        Some(Bsd { settings, module: Some(module), names, first, asked: BTreeSet::new(), bridges: Vec::new(), frames: Frames::new() });

    let (here, message) = (asm.label(), asm.label());
    test(asm, RDI);
    asm.jcc(CC_NE, here);
    // Linux. write(2, message, its length), exit_group(126)
    let text = b"this program is for FreeBSD\n";
    mov_r_imm(asm, RDI, 2, false);
    asm.address(RSI, message);
    mov_r_imm(asm, RDX, text.len() as i64, false);
    mov_r_imm(asm, RAX, 1, false);
    enter_kernel(asm);
    mov_r_imm(asm, RDI, 126, false);
    mov_r_imm(asm, RAX, 231, false);
    enter_kernel(asm);
    asm.bind(message);
    asm.bytes(text);
    asm.bind(here);
    // The code behind expects a multiple of 16, as Linux gives.
    alu_imm(asm, 4, Rm::R(RSP), -16);
    request(asm, "start");
}

/// Nobody can write to the `rsi` bytes at `rdi` from here on.
pub(crate) fn protect(asm: &mut Asm) {
    mov_r_imm(asm, RDX, 1, false); // PROT_READ
    request(asm, "protect");
}

/// `x86opt::emit_handle_faults`
pub(crate) fn handle_faults(asm: &mut Asm, handler: Label, threads: bool) {
    asm.address(RDI, handler);
    mov_r_imm(asm, RSI, threads.into(), false);
    request(asm, "faults");
}

/// `x86opt::emit_fault_handler`: `handler(rdi = signal, rsi = siginfo_t *, rdx = ucontext_t *)`. When it returns, the signal comes once more, no longer handled, and ends
/// the program.
pub(crate) fn fault_handler(asm: &mut Asm, handler: Label, uses: &Uses, io: &Labels, threads: Option<&Threads>) {
    let other = asm.label();
    asm.bind(handler);
    // The interrupted registers come back from the ucontext_t, so any may be used here.
    mov_r_rm(asm, RBX, Rm::R(RSI));
    mov_r_rm(asm, RBP, Rm::R(RDX));
    x86rt::emit_call_flush_alone(asm, uses, io, threads);
    mov_r_rm(asm, RDI, Rm::R(RBX));
    mov_r_rm(asm, RSI, Rm::R(RBP));
    request(asm, "near_stack");
    test(asm, RAX);
    asm.jcc(CC_E, other);
    x86opt::emit_complain(asm, b"stack overflow: the recursion is too deep\n");
    asm.bind(other);
    request(asm, "end_of_fault");
    // To the code of the system that ends a handler.
    asm.bytes(&[0xC3]);
}

/// Makes the first `initial` bytes of the memory usable, and fills in what each emitter has about it.
pub(crate) fn memory_setup(asm: &mut Asm, place: Place, no_memory: Label, initial: i64) {
    let most = used(asm).settings.most_memory.unwrap_or(crate::x86::RESERVE).min(crate::x86::RESERVE) as i64 & !0xFFFF;
    mov_r_imm(asm, RDI, most, false);
    mov_r_imm(asm, RSI, initial, false);
    request(asm, "memory");
    test(asm, RAX);
    asm.jcc(CC_E, no_memory);
    mov_r_rm(asm, RBX, Rm::R(RAX));
    match place {
        Place::Fixed => {
            mov_rm_r(asm, RESERVED, RBX);
            for (to, v) in [(COMMITTED, initial), (SIZE, initial), (SIZE_7, initial - 7)] {
                enc(asm, true, false, &[0xC7], 0, to);
                asm.bytes(&(v as i32).to_le_bytes());
            }
        }
        Place::Registers => {
            mov_r_imm(asm, R15, HEAP.into(), false);
            mov_r_imm(asm, R12, initial, false);
            mov_r_imm(asm, R14, initial, false);
            mov_r_imm(asm, R13, initial - 7, false);
        }
    }
}

// ---------------------------------------------------------------------------------------
// Where Linux has a system call

/// Calls the function `name` of `system.rt` with the operands of a system call.
pub(crate) fn request(asm: &mut Asm, name: &str) {
    let known = used(asm).bridges.iter().find(|(n, _)| n == name).map(|(_, l)| *l);
    let l = known.unwrap_or_else(|| {
        let l = asm.label();
        used(asm).bridges.push((name.into(), l));
        l
    });
    asm.call(l);
}

/// The system call with this number of Linux.
///
/// # Panics
///
/// For one that the runtime has no use for on FreeBSD.
pub(crate) fn kernel(asm: &mut Asm, number: i64) {
    let name = match number {
        1 => "say",
        7 => "pause",
        9 => "map",
        10 => "protect",
        16 => "terminal",
        97 => "stack_limit",
        231 => "quit",
        318 => "sys_getrandom",
        n => panic!("system call {n} has no counterpart on FreeBSD"),
    };
    request(asm, name);
}

/// `futex`, which waits or wakes: `rdi` = the word, `edx` = its value or how many threads, and `r10` = where the time limit is, or 0.
pub(crate) fn futex(asm: &mut Asm, wait: bool) {
    request(asm, if wait { "park" } else { "wake" });
}

/// One operation of the table, its operands checked, turned into pointers, and in the registers of a system call.
pub(crate) fn perform(asm: &mut Asm, row: &Row) {
    // The name in the table is that of the system call, which is another one here and there.
    request(asm, &format!("sys_{:?}", row.op).to_lowercase());
    asm.bytes(&[0xC3]);
}

/// Makes the terminal what it was, at the end of a program.
pub(crate) fn release(asm: &mut Asm) {
    request(asm, "sys_release");
    asm.bytes(&[0xC3]);
}

/// Fails here, before a lock is taken, if the stack is nearly full.
pub(crate) fn probe(asm: &mut Asm) {
    enc(asm, true, false, &[0x83], 1, based(RSP, -PROBE)); // or qword [rsp - PROBE], 0
    asm.bytes(&[0]);
}

/// From the registers of a system call (`rdi`, `rsi`, `rdx`, `r10`, `r8`, `r9`) to those of a function of `system.rt` (`rcx`, `rdx`, `r8`, `r9` and the stack), and all of them stay.
fn bridge(asm: &mut Asm, to: Label) {
    const KEPT: [u8; 6] = [RDI, RSI, RDX, R8, R9, R10];
    push(asm, RBP);
    mov_r_rm(asm, RBP, Rm::R(RSP));
    KEPT.iter().for_each(|r| push(asm, *r));
    alu_imm(asm, 4, Rm::R(RSP), -16);
    alu_imm(asm, 5, Rm::R(RSP), 48);
    mov_rm_r(asm, based(RSP, 32), R8);
    mov_rm_r(asm, based(RSP, 40), R9);
    mov_r_rm(asm, R8, Rm::R(RDX));
    mov_r_rm(asm, R9, Rm::R(R10));
    mov_r_rm(asm, RDX, Rm::R(RSI));
    mov_r_rm(asm, RCX, Rm::R(RDI));
    asm.call(to);
    enc(asm, true, false, &[LEA], RSP, based(RBP, -8 * KEPT.len() as i32));
    KEPT.iter().rev().for_each(|r| pop(asm, *r));
    pop(asm, RBP);
    asm.bytes(&[0xC3]);
}

/// What `bridge` pushes with the return address, and what it has for the function that it calls.
const BRIDGE: u64 = 8 * 8 + 16 + 48;

// ---------------------------------------------------------------------------------------
// Threads

/// `x86par::emit_start`, once the block of the first thread is in `rax`.
pub(crate) fn first_block(asm: &mut Asm) {
    mov_r_rm(asm, RDI, Rm::R(RAX));
    request(asm, "first_block");
}

/// `rax` = the processors that the system has for the program.
pub(crate) fn processors(asm: &mut Asm) {
    request(asm, "processors");
}

/// `x86par`'s `launch`: starts a thread on the block at `rdi` for the record at `rsi`, or for the pool. `rax` is not negative if that worked.
pub(crate) fn launch_thread(asm: &mut Asm, t: &Threads, x: &Around) {
    const TASK: i32 = crate::a64par::TASK as i32;
    let (child, after) = (asm.label(), asm.label());
    mov_rm_r(asm, based(RDI, TASK), RSI);
    // `x86.rs` has how far the memory can grow in rbx.
    mov_rm_r(asm, based(RDI, TASK + 8), RBX);
    asm.address(RSI, child);
    enc(asm, true, false, &[LEA], RDX, based(RDI, x86par::TID));
    request(asm, "launch");
    asm.jmp(after);

    // The new thread, with its block in rdi, where its stack begins.
    asm.bind(child);
    mov_r_rm(asm, RSP, Rm::R(RDI));
    if x.handler {
        mov_r_rm(asm, RBX, Rm::R(RDI));
        enc(asm, true, false, &[LEA], RDI, based(RBX, x86par::HANDLER));
        request(asm, "signal_stack");
        mov_r_rm(asm, RDI, Rm::R(RBX));
    }
    mov_r_rm(asm, R9, based(RDI, TASK));
    mov_r_rm(asm, RBX, based(RDI, TASK + 8));
    mov_r_imm(asm, R15, HEAP.into(), false);
    x86par::emit_child(asm, t, x, |asm| {
        // The system writes 1 there once nothing uses the stack any more.
        x86par::load_block(asm, false, RDI, x86par::SELF);
        alu_imm(asm, 0, Rm::R(RDI), x86par::TID);
        mov_r_imm(asm, RAX, 431, false); // thr_exit
        enter_kernel(asm);
    });
    asm.bind(after);
}

// ---------------------------------------------------------------------------------------
// The end

/// Everything that the code so far asks for.
pub(crate) fn routines(asm: &mut Asm) {
    let (mut done, mut bridged) = (BTreeSet::new(), 0);
    loop {
        if let Some((name, l)) = used(asm).bridges.get(bridged).cloned() {
            bridged += 1;
            asm.bind(l);
            let to = routine(asm, &name);
            bridge(asm, to);
            continue;
        }
        let w = used(asm);
        let Some(k) = w.asked.difference(&done).next().copied() else { break };
        done.insert(k);
        let (l, name) = (w.first.after(k), w.names[k].clone());
        asm.bind(l);
        if let Some(bytes) = table(&name) {
            asm.code.extend(bytes);
            continue;
        }
        if name == LET_GO {
            request(asm, "let_go");
            asm.bytes(&[0xC3]);
            continue;
        }
        let module = used(asm).module.take().expect("one at a time");
        module.translate(asm, &name);
        used(asm).module = Some(module);
    }
}

/// What the runtime takes below a function of the program that calls it, once [`routines`] has made it.
pub(crate) fn needs(asm: &Asm) -> u64 {
    let w = asm.bsd.as_ref().expect("a program for FreeBSD");
    let mut known = BTreeMap::new();
    let own = w.bridges.iter().map(|(name, _)| BRIDGE + lang::deepest(&w.frames, name, &mut known)).max().unwrap_or(0);
    stack::PUSHED + own.max(PROBE as u64)
}

/// What the runtime writes: its address and size.
pub(crate) fn segment(asm: &Asm) -> (u64, u64) {
    let size = asm.bsd.as_ref().and_then(|w| w.module.as_ref()).expect("nothing is translated any more").state_size;
    assert!(size <= (STATE_END - STATE) as u64, "the state of system.rt is too large: {size}");
    (STATE as u64, (HEAP - STATE) as u64)
}
