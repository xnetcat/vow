//! Windows on x86-64, for both emitters.
//!
//! The code that `x86opt.rs` and `x86.rs` make for a program is the same as on Linux but for how it reaches the memory, and so
//! is most of the runtime (`x86rt.rs`, `x86par.rs`), which talks to the system with `syscall`. Windows has no
//! system calls that stay the same: its interface are the functions of its libraries. So where Linux has a
//! `syscall`, the code calls a routine here ([`kernel`]) with the operands in the registers of the system
//! call. It keeps all registers but `rax`, `rcx`, `r11` and those for floats, and an error is minus the number that
//! Linux has for it. What these routines do is in `x86win/system.rt`, a text in a small language that
//! `x86win/lang.rs` translates into every program, as far as the program needs it.
//!
//! # Addresses
//!
//! Nothing has a fixed address. Windows has a page of its own at 2 GiB, so the memory cannot start below that and
//! grow, and it uses `gs` itself and does not keep `fs`. So `r15` holds the address of the memory
//! ([`Reach::R15`](crate::x86opt::Reach)) from the start of the program to its end, the state of the runtime is right
//! below the memory, and the code and what it calls may be loaded anywhere: a program has address space layout
//! randomisation over the whole range (`pe.rs` has the file).
//!
//! # The stack
//!
//! A page of the stack is there once the one above it was touched, so every frame of more than half a page is
//! touched in steps (`x86c::touches`). Windows says where a function has its return address with tables
//! ([`Unwind`]), which debuggers and profilers read. The routines of `x86rt.rs` and `x86par.rs`, which are no functions of the
//! program, have none.
//!
//! # Threads
//!
//! They are made with `CreateThread`, and Windows makes their stacks. The address of a thread's block is in one of the 64
//! slots that the thread environment block has for that; `r15` leads to where that slot is.

use crate::cabi::Imports;
use crate::check::Uses;
use crate::library::Library;
use crate::ra::{R10, R12, R13, R14, R15, R8, R9, RAX, RBP, RBX, RCX, RDI, RDX, RSI, RSP};
use crate::stack::{self, StackUse};
use crate::x86::{Asm, Label};
use crate::x86c;
use crate::x86opt::{alu_imm, based, enc, mov_r_imm, mov_r_rm, mov_rm_r, Code, Rm, Stack, COMMITTED, LEA, RESERVED, SIZE, SIZE_7};
use crate::x86par::{self, Around, Threads};
use crate::x86rt::{self, pop, push, Labels, Place};
use crate::{BackendError, Options};
use std::collections::{BTreeMap, BTreeSet};
use vow_ir::{Row, SysOp};

mod coff;
#[cfg(test)]
mod eval;
mod foreign;
mod lang;
mod library;
#[cfg(test)]
mod locked;
mod pe;
#[cfg(test)]
mod started;

pub use coff::import_library;
pub(crate) use foreign::{call_pointer, called_by_c, exit_of_c, functions_of_c, is_made, load_memory, name_of_c, this_thread};
pub(crate) use library::{end_of_setup, setup};

/// What the functions of this system are, in the language of [`lang`].
fn text() -> &'static str {
    include_str!("x86win/system.rt")
}

/// Where the code is, as far as the emitters need an address: it starts a section.
pub(crate) const ORIGIN: u64 = pe::BASE + pe::TEXT as u64;
/// Where the runtime has how far from `gs` the address of the thread's block is.
const SLOT: Rm = Rm::Abs(crate::state::x86::SLOT);
/// Where a new thread finds its record, and what `x86.rs` has in `rbx`.
const TASK: i32 = crate::a64par::TASK as i32;
/// What [`probe`] makes sure of: more than a routine needs that is called with a lock.
const PROBE: i32 = 32 << 10;
/// More than the functions of Windows take that `system.rt` calls: `tests/stack.rs` measures some.
const SYSTEM: u64 = 64 << 10;
/// What a stack has besides the room for the program: what Windows keeps free for the time after an overflow (`keep_stack` in `system.rt`), the
/// pages at the end that nobody can use, and what is there before the program starts.
const BESIDE: u64 = 128 << 10;
/// Windows reserves addresses in steps of so many bytes.
const STEP: u64 = 64 << 10;

/// How a program is made for Windows.
#[derive(Clone, Copy)]
pub(crate) struct Settings {
    most_memory: Option<u64>,
}

impl Settings {
    pub(crate) fn new(options: &Options) -> Settings {
        Settings { most_memory: options.most_memory }
    }
}

/// What an instruction of a prologue does to the stack.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Step {
    /// `push`
    Push(u8),
    /// `sub rsp, bytes`
    Lower(i32),
    /// `mov rbp, rsp`: from here on `rbp` says where the frame is.
    Frame,
    /// `movups [rsp + at], xmm`: where the frame keeps a float register of the caller.
    Float(u8, i32),
}

/// A piece of the code that has a frame: from where to where, and what its prologue did. The numbers are where in the piece each
/// step is done, or 0 if that was before it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Unwind {
    pub(crate) start: usize,
    pub(crate) end: usize,
    pub(crate) steps: Vec<(u8, Step)>,
    /// Whether an exception that gets here ends the program (`uncaught` in `system.rt`).
    pub(crate) guard: bool,
}

/// What a program for Windows has besides.
pub(crate) struct Windows {
    /// `system.rt`; taken out while it is translated.
    module: Option<lang::Module>,
    /// Its functions and [`OWN`], and the label of the first; the others follow.
    names: Vec<String>,
    first: Label,
    asked: BTreeSet<usize>,
    /// Those that Windows calls through a pointer.
    called: BTreeSet<usize>,
    /// A routine for each of these with the operands as [`bridge`] says.
    bridges: Vec<(String, Label)>,
    imports: Imports,
    unwind: Vec<Unwind>,
    /// The bytes that each function of `system.rt` takes on the stack, with the return address, and which others it calls.
    frames: BTreeMap<String, (u64, BTreeSet<String>)>,
    /// What C may call through a pointer.
    entries: Vec<Label>,
    /// The bytes that the memory may have, and that it has at the start.
    memory: (i64, i64),
    /// In a library: where the code begins that sets it up.
    set_up: Option<usize>,
    /// A `ret`, for the time before Windows has something to check a pointer with.
    unchecked: Label,
}

/// The functions that `system.rt` calls and that are written here.
const OWN: [&str; 3] = ["flush_held", "child", library::SET_UP];

fn used(asm: &mut Asm) -> &mut Windows {
    asm.windows.as_mut().expect("a program for Windows")
}

/// The function `name` of `system.rt` or of [`OWN`].
fn routine(asm: &mut Asm, name: &str) -> Label {
    let w = used(asm);
    let k = w.names.iter().position(|n| n == name).unwrap_or_else(|| panic!("system.rt has no function {name}"));
    w.asked.insert(k);
    w.first.after(k)
}

/// The same for one whose address Windows gets.
fn called_by_windows(asm: &mut Asm, name: &str) -> Label {
    let l = routine(asm, name);
    let w = used(asm);
    let k = w.names.iter().position(|n| n == name).expect("found above");
    w.called.insert(k);
    l
}

// ---------------------------------------------------------------------------------------
// References to data. `Asm::data_refs` has the place of each and what it is to: 8 times the number of an imported function,
// or, from [`pe::STATE`] on, a byte of the state of `system.rt`, or the pointer that checks pointers.

/// `[rip + data]` as the operand of an instruction with this `opcode`.
fn data(asm: &mut Asm, opcode: &[u8], r: u8, to: u64) {
    asm.bytes(opcode);
    asm.bytes(&[(r & 7) << 3 | 5]);
    asm.data_refs.push((asm.code.len(), to));
    asm.bytes(&[0; 4]);
}

/// `r` = the address of a byte of the state of `system.rt`.
fn state_at(asm: &mut Asm, r: u8, at: u64) {
    data(asm, &[0x48 | (r >> 3) << 2, LEA], r, pe::STATE + at);
}

/// `call` of a function of Windows.
fn call_windows(asm: &mut Asm, library: &str, name: &str) {
    let k = used(asm).imports.pointer(library, name) as u64;
    data(asm, &[0xFF], 2, 8 * k);
}

/// Has Windows end the program if the address in `rcx` is not one of a function that may be called.
fn check_target(asm: &mut Asm) {
    data(asm, &[0xFF], 2, pe::CHECK);
}

/// `r` = one of the numbers that `system.rt` keeps for the code here.
fn load_state(asm: &mut Asm, r: u8, name: &str) {
    let at = used(asm).module.as_ref().expect("not translated yet").state(name);
    data(asm, &[0x48 | (r >> 3) << 2, 0x8B], r, pe::STATE + at);
}

// ---------------------------------------------------------------------------------------
// The start

/// The first instructions of the program; those of a `library` are in `library.rs`. `initial`: the bytes of the memory at the start.
pub(crate) fn start(asm: &mut Asm, uses: &Uses, settings: Settings, initial: i64, library: bool) {
    let has = lang::Has {
        sockets: uses.has_sys(SysOp::Socket) || uses.has_sys(SysOp::Pipe),
        locks: uses.has_sys(SysOp::Lock),
        terminal: uses.holds(),
        terminals: uses.has_sys(SysOp::Pty),
        library,
    };
    let module = lang::Module::read(text(), has);
    let names: Vec<String> = module.names().into_iter().chain(OWN.map(String::from)).collect();
    let (first, unchecked) = (asm.labels(names.len()), asm.label());
    let most = settings.most_memory.unwrap_or(crate::x86::RESERVE).min(crate::x86::RESERVE) as i64 & !0xFFFF;
    let (room, least) = if uses.memory { (most, initial) } else { (0, 0) };
    asm.windows = Some(Windows {
        module: Some(module),
        names,
        first,
        asked: BTreeSet::new(),
        called: BTreeSet::new(),
        bridges: Vec::new(),
        imports: Imports { libraries: Vec::new(), functions: Vec::new() },
        unwind: Vec::new(),
        frames: BTreeMap::new(),
        entries: Vec::new(),
        memory: (room, least),
        set_up: None,
        unchecked,
    });
    if library {
        return;
    }
    push(asm, RBP);
    mov_r_rm(asm, RBP, Rm::R(RSP));
    alu_imm(asm, 5, Rm::R(RSP), 32);
    mov_r_imm(asm, RCX, room, false);
    mov_r_imm(asm, RDX, least, false);
    let l = routine(asm, "start");
    asm.call(l);
    mov_r_rm(asm, R15, Rm::R(RAX));
}

/// Behind the code that calls `main`.
pub(crate) fn end_of_start(asm: &mut Asm) {
    if asm.windows.is_some() && !x86c::is_library(asm) {
        framed(asm, 0);
    }
}

/// The code from `start` on is a function that begins with `push rbp` and `mov rbp, rsp`.
pub(crate) fn framed(asm: &mut Asm, start: usize) {
    framed_with(asm, start, false);
}

/// The same for one that calls C, whose exceptions go no further.
pub(crate) fn framed_for_c(asm: &mut Asm, start: usize) {
    if asm.windows.is_some() {
        called_by_windows(asm, "uncaught");
        framed_with(asm, start, true);
    }
}

/// The same with other `steps`, for a part of a function. Gives where the next one starts.
pub(crate) fn framed_for_c_as(asm: &mut Asm, start: usize, steps: &[(u8, Step)]) -> usize {
    let end = asm.code.len();
    if asm.windows.is_some() {
        called_by_windows(asm, "uncaught");
        used(asm).unwind.push(Unwind { start, end, steps: steps.to_vec(), guard: true });
    }
    end
}

fn framed_with(asm: &mut Asm, start: usize, guard: bool) {
    let end = asm.code.len();
    if let Some(w) = &mut asm.windows {
        w.unwind.push(Unwind { start, end, steps: vec![(1, Step::Push(RBP)), (4, Step::Frame)], guard });
    }
}

/// The code of a function of `x86opt.rs` up to here, `since` it had the stack as this says.
pub(crate) fn region(asm: &mut Asm, (start, stack): (usize, Stack), steps: &[(u8, Step)]) {
    let end = asm.code.len();
    let Some(w) = &mut asm.windows else { return };
    if stack == Stack::Bare || start == end || steps.is_empty() {
        return;
    }
    let at = |n: u8| if stack == Stack::Prologue { n } else { 0 };
    w.unwind.push(Unwind { start, end, steps: steps.iter().map(|(n, s)| (at(*n), *s)).collect(), guard: false });
}

/// `start` has made the first `initial` bytes of the memory usable. This fills in what each emitter has about it.
pub(crate) fn memory_setup(asm: &mut Asm, place: Place, initial: i64) {
    load_state(asm, RBX, "room");
    match place {
        Place::Fixed => {
            mov_rm_r(asm, RESERVED, RBX);
            for (to, v) in [(COMMITTED, initial), (SIZE, initial), (SIZE_7, initial - 7)] {
                enc(asm, true, false, &[0xC7], 0, to);
                asm.bytes(&(v as i32).to_le_bytes());
            }
        }
        Place::Registers => {
            mov_r_imm(asm, R12, initial, false);
            mov_r_imm(asm, R14, initial, false);
            mov_r_imm(asm, R13, initial - 7, false);
        }
    }
}

// ---------------------------------------------------------------------------------------
// Where Linux has a system call

/// Calls the function `name` of `system.rt` with the operands of a system call.
fn request(asm: &mut Asm, name: &str) {
    let known = used(asm).bridges.iter().find(|(n, _)| n == name).map(|(_, l)| *l);
    let l = known.unwrap_or_else(|| {
        let l = asm.label();
        used(asm).bridges.push((name.into(), l));
        l
    });
    asm.call(l);
}

/// The system call with this number.
///
/// # Panics
///
/// For one that the runtime has no use for on Windows.
pub(crate) fn kernel(asm: &mut Asm, number: i64) {
    let name = match number {
        1 => "say",
        7 => "pause",
        9 => "map",
        10 => "commit",
        16 => "terminal",
        231 => "quit",
        318 => "sys_getrandom",
        n => panic!("system call {n} has no counterpart on Windows"),
    };
    request(asm, name);
}

/// Nobody can write to the `rsi` bytes at `rdi` from here on.
pub(crate) fn protect(asm: &mut Asm) {
    request(asm, "protect");
}

/// `futex`, which waits or wakes: `rdi` = the word, `edx` = its value or how many threads, and `r10` = where the time
/// limit is, or 0.
pub(crate) fn futex(asm: &mut Asm, wait: bool) {
    request(asm, if wait { "park" } else { "wake" });
}

/// One operation of the table, its operands checked, turned into pointers, and in the registers of a system call.
pub(crate) fn perform(asm: &mut Asm, row: &Row) {
    probe(asm);
    // The name in the table is that of the system call, which is another one here and there.
    let name = format!("sys_{:?}", row.op).to_lowercase();
    request(asm, &name);
    asm.bytes(&[0xC3]);
}

/// Makes the terminal what it was, at the end of a program.
pub(crate) fn release(asm: &mut Asm) {
    request(asm, "sys_release");
    asm.bytes(&[0xC3]);
}

/// Fails here, before a lock is taken, if the stack is nearly full.
pub(crate) fn probe(asm: &mut Asm) {
    for at in (1..=PROBE / 4096).map(|k| 4096 * k) {
        enc(asm, true, false, &[0x83], 1, based(RSP, -at)); // or qword [rsp - at], 0
        asm.bytes(&[0]);
    }
}

/// From the registers of a system call (`rdi`, `rsi`, `rdx`, `r10`, `r8`, `r9`) to those of a function on Windows (`rcx`,
/// `rdx`, `r8`, `r9` and the stack), which keeps `rdi` and `rsi`.
fn bridge(asm: &mut Asm, to: Label) {
    const KEPT: [u8; 4] = [RDX, R8, R9, R10];
    let start = asm.code.len();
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
    framed(asm, start);
}

// ---------------------------------------------------------------------------------------
// Threads

/// `r` = the address of the block of this thread.
pub(crate) fn load_block(asm: &mut impl Code, r: u8) {
    mov_r_rm(asm, r, SLOT);
    asm.put(&[0x65, 0x48 | (r >> 3) << 2 | r >> 3, 0x8B]); // mov r, gs:[r]
    match r & 7 {
        4 => asm.put(&[(r & 7) << 3 | 4, 0x24]),
        5 => asm.put(&[1 << 6 | (r & 7) << 3 | 5, 0]),
        low => asm.put(&[low << 3 | low]),
    }
}

/// `x86par::emit_start`, once the block of the first thread is in `rax`.
pub(crate) fn first_block(asm: &mut Asm) {
    mov_r_rm(asm, RDI, Rm::R(RAX));
    request(asm, "first_block");
}

/// `rax` = the processors that the system has for the program.
pub(crate) fn processors(asm: &mut Asm) {
    request(asm, "processors");
}

/// `x86par`'s `launch`: starts a thread on the block at `rdi` for the record at `rsi`, or for the pool. `rax` is not
/// negative if that worked. At `stack` is how much the calls of the thread take, or 0.
pub(crate) fn launch_thread(asm: &mut Asm, stack: Label) {
    mov_rm_r(asm, based(RDI, TASK), RSI);
    // `x86.rs` has how far the memory can grow in rbx.
    mov_rm_r(asm, based(RDI, TASK + 8), RBX);
    asm.address(RSI, stack);
    mov_r_rm(asm, RSI, based(RSI, 0));
    mov_r_imm(asm, RDX, BESIDE as i64, false);
    request(asm, "launch");
}

/// `child(block)`: what a new thread does.
fn child(asm: &mut Asm, t: &Threads, x: &Around) {
    let start = asm.code.len();
    push(asm, RBP);
    mov_r_rm(asm, RBP, Rm::R(RSP));
    alu_imm(asm, 5, Rm::R(RSP), 32);
    mov_r_rm(asm, RBX, Rm::R(RCX));
    let l = routine(asm, "own_block");
    asm.call(l);
    mov_r_rm(asm, R15, Rm::R(RAX));
    mov_r_rm(asm, R9, based(RBX, TASK));
    mov_r_rm(asm, RBX, based(RBX, TASK + 8));
    x86par::emit_child(asm, t, x, |asm| {
        mov_r_imm(asm, RCX, 0, false);
        call_windows(asm, "kernel32.dll", "ExitThread");
    });
    framed(asm, start);
}

/// `flush_held()`: writes out what the program printed, and has every other thread that wants to print or to end the
/// program wait for ever. Any thread may call it.
fn flush_held(asm: &mut Asm, uses: &Uses, io: &Labels, threads: Option<&Threads>) {
    const KEPT: [u8; 6] = [RBX, RSI, RDI, R12, R13, R14];
    let start = asm.code.len();
    push(asm, RBP);
    mov_r_rm(asm, RBP, Rm::R(RSP));
    KEPT.iter().for_each(|r| push(asm, *r));
    push(asm, R15);
    alu_imm(asm, 5, Rm::R(RSP), 8);
    load_state(asm, R15, "heap");
    match threads {
        // Also when there is nothing to write: a second thread waits here.
        Some(t) if !uses.prints() => x86par::emit_last_output(asm, t),
        _ => x86rt::emit_call_flush(asm, uses, io, threads),
    }
    alu_imm(asm, 0, Rm::R(RSP), 8);
    pop(asm, R15);
    KEPT.iter().rev().for_each(|r| pop(asm, *r));
    pop(asm, RBP);
    asm.bytes(&[0xC3]);
    framed(asm, start);
}

// ---------------------------------------------------------------------------------------
// The end

/// Windows marks the functions that may be called through a pointer in steps of 16 bytes.
fn align(asm: &mut Asm) {
    while !asm.code.len().is_multiple_of(16) {
        asm.bytes(&[0xCC]);
    }
}

/// Everything that the code so far asks for.
pub(crate) fn routines(asm: &mut Asm, uses: &Uses, io: &Labels, threads: Option<(&Threads, &Around)>) {
    // Some routines of `x86par.rs` are called only by those here.
    let (mut done, mut bridged) = (BTreeSet::new(), 0);
    loop {
        if let Some((name, l)) = used(asm).bridges.get(bridged).cloned() {
            bridged += 1;
            align(asm);
            asm.bind(l);
            let to = routine(asm, &name);
            bridge(asm, to);
            continue;
        }
        let w = used(asm);
        let Some(k) = w.asked.difference(&done).next().copied() else { break };
        done.insert(k);
        let (l, name) = (w.first.after(k), w.names[k].clone());
        if name == library::SET_UP {
            // The emitters have written it.
            continue;
        }
        align(asm);
        asm.bind(l);
        match (name.as_str(), threads) {
            ("flush_held", _) => flush_held(asm, uses, io, threads.map(|t| t.0)),
            ("child", Some((t, x))) => child(asm, t, x),
            ("child", None) => unreachable!("a thread in a program without any"),
            _ => {
                // The bytes that the flush asks `load_state` for are known by then.
                let module = used(asm).module.take().expect("one at a time");
                module.translate(asm, &name);
                used(asm).module = Some(module);
            }
        }
    }
    align(asm);
    let l = used(asm).unchecked;
    asm.bind(l);
    asm.bytes(&[0xC3]);
}

/// What the runtime takes below a function of the program that calls it, once [`routines`] has made it. `bridge` calls
/// `system.rt`, which calls Windows, and every routine that takes a lock first makes sure of [`PROBE`] bytes.
pub(crate) fn needs(asm: &Asm) -> u64 {
    fn deepest(w: &Windows, name: &str, known: &mut BTreeMap<String, Option<u64>>) -> u64 {
        match known.get(name) {
            Some(Some(bytes)) => return *bytes,
            Some(None) => panic!("{name} of system.rt calls itself"),
            None => known.insert(name.into(), None),
        };
        let (frame, calls) = w.frames.get(name).unwrap_or_else(|| panic!("{name} is not in system.rt, or has no code"));
        let bytes = frame + calls.iter().map(|c| deepest(w, c, known)).max().unwrap_or(0);
        known.insert(name.into(), Some(bytes));
        bytes
    }
    // What `bridge` pushes, and what it has for the function that it calls.
    const BRIDGE: u64 = 8 * 6 + 16 + 48;
    let w = asm.windows.as_ref().expect("a program for Windows");
    let mut known = BTreeMap::new();
    let own = w.bridges.iter().map(|(name, _)| BRIDGE + deepest(w, name, &mut known)).max().unwrap_or(0);
    stack::PUSHED + (own + SYSTEM).max(PROBE as u64)
}

/// The stack of the first thread, which needs `main` bytes if that is not 0.
fn first_stack(main: u64) -> u64 {
    // As large as on Linux, if nobody changed it there.
    const USUAL: u64 = 8 << 20;
    match main {
        0 => USUAL,
        bytes => USUAL.max((bytes + BESIDE).next_multiple_of(STEP)),
    }
}

/// The executable. Its file says how large the stack of the first thread is, and that is the size for the others, too, if nobody
/// knows how much they need. Or the `library`.
pub(crate) fn finish(mut asm: Asm, need: &StackUse, library: Option<&Library>) -> Result<Vec<u8>, BackendError> {
    let stack = first_stack(need.for_main());
    let w = asm.windows.take().expect("a program for Windows");
    let mut refs = std::mem::take(&mut asm.data_refs);
    let place = |l: Label| asm.place(l).ok_or_else(|| BackendError::new("a routine without code"));
    let called = w.called.iter().map(|k| place(w.first.after(*k))).chain(w.entries.iter().map(|l| place(*l)));
    let targets = called.chain([Ok(0)]).collect::<Result<Vec<u64>, _>>()?;
    let guard =
        w.names.iter().position(|n| n == "uncaught").filter(|k| w.called.contains(k)).map(|k| place(w.first.after(k))).transpose()?;
    let unchecked = place(w.unchecked)?;
    let mut state = w.module.expect("nothing is translated any more").state_size;
    if let Some(library) = library {
        let f = asm.foreign.as_ref().ok_or_else(|| BackendError::new("a library without functions"))?;
        let exports = f.exports().iter().map(|l| place(*l)).collect::<Result<_, _>>()?;
        let main = w.names.iter().position(|n| n == "loaded").map(|k| place(w.first.after(k))).expect("in system.rt")?;
        let functions = asm.foreign.take().expect("just seen").imports;
        let code = asm.finish()?;
        let program = pe::Program {
            code,
            refs,
            imports: w.imports,
            targets,
            unchecked,
            unwind: w.unwind,
            guard,
            state,
            stack,
            library: None,
            anywhere: false,
        };
        return library::finish(program, functions, exports, main, library);
    }
    if let Some(f) = asm.foreign.take() {
        // The pointers to the functions of C are behind the state.
        refs.iter_mut().filter(|r| (foreign::TABLE..pe::CHECK).contains(&r.1)).for_each(|r| r.1 = r.1 - foreign::TABLE + pe::STATE + state);
        state += 8 * f.imports.functions.len() as u64;
    }
    let code = asm.finish()?;
    let anywhere = false;
    pe::file_of(&pe::Program {
        code,
        refs,
        imports: w.imports,
        targets,
        unchecked,
        unwind: w.unwind,
        guard,
        state,
        stack,
        library: None,
        anywhere,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::x86opt::HEAP;

    /// `system.rt` counts from the memory downwards to the same word.
    #[test]
    fn the_slot_is_the_same_in_the_runtime() {
        assert_eq!(crate::state::x86::SLOT, HEAP - 0x1000 + 3072);
        assert!(text().contains("\nconst SLOT = 0x1000 - 3072;"));
    }

    #[test]
    fn loads_the_block_of_a_thread() {
        for (r, bytes) in
            [(RAX, vec![0x65, 0x48, 0x8B, 0x00]), (R12, vec![0x65, 0x4D, 0x8B, 0x24, 0x24]), (R13, vec![0x65, 0x4D, 0x8B, 0x6D, 0])]
        {
            let mut asm = Asm::default();
            load_block(&mut asm, r);
            assert!(asm.code.ends_with(&bytes), "{:x?}", asm.code);
        }
    }

    /// A `syscall` is always written as an instruction of its own, by `Asm::bytes` or in the body of a function by `Body::put`. Both refuse it
    /// in a build for Windows.
    #[test]
    #[should_panic(expected = "a `syscall` in a program for Windows")]
    fn a_program_calls_only_libraries() {
        let mut asm = Asm::default();
        asm.bytes(&[0x0F, 0x05]);
        start(&mut asm, &Uses::default(), Settings { most_memory: None }, 0, false);
        asm.bytes(&[0x0F, 0x05]);
    }

    /// Every operation that is a call of the system is in `system.rt`.
    #[test]
    fn no_operation_is_forgotten() {
        let module = lang::Module::read(text(), lang::Has::ALL);
        for row in vow_ir::SYS_TABLE.iter().filter(|r| r.op < SysOp::Processor) {
            let there = module.functions.contains_key(&format!("sys_{:?}", row.op).to_lowercase());
            assert!(there, "{:?}", row.op);
        }
    }

    #[test]
    fn the_stack_of_main_is_never_smaller_than_usual() {
        let usual = 8 << 20;
        assert_eq!([0, 1, usual - BESIDE].map(first_stack), [usual; 3]);
        assert_eq!(first_stack(usual - BESIDE + 1), usual + STEP);
        assert_eq!(first_stack(stack::MOST_MAIN), stack::MOST_MAIN + BESIDE);
    }

    /// Every function of `system.rt` can be translated, also those that no program asks for yet.
    #[test]
    fn system_rt_is_in_the_language() {
        for has in [lang::Has::NOTHING, lang::Has::ALL] {
            let mut asm = Asm::default();
            let uses = Uses::default();
            start(&mut asm, &uses, Settings { most_memory: None }, 0, false);
            let w = used(&mut asm);
            let module = lang::Module::read(text(), has);
            let names = module.names();
            w.asked.extend(0..names.len());
            for name in &names {
                module.translate(&mut asm, name);
            }
            // None of them that a program calls goes round in a circle, and all leave the stack to Windows in time.
            let mut calls: Vec<String> = names.iter().filter(|n| n.starts_with("sys_")).cloned().collect();
            calls.extend(
                ["say", "pause", "map", "commit", "protect", "terminal", "quit", "park", "wake", "launch", "first_block", "processors"]
                    .map(String::from),
            );
            for name in calls {
                request(&mut asm, &name);
            }
            let needs = needs(&asm);
            // Renaming goes the deepest: several paths are on the stack at once.
            assert!((SYSTEM + (64 << 10)..SYSTEM + (96 << 10)).contains(&needs), "{needs}");
        }
    }
}
