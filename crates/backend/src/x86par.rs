//! Threads on x86-64 Linux, for both emitters: `Par`, `Spawn` and the operations that
//! synchronise (see "Threads" in `vow-ir`). There is no libc: threads are made with `clone`,
//! and they wait with `futex`. A program without any of these has none of the code here.
//!
//! # Threads
//!
//! Every thread has a *block* ([`SELF`] and the offsets after it), which `fs` points to. The
//! thread's stack ends where its block starts, with [`GUARD`] bytes below it that cannot be
//! touched, and is as large as that of the first thread may become, so that a recursion of
//! one depth runs out on any of them. Blocks are in a list that only grows. A thread that ends gives its block
//! back: it clears [`BUSY`], and the kernel clears [`TID`] once nothing runs on the stack any
//! more. Both must be clear before a new thread takes the block.
//!
//! # Records and queues
//!
//! A `Par` offers all calls but its first to other threads, as *records* ([`CODE`] and the
//! offsets after it): which function, the arguments, and later the results. They are an array
//! at the end of the block of the thread that runs the `Par`, used as a stack. Its state is one
//! word, [`QUEUE`]:
//!
//! ```text
//!   bits 0-15   how many records are in use
//!   bits 16-31  how many of them, from the bottom, were taken by other threads
//!   bits 32-63  how many records this thread has run for others, modulo 2^32
//! ```
//!
//! - *Push* (the owner): fill the records, then `lock add` their number.
//! - *Take* (any other thread): `lock cmpxchg` with one more taken, if not all are. The taken
//!   record is the oldest, which is usually the largest piece of work.
//! - *Pop* (the owner): `lock xadd` with -1. If the record was not taken before, no one can
//!   take it any more, and the owner makes the call itself.
//!
//! Every change of the word that can meet another one is one atomic instruction on the whole
//! word, so all of them happen in one order, and in it each record is either popped or taken,
//! once. (While all records are taken, no other thread changes the word: what they compare it
//! with has a record left. Then the owner may use plain instructions.) With [`RECORDS`]
//! records in use, a `Par` makes its calls in order.
//!
//! The thread that took a record writes its own block to [`THIEF`], runs the call, writes the results,
//! and sets [`STATUS`] to [`DONE`] with `xchg`.
//!
//! # Waiting for a record that was taken
//!
//! The owner looks whether the thread that took it has records to take, and runs one, which must be a part
//! of the call it waits for: the taking thread's records were all taken when it took
//! this one, and the third field of `QUEUE` changes when it is done with it. (Read the word, see that
//! the call is not done, then `cmpxchg` with what was read.) So the owner never starts
//! something else on top of its stack, which has two consequences. The stack is no deeper than when all calls are
//! made in order. And what it runs would, in order, end before its own call returns, so it waits
//! for nothing it would not have waited for in order: `Par`s cannot deadlock, whatever else the program
//! waits for. When there is nothing to take, it spins for a moment and then sleeps at `STATUS`,
//! for a limited time, since there may be something to take later.
//!
//! # The pool
//!
//! The first push starts one thread less than there are processors for this process. Each takes records
//! from any thread. [`IDLE`] counts, in its low half, the threads that sleep, and in the high half those that
//! search. A push wakes one that sleeps if none searches; one that finds something wakes another
//! if it was the last that searched. A thread that gives up searching first counts itself as sleeping and
//! then looks at all queues once more. So no record is forgotten: `lock add` on the queue and on `IDLE`
//! are full barriers, and either the push sees that the thread sleeps or the thread sees the record.
//! A thread sleeps until it gets one unit of [`TOKENS`]; whoever moves it from the low to the high half
//! gives one. That a record waits although threads sleep would only cost time: the owner makes the call.
//!
//! If no thread can be started for the pool, the program runs on those it has.
//!
//! # Memory order
//!
//! What x86-64 promises is used, and nothing else: loads are not reordered with loads, nor stores with stores,
//! nor a load with a later store; an instruction with `lock`, and `xchg`, is a full barrier; all
//! threads see stores in one order. So a plain store releases and a plain load acquires. These pairs
//! carry data from one thread to another:
//!
//! - records: arguments are stored before the `lock add` of a push, and read after the `cmpxchg` of a take;
//!   results are stored before the `xchg` of `STATUS` and read after a load that saw it;
//! - locks: what is written under a lock is written before the `xchg` that releases it, and read after
//!   the `cmpxchg` that acquires it;
//! - the size of the memory grows under a lock and is read without one: a thread
//!   that got an address got it along one of the ways above, after the size was stored.
//!
//! # Output
//!
//! One lock protects the output that is held back. A print is one call of `out`, so its bytes stay together. A thread that ends the
//! program takes the lock and never gives it back: what is held back is written once, no other thread
//! adds to it, and of several threads that end the program one does. No fault can happen while the lock is
//! held: the stack is touched below what is needed first ([`probe`]).
//!
//! # Locks
//!
//! 0 is free, 1 taken, 2 taken and someone may sleep. A thread spins for a moment before it sleeps.

use crate::check::Uses;
use crate::layout::Layout;
use crate::ra::*;
use crate::state::x86 as state;
use crate::x86::{Asm, Label};
use crate::x86bsd;
use crate::x86c;
use crate::x86mac;
use crate::x86opt::{address, alu_imm, based, enc, mov_r_imm, mov_r_rm, mov_rm_r, Code as _, Rm, COMMITTED, HEAP, LEA, SIZE};
use crate::x86rt::{self, Labels, Place};
use crate::x86win;
use vow_ir::{Expr, FuncId, Program};

/// The routines that generated code calls, with operands in `rdi`, `rsi` and `rdx` and the result
/// in `rax`. All destroy only what a call may.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Routine {
    /// The first of `rdi` free records of this thread, or 0 if there are not as many.
    Open,
    /// Offers the `rdi` records from the first free one on.
    Push,
    /// Takes back the last record in use: 1, or 0 if another thread has it.
    Pop,
    /// Waits until the last record in use, at `rdi`, is done, and frees it.
    Await,
    /// A record for a thread of its own.
    Fresh,
    /// Starts the thread for the record at `rdi`.
    Start,
    Lock,
    Unlock,
    /// Sleeps if the word at `rdi` is `rsi`, for `rdx` nanoseconds at most if that is not negative.
    Wait,
    /// Wakes up to `rsi` threads that sleep at `rdi`.
    Wake,
    /// Sets the word of the thread.
    SetOwn,
    // The others have no code on x86-64, where a load or a store does it. They are there for
    // WebAssembly (`wasmpar.rs`), whose records are not in the memory of the program.
    /// The word at offset `args[1]` of the record at `args[0]`.
    Get,
    /// Writes `args[2]` there.
    Put,
    /// `PrimOp::LoadWord` and `PrimOp::StoreWord`.
    LoadWord,
    StoreWord,
}

pub(crate) const ROUTINES: usize = 11;

impl Routine {
    /// Those that have code here.
    pub(crate) const NATIVE: [Routine; ROUTINES] = {
        use Routine::*;
        [Open, Push, Pop, Await, Fresh, Start, Lock, Unlock, Wait, Wake, SetOwn]
    };

    /// How many operands it has.
    pub(crate) fn takes(self) -> usize {
        match self {
            Routine::Pop | Routine::Fresh => 0,
            Routine::Wake | Routine::Get | Routine::LoadWord => 2,
            Routine::Wait | Routine::Put | Routine::StoreWord => 3,
            _ => 1,
        }
    }

    /// Whether it has a result.
    pub(crate) fn gives(self) -> bool {
        matches!(self, Routine::Open | Routine::Pop | Routine::Fresh | Routine::Get | Routine::LoadWord)
    }

    /// Whether what this thread knows about memory may be outdated afterwards. (`Wake` and
    /// `Fresh` let no other thread write what this one reads.)
    pub(crate) fn synchronises(self) -> bool {
        !matches!(self, Routine::Wake | Routine::Fresh | Routine::Open | Routine::Get | Routine::Put | Routine::LoadWord)
    }
}

/// How `Par` and `Spawn` pass arguments and results.
pub(crate) struct Records {
    /// The functions that a thread can be asked to run: a record has the index of one.
    pub(crate) targets: Vec<FuncId>,
    /// The bytes of one record.
    pub(crate) size: i32,
    /// For WebAssembly: loads and stores do not reach the records ([`Routine::Get`]), and only
    /// special ones may meet those of another thread ([`Routine::LoadWord`]).
    pub(crate) wasm: bool,
    /// The bytes in a block for the stack of the handler of `SIGSEGV`.
    pub(crate) handler: i32,
}

/// The offsets in a record: which function, how far it is, which thread has it, and then the arguments and
/// afterwards the results.
pub(crate) const CODE: i32 = 0;
pub(crate) const STATUS: i32 = 4;
pub(crate) const THIEF: i32 = 8;
pub(crate) const VALUES: i32 = 16;

/// [`STATUS`]: 0, or
pub(crate) const DONE: i32 = 1;
pub(crate) const OWNER_SLEEPS: i32 = 2;

/// The most records of one thread. It is reached when so many calls that no one took are on hold, one inside
/// the other.
pub(crate) const RECORDS: i32 = 1024;

impl Records {
    pub(crate) fn new(program: &Program, layout: &Layout) -> Records {
        let mut targets = std::collections::BTreeSet::new();
        let mut todo: Vec<&Expr> = program.funcs.iter().map(|f| &f.body).collect();
        while let Some(e) = todo.pop() {
            match e {
                Expr::Par { calls, .. } => targets.extend(calls[1..].iter().map(|c| c.func)),
                Expr::Spawn { func, .. } => {
                    targets.insert(*func);
                }
                _ => {}
            }
            crate::par::children(e, &mut todo);
        }
        let words = |f: &FuncId| {
            let f = &program.funcs[f.0 as usize];
            let params: u32 = f.locals[..f.params as usize].iter().map(|t| layout.slots(*t)).sum();
            params.max(layout.slots(f.ret))
        };
        let most = targets.iter().map(words).max().unwrap_or(0) as i32;
        // Records of different threads' interest do not share a cache line.
        let size = (VALUES + 8 * most + 63) & -64;
        Records { targets: targets.into_iter().collect(), size, wasm: false, handler: crate::x86opt::HANDLER_STACK }
    }

    pub(crate) fn for_wasm(program: &Program, layout: &Layout) -> Records {
        Records { wasm: true, ..Records::new(program, layout) }
    }

    /// The number of `func` in a record. Its status, in the same word, is 0.
    pub(crate) fn code(&self, func: FuncId) -> i64 {
        self.targets.binary_search(&func).expect("a target of the program") as i64
    }

    /// The place of the first record in a block.
    fn first(&self) -> i32 {
        HANDLER + self.handler
    }

    /// The bytes of a block.
    fn block(&self) -> i32 {
        self.first() + (RECORDS + 1) * self.size
    }

    /// The record for the call of a spawned thread, in its own block.
    fn own(&self) -> i32 {
        self.first() + RECORDS * self.size
    }
}

/// The offsets in a block.
pub(crate) const SELF: i32 = 0;
pub(crate) const OWN: i32 = 8;
/// The next block in the list.
const NEXT: i32 = 16;
const BUSY: i32 = 24;
pub(crate) const TID: i32 = 32;
const QUEUE: i32 = 128;
/// The stack for the handler of `SIGSEGV`; the records are behind it.
pub(crate) const HANDLER: i32 = 4096;

/// More than a frame can take: `MAX_FRAME_SLOTS` words.
pub(crate) const GUARD: i32 = 128 << 10;
/// The largest stack, also when there is no limit for the first thread.
const MAX_STACK: i32 = 256 << 20;

/// What all threads share, in the state page: the list of blocks, whether the pool was started, the size of a stack,
/// and words that threads change often, each in a cache line of its own.
const BLOCKS: Rm = Rm::Abs(state::BLOCKS);
const POOL: Rm = Rm::Abs(state::POOL);
const IDLE: Rm = Rm::Abs(state::IDLE);
const IDLE_HIGH: Rm = Rm::Abs(state::IDLE + 4);
const TOKENS: i32 = state::TOKENS;
const OUT_LOCK: i32 = state::OUT_LOCK;
const GROW_LOCK: i32 = state::GROW_LOCK;

/// How often a thread looks for something before it sleeps, some tens of nanoseconds each.
const SPINS: i64 = 200;
/// How often for a lock.
const LOCK_SPINS: i64 = 100;
/// How often `Wait` looks at the word before it sleeps.
const WAIT_SPINS: i64 = 100;
/// The first and the longest time to sleep while waiting for a record, in nanoseconds.
const NAP: i64 = 50_000;
const LONGEST_NAP: i32 = 2_000_000;

const CC_B: u8 = 0x2;
const CC_AE: u8 = 0x3;
const CC_E: u8 = 0x4;
const CC_NE: u8 = 0x5;
const CC_BE: u8 = 0x6;
const CC_A: u8 = 0x7;
const CC_S: u8 = 0x8;
const CC_GE: u8 = 0xD;
const CC_LE: u8 = 0xE;

/// One searches, one less sleeps; and the other way round.
const TO_SEARCH: i64 = (1 << 32) - 1;
const SEARCH: i64 = 1 << 32;

const FUTEX_WAIT: i64 = 128;
const FUTEX_WAKE: i64 = 129;

/// The labels of the code here.
#[derive(Clone, Copy)]
pub(crate) struct Threads {
    first: Label,
    /// `run(rdi = which, rsi = record)`, generated from the program.
    pub(crate) run: Label,
    pub(crate) lock: Label,
    pub(crate) unlock: Label,
    wake: Label,
    take: Label,
    look: Label,
    task: Label,
    block: Label,
    launch: Label,
    search: Label,
    no_thread: Label,
    grow: Label,
    /// The bytes that the stack of a thread needs, or 0 (`stack.rs`).
    pub(crate) stack: Label,
}

impl Threads {
    pub(crate) fn new(asm: &mut Asm) -> Threads {
        let first = asm.labels(ROUTINES);
        let [run, lock, unlock, wake, take, look, task, block, launch, search, no_thread, grow, stack] =
            std::array::from_fn(|_| asm.label());
        Threads { first, run, lock, unlock, wake, take, look, task, block, launch, search, no_thread, grow, stack }
    }

    pub(crate) fn label(&self, r: Routine) -> Label {
        self.first.after(r as usize)
    }
}

/// What the code here is made for.
#[derive(Clone, Copy)]
pub(crate) struct Around<'a> {
    pub(crate) uses: &'a Uses,
    pub(crate) io: &'a Labels,
    pub(crate) place: Place,
    /// A memory access out of bounds.
    pub(crate) fault: Label,
    /// The handler of `SIGSEGV` is installed.
    pub(crate) handler: bool,
    pub(crate) records: &'a Records,
}

// Instructions the emitters have no use for.

fn load(asm: &mut Asm, r: u8, m: Rm) {
    mov_r_rm(asm, r, m);
}
fn store(asm: &mut Asm, m: Rm, r: u8) {
    mov_rm_r(asm, m, r);
}
fn load32(asm: &mut Asm, r: u8, m: Rm) {
    enc(asm, false, false, &[0x8B], r, m);
}
/// `mov m, v`, of 8 bytes or of 4.
fn put(asm: &mut Asm, wide: bool, m: Rm, v: i32) {
    enc(asm, wide, false, &[0xC7], 0, m);
    asm.bytes(&v.to_le_bytes());
}
fn cmp32(asm: &mut Asm, m: Rm, v: i32) {
    enc(asm, false, false, &[0x81], 7, m);
    asm.bytes(&v.to_le_bytes());
}
fn reg(asm: &mut Asm, op: u8, a: u8, b: u8) {
    enc(asm, true, false, &[op], b, Rm::R(a));
}
const ADD: u8 = 0x01;
const CMP: u8 = 0x39;
const TEST: u8 = 0x85;
const MOV: u8 = 0x89;

fn locked(asm: &mut Asm, wide: bool, opcode: &[u8], r: u8, m: Rm) {
    asm.bytes(&[0xF0]);
    enc(asm, wide, false, opcode, r, m);
}
/// `lock cmpxchg m, r`: if `m` is `rax`, `m = r` and the zero flag; else `rax = m`.
fn cmpxchg(asm: &mut Asm, wide: bool, m: Rm, r: u8) {
    locked(asm, wide, &[0x0F, 0xB1], r, m);
}
fn xadd(asm: &mut Asm, m: Rm, r: u8) {
    locked(asm, true, &[0x0F, 0xC1], r, m);
}
fn locked_add(asm: &mut Asm, wide: bool, m: Rm, r: u8) {
    locked(asm, wide, &[ADD], r, m);
}
fn xchg32(asm: &mut Asm, m: Rm, r: u8) {
    enc(asm, false, false, &[0x87], r, m);
}
fn pause(asm: &mut Asm) {
    asm.bytes(&[0xF3, 0x90]);
}
fn syscall(asm: &mut Asm, number: i64) {
    mov_r_imm(asm, RAX, number, false);
    x86mac::kernel(asm, number);
}
fn ret(asm: &mut Asm) {
    asm.bytes(&[0xC3]);
}
/// `mov r, fs:[at]`, or on macOS and Windows from the block that `gs` leads to.
pub(crate) fn load_block(asm: &mut impl crate::x86opt::Code, mac: bool, r: u8, at: i32) {
    if mac || asm.r15() {
        if mac {
            x86mac::load_block(asm, r);
        } else {
            x86win::load_block(asm, r);
        }
        return if at != SELF {
            crate::x86opt::follow(asm, r, at)
        };
    }
    asm.put(&[0x64]);
    enc(asm, true, false, &[0x8B], r, Rm::Abs(at));
}
/// `r` = the block of this thread.
fn this_block(asm: &mut Asm, r: u8) {
    let mac = x86mac::is_mac(asm);
    load_block(asm, mac, r, SELF);
}
/// `futex(rdi, operation, edx, r10 = no limit)`
fn futex(asm: &mut Asm, operation: i64) {
    mov_r_imm(asm, RSI, operation, false);
    mov_r_imm(asm, R10, 0, false);
    futex_within(asm, operation);
}
/// The same with a limit, which `r10` points to, and the operation in `rsi`.
fn futex_within(asm: &mut Asm, operation: i64) {
    if x86mac::is_mac(asm) {
        x86mac::futex(asm, operation == FUTEX_WAIT);
    } else if asm.windows.is_some() {
        x86win::futex(asm, operation == FUTEX_WAIT);
    } else if asm.bsd.is_some() {
        x86bsd::futex(asm, operation == FUTEX_WAIT);
    } else {
        syscall(asm, 202);
    }
}
/// From the queue word in `rax`: `ecx` = the records in use, `esi` = those taken.
fn split(asm: &mut Asm) {
    asm.bytes(&[0x0F, 0xB7, 0xC8]); // movzx ecx, ax
    asm.bytes(&[0x89, 0xC6]); // mov esi, eax
    asm.bytes(&[0xC1, 0xEE, 0x10]); // shr esi, 16
}

/// What [`probe`] makes sure of on Linux. `stack.rs` counts it, and what is pushed before.
pub(crate) const ROOM: i32 = 2 << 10;

/// Fails here, before a lock is taken, if the stack is nearly full.
fn probe(asm: &mut Asm) {
    if x86mac::is_mac(asm) {
        return x86mac::probe(asm);
    }
    if asm.windows.is_some() {
        return x86win::probe(asm);
    }
    if asm.bsd.is_some() {
        return x86bsd::probe(asm);
    }
    enc(asm, true, false, &[0x83], 1, based(RSP, -ROOM)); // or qword [rsp - ROOM], 0
    asm.bytes(&[0]);
}

/// Takes the lock of the output for ever, on the way out of the program. Keeps no register but `rbx`, `rbp`
/// and `r12`-`r15`.
pub(crate) fn emit_last_output(asm: &mut Asm, t: &Threads) {
    address(asm, RDI, OUT_LOCK.into());
    asm.call(t.lock);
}

/// Runs `inner` with the lock at `lock`, keeping `args` for it and its result in `rax`.
fn with_lock(asm: &mut Asm, t: &Threads, lock: i32, args: &[u8], inner: Label) {
    probe(asm);
    args.iter().for_each(|r| x86rt::push(asm, *r));
    address(asm, RDI, lock.into());
    asm.call(t.lock);
    args.iter().rev().for_each(|r| x86rt::pop(asm, *r));
    asm.call(inner);
    x86rt::push(asm, RAX);
    address(asm, RDI, lock.into());
    asm.call(t.unlock);
    x86rt::pop(asm, RAX);
    ret(asm);
}

/// In a program with threads, `out` and `flush` are these, around the ones that do the work.
pub(crate) fn emit_output(asm: &mut Asm, t: &Threads, io: &Labels) {
    asm.bind(io.out);
    with_lock(asm, t, OUT_LOCK, &[RSI, RDX], io.raw_out);
    asm.bind(io.flush);
    with_lock(asm, t, OUT_LOCK, &[], io.raw_flush);
}

/// `r13` and `r14`, where `x86.rs` has the size of the memory, may be outdated once another thread may
/// have made it larger.
fn reload_size(asm: &mut Asm, x: &Around) {
    if x.place == Place::Registers && x.uses.memory {
        load(asm, R14, SIZE);
        enc(asm, true, false, &[LEA], R13, based(R14, -7));
    }
}

/// `grow`, which only one thread at a time may run. `x86.rs` has its state in registers, which are given
/// the shared one before and store it afterwards.
pub(crate) fn emit_grow(asm: &mut Asm, t: &Threads, x: &Around, grow: Label) -> Label {
    asm.bind(grow);
    let inner = t.grow;
    if x.place == Place::Fixed {
        with_lock(asm, t, GROW_LOCK, &[RDI], inner);
        return inner;
    }
    let raw = asm.label();
    with_lock(asm, t, GROW_LOCK, &[RDI], inner);
    asm.bind(inner);
    load(asm, R12, COMMITTED);
    reload_size(asm, x);
    asm.call(raw);
    store(asm, COMMITTED, R12);
    store(asm, SIZE, R14);
    ret(asm);
    raw
}

/// `[rdi]` becomes a pointer, inside the memory.
fn word_pointer(asm: &mut Asm, x: &Around) {
    mov_r_imm(asm, RAX, 8, false);
    x86rt::emit_check(asm, RDI, x.place, x.fault);
    x.place.pointer(asm, RDI);
}

/// A record's address, as generated code has it, to a pointer, and back: with a fixed memory it is
/// relative to that, so that the instructions for memory reach it.
fn record_pointer(asm: &mut Asm, r: u8, x: &Around) {
    if x.place == Place::Fixed {
        alu_imm(asm, 0, Rm::R(r), HEAP);
        x86c::moved(asm, r);
    }
}
/// The way back: `lea r, m` with [`record_offset`] in `m`, and what is left where the memory has no fixed address.
fn record_address(asm: &mut Asm, r: u8, m: Rm, x: &Around) {
    enc(asm, true, false, &[LEA], r, m);
    if x.place == Place::Fixed && asm.r15() {
        alu_imm(asm, 0, Rm::R(r), HEAP);
        enc(asm, true, false, &[0x2B], r, Rm::R(R15)); // sub
    }
}
fn record_offset(x: &Around) -> i32 {
    if x.place == Place::Fixed {
        -HEAP
    } else {
        0
    }
}

/// At the start of the program, after the memory was set up: the block of the first thread.
pub(crate) fn emit_start(asm: &mut Asm, t: &Threads, x: &Around) {
    if x.place == Place::Registers && x.uses.memory {
        store(asm, COMMITTED, R12);
        store(asm, SIZE, R14);
    }
    mov_r_imm(asm, RDI, 0, false);
    mov_r_imm(asm, RSI, i64::from(x.records.block()), false);
    mov_r_imm(asm, RDX, 3, false); // PROT_READ | PROT_WRITE
    mmap(asm);
    asm.jcc(CC_A, t.no_thread);
    store(asm, based(RAX, SELF), RAX);
    put(asm, true, based(RAX, BUSY), 1);
    store(asm, BLOCKS, RAX);
    put(asm, true, IDLE, 1); // the first push starts the pool
    if x86mac::is_mac(asm) {
        return x86mac::first_block(asm);
    }
    if asm.windows.is_some() {
        return x86win::first_block(asm);
    }
    if asm.bsd.is_some() {
        return x86bsd::first_block(asm);
    }
    mov_r_imm(asm, RDI, 0x1002, false); // ARCH_SET_FS
    reg(asm, MOV, RSI, RAX);
    syscall(asm, 158); // arch_prctl
}

/// `mmap(rdi, rsi, rdx, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0)`; "above" if it failed.
fn mmap(asm: &mut Asm) {
    mov_r_imm(asm, R10, 0x4022, false);
    mov_r_imm(asm, R8, -1, false);
    mov_r_imm(asm, R9, 0, false);
    syscall(asm, 9);
    alu_imm(asm, 7, Rm::R(RAX), -4096);
}

pub(crate) fn emit_runtime(asm: &mut Asm, t: &Threads, x: &Around) {
    emit_locks(asm, t, x);
    if x.uses.threads() {
        emit_blocks(asm, t, x);
    }
    if x.uses.par {
        emit_queue(asm, t, x);
        emit_await(asm, t, x);
        emit_pool(asm, t, x);
    }
    if x.uses.spawn {
        asm.bind(t.label(Routine::Fresh));
        asm.call(t.block);
        reg(asm, TEST, RAX, RAX);
        asm.jcc(CC_E, t.no_thread);
        record_address(asm, RAX, based(RAX, x.records.own() + record_offset(x)), x);
        ret(asm);

        asm.bind(t.label(Routine::Start));
        record_pointer(asm, RDI, x);
        reg(asm, MOV, RSI, RDI);
        alu_imm(asm, 5, Rm::R(RDI), x.records.own());
        asm.call(t.launch);
        reg(asm, TEST, RAX, RAX);
        asm.jcc(CC_S, t.no_thread);
        ret(asm);
    }
    asm.bind(t.no_thread);
    x86rt::emit_call_flush(asm, x.uses, x.io, Some(t));
    // `StackUse::for_the_code`: how long the text is, and the text.
    asm.address(RSI, t.stack);
    load(asm, RDX, based(RSI, 8));
    alu_imm(asm, 0, Rm::R(RSI), 16);
    mov_r_imm(asm, RDI, 2, false);
    syscall(asm, 1); // write
    mov_r_imm(asm, RDI, 134, false);
    x86rt::emit_exit(asm);
}

/// `lock(rdi)`, `unlock(rdi)`, both of a pointer, and the operations of the IR.
fn emit_locks(asm: &mut Asm, t: &Threads, x: &Around) {
    let (spin, slow, sleep, got) = (asm.label(), asm.label(), asm.label(), asm.label());
    let m = based(RDI, 0);
    asm.bind(t.lock);
    mov_r_imm(asm, RDX, LOCK_SPINS, false);
    asm.bind(spin);
    mov_r_imm(asm, RAX, 0, false);
    mov_r_imm(asm, RCX, 1, false);
    cmpxchg(asm, false, m, RCX);
    asm.jcc(CC_E, got);
    asm.bind(slow);
    alu_imm(asm, 5, Rm::R(RDX), 1);
    asm.jcc(CC_E, sleep);
    pause(asm);
    cmp32(asm, m, 0);
    asm.jcc(CC_NE, slow);
    asm.jmp(spin);
    asm.bind(sleep);
    mov_r_imm(asm, RAX, 2, false);
    xchg32(asm, m, RAX);
    reg(asm, TEST, RAX, RAX);
    asm.jcc(CC_E, got);
    mov_r_imm(asm, RDX, 2, false);
    futex(asm, FUTEX_WAIT);
    asm.jmp(sleep);
    asm.bind(got);
    ret(asm);

    let free = asm.label();
    asm.bind(t.unlock);
    mov_r_imm(asm, RAX, 0, false);
    xchg32(asm, m, RAX);
    alu_imm(asm, 7, Rm::R(RAX), 2);
    asm.jcc(CC_NE, free);
    mov_r_imm(asm, RDX, 1, false);
    futex(asm, FUTEX_WAKE);
    asm.bind(free);
    ret(asm);

    if x.uses.memory {
        asm.bind(t.label(Routine::Lock));
        word_pointer(asm, x);
        asm.call(t.lock);
        reload_size(asm, x);
        ret(asm);
        asm.bind(t.label(Routine::Unlock));
        word_pointer(asm, x);
        asm.jmp(t.unlock);

        let (changed, look, limited) = (asm.label(), asm.label(), asm.label());
        asm.bind(t.label(Routine::Wait));
        word_pointer(asm, x);
        x86rt::push(asm, RDX);
        if x.uses.prints() {
            x86rt::push(asm, RDI);
            x86rt::push(asm, RSI);
            asm.call(x.io.flush);
            x86rt::pop(asm, RSI);
            x86rt::pop(asm, RDI);
        }
        // What is awaited is often about to happen. The kernel compares the low half only.
        mov_r_imm(asm, RDX, WAIT_SPINS, false);
        asm.bind(look);
        enc(asm, false, false, &[CMP], RSI, m);
        asm.jcc(CC_NE, changed);
        pause(asm);
        alu_imm(asm, 5, Rm::R(RDX), 1);
        asm.jcc(CC_NE, look);
        load(asm, RAX, based(RSP, 0));
        reg(asm, TEST, RAX, RAX);
        asm.jcc(CC_E, changed);
        asm.jcc(0x9, limited); // not negative
        reg(asm, MOV, RDX, RSI);
        futex(asm, FUTEX_WAIT);
        asm.jmp(changed);
        // struct timespec
        asm.bind(limited);
        mov_r_imm(asm, RDX, 0, false);
        mov_r_imm(asm, RCX, 1_000_000_000, false);
        asm.bytes(&[0x48, 0xF7, 0xF1]); // div rcx
        store(asm, based(RSP, 0), RDX);
        x86rt::push(asm, RAX);
        reg(asm, MOV, R10, RSP);
        reg(asm, MOV, RDX, RSI);
        mov_r_imm(asm, RSI, FUTEX_WAIT, false);
        futex_within(asm, FUTEX_WAIT);
        x86rt::pop(asm, RAX);
        asm.bind(changed);
        x86rt::pop(asm, RAX);
        reload_size(asm, x);
        ret(asm);

        asm.bind(t.label(Routine::Wake));
        word_pointer(asm, x);
        // The kernel takes 32 bits with a sign, and wakes one thread for a negative number.
        let (few, none) = (asm.label(), asm.label());
        mov_r_imm(asm, RDX, i64::from(i32::MAX), false);
        reg(asm, CMP, RSI, RDX);
        asm.jcc(CC_GE, few);
        reg(asm, MOV, RDX, RSI);
        asm.bind(few);
        alu_imm(asm, 7, Rm::R(RSI), 0);
        asm.jcc(CC_LE, none);
        futex(asm, FUTEX_WAKE);
        asm.bind(none);
        ret(asm);
    }
    asm.bind(t.label(Routine::SetOwn));
    if x86mac::is_mac(asm) || asm.windows.is_some() {
        this_block(asm, RAX);
        store(asm, based(RAX, OWN), RDI);
    } else {
        asm.bytes(&[0x64]);
        enc(asm, true, false, &[MOV], RDI, Rm::Abs(OWN));
    }
    ret(asm);
}

/// `block() -> rax`: a block that is free or new, now busy; 0 if there is no memory. `launch(rdi = block,
/// rsi = record or 0)`: starts a thread on it that runs the record, or one for the pool; negative if that fails.
fn emit_blocks(asm: &mut Asm, t: &Threads, x: &Around) {
    let (each, next, taken, new, limited, insert, failed) =
        (asm.label(), asm.label(), asm.label(), asm.label(), asm.label(), asm.label(), asm.label());
    asm.bind(t.block);
    load(asm, RDX, BLOCKS);
    asm.bind(each);
    mov_r_imm(asm, RAX, 0, false);
    alu_imm(asm, 7, based(RDX, BUSY), 0);
    asm.jcc(CC_NE, next);
    mov_r_imm(asm, RCX, 1, false);
    cmpxchg(asm, true, based(RDX, BUSY), RCX);
    asm.jcc(CC_NE, next);
    // Its last thread may still be on its way out.
    let (mac, windows) = (x86mac::is_mac(asm), asm.windows.is_some());
    if mac {
        reg(asm, MOV, RDI, RDX);
        x86mac::join(asm);
        asm.jmp(taken);
    } else if windows {
        // It uses nothing of the block any more, and its stack is not here.
        asm.jmp(taken);
    } else {
        // FreeBSD writes 1 when a thread is gone, and 0 is there before the first.
        let bsd = asm.bsd.is_some();
        cmp32(asm, based(RDX, TID), i32::from(bsd));
        asm.jcc(if bsd { CC_BE } else { CC_E }, taken);
        put(asm, true, based(RDX, BUSY), 0);
    }
    asm.bind(next);
    load(asm, RDX, based(RDX, NEXT));
    reg(asm, TEST, RDX, RDX);
    asm.jcc(CC_NE, each);
    asm.jmp(new);
    asm.bind(taken);
    put(asm, true, based(RDX, OWN), 0);
    reg(asm, MOV, RAX, RDX);
    ret(asm);

    asm.bind(new);
    alu_imm(asm, 5, Rm::R(RSP), 24);
    if windows {
        // Windows makes the stack.
        mov_r_imm(asm, RDI, 0, false);
        mov_r_imm(asm, RSI, x.records.block().into(), false);
        mov_r_imm(asm, RDX, 3, false);
        mmap(asm);
        reg(asm, MOV, RDX, RAX);
        asm.jcc(CC_A, failed);
    } else {
        new_stack(asm, t, x, mac, (limited, failed));
    }
    alu_imm(asm, 0, Rm::R(RSP), 24);
    store(asm, based(RDX, SELF), RDX);
    put(asm, true, based(RDX, BUSY), 1);
    load(asm, RAX, BLOCKS);
    asm.bind(insert);
    store(asm, based(RDX, NEXT), RAX);
    cmpxchg(asm, true, BLOCKS, RDX);
    asm.jcc(CC_NE, insert);
    reg(asm, MOV, RAX, RDX);
    ret(asm);
    asm.bind(failed);
    alu_imm(asm, 0, Rm::R(RSP), 24);
    mov_r_imm(asm, RAX, 0, false);
    ret(asm);

    // clone(flags, stack, where the kernel writes the thread's number, where it clears it, fs)
    let (child, started) = (asm.label(), asm.label());
    asm.bind(t.launch);
    if mac || windows || asm.bsd.is_some() {
        probe(asm);
        if asm.windows.is_some() {
            x86win::launch_thread(asm, t.stack);
        } else if asm.bsd.is_some() {
            x86bsd::launch_thread(asm, t, x);
        } else {
            x86mac::launch_thread(asm);
        }
        reg(asm, TEST, RAX, RAX);
        asm.jcc(CC_E, started);
        put(asm, true, based(RDI, BUSY), 0);
        asm.bind(started);
        return ret(asm);
    }
    reg(asm, MOV, R9, RSI);
    reg(asm, MOV, R8, RDI);
    reg(asm, MOV, RSI, RDI);
    enc(asm, true, false, &[LEA], RDX, based(RDI, TID));
    reg(asm, MOV, R10, RDX);
    // VM | FS | FILES | SIGHAND | THREAD | SYSVSEM | SETTLS | PARENT_SETTID | CHILD_CLEARTID
    mov_r_imm(asm, RDI, 0x3D_0F00, false);
    syscall(asm, 56);
    reg(asm, TEST, RAX, RAX);
    asm.jcc(CC_E, child);
    asm.jcc(0x9, started); // not negative
    put(asm, true, based(R8, BUSY), 0);
    asm.bind(started);
    ret(asm);

    asm.bind(child);
    if x.handler {
        // sigaltstack(&{ HANDLER, 0, its size }, NULL)
        enc(asm, true, false, &[LEA], RAX, based(RSP, HANDLER));
        asm.bytes(&[0x68]); // push
        asm.bytes(&crate::x86opt::HANDLER_STACK.to_le_bytes());
        asm.bytes(&[0x6A, 0x00]);
        x86rt::push(asm, RAX);
        reg(asm, MOV, RDI, RSP);
        mov_r_imm(asm, RSI, 0, false);
        syscall(asm, 131);
        alu_imm(asm, 0, Rm::R(RSP), 24);
    }
    emit_child(asm, t, x, |asm| {
        // Nothing uses the stack from here on.
        mov_r_imm(asm, RDI, 0, false);
        syscall(asm, 60); // exit, of this thread
    });
}

/// `rdx` = a new block, behind the stack of its thread. There are 24 bytes at `rsp` for this.
fn new_stack(asm: &mut Asm, t: &Threads, x: &Around, mac: bool, (limited, failed): (Label, Label)) {
    // As much as is needed, if that is known, else getrlimit(RLIMIT_STACK).
    let known = asm.label();
    asm.address(RAX, t.stack);
    load(asm, RAX, based(RAX, 0));
    reg(asm, TEST, RAX, RAX);
    asm.jcc(CC_NE, known);
    mov_r_imm(asm, RDI, 3, false);
    reg(asm, MOV, RSI, RSP);
    syscall(asm, 97);
    load(asm, RAX, based(RSP, 0));
    alu_imm(asm, 7, Rm::R(RAX), MAX_STACK); // unsigned: no limit is the largest number
    asm.jcc(CC_B, limited);
    mov_r_imm(asm, RAX, i64::from(MAX_STACK), false);
    asm.bind(limited);
    alu_imm(asm, 4, Rm::R(RAX), -4096);
    asm.bind(known);
    store(asm, based(RSP, 8), RAX);
    mov_r_imm(asm, RDI, 0, false);
    enc(asm, true, false, &[LEA], RSI, based(RAX, GUARD + x.records.block()));
    mov_r_imm(asm, RDX, 0, false); // PROT_NONE
    mmap(asm);
    asm.jcc(CC_A, failed);
    enc(asm, true, false, &[LEA], RDI, based(RAX, GUARD));
    store(asm, based(RSP, 16), RDI);
    load(asm, RSI, based(RSP, 8));
    alu_imm(asm, 0, Rm::R(RSI), x.records.block());
    mov_r_imm(asm, RDX, 3, false);
    syscall(asm, 10); // mprotect
    reg(asm, TEST, RAX, RAX);
    asm.jcc(CC_NE, failed);
    if !mac && asm.bsd.is_none() {
        // No huge pages: a thread that needs little must not take 2 MiB. (rdi and rsi are still there.)
        mov_r_imm(asm, RDX, 15, false); // MADV_NOHUGEPAGE
        syscall(asm, 28); // madvise
    }
    load(asm, RDX, based(RSP, 16));
    enc(asm, true, false, &[0x03], RDX, based(RSP, 8));
    if mac {
        reg(asm, MOV, RDI, RDX);
        load(asm, RAX, based(RSP, 16));
        load(asm, RCX, based(RSP, 8));
        x86mac::new_block(asm, RAX, RCX);
    }
}

/// What a new thread does, with its record in `r9`, or 0 there for one of the pool. `leave` ends it.
pub(crate) fn emit_child(asm: &mut Asm, t: &Threads, x: &Around, leave: impl FnOnce(&mut Asm)) {
    if x.uses.par {
        reg(asm, TEST, R9, R9);
        asm.jcc(CC_E, t.search);
    }
    if x.uses.spawn {
        reload_size(asm, x);
        load32(asm, RDI, based(R9, CODE));
        record_address(asm, RSI, based(R9, record_offset(x)), x);
        asm.call(t.run);
        this_block(asm, RDX);
        put(asm, true, based(RDX, BUSY), 0);
        leave(asm);
    }
    asm.bytes(&[0x0F, 0x0B]);
}

/// `Open`, `Push` and `Pop`; and for the threads of the pool `take() -> rax`, a record of any other thread or 0, and
/// `look`, the same without taking it. These two keep `r8`.
fn emit_queue(asm: &mut Asm, t: &Threads, x: &Around) {
    let size = x.records.size;
    let full = asm.label();
    asm.bind(t.label(Routine::Open));
    this_block(asm, RAX);
    enc(asm, false, false, &[0x0F, 0xB7], RCX, based(RAX, QUEUE)); // movzx ecx, word
    reg(asm, ADD, RDI, RCX);
    alu_imm(asm, 7, Rm::R(RDI), RECORDS);
    asm.jcc(CC_A, full);
    enc(asm, true, false, &[0x69], RCX, Rm::R(RCX)); // imul rcx, rcx, size
    asm.bytes(&size.to_le_bytes());
    record_address(asm, RAX, Rm::M { base: Some(RAX), index: Some((RCX, 0)), disp: x.records.first() + record_offset(x) }, x);
    ret(asm);
    asm.bind(full);
    mov_r_imm(asm, RAX, 0, false);
    ret(asm);

    let quiet = asm.label();
    asm.bind(t.label(Routine::Push));
    this_block(asm, RAX);
    locked_add(asm, true, based(RAX, QUEUE), RDI);
    cmp32(asm, IDLE, 0);
    asm.jcc(CC_E, quiet);
    cmp32(asm, IDLE_HIGH, 0);
    asm.jcc(CC_E, t.wake);
    asm.bind(quiet);
    ret(asm);

    let (gone, got) = (asm.label(), asm.label());
    asm.bind(t.label(Routine::Pop));
    this_block(asm, RDX);
    load(asm, RAX, based(RDX, QUEUE));
    split(asm);
    reg(asm, CMP, RSI, RCX);
    asm.jcc(CC_AE, gone);
    mov_r_imm(asm, RAX, -1, false);
    xadd(asm, based(RDX, QUEUE), RAX);
    split(asm);
    reg(asm, CMP, RSI, RCX);
    asm.jcc(CC_B, got);
    // Taken in between, and now they are all taken: no one else changes the word.
    alu_imm(asm, 0, based(RDX, QUEUE), 1);
    asm.bind(gone);
    mov_r_imm(asm, RAX, 0, false);
    ret(asm);
    asm.bind(got);
    mov_r_imm(asm, RAX, 1, false);
    ret(asm);

    for (label, takes) in [(t.take, true), (t.look, false)] {
        let (next, this, none, found) = (asm.label(), asm.label(), asm.label(), asm.label());
        asm.bind(label);
        this_block(asm, RDI);
        reg(asm, MOV, RDX, RDI);
        asm.bind(next);
        load(asm, RDX, based(RDX, NEXT));
        reg(asm, TEST, RDX, RDX);
        asm.jcc(CC_NE, this);
        load(asm, RDX, BLOCKS);
        asm.bind(this);
        reg(asm, CMP, RDX, RDI);
        asm.jcc(CC_E, none);
        load(asm, RAX, based(RDX, QUEUE));
        split(asm);
        reg(asm, CMP, RSI, RCX);
        asm.jcc(CC_AE, next);
        if takes {
            enc(asm, true, false, &[LEA], RCX, based(RAX, 1 << 16));
            cmpxchg(asm, true, based(RDX, QUEUE), RCX);
            asm.jcc(CC_NE, next);
            emit_taken(asm, x, RAX);
            ret(asm);
        } else {
            asm.jmp(found);
        }
        asm.bind(none);
        mov_r_imm(asm, RAX, 0, false);
        asm.bind(found);
        ret(asm);
    }
}

/// Record number `rsi` of the block `rdx`, now this thread's (block in `rdi`), into `to`.
fn emit_taken(asm: &mut Asm, x: &Around, to: u8) {
    enc(asm, true, false, &[0x69], RSI, Rm::R(RSI)); // imul rsi, rsi, size
    asm.bytes(&x.records.size.to_le_bytes());
    enc(asm, true, false, &[LEA], to, Rm::M { base: Some(RDX), index: Some((RSI, 0)), disp: x.records.first() });
    store(asm, based(to, THIEF), RDI);
}

/// `task(rdi = pointer to a record this thread has taken)`: runs it and says so. Then `Await`.
fn emit_await(asm: &mut Asm, t: &Threads, x: &Around) {
    let awake = asm.label();
    asm.bind(t.task);
    x86rt::push(asm, RDI);
    reload_size(asm, x);
    record_address(asm, RSI, based(RDI, record_offset(x)), x);
    load32(asm, RDI, based(RDI, CODE));
    asm.call(t.run);
    x86rt::pop(asm, RDI);
    this_block(asm, RAX);
    // Before the record is done: see "Waiting" above. No one else changes the word now.
    alu32_add(asm, based(RAX, QUEUE + 4), 1);
    mov_r_imm(asm, RAX, i64::from(DONE), false);
    xchg32(asm, based(RDI, STATUS), RAX);
    alu_imm(asm, 7, Rm::R(RAX), OWNER_SLEEPS);
    asm.jcc(CC_NE, awake);
    alu_imm(asm, 0, Rm::R(RDI), STATUS);
    mov_r_imm(asm, RDX, 1, false);
    // The owner may be gone from there already: then this wakes no one, or someone who looks again.
    futex(asm, FUTEX_WAKE);
    asm.bind(awake);
    ret(asm);

    // On the stack: a `struct timespec`, and the record.
    let (again, look, nothing, done, long) = (asm.label(), asm.label(), asm.label(), asm.label(), asm.label());
    asm.bind(t.label(Routine::Await));
    record_pointer(asm, RDI, x);
    alu_imm(asm, 5, Rm::R(RSP), 24);
    put(asm, true, based(RSP, 0), 0);
    put(asm, true, based(RSP, 8), NAP as i32);
    store(asm, based(RSP, 16), RDI);
    asm.bind(again);
    mov_r_imm(asm, R8, SPINS, false);
    asm.bind(look);
    load(asm, R9, based(RSP, 16));
    cmp32(asm, based(R9, STATUS), DONE);
    asm.jcc(CC_E, done);
    load(asm, RDX, based(R9, THIEF));
    reg(asm, TEST, RDX, RDX);
    asm.jcc(CC_E, nothing); // taken a moment ago
    load(asm, RAX, based(RDX, QUEUE));
    split(asm);
    reg(asm, CMP, RSI, RCX);
    asm.jcc(CC_AE, nothing);
    cmp32(asm, based(R9, STATUS), DONE);
    asm.jcc(CC_E, done);
    enc(asm, true, false, &[LEA], RCX, based(RAX, 1 << 16));
    cmpxchg(asm, true, based(RDX, QUEUE), RCX);
    asm.jcc(CC_NE, look);
    this_block(asm, RDI);
    emit_taken(asm, x, RAX);
    reg(asm, MOV, RDI, RAX);
    asm.call(t.task);
    put(asm, true, based(RSP, 8), NAP as i32);
    asm.jmp(again);
    asm.bind(nothing);
    pause(asm);
    alu_imm(asm, 5, Rm::R(R8), 1);
    asm.jcc(CC_NE, look);
    mov_r_imm(asm, RAX, 0, false);
    mov_r_imm(asm, RCX, i64::from(OWNER_SLEEPS), false);
    cmpxchg(asm, false, based(R9, STATUS), RCX);
    alu_imm(asm, 7, Rm::R(RAX), DONE);
    asm.jcc(CC_E, done);
    enc(asm, true, false, &[LEA], RDI, based(R9, STATUS));
    mov_r_imm(asm, RSI, FUTEX_WAIT, false);
    mov_r_imm(asm, RDX, i64::from(OWNER_SLEEPS), false);
    reg(asm, MOV, R10, RSP);
    futex_within(asm, FUTEX_WAIT);
    alu_imm(asm, 7, based(RSP, 8), LONGEST_NAP);
    asm.jcc(CC_AE, long);
    enc(asm, true, false, &[0xD1], 4, based(RSP, 8)); // shl qword [rsp + 8], 1
    asm.bind(long);
    asm.jmp(again);
    asm.bind(done);
    alu_imm(asm, 0, Rm::R(RSP), 24);
    // One less in use and one less taken; all are taken.
    this_block(asm, RAX);
    alu32_add(asm, based(RAX, QUEUE), -0x1_0001);
    reload_size(asm, x);
    ret(asm);
}

/// `add dword m, v`
fn alu32_add(asm: &mut Asm, m: Rm, v: i32) {
    enc(asm, false, false, &[0x81], 0, m);
    asm.bytes(&v.to_le_bytes());
}

/// `wake`, which starts the pool or wakes one of its threads, and `search`, what these do.
fn emit_pool(asm: &mut Asm, t: &Threads, _: &Around) {
    let (retry, nobody, start) = (asm.label(), asm.label(), asm.label());
    asm.bind(t.wake);
    load(asm, RAX, IDLE);
    asm.bind(retry);
    asm.bytes(&[0x85, 0xC0]); // test eax, eax
    asm.jcc(CC_E, nobody);
    reg(asm, MOV, RDX, RAX);
    asm.bytes(&[0x48, 0xC1, 0xEA, 0x20]); // shr rdx, 32
    asm.jcc(CC_NE, nobody);
    mov_r_imm(asm, RCX, TO_SEARCH, false);
    reg(asm, ADD, RCX, RAX);
    cmpxchg(asm, true, IDLE, RCX);
    asm.jcc(CC_NE, retry);
    cmp32(asm, POOL, 0);
    asm.jcc(CC_E, start);
    mov_r_imm(asm, RAX, 1, false);
    locked_add(asm, false, Rm::Abs(TOKENS), RAX);
    address(asm, RDI, TOKENS.into());
    mov_r_imm(asm, RDX, 1, false);
    futex(asm, FUTEX_WAKE);
    asm.bind(nobody);
    ret(asm);

    // Only the first push gets here: `IDLE` is 0 in the low half until a thread of the pool sleeps.
    const MASK: i32 = 1024;
    let (words, bits, next, counted, one, more, stop) =
        (asm.label(), asm.label(), asm.label(), asm.label(), asm.label(), asm.label(), asm.label());
    asm.bind(start);
    put(asm, false, POOL, 1);
    alu_imm(asm, 5, Rm::R(RSP), MASK + 16);
    if x86mac::is_mac(asm) || asm.windows.is_some() || asm.bsd.is_some() {
        if asm.windows.is_some() {
            x86win::processors(asm);
        } else if asm.bsd.is_some() {
            x86bsd::processors(asm);
        } else {
            x86mac::processors(asm);
        }
        enc(asm, true, false, &[LEA], RDX, based(RAX, -1));
        asm.jmp(counted);
    } else {
        mov_r_imm(asm, RDI, 0, false);
        mov_r_imm(asm, RSI, i64::from(MASK), false);
        reg(asm, MOV, RDX, RSP);
        syscall(asm, 204); // sched_getaffinity: the bytes written
    }
    mov_r_imm(asm, RDX, -1, false); // one thread is there
    reg(asm, TEST, RAX, RAX);
    asm.jcc(CC_S, one);
    asm.bind(words);
    alu_imm(asm, 5, Rm::R(RAX), 8);
    asm.jcc(CC_S, counted);
    load(asm, RCX, Rm::M { base: Some(RSP), index: Some((RAX, 0)), disp: 0 });
    asm.bind(bits);
    reg(asm, TEST, RCX, RCX);
    asm.jcc(CC_E, next);
    alu_imm(asm, 0, Rm::R(RDX), 1);
    enc(asm, true, false, &[LEA], RSI, based(RCX, -1));
    reg(asm, 0x21, RCX, RSI); // and rcx, rsi: without its lowest bit
    asm.jmp(bits);
    asm.bind(next);
    asm.jmp(words);
    asm.bind(counted);
    reg(asm, TEST, RDX, RDX);
    asm.jcc(0xE, one); // <= 0
    store(asm, based(RSP, MASK), RDX);
    // One is counted as searching; before each other one is started, it is counted, too.
    asm.bind(more);
    asm.call(t.block);
    reg(asm, TEST, RAX, RAX);
    asm.jcc(CC_E, one);
    reg(asm, MOV, RDI, RAX);
    mov_r_imm(asm, RSI, 0, false);
    asm.call(t.launch);
    reg(asm, TEST, RAX, RAX);
    asm.jcc(CC_S, one);
    alu_imm(asm, 5, based(RSP, MASK), 1);
    asm.jcc(CC_E, stop);
    mov_r_imm(asm, RAX, SEARCH, false);
    locked_add(asm, true, IDLE, RAX);
    asm.jmp(more);
    asm.bind(one);
    mov_r_imm(asm, RAX, -SEARCH, false);
    locked_add(asm, true, IDLE, RAX);
    asm.bind(stop);
    alu_imm(asm, 0, Rm::R(RSP), MASK + 16);
    ret(asm);

    let (scan, found, rise, sleep, wait, last) = (asm.label(), asm.label(), asm.label(), asm.label(), asm.label(), asm.label());
    asm.bind(t.search);
    mov_r_imm(asm, R8, SPINS, false);
    asm.bind(scan);
    asm.call(t.take);
    reg(asm, TEST, RAX, RAX);
    asm.jcc(CC_NE, found);
    pause(asm);
    alu_imm(asm, 5, Rm::R(R8), 1);
    asm.jcc(CC_NE, scan);
    mov_r_imm(asm, RAX, -TO_SEARCH, false);
    locked_add(asm, true, IDLE, RAX);
    asm.call(t.look);
    reg(asm, TEST, RAX, RAX);
    asm.jcc(CC_E, sleep);
    // There is something. Back to searching, unless someone has seen to that already.
    load(asm, RAX, IDLE);
    asm.bind(rise);
    asm.bytes(&[0x85, 0xC0]); // test eax, eax
    asm.jcc(CC_E, sleep);
    mov_r_imm(asm, RCX, TO_SEARCH, false);
    reg(asm, ADD, RCX, RAX);
    cmpxchg(asm, true, IDLE, RCX);
    asm.jcc(CC_NE, rise);
    asm.jmp(t.search);
    asm.bind(sleep);
    load32(asm, RAX, Rm::Abs(TOKENS));
    asm.bytes(&[0x85, 0xC0]); // test eax, eax
    asm.jcc(CC_E, wait);
    enc(asm, true, false, &[LEA], RCX, based(RAX, -1));
    cmpxchg(asm, false, Rm::Abs(TOKENS), RCX);
    asm.jcc(CC_NE, sleep);
    asm.jmp(t.search);
    asm.bind(wait);
    address(asm, RDI, TOKENS.into());
    mov_r_imm(asm, RDX, 0, false);
    futex(asm, FUTEX_WAIT);
    asm.jmp(sleep);

    asm.bind(found);
    x86rt::push(asm, RAX);
    mov_r_imm(asm, RAX, -SEARCH, false);
    xadd(asm, IDLE, RAX);
    asm.bytes(&[0x48, 0xC1, 0xE8, 0x20]); // shr rax, 32
    alu_imm(asm, 7, Rm::R(RAX), 1);
    asm.jcc(CC_NE, last);
    asm.call(t.wake);
    asm.bind(last);
    x86rt::pop(asm, RDI);
    asm.call(t.task);
    mov_r_imm(asm, RAX, SEARCH, false);
    locked_add(asm, true, IDLE, RAX);
    asm.jmp(t.search);
}
