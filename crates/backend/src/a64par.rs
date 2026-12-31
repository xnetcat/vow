//! Threads on ARM64: `Par`, `Spawn` and the operations that synchronise, for Linux and macOS.
//! `x86par.rs` says how all of it works, the blocks, the records and their queues, the pool, and why
//! nothing is lost and nothing deadlocks. The routines here are the same, step by step, also on Windows
//! (`x86win/arm64.rs` says how a thread starts there, sleeps and ends). This
//! file says what is different: the order of memory, which x86-64 gives for free, how a thread sleeps, and
//! how it starts and ends. A program without threads has none of the code here.
//!
//! # A thread
//!
//! `x29` holds the address of the thread's block, on both systems and in the whole program. The block starts
//! with two words of zeros, so for whoever walks the stack `x29` is the last frame record, which is
//! what macOS asks for. Records are given to generated code relative to `x28`, the start of the
//! memory, so that the instructions for memory reach them.
//!
//! On Linux a thread is made with `clone`, and the kernel clears [`THREAD`] once nothing runs on its
//! stack any more. On macOS it is made with `pthread_create`, on a stack of ours, and [`THREAD`] is what
//! `pthread_join` takes: whoever uses the block next waits there until the thread is gone. The thread writes
//! it itself, since it may be done before `pthread_create` returns to the thread that called it.
//!
//! # Sleeping
//!
//! [`wait`](Threads) and `wake` do what `futex` does, on Linux with it. macOS has no documented call that does it
//! on each version that programs run on. There the state has [`BUCKETS`] of threads that sleep, each a list behind a
//! mutex; the address of the word says which one. A thread takes the mutex, looks at the word, puts its block
//! into the list and sleeps at the condition variable of its block. A thread that wakes takes the mutex, too, so
//! either it finds the sleeper in the list, or the sleeper came later and sees the word as it is now.
//!
//! The functions of libSystem need stack and have locks of their own, which a full stack must not leave
//! taken: [`probe`] touches the stack below before one is called.
//!
//! # Memory order
//!
//! ARM64 may reorder any two accesses to different places that do not depend on each other. Every access to a word
//! that another thread may use at the same time says here which order it needs ([`Order`]), and
//! `docs/internals/arm64.md` has the table of these words with the reasons. Two rules are enough:
//!
//! - What is written before a store that releases is seen after a load that acquires and finds what was stored, also
//!   when other threads changed the word with atomic instructions in between.
//! - A store that releases and a later load that acquires stay in this order, at any two places. So of two
//!   threads that each write one word and then read the other's, one sees what the other wrote.

use crate::a64::{
    self, load, load_acquire, mov, pair, store, store_release, Asm, Cc, Else, Label, Logic, Mem, Order, Shift, Step, LR, SP, X16, X17, ZR,
};
use crate::a64low::MEMORY;
use crate::a64rt::{back, keep, Runtime, HANDLER_STACK};
use crate::x86par::{Records, Routine, CODE, DONE, OWNER_SLEEPS, RECORDS, ROUTINES, STATUS, THIEF};
use crate::x86win::arm64;

/// The register with the address of the thread's block.
pub(crate) const BLOCK: u8 = 29;

// The offsets in a block, after the 16 bytes of the frame record.
pub(crate) const OWN: i64 = 16;
/// The next block in the list.
const NEXT: i64 = 24;
const BUSY: i64 = 32;
/// What says that the thread before is gone; see above.
pub(crate) const THREAD: i64 = 40;
/// The record a new thread runs, or 0 for one of the pool, and `x28`.
pub(crate) const TASK: i64 = 48;
/// The lowest address of the stack, and its size.
pub(crate) const STACK: i64 = 64;
/// On macOS, while the thread sleeps: the word it sleeps at, or 0 once it was woken, and the next
/// block in the list.
const KEY: i64 = 80;
const LINK: i64 = 88;
const QUEUE: i64 = 128;
/// The condition variable, a `pthread_cond_t` of 48 bytes.
pub(crate) const CONDITION: i64 = 256;
/// The stack for the handler of `SIGSEGV`.
const HANDLER: i64 = 4096;
/// The first record.
const FIRST: i64 = HANDLER + HANDLER_STACK;

/// The bytes below a stack that cannot be touched. A frame that is larger touches the stack as it
/// grows (`a64opt.rs`).
pub(crate) const GUARD: i64 = 128 << 10;
/// The largest stack, also when there is no limit for the first thread.
const MAX_STACK: i64 = 256 << 20;
/// The largest size of a page there is.
const PAGE: i64 = 1 << 16;
/// What [`probe`] makes sure of: more than the functions of libSystem called here need. `stack.rs` counts it, and what is pushed before.
pub(crate) const ROOM: i64 = 16 << 10;

// What all threads share, by its place in the state: the list of blocks, whether the pool was started,
// and words that threads change often, each in a cache line of its own.
const BLOCKS: u64 = 1024;
const POOL: u64 = 1032;
/// On Linux and Windows, not 0 if the processor has the atomic instructions of ARMv8.1.
const SINGLE: u64 = 1040;
const IDLE: u64 = 1152;
const TOKENS: u64 = 1280;
const OUT_LOCK: u64 = 1408;
const GROW_LOCK: u64 = 1536;
/// For the files that `a64mac.rs` makes up.
pub(crate) const FILES_LOCK: u64 = 1664;
/// The lists of threads that sleep: a `pthread_mutex_t` of 64 bytes, the first block, and the
/// address of the word where the next one goes.
pub(crate) const BUCKETS: u64 = 2048;
pub(crate) const BUCKET: i64 = 128;
pub(crate) const BUCKET_COUNT: i64 = 16;
pub(crate) const HEAD: i64 = 64;
pub(crate) const TAIL: i64 = 72;

/// How often a thread looks for something before it sleeps, some tens of nanoseconds each.
const SPINS: i64 = 400;
/// How many pauses it makes for a lock before it sleeps. It looks at the lock after one pause, then after two more, four
/// more, and so on up to [`LONGEST_PAUSE`]: whoever has the lock may take it several times before the cache line has to
/// go to another processor.
const LOCK_SPINS: i64 = 600;
const LONGEST_PAUSE: i64 = 64;
/// How often `Wait` looks at the word before it sleeps.
const WAIT_SPINS: i64 = 200;
/// The first and the longest time to sleep while waiting for a record, in nanoseconds.
const NAP: i64 = 50_000;
const LONGEST_NAP: i64 = 2_000_000;

/// One searches, one less sleeps.
const TO_SEARCH: i64 = (1 << 32) - 1;
const SEARCH: i64 = 1 << 32;

/// The labels of the code here.
#[derive(Clone, Copy)]
pub(crate) struct Threads {
    first: Label,
    /// `run(x0 = which, x1 = record)`, generated from the program.
    pub(crate) run: Label,
    /// The bytes of a record.
    size: i64,
    lock: Label,
    unlock: Label,
    /// `wait(x0 = pointer, x1 = 32 bits, x2 = nanoseconds, or 0 for no limit)` sleeps if the word is `x1`, and
    /// `wake(x0 = pointer, x1 > 0)` wakes so many of the threads that sleep there.
    wait: Label,
    wake: Label,
    /// Has a thread of the pool look for records.
    call: Label,
    take: Label,
    look: Label,
    task: Label,
    block: Label,
    launch: Label,
    search: Label,
    no_thread: Label,
}

impl Threads {
    pub(crate) fn new(asm: &mut Asm, records: &Records) -> Threads {
        let first = asm.labels(ROUTINES);
        let [run, lock, unlock, wait, wake, call, take, look, task, block, launch, search, no_thread] =
            std::array::from_fn(|_| asm.label());
        Threads {
            first,
            run,
            size: i64::from(records.size),
            lock,
            unlock,
            wait,
            wake,
            call,
            take,
            look,
            task,
            block,
            launch,
            search,
            no_thread,
        }
    }

    /// `wait` and `wake` ([`parking`]), and `lock` and `unlock`, for `x86mac.rs`.
    pub(crate) fn sleeping(&self) -> [Label; 4] {
        [self.wait, self.wake, self.lock, self.unlock]
    }

    pub(crate) fn label(&self, r: Routine) -> Label {
        self.first.after(r as usize)
    }

    /// The bytes of a block: whole pages.
    fn bytes(&self) -> i64 {
        (self.own() + self.size + PAGE - 1) & -PAGE
    }

    /// The record for the call of a spawned thread, in its own block.
    fn own(&self) -> i64 {
        FIRST + i64::from(RECORDS) * self.size
    }
}

// ---------------------------------------------------------------------------------------
// Atomic instructions

// ARMv8.1 has instructions for them, and each Mac does. On an Apple M4 a lock that is taken and given back takes 8 cycles with
// them, and 28 with a loop of a load and a store that fails if another thread wrote the word in between. On Linux and Windows
// [`SINGLE`] says at each of them whether the processor has the instructions; if not, it is the loop.

/// One of the two.
fn atomic(rt: &Runtime, asm: &mut Asm, single: impl FnOnce(&mut Asm), by_loop: impl FnOnce(&mut Asm)) {
    if rt.mac() {
        return single(asm);
    }
    let (old, done) = (asm.label(), asm.label());
    rt.state(asm, X17, SINGLE);
    asm.put(load(Mem::X, X17, X17, 0));
    asm.jump_zero(X17, old);
    single(asm);
    asm.jump(done);
    asm.bind(old);
    by_loop(asm);
    asm.bind(done);
}

/// `old` = the word at `n`, to which `by` is added, or which `by` replaces with `swap`. Destroys `x16` and `x17`.
#[allow(clippy::too_many_arguments)]
fn fetch(rt: &Runtime, asm: &mut Asm, swap: bool, wide: bool, n: u8, by: u8, old: u8, order: Order) {
    let single = |asm: &mut Asm| asm.put(a64::fetch(!swap, wide, order, by, old, n));
    atomic(rt, asm, single, |asm| {
        asm.put(a64::load_exclusive(wide, order, old, n));
        asm.put(if swap { mov(X16, by) } else { a64::add(X16, old, by) });
        asm.put(a64::store_exclusive(wide, order, X17, X16, n));
        asm.put(a64::again(X17, 3));
    });
}

/// `old` = the word at `n`, which becomes `new` if it was `expected`: then the flags say "equal". Destroys `x17`.
#[allow(clippy::too_many_arguments)]
fn exchange(rt: &Runtime, asm: &mut Asm, wide: bool, n: u8, expected: u8, new: u8, old: u8, order: Order) {
    let single = |asm: &mut Asm| {
        asm.put(mov(old, expected));
        asm.put(a64::compare_swap(wide, order, old, new, n));
        asm.put(a64::cmp(old, expected));
    };
    atomic(rt, asm, single, |asm| {
        let other = asm.label();
        asm.put(a64::load_exclusive(wide, order, old, n));
        asm.put(a64::cmp(old, expected));
        asm.jump_if(Cc::Ne, other);
        asm.put(a64::store_exclusive(wide, order, X17, new, n));
        asm.put(a64::again(X17, 4));
        asm.bind(other);
    });
}

/// Adds `k` to the word at `x9`, which is one of all threads: `x10` is what it was. Destroys `x11`.
fn add_shared(rt: &Runtime, asm: &mut Asm, wide: bool, k: i64, order: Order) {
    asm.mov_imm(11, k);
    fetch(rt, asm, false, wide, 9, 11, 10, order);
}

// ---------------------------------------------------------------------------------------
// Parts of routines

/// Fails here, before a lock is taken, if the stack is nearly full. Destroys `x16`.
pub(crate) fn probe(rt: &Runtime, asm: &mut Asm) {
    if rt.windows() {
        return arm64::probe(asm);
    }
    asm.add_imm(X16, SP, -ROOM);
    asm.put(load(Mem::X, ZR, X16, 0));
}

/// Saves the registers, in pairs, above `room` bytes, and [`leave`] takes them back.
fn enter(asm: &mut Asm, room: i64, regs: &[(u8, u8)]) {
    asm.add_imm(SP, SP, -(room + 16 * regs.len() as i64));
    (0..).zip(regs).for_each(|(k, (r, s))| keep(asm, *r, *s, room + 16 * k));
}

fn leave(asm: &mut Asm, room: i64, regs: &[(u8, u8)]) {
    (0..).zip(regs).for_each(|(k, (r, s))| back(asm, *r, *s, room + 16 * k));
    asm.add_imm(SP, SP, room + 16 * regs.len() as i64);
    asm.put(a64::RET);
}

/// From the queue word in `x11`: `x12` = the records in use, `x13` = those taken; and compares: "lower" is that
/// there is one to take.
fn split(asm: &mut Asm) {
    asm.put(a64::extract(false, 12, 11, 0, 16));
    asm.put(a64::extract(false, 13, 11, 16, 16));
    asm.put(a64::cmp(13, 12));
}

/// Takes the oldest record of the block `x9`, whose queue word is at `x10` and was `x11` ([`split`]), and goes to
/// `lost` if the word has changed. `x0` = the record.
fn take(rt: &Runtime, asm: &mut Asm, lost: Label) {
    asm.add_imm(14, 11, 1 << 16);
    exchange(rt, asm, true, 10, 11, 14, 15, Order::Acquire);
    asm.jump_if(Cc::Ne, lost);
    asm.mov_imm(14, rt.threads().size);
    asm.put(a64::madd(false, 0, 13, 14, 9));
    asm.add_imm(0, 0, FIRST);
    asm.put(store(Mem::X, BLOCK, 0, i64::from(THIEF)));
}

/// Adds `k` to the queue word of this thread, which no other thread changes now: all its records are taken.
fn add_own(asm: &mut Asm, k: i64) {
    asm.put(load(Mem::X, 9, BLOCK, QUEUE));
    asm.mov_imm(10, k);
    asm.put(a64::add(9, 9, 10));
    asm.put(store(Mem::X, 9, BLOCK, QUEUE));
}

/// Gives the block at `n` back. Destroys `x9`.
fn not_busy(asm: &mut Asm, n: u8) {
    asm.add_imm(9, n, BUSY);
    asm.put(store_release(true, ZR, 9));
}

/// `lock` or `unlock` for one of the locks here. Destroys what a call may.
fn on_lock(rt: &Runtime, asm: &mut Asm, routine: Label, lock: u64) {
    rt.state(asm, 0, lock);
    asm.call(routine);
}

/// The same between two instructions of a routine: `x0`-`x5` stay.
fn on_lock_within(rt: &Runtime, asm: &mut Asm, routine: Label, lock: u64) {
    asm.add_imm(SP, SP, -48);
    (0..3).for_each(|k| keep(asm, 2 * k, 2 * k + 1, 16 * i64::from(k)));
    on_lock(rt, asm, routine, lock);
    (0..3).for_each(|k| back(asm, 2 * k, 2 * k + 1, 16 * i64::from(k)));
    asm.add_imm(SP, SP, 48);
}

/// Takes the lock at this place of the state; `x0`-`x5` stay. The caller has made sure of the stack ([`probe`]).
pub(crate) fn lock(rt: &Runtime, asm: &mut Asm, at: u64) {
    on_lock_within(rt, asm, rt.threads().lock, at);
}

/// Gives it back; `x0`-`x5` stay.
pub(crate) fn unlock(rt: &Runtime, asm: &mut Asm, at: u64) {
    on_lock_within(rt, asm, rt.threads().unlock, at);
}

/// `outer` calls `inner`, with the same operands and result, while it has the lock.
fn with_lock(rt: &Runtime, asm: &mut Asm, at: u64, outer: Label, inner: Label) {
    asm.bind(outer);
    probe(rt, asm);
    asm.put(pair(false, LR, ZR, SP, -16, Step::Before));
    lock(rt, asm, at);
    asm.call(inner);
    unlock(rt, asm, at);
    asm.put(pair(true, LR, ZR, SP, 16, Step::After));
    asm.put(a64::RET);
}

/// Takes the lock of the output for ever, on the way out of the program.
pub(crate) fn last_output(rt: &Runtime, asm: &mut Asm) {
    on_lock(rt, asm, rt.threads().lock, OUT_LOCK);
}

// ---------------------------------------------------------------------------------------
// The start, and the routines

/// At the start of the program, after the memory was set up: the block of the first thread.
pub(crate) fn start(rt: &mut Runtime, asm: &mut Asm) {
    let t = rt.threads();
    asm.mov_imm(1, t.bytes());
    rt.map(asm, 3); // PROT_READ | PROT_WRITE
    asm.jump_if(Cc::Hs, t.no_thread);
    asm.put(mov(BLOCK, 0));
    if rt.mac() {
        // The buckets, then the condition variable of the block.
        let bucket = asm.label();
        rt.state(asm, 19, BUCKETS);
        asm.mov_imm(20, BUCKET_COUNT);
        asm.bind(bucket);
        asm.add_imm(9, 19, HEAD);
        asm.put(store(Mem::X, 9, 19, TAIL));
        asm.put(mov(0, 19));
        asm.mov_imm(1, 0);
        rt.function(asm, "_pthread_mutex_init");
        asm.add_imm(19, 19, BUCKET);
        asm.add_imm(20, 20, -1);
        asm.jump_not_zero(20, bucket);
        condition(rt, asm, BLOCK);
    }
    asm.mov_imm(9, 1);
    asm.put(store(Mem::X, 9, BLOCK, BUSY));
    rt.state(asm, 10, BLOCKS);
    asm.put(store(Mem::X, BLOCK, 10, 0));
    rt.state(asm, 10, IDLE);
    asm.put(store(Mem::X, 9, 10, 0)); // the first push starts the pool
}

/// Sets [`SINGLE`] from what the kernel put above the stack: the number of the arguments, these, 0, the environment, 0, and then
/// pairs of a number and a value up to one with the number 0. `sp` is as it was when the program began. Windows is asked.
pub(crate) fn single_instructions(rt: &mut Runtime, asm: &mut Asm) {
    const AT_HWCAP: u64 = 16;
    const HWCAP_ATOMICS: u64 = 1 << 8;
    if rt.windows() {
        arm64::features(rt, asm);
        asm.put(a64::logic_imm(Logic::And, 11, 11, HWCAP_ATOMICS));
        rt.state(asm, 9, SINGLE);
        return asm.put(store(Mem::X, 11, 9, 0));
    }
    let (environment, pairs, done) = (asm.label(), asm.label(), asm.label());
    asm.put(load(Mem::X, 9, SP, 0));
    asm.add_imm(10, SP, 16);
    asm.put(a64::addsub(false, false, 9, 10, 9, Shift::Lsl, 3));
    asm.bind(environment);
    asm.put(load(Mem::X, 10, 9, 0));
    asm.add_imm(9, 9, 8);
    asm.jump_not_zero(10, environment);
    asm.bind(pairs);
    asm.put(pair(true, 10, 11, 9, 16, Step::After));
    asm.jump_zero(10, done);
    asm.put(a64::cmp_imm(10, AT_HWCAP));
    asm.jump_if(Cc::Ne, pairs);
    asm.put(a64::logic_imm(Logic::And, 11, 11, HWCAP_ATOMICS));
    rt.state(asm, 9, SINGLE);
    asm.put(store(Mem::X, 11, 9, 0));
    asm.bind(done);
}

/// Makes the condition variable of the block `r`.
fn condition(rt: &mut Runtime, asm: &mut Asm, r: u8) {
    asm.add_imm(0, r, CONDITION);
    asm.mov_imm(1, 0);
    rt.function(asm, "_pthread_cond_init");
}

pub(crate) fn routines(rt: &mut Runtime, asm: &mut Asm) {
    let t = rt.threads();
    let labels = rt.labels;
    if rt.uses.prints() {
        with_lock(rt, asm, OUT_LOCK, labels.out, labels.raw_out);
        with_lock(rt, asm, OUT_LOCK, labels.flush, labels.raw_flush);
    }
    if rt.uses.grow {
        with_lock(rt, asm, GROW_LOCK, labels.grow, labels.raw_grow);
    }
    locks(rt, asm);
    if rt.linux() {
        futex(rt, asm);
    } else if rt.windows() {
        address(rt, asm);
    } else {
        parking(rt, asm);
    }
    if rt.uses.memory {
        operations(rt, asm);
    }
    asm.bind(t.label(Routine::SetOwn));
    asm.put(store(Mem::X, 0, BLOCK, OWN));
    asm.put(a64::RET);
    if rt.uses.threads() {
        blocks(rt, asm);
    }
    if rt.uses.par {
        queue(rt, asm);
        done(rt, asm);
        pool(rt, asm);
    }
    if rt.uses.spawn {
        asm.bind(t.label(Routine::Fresh));
        asm.put(pair(false, LR, ZR, SP, -16, Step::Before));
        asm.call(t.block);
        asm.jump_zero(0, t.no_thread);
        asm.add_imm(0, 0, t.own());
        asm.put(a64::sub(0, 0, MEMORY));
        asm.put(pair(true, LR, ZR, SP, 16, Step::After));
        asm.put(a64::RET);

        asm.bind(t.label(Routine::Start));
        asm.put(pair(false, LR, ZR, SP, -16, Step::Before));
        asm.put(a64::add(1, 0, MEMORY));
        asm.add_imm(0, 1, -t.own());
        asm.call(t.launch);
        asm.jump_not_zero(0, t.no_thread);
        asm.put(pair(true, LR, ZR, SP, 16, Step::After));
        asm.put(a64::RET);
    }
    asm.bind(t.no_thread);
    rt.flush_last(asm, false);
    // `StackUse::for_the_code`: how long the text is, and the text.
    asm.address(9, rt.thread_stack);
    asm.put(load(Mem::X, 2, 9, 8));
    asm.add_imm(1, 9, 16);
    rt.write_error(asm);
    asm.mov_imm(0, 134);
    rt.exit(asm);
}

/// `lock(x0)` and `unlock(x0)`, both of a pointer.
fn locks(rt: &Runtime, asm: &mut Asm) {
    let t = rt.threads();
    let (spin, slow, pause, sleep) = (asm.label(), asm.label(), asm.label(), asm.label());
    let (again, got) = (asm.label(), asm.label());
    asm.bind(t.lock);
    asm.mov_imm(9, LOCK_SPINS);
    asm.mov_imm(10, 1);
    asm.mov_imm(12, 1);
    asm.bind(spin);
    exchange(rt, asm, false, 0, ZR, 10, 11, Order::Acquire);
    asm.jump_if(Cc::Eq, got);
    asm.bind(slow);
    asm.put(mov(13, 12));
    asm.bind(pause);
    asm.put(a64::PAUSE);
    asm.add_imm(13, 13, -1);
    asm.jump_not_zero(13, pause);
    asm.put(a64::addsub(true, true, 9, 9, 12, Shift::Lsl, 0));
    asm.jump_if(Cc::Le, sleep);
    asm.put(a64::add(12, 12, 12));
    asm.mov_imm(13, LONGEST_PAUSE);
    asm.put(a64::cmp(12, 13));
    asm.put(a64::select(Else::Same, 12, 12, 13, Cc::Lt));
    asm.put(load(Mem::W, 11, 0, 0));
    asm.jump_not_zero(11, slow);
    asm.jump(spin);
    asm.bind(sleep);
    let regs = [(19, LR)];
    enter(asm, 0, &regs);
    asm.put(mov(19, 0));
    asm.bind(again);
    asm.mov_imm(10, 2);
    fetch(rt, asm, true, false, 19, 10, 11, Order::Acquire);
    let mine = asm.label();
    asm.jump_zero(11, mine);
    asm.put(mov(0, 19));
    asm.mov_imm(1, 2);
    asm.mov_imm(2, 0);
    asm.call(t.wait);
    asm.jump(again);
    asm.bind(mine);
    leave(asm, 0, &regs);
    asm.bind(got);
    asm.put(a64::RET);

    // The word may be gone once it is 0: only its address is used from there on.
    let free = asm.label();
    asm.bind(t.unlock);
    fetch(rt, asm, true, false, 0, ZR, 11, Order::Release);
    asm.put(a64::cmp_imm(11, 2));
    asm.jump_if(Cc::Ne, free);
    asm.mov_imm(1, 1);
    asm.jump(t.wake);
    asm.bind(free);
    asm.put(a64::RET);
}

/// `wait` and `wake` on Linux.
fn futex(rt: &Runtime, asm: &mut Asm) {
    let t = rt.threads();
    let call = |asm: &mut Asm, operation: i64| {
        asm.put(mov(2, 1));
        asm.mov_imm(1, operation | 128); // of this process only
        rt.svc(asm, 98);
    };
    asm.bind(t.wait);
    asm.mov_imm(9, 1_000_000_000);
    asm.put(a64::udiv(10, 2, 9));
    asm.put(a64::madd(true, 11, 10, 9, 2));
    asm.put(pair(false, 10, 11, SP, -16, Step::Before)); // struct timespec
    asm.add_imm(3, SP, 0);
    asm.put(a64::cmp_imm(2, 0));
    asm.put(a64::select(Else::Same, 3, 3, ZR, Cc::Ne));
    call(asm, 0);
    asm.add_imm(SP, SP, 16);
    asm.put(a64::RET);
    asm.bind(t.wake);
    call(asm, 1);
    asm.put(a64::RET);
}

/// `wait` and `wake` on Windows, which has calls that do it (`park` in `system.rt`).
fn address(rt: &mut Runtime, asm: &mut Asm) {
    let t = rt.threads();
    asm.bind(t.wait);
    probe(rt, asm);
    asm.mov_imm(9, 1_000_000_000);
    asm.put(a64::udiv(10, 2, 9));
    asm.put(a64::madd(true, 11, 10, 9, 2));
    asm.put(pair(false, LR, ZR, SP, -32, Step::Before));
    keep(asm, 10, 11, 16); // struct timespec
    asm.add_imm(3, SP, 16);
    asm.put(a64::cmp_imm(2, 0));
    asm.put(a64::select(Else::Same, 3, 3, ZR, Cc::Ne));
    asm.put(mov(2, 1));
    arm64::call(rt, asm, "park");
    asm.put(pair(true, LR, ZR, SP, 32, Step::After));
    asm.put(a64::RET);
    asm.bind(t.wake);
    probe(rt, asm);
    asm.put(mov(2, 1));
    let l = arm64::bridged(rt, "wake");
    asm.jump(l);
}

/// `wait` and `wake` on macOS; see "Sleeping" above.
pub(crate) fn parking(rt: &mut Runtime, asm: &mut Asm) {
    let t = rt.threads();
    // x19 = the word, x20 = the second operand, x21 = the bucket, with its mutex taken
    let regs = [(19, 20), (21, 22), (LR, ZR)];
    let begin = |rt: &mut Runtime, asm: &mut Asm| {
        asm.put(a64::logic(Logic::Eor, false, 9, 19, 19, Shift::Lsr, 7));
        asm.put(a64::extract(false, 9, 9, 3, BUCKET_COUNT.ilog2() as u8));
        rt.state(asm, 21, BUCKETS);
        asm.put(a64::addsub(false, false, 21, 21, 9, Shift::Lsl, BUCKET.ilog2() as u8));
        asm.put(mov(0, 21));
        rt.function(asm, "_pthread_mutex_lock");
    };
    // x9 = the block that the word at x22 leads to; `x22` is the next such word otherwise.
    let unlink = |asm: &mut Asm| {
        let inner = asm.label();
        asm.put(load(Mem::X, 10, 9, LINK));
        asm.put(store(Mem::X, 10, 22, 0));
        asm.jump_not_zero(10, inner);
        asm.put(store(Mem::X, 22, 21, TAIL));
        asm.bind(inner);
    };
    let end = |rt: &mut Runtime, asm: &mut Asm| {
        asm.put(mov(0, 21));
        rt.function(asm, "_pthread_mutex_unlock");
    };

    let (sleep, limited, slept, find, other, out) = (asm.label(), asm.label(), asm.label(), asm.label(), asm.label(), asm.label());
    asm.bind(t.wait);
    probe(rt, asm);
    enter(asm, 16, &regs);
    asm.put(mov(19, 0));
    asm.put(mov(20, 1));
    asm.put(mov(22, 2));
    let forever = asm.label();
    asm.jump_zero(22, forever);
    // The time when it ends, as `pthread_cond_timedwait` wants it.
    asm.mov_imm(0, 0); // CLOCK_REALTIME
    asm.add_imm(1, SP, 0);
    rt.function(asm, "_clock_gettime");
    back(asm, 9, 10, 0);
    asm.mov_imm(11, 1_000_000_000);
    asm.put(a64::udiv(12, 22, 11));
    asm.put(a64::add(9, 9, 12));
    asm.put(a64::madd(true, 12, 12, 11, 22));
    asm.put(a64::add(10, 10, 12));
    asm.put(a64::cmp(10, 11));
    asm.put(a64::sub(12, 10, 11));
    asm.put(a64::select(Else::Same, 10, 12, 10, Cc::Hs));
    asm.put(a64::select(Else::Inc, 9, 9, 9, Cc::Lo));
    keep(asm, 9, 10, 0);
    asm.bind(forever);
    begin(rt, asm);
    asm.put(load(Mem::W, 9, 19, 0));
    asm.put(a64::extract(false, 10, 20, 0, 32));
    asm.put(a64::cmp(9, 10));
    asm.jump_if(Cc::Ne, out);
    asm.put(pair(false, 19, ZR, BLOCK, KEY, Step::None));
    asm.put(load(Mem::X, 9, 21, TAIL));
    asm.put(store(Mem::X, BLOCK, 9, 0));
    asm.add_imm(9, BLOCK, LINK);
    asm.put(store(Mem::X, 9, 21, TAIL));
    asm.bind(sleep);
    asm.add_imm(0, BLOCK, CONDITION);
    asm.put(mov(1, 21));
    asm.jump_not_zero(22, limited);
    rt.function(asm, "_pthread_cond_wait");
    asm.jump(slept);
    asm.bind(limited);
    asm.add_imm(2, SP, 0);
    rt.function(asm, "_pthread_cond_timedwait");
    asm.bind(slept);
    asm.put(load(Mem::X, 9, BLOCK, KEY));
    asm.jump_zero(9, out);
    asm.put(a64::extract(false, 0, 0, 0, 32));
    asm.jump_zero(0, sleep); // woken by nobody
                             // Too late: out of the list.
    asm.add_imm(22, 21, HEAD);
    asm.bind(find);
    asm.put(load(Mem::X, 9, 22, 0));
    asm.put(a64::cmp(9, BLOCK));
    asm.jump_if(Cc::Ne, other);
    unlink(asm);
    asm.jump(out);
    asm.bind(other);
    asm.add_imm(22, 9, LINK);
    asm.jump(find);
    asm.bind(out);
    end(rt, asm);
    leave(asm, 16, &regs);

    let (each, other, last) = (asm.label(), asm.label(), asm.label());
    asm.bind(t.wake);
    probe(rt, asm);
    enter(asm, 0, &regs);
    asm.put(mov(19, 0));
    asm.put(mov(20, 1));
    begin(rt, asm);
    asm.add_imm(22, 21, HEAD);
    asm.bind(each);
    asm.put(load(Mem::X, 9, 22, 0));
    asm.jump_zero(9, last);
    asm.put(load(Mem::X, 10, 9, KEY));
    asm.put(a64::cmp(10, 19));
    asm.jump_if(Cc::Ne, other);
    unlink(asm);
    asm.put(store(Mem::X, ZR, 9, KEY));
    asm.add_imm(0, 9, CONDITION);
    rt.function(asm, "_pthread_cond_signal");
    asm.add_imm(20, 20, -1);
    asm.jump_not_zero(20, each);
    asm.jump(last);
    asm.bind(other);
    asm.add_imm(22, 9, LINK);
    asm.jump(each);
    asm.bind(last);
    end(rt, asm);
    leave(asm, 0, &regs);
}

/// The operations of the IR on a word of the memory.
fn operations(rt: &Runtime, asm: &mut Asm) {
    let t = rt.threads();
    let word = |asm: &mut Asm| {
        asm.mov_imm(9, 8);
        rt.check(asm, 0);
        asm.put(a64::add(0, 0, MEMORY));
    };
    asm.bind(t.label(Routine::Lock));
    word(asm);
    asm.jump(t.lock);
    asm.bind(t.label(Routine::Unlock));
    word(asm);
    asm.jump(t.unlock);

    let (look, changed) = (asm.label(), asm.label());
    asm.bind(t.label(Routine::Wait));
    word(asm);
    if rt.uses.prints() {
        asm.put(pair(false, 0, 1, SP, -32, Step::Before));
        keep(asm, LR, 2, 16);
        asm.call(rt.labels.flush);
        back(asm, LR, 2, 16);
        asm.put(pair(true, 0, 1, SP, 32, Step::After));
    }
    // What is awaited is often about to happen. Only the low half counts.
    asm.mov_imm(10, WAIT_SPINS);
    asm.put(a64::extract(false, 1, 1, 0, 32));
    asm.bind(look);
    asm.put(load(Mem::W, 9, 0, 0));
    asm.put(a64::cmp(9, 1));
    asm.jump_if(Cc::Ne, changed);
    asm.put(a64::PAUSE);
    asm.add_imm(10, 10, -1);
    asm.jump_not_zero(10, look);
    // There 0 is no limit, and here a negative one.
    asm.jump_zero(2, changed);
    asm.put(a64::cmp_imm(2, 0));
    asm.put(a64::select(Else::Same, 2, ZR, 2, Cc::Lt));
    asm.jump(t.wait);
    asm.bind(changed);
    asm.put(a64::RET);

    // Not over what `futex` takes, which has 32 bits with a sign.
    asm.bind(t.label(Routine::Wake));
    word(asm);
    asm.mov_imm(9, i64::from(i32::MAX));
    asm.put(a64::cmp(1, 9));
    asm.put(a64::select(Else::Same, 1, 1, 9, Cc::Lt));
    asm.put(a64::cmp_imm(1, 0));
    asm.jump_if(Cc::Gt, t.wake);
    asm.put(a64::RET);
}

/// `block() -> x0`: a block that is free or new, now busy; 0 if there is no memory. `launch(x0 = block,
/// x1 = record or 0) -> x0`: starts a thread on it that runs the record, or one for the pool; 0, or something
/// else if that fails.
fn blocks(rt: &mut Runtime, asm: &mut Asm) {
    let t = rt.threads();
    let (each, next, new, insert, failed) = (asm.label(), asm.label(), asm.label(), asm.label(), asm.label());
    let (taken, out) = (asm.label(), asm.label());
    let regs = [(19, 20), (21, LR)];
    asm.bind(t.block);
    probe(rt, asm);
    enter(asm, 16, &regs);
    rt.state(asm, 9, BLOCKS);
    asm.put(load_acquire(true, 19, 9));
    asm.bind(each);
    asm.put(load(Mem::X, 9, 19, BUSY));
    asm.jump_not_zero(9, next);
    asm.add_imm(9, 19, BUSY);
    asm.mov_imm(10, 1);
    exchange(rt, asm, true, 9, ZR, 10, 11, Order::Acquire);
    asm.jump_if(Cc::Ne, next);
    // Its last thread may still be on its way out.
    if rt.linux() {
        asm.put(load(Mem::W, 9, 19, THREAD));
        asm.jump_zero(9, taken);
        not_busy(asm, 19);
    } else if rt.windows() {
        // It has a stack of its own from Windows, and has left this block to others when it says so.
        asm.jump(taken);
    } else {
        asm.put(load(Mem::X, 0, 19, THREAD));
        asm.jump_zero(0, taken);
        asm.mov_imm(1, 0);
        rt.function(asm, "_pthread_join");
        asm.put(store(Mem::X, ZR, 19, THREAD));
        asm.jump(taken);
    }
    asm.bind(next);
    asm.put(load(Mem::X, 19, 19, NEXT));
    asm.jump_not_zero(19, each);
    asm.jump(new);
    asm.bind(taken);
    asm.put(store(Mem::X, ZR, 19, OWN));
    asm.put(mov(0, 19));
    asm.jump(out);

    asm.bind(new);
    if rt.windows() {
        asm.mov_imm(1, t.bytes());
        rt.map(asm, 3); // PROT_READ | PROT_WRITE
        asm.jump_if(Cc::Hs, failed);
        asm.put(mov(19, 0));
    } else {
        block_with_stack(rt, asm, failed);
    }
    asm.mov_imm(9, 1);
    asm.put(store(Mem::X, 9, 19, BUSY));
    rt.state(asm, 9, BLOCKS);
    asm.put(load(Mem::X, 10, 9, 0));
    asm.bind(insert);
    asm.put(store(Mem::X, 10, 19, NEXT));
    exchange(rt, asm, true, 9, 10, 19, 11, Order::Release);
    asm.put(mov(10, 11));
    asm.jump_if(Cc::Ne, insert);
    asm.put(mov(0, 19));
    asm.jump(out);
    asm.bind(failed);
    asm.mov_imm(0, 0);
    asm.bind(out);
    leave(asm, 16, &regs);

    if rt.windows() {
        return on_windows(rt, asm);
    }
    launch(rt, asm);
}

/// `launch`, and what a thread does, on Windows.
fn on_windows(rt: &mut Runtime, asm: &mut Asm) {
    let t = rt.threads();
    let regs = [(19, LR)];
    let started = asm.label();
    asm.bind(t.launch);
    probe(rt, asm);
    enter(asm, 0, &regs);
    asm.put(mov(19, 0));
    arm64::launch_thread(rt, asm);
    asm.jump_zero(0, started);
    not_busy(asm, 19);
    asm.bind(started);
    leave(asm, 0, &regs);

    let pieces = arm64::child(rt, asm);
    if rt.uses.foreign {
        asm.call(rt.foreign.thread);
    }
    run_task(rt, asm);
    if rt.uses.spawn {
        arm64::exit_thread(rt, asm);
    }
    asm.put(a64::UDF);
    arm64::end_of_start(rt, asm, pieces);
}

/// The first call of a new thread, whose block is in `x29`: the pool, or that of a spawned thread, behind which nobody needs the block.
fn run_task(rt: &mut Runtime, asm: &mut Asm) {
    let t = rt.threads();
    asm.put(pair(true, 0, MEMORY, BLOCK, TASK, Step::None));
    if rt.uses.par {
        asm.jump_zero(0, t.search);
    }
    if rt.uses.spawn {
        asm.put(a64::sub(1, 0, MEMORY));
        asm.put(load(Mem::W, 0, 0, i64::from(CODE)));
        asm.call(t.run);
        not_busy(asm, BLOCK);
        asm.mov_imm(0, 0);
    }
}

/// `x19` = a new block with a stack below it, on Linux and macOS. `x20` and `x21` and 16 bytes at `sp` are free. Goes to `failed` if there is no
/// memory.
fn block_with_stack(rt: &mut Runtime, asm: &mut Asm, failed: Label) {
    let t = rt.threads();
    // The stack: as large as it has to be, if that is known, else as that of the first thread may become.
    let known = asm.label();
    asm.address(9, rt.thread_stack);
    asm.put(load(Mem::X, 20, 9, 0));
    asm.jump_not_zero(20, known);
    asm.mov_imm(0, 3); // RLIMIT_STACK
    asm.add_imm(1, SP, 0);
    if rt.linux() {
        rt.svc(asm, 163); // getrlimit
    } else {
        rt.function(asm, "_getrlimit");
    }
    asm.put(load(Mem::X, 20, SP, 0));
    asm.mov_imm(9, MAX_STACK);
    asm.put(a64::cmp(20, 9)); // unsigned: no limit is the largest number
    asm.put(a64::select(Else::Same, 20, 20, 9, Cc::Lo));
    asm.add_imm(20, 20, PAGE - 1);
    asm.put(a64::logic_imm(Logic::And, 20, 20, -PAGE as u64));
    asm.bind(known);
    asm.add_imm(1, 20, GUARD + t.bytes());
    rt.map(asm, 0); // PROT_NONE
    asm.jump_if(Cc::Hs, failed);
    asm.add_imm(21, 0, GUARD);
    asm.put(mov(0, 21));
    asm.add_imm(1, 20, t.bytes());
    asm.mov_imm(2, 3);
    rt.protect(asm);
    asm.jump_not_zero(0, failed);
    if rt.linux() {
        // No huge pages: a thread that needs little must not take 2 MiB.
        asm.put(mov(0, 21));
        asm.add_imm(1, 20, t.bytes());
        asm.mov_imm(2, 15); // MADV_NOHUGEPAGE
        rt.svc(asm, 233); // madvise
    }
    asm.put(a64::add(19, 21, 20));
    asm.put(pair(false, 21, 20, 19, STACK, Step::None));
    if !rt.linux() {
        condition(rt, asm, 19);
    }
}

/// `launch`, and what a thread does, on Linux and macOS.
fn launch(rt: &mut Runtime, asm: &mut Asm) {
    let t = rt.threads();
    let (child, started) = (asm.label(), asm.label());
    const ATTRIBUTES: i64 = 64; // pthread_attr_t
    asm.bind(t.launch);
    probe(rt, asm);
    let regs = [(19, LR)];
    enter(asm, ATTRIBUTES + 16, &regs);
    asm.put(mov(19, 0));
    asm.put(pair(false, 1, MEMORY, 19, TASK, Step::None));
    if rt.linux() {
        // clone(flags, stack, where the kernel writes the thread's number, no thread pointer, where it clears it)
        asm.put(mov(1, 19));
        asm.add_imm(2, 19, THREAD);
        asm.mov_imm(3, 0);
        asm.put(mov(4, 2));
        // VM | FS | FILES | SIGHAND | THREAD | SYSVSEM | PARENT_SETTID | CHILD_CLEARTID
        asm.mov_imm(0, 0x35_0F00);
        rt.svc(asm, 220);
        asm.jump_zero(0, child);
        asm.put(a64::logic_imm(Logic::And, 0, 0, 1 << 63));
    } else {
        asm.add_imm(0, SP, 0);
        rt.function(asm, "_pthread_attr_init");
        asm.add_imm(0, SP, 0);
        asm.put(pair(true, 1, 2, 19, STACK, Step::None));
        rt.function(asm, "_pthread_attr_setstack");
        asm.add_imm(0, SP, ATTRIBUTES);
        asm.add_imm(1, SP, 0);
        asm.address(2, child);
        asm.put(mov(3, 19));
        rt.function(asm, "_pthread_create");
        asm.put(a64::extract(false, 0, 0, 0, 32));
    }
    asm.jump_zero(0, started);
    not_busy(asm, 19);
    asm.bind(started);
    leave(asm, ATTRIBUTES + 16, &regs);

    // The new thread. On Linux `sp` is its block; on macOS that is the operand.
    asm.bind(child);
    if rt.linux() {
        asm.add_imm(BLOCK, SP, 0);
    } else {
        asm.put(pair(false, MEMORY, BLOCK, SP, -32, Step::Before));
        keep(asm, LR, ZR, 16);
        asm.put(mov(BLOCK, 0));
        rt.function(asm, "_pthread_self");
        asm.put(store(Mem::X, 0, BLOCK, THREAD));
    }
    asm.add_imm(9, BLOCK, HANDLER);
    rt.signal_stack(asm);
    if rt.uses.foreign {
        asm.call(rt.foreign.thread);
    }
    run_task(rt, asm);
    if rt.uses.spawn {
        if rt.linux() {
            // Nothing uses the stack from here on.
            rt.svc(asm, 93); // exit, of this thread
        } else {
            back(asm, LR, ZR, 16);
            asm.put(pair(true, MEMORY, BLOCK, SP, 32, Step::After));
            asm.put(a64::RET);
        }
    }
    asm.put(a64::UDF);
}

/// `Open`, `Push` and `Pop`; and `take() -> x0`, a record of any other thread or 0, and `look`, the same without taking
/// it.
fn queue(rt: &Runtime, asm: &mut Asm) {
    let t = rt.threads();
    let full = asm.label();
    asm.bind(t.label(Routine::Open));
    asm.put(load(Mem::H, 9, BLOCK, QUEUE)); // the records in use
    asm.put(a64::add(0, 0, 9));
    asm.put(a64::cmp_imm(0, RECORDS as u64));
    asm.mov_imm(0, 0);
    asm.jump_if(Cc::Hi, full);
    asm.mov_imm(10, t.size);
    asm.put(a64::madd(false, 0, 9, 10, BLOCK));
    asm.add_imm(0, 0, FIRST);
    asm.put(a64::sub(0, 0, MEMORY));
    asm.bind(full);
    asm.put(a64::RET);

    let quiet = asm.label();
    asm.bind(t.label(Routine::Push));
    asm.add_imm(9, BLOCK, QUEUE);
    fetch(rt, asm, false, true, 9, 0, 10, Order::Release);
    rt.state(asm, 9, IDLE);
    asm.put(load_acquire(true, 10, 9));
    asm.put(a64::extract(false, 11, 10, 0, 32));
    asm.jump_zero(11, quiet);
    asm.put(a64::shift_imm(Shift::Lsr, 11, 10, 32));
    asm.jump_zero(11, t.call);
    asm.bind(quiet);
    asm.put(a64::RET);

    let gone = asm.label();
    asm.bind(t.label(Routine::Pop));
    asm.mov_imm(0, 0);
    asm.add_imm(9, BLOCK, QUEUE);
    asm.put(load(Mem::X, 11, 9, 0));
    split(asm);
    asm.jump_if(Cc::Hs, gone);
    asm.mov_imm(10, -1);
    fetch(rt, asm, false, true, 9, 10, 11, Order::None);
    split(asm);
    asm.put(a64::cset(0, Cc::Lo));
    asm.jump_if(Cc::Lo, gone);
    // Taken in between, and now they are all taken: no one else changes the word.
    add_own(asm, 1);
    asm.bind(gone);
    asm.put(a64::RET);

    for (label, takes) in [(t.take, true), (t.look, false)] {
        let (next, this, none) = (asm.label(), asm.label(), asm.label());
        asm.bind(label);
        asm.put(mov(9, BLOCK));
        asm.bind(next);
        asm.put(load(Mem::X, 9, 9, NEXT));
        asm.jump_not_zero(9, this);
        rt.state(asm, 9, BLOCKS);
        asm.put(load_acquire(true, 9, 9));
        asm.bind(this);
        asm.mov_imm(0, 0);
        asm.put(a64::cmp(9, BLOCK));
        asm.jump_if(Cc::Eq, none);
        asm.add_imm(10, 9, QUEUE);
        asm.put(load_acquire(true, 11, 10));
        split(asm);
        asm.jump_if(Cc::Hs, next);
        if takes {
            take(rt, asm, next);
        } else {
            asm.put(mov(0, 9));
        }
        asm.bind(none);
        asm.put(a64::RET);
    }
}

/// `task(x0 = pointer to a record this thread has taken)`: runs it and says so. Then `Await`.
fn done(rt: &Runtime, asm: &mut Asm) {
    let t = rt.threads();
    let awake = asm.label();
    let regs = [(19, LR)];
    asm.bind(t.task);
    enter(asm, 0, &regs);
    asm.put(mov(19, 0));
    asm.put(a64::sub(1, 0, MEMORY));
    asm.put(load(Mem::W, 0, 0, i64::from(CODE)));
    asm.call(t.run);
    add_own(asm, 1 << 32);
    asm.add_imm(0, 19, i64::from(STATUS));
    asm.mov_imm(9, i64::from(DONE));
    fetch(rt, asm, true, false, 0, 9, 10, Order::Release);
    asm.put(a64::cmp_imm(10, OWNER_SLEEPS as u64));
    asm.jump_if(Cc::Ne, awake);
    asm.mov_imm(1, 1);
    // The owner may be gone from there already: then this wakes no one, or someone who looks again.
    asm.call(t.wake);
    asm.bind(awake);
    leave(asm, 0, &regs);

    // x19 = the record, x20 = how often it still looks, x21 = the time to sleep, x22 = where the status is
    let regs = [(19, 20), (21, 22), (LR, ZR)];
    let (nap, again, look, nothing, done) = (asm.label(), asm.label(), asm.label(), asm.label(), asm.label());
    asm.bind(t.label(Routine::Await));
    enter(asm, 0, &regs);
    asm.put(a64::add(19, 0, MEMORY));
    asm.add_imm(22, 19, i64::from(STATUS));
    asm.bind(nap);
    asm.mov_imm(21, NAP);
    asm.bind(again);
    asm.mov_imm(20, SPINS);
    asm.bind(look);
    let is_done = |asm: &mut Asm| {
        asm.put(load_acquire(false, 9, 22));
        asm.put(a64::cmp_imm(9, DONE as u64));
        asm.jump_if(Cc::Eq, done);
    };
    is_done(asm);
    asm.put(load(Mem::X, 9, 19, i64::from(THIEF)));
    asm.jump_zero(9, nothing); // taken a moment ago
    asm.add_imm(10, 9, QUEUE);
    asm.put(load_acquire(true, 11, 10));
    split(asm);
    asm.jump_if(Cc::Hs, nothing);
    asm.put(mov(14, 9));
    is_done(asm);
    asm.put(mov(9, 14));
    take(rt, asm, look);
    asm.call(t.task);
    asm.jump(nap);
    asm.bind(nothing);
    asm.put(a64::PAUSE);
    asm.add_imm(20, 20, -1);
    asm.jump_not_zero(20, look);
    asm.mov_imm(10, i64::from(OWNER_SLEEPS));
    exchange(rt, asm, false, 22, ZR, 10, 11, Order::Acquire);
    asm.put(a64::cmp_imm(11, DONE as u64));
    asm.jump_if(Cc::Eq, done);
    asm.put(mov(0, 22));
    asm.mov_imm(1, i64::from(OWNER_SLEEPS));
    asm.put(mov(2, 21));
    asm.call(t.wait);
    // Twice as long the next time.
    asm.put(a64::shift_imm(Shift::Lsl, 21, 21, 1));
    asm.mov_imm(9, LONGEST_NAP);
    asm.put(a64::cmp(21, 9));
    asm.put(a64::select(Else::Same, 21, 21, 9, Cc::Lo));
    asm.jump(again);
    asm.bind(done);
    // One less in use and one less taken; all are taken.
    add_own(asm, -0x1_0001);
    leave(asm, 0, &regs);
}

/// `call`, which starts the pool or wakes one of its threads, and `search`, what these do.
fn pool(rt: &mut Runtime, asm: &mut Asm) {
    let t = rt.threads();
    // Moves one thread from those that sleep to those that search, if one sleeps and, with `alone`, none
    // searches. The word is at x9, and x10 is what it was.
    let to_search = |rt: &Runtime, asm: &mut Asm, alone: bool, no: Label| {
        let retry = asm.label();
        rt.state(asm, 9, IDLE);
        asm.put(load(Mem::X, 10, 9, 0));
        asm.bind(retry);
        asm.put(a64::extract(false, 11, 10, 0, 32));
        asm.jump_zero(11, no);
        if alone {
            asm.put(a64::shift_imm(Shift::Lsr, 11, 10, 32));
            asm.jump_not_zero(11, no);
        }
        asm.mov_imm(12, TO_SEARCH);
        asm.put(a64::add(12, 10, 12));
        exchange(rt, asm, true, 9, 10, 12, 11, Order::Both);
        asm.put(mov(10, 11));
        asm.jump_if(Cc::Ne, retry);
    };
    let (nobody, start) = (asm.label(), asm.label());
    asm.bind(t.call);
    to_search(rt, asm, true, nobody);
    rt.state(asm, 9, POOL);
    asm.put(load(Mem::X, 10, 9, 0));
    asm.jump_zero(10, start);
    rt.state(asm, 9, TOKENS);
    add_shared(rt, asm, false, 1, Order::Release);
    asm.put(mov(0, 9));
    asm.mov_imm(1, 1);
    asm.jump(t.wake);
    asm.bind(nobody);
    asm.put(a64::RET);

    // Only the first push gets here: `IDLE` is 0 in the low half until a thread of the pool sleeps.
    const MASK: i64 = 1024;
    let regs = [(19, LR)];
    let (words, bits, next, counted, one, more, stop) =
        (asm.label(), asm.label(), asm.label(), asm.label(), asm.label(), asm.label(), asm.label());
    asm.bind(start);
    asm.put(store(Mem::X, BLOCK, 9, 0));
    enter(asm, 0, &regs);
    // x19 = the processors for this process, but for one: this thread is there.
    asm.mov_imm(19, -1);
    if rt.linux() {
        asm.add_imm(SP, SP, -MASK);
        asm.mov_imm(0, 0);
        asm.mov_imm(1, MASK);
        asm.add_imm(2, SP, 0);
        rt.svc(asm, 123); // sched_getaffinity: the bytes written
        asm.add_imm(9, SP, 0);
        asm.bind(words);
        asm.add_imm(0, 0, -8);
        asm.jump_bit(true, 0, 63, counted);
        asm.put(a64::access_at(true, Mem::X, 10, 9, 0, false));
        asm.bind(bits);
        asm.jump_zero(10, next);
        asm.add_imm(19, 19, 1);
        asm.add_imm(11, 10, -1);
        asm.put(a64::logic(Logic::And, false, 10, 10, 11, Shift::Lsl, 0)); // without its lowest bit
        asm.jump(bits);
        asm.bind(next);
        asm.jump(words);
        asm.bind(counted);
        asm.add_imm(SP, SP, MASK);
    } else if rt.windows() {
        arm64::call(rt, asm, "processors");
        asm.put(a64::add(19, 19, 0));
    } else {
        asm.mov_imm(0, 58); // _SC_NPROCESSORS_ONLN
        rt.function(asm, "_sysconf");
        asm.put(a64::add(19, 19, 0));
    }
    asm.put(a64::cmp_imm(19, 0));
    asm.jump_if(Cc::Le, one);
    // One is counted as searching; before each other one is started, it is counted, too.
    asm.bind(more);
    asm.call(t.block);
    asm.jump_zero(0, one);
    asm.mov_imm(1, 0);
    asm.call(t.launch);
    asm.jump_not_zero(0, one);
    asm.add_imm(19, 19, -1);
    asm.jump_zero(19, stop);
    rt.state(asm, 9, IDLE);
    add_shared(rt, asm, true, SEARCH, Order::Both);
    asm.jump(more);
    asm.bind(one);
    rt.state(asm, 9, IDLE);
    add_shared(rt, asm, true, -SEARCH, Order::Both);
    asm.bind(stop);
    leave(asm, 0, &regs);

    // It never returns, so it needs to save nothing.
    let (scan, found, sleep, wait, last) = (asm.label(), asm.label(), asm.label(), asm.label(), asm.label());
    asm.bind(t.search);
    asm.mov_imm(19, SPINS);
    asm.bind(scan);
    asm.call(t.take);
    asm.jump_not_zero(0, found);
    asm.put(a64::PAUSE);
    asm.add_imm(19, 19, -1);
    asm.jump_not_zero(19, scan);
    rt.state(asm, 9, IDLE);
    add_shared(rt, asm, true, -TO_SEARCH, Order::Both);
    asm.call(t.look);
    asm.jump_zero(0, sleep);
    // There is something. Back to searching, unless someone has seen to that already.
    to_search(rt, asm, false, sleep);
    asm.jump(t.search);
    asm.bind(sleep);
    rt.state(asm, 9, TOKENS);
    asm.put(load(Mem::W, 10, 9, 0));
    asm.jump_zero(10, wait);
    asm.add_imm(12, 10, -1);
    exchange(rt, asm, false, 9, 10, 12, 11, Order::Acquire);
    asm.jump_if(Cc::Ne, sleep);
    asm.jump(t.search);
    asm.bind(wait);
    asm.put(mov(0, 9));
    asm.mov_imm(1, 0);
    asm.mov_imm(2, 0);
    asm.call(t.wait);
    asm.jump(sleep);

    asm.bind(found);
    asm.put(mov(20, 0));
    rt.state(asm, 9, IDLE);
    add_shared(rt, asm, true, -SEARCH, Order::Both);
    asm.put(a64::shift_imm(Shift::Lsr, 10, 10, 32));
    asm.put(a64::cmp_imm(10, 1));
    asm.jump_if(Cc::Ne, last);
    asm.call(t.call);
    asm.bind(last);
    asm.put(mov(0, 20));
    asm.call(t.task);
    rt.state(asm, 9, IDLE);
    add_shared(rt, asm, true, SEARCH, Order::Both);
    asm.jump(t.search);
}
