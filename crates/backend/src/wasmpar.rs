//! Threads in WebAssembly, for both emitters: `Par`, `Spawn` and the operations that
//! synchronise (see "Threads" in `vow-ir`). A program without any of these has none of the
//! code here, and its module is the one that `wasm.rs` describes.
//!
//! What the threads do is the same as on x86-64: the queues of records, waiting for a record
//! that was taken, and the pool are described in `x86par.rs`, and the functions here have the
//! names of the routines there. This is about what is different.
//!
//! # Instances
//!
//! A thread is an instance of the module of its own, run by an agent of the host (a worker).
//! The instances share one memory, which they import, so everything that belongs to one thread is
//! in globals: its word ([`Threads::own`]), its block ([`Threads::me`]), and what `resume.rs`
//! saves. Values are in locals, so there is no stack in the memory.
//!
//! The names are those of the proposal wasi-threads: the import `wasi.thread-spawn (i32) ->
//! i32` starts an instance and calls its export `wasi_thread_start (i32 number, i32 argument)`,
//! which gets the argument. A negative result says that there is no thread. The other imports
//! are in `vow`:
//!
//! - `memory`: shared, with the least and the greatest number of pages that the module names.
//! - `sleeps`, a global `i32`: whether this instance may sleep. It is 0 where the host forbids it,
//!   as a browser does on the main thread.
//! - `processors`, a global `i32`, in a program with `Par`: how many threads can run at once.
//! - `cannot (i32)`, which only an instance calls that may not sleep, or one that cannot go on:
//!   with [`SPINS_FOR_LOCK`] from time to time while it waits for a lock that another thread holds
//!   for a moment, and the call returns; with [`WOULD_SLEEP`] when the program waits there, and
//!   with [`NO_THREAD`] when there is no room for another thread, and the call must not return.
//! - `sleeping (i32)`: the thread is about to sleep until the word at this address of the memory changes, or for a
//!   while. So a host whose program is over can wake the threads that sleep; they then come here again, and it
//!   can end them. Not every host is able to end a thread that sleeps.
//!
//! The custom section `vow.threads` tells the host, as JSON, what it needs before there is an
//! instance: `base`, `initial` and `maximum`, the last two in pages.
//!
//! An instance that may not sleep makes the calls of a `Par` in order, since it could not wait for
//! one that another thread took.
//!
//! # Memory
//!
//! The words that the threads share come first, then a block for each thread, and at `base`, a
//! multiple of the page size, the memory of the program. Its address `a` is `base + a`: the
//! emitters add `base` to the offset of each instruction, which the engine adds to the address
//! without wrapping round, so nothing that the program computes reaches what is below. The
//! host gets addresses of the program as they are, without `base`.
//!
//! ## A size that is out of date
//!
//! When one thread makes the memory larger, the others need not know. An engine may keep the size for each
//! instance, and check accesses against what it was. V8 (Chrome, Node, Deno) does so for atomic instructions and for
//! `memory.fill`, and for every load and store where it cannot use guard pages. It corrects the size of another
//! thread only when that gets to a certain place in its code, so a valid access may trap before. `memory.grow` with 0
//! brings the size of the instance that executes it up to date, but takes too long to do it before
//! every access. In JavaScriptCore (seen in Bun 1.4) all instances know the new size at once, but one that is made
//! while another thread makes the memory larger may never learn it, nor by a `memory.grow` with 0, and sometimes
//! the other thread stands still for ever.
//!
//! So the word [`GROWN`] counts how often the memory became larger, and each instance has in a global,
//! [`Threads::seen`], what it was when its own size was right. They are compared
//! wherever a thread may learn of an address that another one has got ([`Threads::refresh`]):
//! when it has taken a lock, before it runs the call in a record, when the record it waited for is done, and
//! when the host calls an export with an argument that may be an address. An address
//! that comes in any other way is one that the thread knew already: `LoadWord` and `Wait` promise nothing about
//! other memory (see `vow-ir`). The memory grows in steps that become larger with it, so few comparisons find a
//! difference.
//!
//! And whatever changes what an engine knows of the memory happens with the lock [`GROW_LOCK`] held, one after the
//! other: each `memory.grow`, also one with 0, and also what the host does. **A host takes that lock, the 32-bit word at
//! 64, to make an instance** other than the first, and for a `memory.grow` of its own (`still` in `web/vow-worker.js`,
//! `refresh` in `web/vow-threads.js`): 0 is free, 1 taken, and 2 taken with someone asleep, whom
//! the one who gives it back wakes. The start function does not use it.
//!
//! The memory starts as zeros. The first instance copies the data of the program in, when it
//! is made; the others wait until it is done.
//!
//! # Threads that are done
//!
//! They keep their block and sleep until the next `Spawn` has a record for it. So a program that
//! starts a thread for every piece of work makes no more instances than run at the same time.
//!
//! # Memory order
//!
//! The atomic instructions of all threads happen in one order. Those of one thread before
//! (after) an atomic access stay before (after) it as seen by a thread that reads what it
//! wrote (whose write it read). Ordinary accesses promise nothing else: neither what x86-64 does
//! by itself, that others see stores in the order they were made, nor that a word of 64 bits is
//! read whole. So every way from one thread to another here is an atomic write that an atomic read
//! sees:
//!
//! - records: arguments are stored before the `rmw.add` of a push, and read after the `cmpxchg` of
//!   a take. Results are stored before the `rmw.xchg` of the status, and read after a load that saw it.
//!   For a thread of its own: before the store of [`JOB`], and after the load that saw it;
//! - locks: what is written under a lock is written before the `rmw.xchg` that releases it, and
//!   read after the `cmpxchg` or `rmw.xchg` that acquires it;
//! - the size of the memory is written and read with atomic instructions, and so is [`GROWN`]. A thread that got an
//!   address got it in one of the ways above, after the memory had grown and [`GROWN`] had been changed;
//! - the data of the program is copied before the store of [`STATE`] that says so, which every
//!   later instance reads before it runs anything.

use crate::layout::Layout;
use crate::limits::MAX_WASM_MEMORY;
use crate::wasm::{op, sleb, uleb, values, PAGE};
use crate::x86par::{Records, Routine, CODE, DONE, OWNER_SLEEPS, STATUS, THIEF, VALUES};
use vow_ir::{FuncId, Program, Ty};

/// What an instance tells the host with `vow.cannot`.
pub(crate) const SPINS_FOR_LOCK: i32 = 0;
pub(crate) const WOULD_SLEEP: i32 = 1;
pub(crate) const NO_THREAD: i32 = 2;

/// The words that all threads share. Those that change often have a cache line of their own.
/// 0, 1 while an instance copies the data of the program in, then 2.
const STATE: i32 = 0;
/// How many blocks have been given out, or more when there were no more.
const BLOCKS: i32 = 4;
/// The size of the program's memory, 64 bits.
const SIZE: i32 = 8;
/// How often the memory became larger.
const GROWN: i32 = 16;
const GROW_LOCK: i32 = 64;
/// 64 bits, as in `x86par.rs`.
const IDLE: i32 = 128;
const TOKENS: i32 = 192;
const POOL: i32 = 256;
const FIRST_BLOCK: i32 = 320;

/// The offsets in a block. `QUEUE` has 64 bits.
const QUEUE: i32 = 0;
/// What the thread that sleeps for work is to do: nothing yet, the call in its own record, or
/// searching for ever.
const JOB: i32 = 64;
const CALL: i32 = 1;
const SEARCH: i32 = 2;
const BUSY: i32 = 68;
/// 1 once there is an instance for it.
const LIVE: i32 = 72;
const RECORDS: i32 = 128;

/// The most threads, in a program with `Par` and in one without. Their blocks take addresses, but
/// no memory before they are used.
const MAX_THREADS: [i32; 2] = [512, 1024];
/// The most records of one thread, and the most bytes that they take unless there are fewer than
/// [`MIN_RECORDS`].
const MAX_RECORDS: i32 = 512;
const RECORD_BYTES: i32 = 32 << 10;
const MIN_RECORDS: i32 = 8;

/// How often a thread looks before it sleeps.
const SPINS: i64 = 400;
const LOCK_SPINS: i32 = 100;
const WAIT_SPINS: i32 = 200;
/// The first and the longest time to sleep while waiting for a record, in nanoseconds.
const NAP: i64 = 50_000;
const LONGEST_NAP: i64 = 2_000_000;

/// The memory grows by a quarter, but by no less and no more pages than these, unless the program needs more at once:
/// 1 MiB and 64 MiB. What is not used takes addresses only.
const LEAST_STEP: i32 = 16;
const MOST_STEP: i32 = 1024;

/// One searches, one less sleeps; and one more searches.
const TO_SEARCH: i64 = (1 << 32) - 1;
const ONE_SEARCHES: i64 = 1 << 32;

/// The instructions with the first byte `0xFE` that are used here.
pub(crate) mod atomic {
    pub(crate) const PREFIX: u8 = 0xFE;
    pub(crate) const NOTIFY: u8 = 0x00;
    pub(crate) const WAIT32: u8 = 0x01;
    pub(crate) const WAIT64: u8 = 0x02;
    pub(crate) const I32_LOAD: u8 = 0x10;
    pub(crate) const I64_LOAD: u8 = 0x11;
    pub(crate) const I32_STORE: u8 = 0x17;
    pub(crate) const I64_STORE: u8 = 0x18;
    pub(crate) const I32_ADD: u8 = 0x1E;
    pub(crate) const I64_ADD: u8 = 0x1F;
    pub(crate) const I32_XCHG: u8 = 0x41;
    pub(crate) const I32_CMPXCHG: u8 = 0x48;
    pub(crate) const I64_CMPXCHG: u8 = 0x49;

    /// The alignment that the instruction must be given, as a power of 2.
    pub(crate) fn align(op: u8) -> u8 {
        if matches!(op, WAIT64 | I64_LOAD | I64_STORE | I64_ADD | I64_CMPXCHG) {
            3
        } else {
            2
        }
    }
}

/// The functions here, in the order in which they are in the module.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Part {
    /// Takes and releases the lock at an address of the memory (`i32`).
    RawLock,
    RawUnlock,
    /// `PrimOp::Lock` and so on, of an address of the program.
    Lock,
    Unlock,
    Wait,
    Wake,
    /// Copies the data in: the start function.
    Init,
    // For records.
    /// A new block, or 0.
    New,
    /// The block of a thread that is done or a new one, or 0.
    Claim,
    Task,
    Fresh,
    Start,
    Thread,
    // For `Par`.
    Open,
    Push,
    Pop,
    Await,
    Take,
    Look,
    WakePool,
    Search,
    /// Brings the size that this instance knows up to date, in a program whose memory grows.
    Refresh,
}

const PARTS: [Part; 22] = [
    Part::RawLock,
    Part::RawUnlock,
    Part::Lock,
    Part::Unlock,
    Part::Wait,
    Part::Wake,
    Part::Init,
    Part::New,
    Part::Claim,
    Part::Task,
    Part::Fresh,
    Part::Start,
    Part::Thread,
    Part::Open,
    Part::Push,
    Part::Pop,
    Part::Await,
    Part::Take,
    Part::Look,
    Part::WakePool,
    Part::Search,
    Part::Refresh,
];

/// Where everything is in a module with threads.
#[derive(Clone, Debug)]
pub(crate) struct Threads {
    /// The first address of the program's memory.
    pub(crate) base: i32,
    /// The bytes of a record and of a block, and how many there are.
    size: i32,
    block: i32,
    records: i32,
    threads: i32,
    /// Some thread runs a record.
    runs: bool,
    par: bool,
    /// The memory may become larger.
    pub(crate) grows: bool,
    /// The function that runs one, from the program.
    pub(crate) run: u32,
    /// The first of the functions here.
    pub(crate) first: u32,
    pub(crate) thread_spawn: u32,
    pub(crate) cannot: u32,
    pub(crate) sleeping: u32,
    pub(crate) abort: u32,
    pub(crate) sleeps: u32,
    pub(crate) processors: u32,
    /// The word of the thread, `i64`.
    pub(crate) own: u32,
    /// Its block, `i32`; 0 if it has none.
    pub(crate) me: u32,
    /// If `grows`: the word [`GROWN`] when the size that the instance knows was right, `i32`.
    pub(crate) seen: u32,
}

impl Threads {
    /// The layout. The numbers of functions and globals are still to be filled in.
    pub(crate) fn new(records: &Records, par: bool, grows: bool) -> Threads {
        let size = records.size;
        let count = if par { (RECORD_BYTES / size).clamp(MIN_RECORDS, MAX_RECORDS) } else { 0 };
        // The last record is for the call of a thread of its own.
        let block = RECORDS + (count + 1) * size;
        let threads = MAX_THREADS[usize::from(!par)];
        let page = PAGE as i32;
        let base = (FIRST_BLOCK + threads * block + page - 1) / page * page;
        let none = u32::MAX;
        Threads {
            base,
            size,
            block,
            records: count,
            threads,
            runs: !records.targets.is_empty(),
            par,
            grows,
            run: none,
            first: none,
            thread_spawn: none,
            cannot: none,
            sleeping: none,
            abort: none,
            sleeps: none,
            processors: none,
            own: none,
            me: none,
            seen: none,
        }
    }

    /// Whether another instance may be started.
    pub(crate) fn starts(&self) -> bool {
        self.runs
    }

    fn has(&self, p: Part) -> bool {
        match p {
            Part::RawLock | Part::RawUnlock | Part::Lock | Part::Unlock | Part::Wait | Part::Wake | Part::Init => true,
            Part::New | Part::Claim | Part::Task | Part::Fresh | Part::Start | Part::Thread => self.runs,
            Part::Open | Part::Push | Part::Pop | Part::Await | Part::Take | Part::Look | Part::WakePool | Part::Search => {
                self.runs && self.par
            }
            Part::Refresh => self.grows,
        }
    }

    fn parts(&self) -> impl Iterator<Item = Part> + '_ {
        PARTS.into_iter().filter(|p| self.has(*p))
    }

    /// How many functions there are.
    pub(crate) fn count(&self) -> u32 {
        self.parts().count() as u32
    }

    pub(crate) fn function(&self, p: Part) -> u32 {
        self.first + self.parts().position(|q| q == p).expect("a part of this module") as u32
    }

    /// The function for a routine that generated code calls.
    pub(crate) fn routine(&self, r: Routine) -> u32 {
        self.function(match r {
            Routine::Open => Part::Open,
            Routine::Push => Part::Push,
            Routine::Pop => Part::Pop,
            Routine::Await => Part::Await,
            Routine::Fresh => Part::Fresh,
            Routine::Start => Part::Start,
            Routine::Lock => Part::Lock,
            Routine::Unlock => Part::Unlock,
            Routine::Wait => Part::Wait,
            Routine::Wake => Part::Wake,
            Routine::SetOwn | Routine::Get | Routine::Put | Routine::LoadWord | Routine::StoreWord => {
                unreachable!("an instruction does it")
            }
        })
    }

    /// The most pages of the memory.
    pub(crate) fn maximum(&self) -> i64 {
        MAX_WASM_MEMORY / PAGE
    }

    /// The pages of the memory at the start.
    pub(crate) fn initial(&self, program: &Program) -> i64 {
        (i64::from(self.base) + program.initial_memory()) / PAGE
    }

    /// The contents of the section `vow.threads`.
    pub(crate) fn section(&self, program: &Program) -> String {
        format!("{{\"base\":{},\"initial\":{},\"maximum\":{}}}", self.base, self.initial(program), self.maximum())
    }

    /// The types and the bodies of the functions, in order.
    pub(crate) fn functions(&self, program: &Program) -> Vec<(Vec<u8>, Vec<u8>, Vec<u8>)> {
        self.parts().map(|p| self.part(p, program)).collect()
    }

    fn part(&self, p: Part, program: &Program) -> (Vec<u8>, Vec<u8>, Vec<u8>) {
        use op::{I32, I64};
        let (params, results): (&[u8], &[u8]) = match p {
            Part::RawLock | Part::RawUnlock | Part::Task => (&[I32], &[]),
            Part::Lock | Part::Unlock | Part::Start | Part::Push | Part::Await => (&[I64], &[]),
            Part::Wait => (&[I64, I64, I64], &[]),
            Part::Wake => (&[I64, I64], &[]),
            Part::Init | Part::WakePool | Part::Search | Part::Refresh => (&[], &[]),
            Part::New | Part::Claim | Part::Take | Part::Look => (&[], &[I32]),
            Part::Fresh | Part::Pop => (&[], &[I64]),
            Part::Thread => (&[I32, I32], &[]),
            Part::Open => (&[I64], &[I64]),
        };
        let mut a = Asm::new(params.len());
        match p {
            Part::RawLock => self.raw_lock(&mut a),
            Part::RawUnlock => self.raw_unlock(&mut a),
            Part::Lock | Part::Unlock => {
                self.pointer(&mut a, 0);
                a.call(self.function(if p == Part::Lock { Part::RawLock } else { Part::RawUnlock }));
                if p == Part::Lock {
                    self.refresh(&mut a);
                }
            }
            Part::Wait => self.wait(&mut a),
            Part::Wake => self.wake(&mut a),
            Part::Init => self.init(&mut a, program),
            Part::New => self.new_block(&mut a),
            Part::Claim => self.claim(&mut a),
            Part::Task => self.task(&mut a),
            Part::Fresh => self.fresh(&mut a),
            Part::Start => self.start(&mut a),
            Part::Thread => self.thread(&mut a),
            Part::Open => self.open(&mut a),
            Part::Push => self.push(&mut a),
            Part::Pop => self.pop(&mut a),
            Part::Await => self.wait_for_record(&mut a),
            Part::Take => self.take(&mut a, true),
            Part::Look => self.take(&mut a, false),
            Part::WakePool => self.wake_pool(&mut a),
            Part::Search => self.search(&mut a),
            Part::Refresh => self.renew_alone(&mut a),
        }
        (params.to_vec(), results.to_vec(), a.finish())
    }

    /// The `MemGrow` helper, `(n: i64) -> i64`: one thread at a time grows the memory.
    pub(crate) fn grow(&self) -> Vec<u8> {
        let mut a = Asm::new(1);
        let (old, new, pages, step) = (a.local(op::I64), a.local(op::I64), a.local(op::I32), a.local(op::I32));
        // If it cannot, the program is over. Others may still look at the size of the memory.
        let fail = |a: &mut Asm| {
            a.i32(GROW_LOCK);
            a.call(self.function(Part::RawUnlock));
            a.i64(134);
            a.call(self.abort);
            a.op(op::UNREACHABLE);
        };
        a.get(0);
        a.op(op::I64_EQZ);
        a.when(|a| {
            self.memory_size(a);
            a.op(op::RETURN);
        });
        a.i32(GROW_LOCK);
        a.call(self.function(Part::RawLock));
        // For `memory.size` below. Nobody else makes the memory larger now, nor writes `SIZE`.
        self.outdated(&mut a, true);
        a.when(|a| self.renew(a));
        a.i32(0);
        a.load(op::I64_LOAD, SIZE);
        a.set(old);
        // n < 0 | n > what is left
        a.get(0);
        a.i64(0);
        a.op(op::I64_LT_S);
        a.get(0);
        a.i64(MAX_WASM_MEMORY - i64::from(self.base));
        a.get(old);
        a.ops(&[op::I64_SUB, op::I64_GT_S, op::I32_OR]);
        a.when(fail);
        a.get(old);
        a.get(0);
        a.op(op::I64_ADD);
        a.set(new);
        a.get(new);
        a.i64(i64::from(self.base) + PAGE - 1);
        a.op(op::I64_ADD);
        a.i64(16);
        a.ops(&[op::I64_SHR_U, op::I32_WRAP_I64, op::MEMORY_SIZE, 0, op::I32_SUB]);
        a.set(pages);
        a.get(pages);
        a.i32(0);
        a.op(op::I32_GT_S);
        a.when(|a| {
            let grow = |a: &mut Asm, by: u32| {
                a.get(by);
                a.ops(&[op::MEMORY_GROW, 0]);
                a.i32(-1);
                a.op(op::I32_EQ);
            };
            // Makes `step` the smaller one of it and `other`, or the larger one.
            let choose = |a: &mut Asm, compare: u8, other: &dyn Fn(&mut Asm)| {
                for _ in 0..2 {
                    a.get(step);
                    other(a);
                }
                a.ops(&[compare, op::SELECT]);
                a.set(step);
            };
            a.ops(&[op::MEMORY_SIZE, 0]);
            a.i32(2);
            a.op(op::I32_SHR_U);
            a.set(step);
            choose(a, op::I32_LT_U, &|a| a.i32(MOST_STEP));
            choose(a, op::I32_GT_S, &|a| a.i32(LEAST_STEP));
            choose(a, op::I32_GT_S, &|a| a.get(pages));
            grow(a, step);
            a.when(|a| {
                // Perhaps there is room for what the program needs.
                grow(a, pages);
                a.when(fail);
            });
            a.i32(0);
            a.i32(1);
            a.atomic(atomic::I32_ADD, GROWN);
            a.i32(1);
            a.op(op::I32_ADD);
            a.set_global(self.seen);
        });
        a.i32(0);
        a.get(new);
        a.atomic(atomic::I64_STORE, SIZE);
        a.i32(GROW_LOCK);
        a.call(self.function(Part::RawUnlock));
        a.get(old);
        a.finish()
    }

    /// Whether the memory may have become larger since this thread looked at its size. `alone`: with the lock
    /// [`GROW_LOCK`] held, without which nobody changes the word.
    fn outdated(&self, a: &mut Asm, alone: bool) {
        a.i32(0);
        if alone {
            a.load(op::I32_LOAD, GROWN);
        } else {
            a.atomic(atomic::I32_LOAD, GROWN);
        }
        a.global(self.seen);
        a.op(op::I32_NE);
    }

    /// Where this thread may just have learned of memory that another one asked for: see "A size that is out
    /// of date".
    fn refresh(&self, a: &mut Asm) {
        if self.grows {
            self.outdated(a, false);
            a.when(|a| a.call(self.function(Part::Refresh)));
        }
    }

    /// Brings the size that this instance knows up to date, with the lock [`GROW_LOCK`] held.
    fn renew(&self, a: &mut Asm) {
        a.i32(0);
        a.ops(&[op::MEMORY_GROW, 0]);
        a.i32(-1);
        a.op(op::I32_EQ);
        a.when(|a| a.op(op::UNREACHABLE)); // nothing was asked for
        a.i32(0);
        a.load(op::I32_LOAD, GROWN);
        a.set_global(self.seen);
    }

    fn renew_alone(&self, a: &mut Asm) {
        self.outdated(a, false);
        a.when(|a| {
            a.i32(GROW_LOCK);
            a.call(self.function(Part::RawLock));
            self.renew(a);
            a.i32(GROW_LOCK);
            a.call(self.function(Part::RawUnlock));
        });
    }

    fn memory_size(&self, a: &mut Asm) {
        a.out.extend_from_slice(&memory_size());
    }

    /// The address in the memory of the word at the program's address in local `l`.
    fn pointer(&self, a: &mut Asm, l: u32) {
        a.get(l);
        a.i64((1 << 32) - 1 - i64::from(self.base));
        a.op(op::I64_GT_U);
        a.when(|a| a.op(op::UNREACHABLE));
        a.get(l);
        a.op(op::I32_WRAP_I64);
        a.i32(self.base);
        a.op(op::I32_ADD);
    }

    fn cannot(&self, a: &mut Asm, what: i32) {
        a.i32(what);
        a.call(self.cannot);
        if what != SPINS_FOR_LOCK {
            a.op(op::UNREACHABLE);
        }
    }

    /// Before a wait for the word at `offset` from the address in local `l`, or from 0. Whoever is woken looks at the
    /// word again and comes here if it is as before.
    fn sleeping(&self, a: &mut Asm, l: Option<u32>, offset: i32) {
        a.i32(offset);
        if let Some(l) = l {
            a.get(l);
            a.op(op::I32_ADD);
        }
        a.call(self.sleeping);
    }

    // ----- Locks: 0 is free, 1 taken, 2 taken and someone may sleep -----

    fn raw_lock(&self, a: &mut Asm) {
        let left = a.local(op::I32);
        let try_it = |a: &mut Asm| {
            a.get(0);
            a.i32(0);
            a.i32(1);
            a.atomic(atomic::I32_CMPXCHG, 0);
            a.op(op::I32_EQZ);
            a.when(|a| a.op(op::RETURN));
        };
        a.i32(LOCK_SPINS);
        a.set(left);
        a.repeat(|a| {
            try_it(a);
            // Reads until it is free, or for long enough.
            a.repeat(|a| {
                a.get(left);
                a.i32(1);
                a.op(op::I32_SUB);
                a.tee(left);
                a.when(|a| {
                    a.get(0);
                    a.atomic(atomic::I32_LOAD, 0);
                    a.branch_if(1);
                    a.branch(2);
                });
            });
            a.global(self.sleeps);
            a.op(op::I32_EQZ);
            a.when(|a| {
                self.cannot(a, SPINS_FOR_LOCK);
                a.i32(LOCK_SPINS);
                a.set(left);
                a.branch(1);
            });
        });
        a.repeat(|a| {
            a.get(0);
            a.i32(2);
            a.atomic(atomic::I32_XCHG, 0);
            a.when(|a| {
                self.sleeping(a, Some(0), 0);
                a.get(0);
                a.i32(2);
                a.i64(-1);
                a.atomic(atomic::WAIT32, 0);
                a.op(op::DROP);
                a.branch(1);
            });
        });
    }

    fn raw_unlock(&self, a: &mut Asm) {
        a.get(0);
        a.i32(0);
        a.atomic(atomic::I32_XCHG, 0);
        a.i32(2);
        a.op(op::I32_EQ);
        a.when(|a| {
            a.get(0);
            a.notify(0, 1);
        });
    }

    /// All 64 bits are compared: `StoreWord` writes them in one access, and what orders atomic
    /// accesses are promises about those of the same size.
    fn wait(&self, a: &mut Asm) {
        const SEEN: u32 = 1;
        const LIMIT: u32 = 2;
        let (at, left) = (a.local(op::I32), a.local(op::I32));
        self.pointer(a, 0);
        a.set(at);
        a.i32(WAIT_SPINS);
        a.set(left);
        // What is awaited is often about to happen.
        a.repeat(|a| {
            a.get(at);
            a.atomic(atomic::I64_LOAD, 0);
            a.get(SEEN);
            a.op(op::I64_NE);
            a.when(|a| a.op(op::RETURN));
            a.get(left);
            a.i32(1);
            a.op(op::I32_SUB);
            a.tee(left);
            a.branch_if(0);
        });
        a.get(LIMIT);
        a.op(op::I64_EQZ);
        a.when(|a| a.op(op::RETURN));
        a.global(self.sleeps);
        a.op(op::I32_EQZ);
        a.when(|a| self.cannot(a, WOULD_SLEEP));
        self.sleeping(a, Some(at), 0);
        a.get(at);
        a.get(SEEN);
        a.get(LIMIT);
        a.atomic(atomic::WAIT64, 0);
        a.op(op::DROP);
    }

    fn wake(&self, a: &mut Asm) {
        a.get(1);
        a.i64(0);
        a.op(op::I64_LE_S);
        a.when(|a| a.op(op::RETURN));
        self.pointer(a, 0);
        // The count is a number without a sign; one that is too large means all.
        a.get(1);
        a.i64(i64::from(i32::MAX));
        a.get(1);
        a.i64(i64::from(i32::MAX));
        a.ops(&[op::I64_LT_S, op::SELECT, op::I32_WRAP_I64]);
        a.atomic(atomic::NOTIFY, 0);
        a.op(op::DROP);
    }

    fn init(&self, a: &mut Asm, program: &Program) {
        a.i32(0);
        a.i32(0);
        a.i32(1);
        a.atomic(atomic::I32_CMPXCHG, STATE);
        a.op(op::I32_EQZ);
        a.either(
            |a| {
                for (i, (at, bytes)) in program.data.iter().enumerate() {
                    a.i32(self.base + *at as i32);
                    a.i32(0);
                    a.i32(bytes.len() as i32);
                    a.ops(&[0xFC, 0x08]); // memory.init
                    uleb(&mut a.out, i as u64);
                    a.out.push(0);
                }
                a.i32(0);
                a.i64(program.initial_memory());
                a.store(op::I64_STORE, SIZE);
                // The first push starts the pool.
                a.i32(0);
                a.i64(1);
                a.store(op::I64_STORE, IDLE);
                a.i32(0);
                a.i32(2);
                a.atomic(atomic::I32_STORE, STATE);
                a.i32(0);
                a.notify(STATE, -1);
            },
            |a| {
                a.repeat(|a| {
                    a.i32(0);
                    a.atomic(atomic::I32_LOAD, STATE);
                    a.i32(2);
                    a.op(op::I32_NE);
                    a.when(|a| {
                        a.global(self.sleeps);
                        a.when(|a| {
                            self.sleeping(a, None, STATE);
                            a.i32(0);
                            a.i32(1);
                            a.i64(-1);
                            a.atomic(atomic::WAIT32, STATE);
                            a.op(op::DROP);
                        });
                        a.branch(1);
                    });
                });
            },
        );
        for i in 0..program.data.len() {
            a.ops(&[0xFC, 0x09]); // data.drop
            uleb(&mut a.out, i as u64);
        }
    }

    // ----- Blocks -----

    /// Block number `i`, a local.
    fn block_at(&self, a: &mut Asm, i: u32) {
        a.get(i);
        a.i32(self.block);
        a.op(op::I32_MUL);
        a.i32(FIRST_BLOCK);
        a.op(op::I32_ADD);
    }

    /// How many blocks have been given out.
    fn blocks(&self, a: &mut Asm) {
        let n = a.local(op::I32);
        a.i32(0);
        a.atomic(atomic::I32_LOAD, BLOCKS);
        a.set(n);
        a.get(n);
        a.i32(self.threads);
        a.get(n);
        a.i32(self.threads);
        a.ops(&[op::I32_LT_U, op::SELECT]);
    }

    /// Makes the block in local `b` busy: whether it was not.
    fn occupy(&self, a: &mut Asm, b: u32) {
        a.get(b);
        a.i32(0);
        a.i32(1);
        a.atomic(atomic::I32_CMPXCHG, BUSY);
        a.op(op::I32_EQZ);
    }

    fn new_block(&self, a: &mut Asm) {
        let (i, b) = (a.local(op::I32), a.local(op::I32));
        a.repeat(|a| {
            self.blocks(a);
            a.i32(self.threads);
            a.op(op::I32_EQ);
            a.when(|a| {
                a.i32(0);
                a.op(op::RETURN);
            });
            a.i32(0);
            a.i32(1);
            a.atomic(atomic::I32_ADD, BLOCKS);
            a.tee(i);
            a.i32(self.threads);
            a.op(op::I32_GE_U);
            a.when(|a| {
                a.i32(0);
                a.op(op::RETURN);
            });
            self.block_at(a, i);
            a.set(b);
            // `Claim` may have been faster since the block was counted.
            self.occupy(a, b);
            a.op(op::I32_EQZ);
            a.branch_if(0);
        });
        a.get(b);
    }

    fn claim(&self, a: &mut Asm) {
        let (i, n, b) = (a.local(op::I32), a.local(op::I32), a.local(op::I32));
        self.blocks(a);
        a.set(n);
        a.repeat(|a| {
            a.get(i);
            a.get(n);
            a.op(op::I32_LT_U);
            a.when(|a| {
                self.block_at(a, i);
                a.tee(b);
                a.atomic(atomic::I32_LOAD, BUSY);
                a.op(op::I32_EQZ);
                a.when(|a| {
                    self.occupy(a, b);
                    a.when(|a| {
                        a.get(b);
                        a.op(op::RETURN);
                    });
                });
                a.get(i);
                a.i32(1);
                a.op(op::I32_ADD);
                a.set(i);
                a.branch(1);
            });
        });
        a.call(self.function(Part::New));
    }

    /// The offset of the record for a thread of its own.
    fn own_record(&self) -> i32 {
        RECORDS + self.records * self.size
    }

    fn fresh(&self, a: &mut Asm) {
        let b = a.local(op::I32);
        a.call(self.function(Part::Claim));
        a.tee(b);
        a.op(op::I32_EQZ);
        a.when(|a| self.cannot(a, NO_THREAD));
        a.get(b);
        a.i32(self.own_record());
        a.ops(&[op::I32_ADD, op::I64_EXTEND_I32_U]);
    }

    fn start(&self, a: &mut Asm) {
        let b = a.local(op::I32);
        a.get(0);
        a.op(op::I32_WRAP_I64);
        a.i32(self.own_record());
        a.op(op::I32_SUB);
        a.set(b);
        let job = |a: &mut Asm| {
            a.get(b);
            a.i32(CALL);
            a.atomic(atomic::I32_STORE, JOB);
        };
        // Only the one who made the block busy looks at this. It is written before the thread gets the
        // call, whose end lets the next one have the block.
        a.get(b);
        a.load(op::I32_LOAD, LIVE);
        a.either(
            |a| {
                job(a);
                a.get(b);
                a.notify(JOB, 1);
            },
            |a| {
                a.get(b);
                a.i32(1);
                a.store(op::I32_STORE, LIVE);
                job(a);
                self.launch(a, b);
                a.op(op::I32_EQZ);
                a.when(|a| self.cannot(a, NO_THREAD));
            },
        );
    }

    /// Starts a thread for the block in local `b`, which says what it is to do: whether there is
    /// one.
    fn launch(&self, a: &mut Asm, b: u32) {
        a.get(b);
        a.call(self.thread_spawn);
        a.i32(0);
        a.op(op::I32_GE_S);
    }

    /// `wasi_thread_start(number, block)`: does what the block says, again and again.
    fn thread(&self, a: &mut Asm) {
        const BLOCK: u32 = 1;
        let job = a.local(op::I32);
        a.get(BLOCK);
        a.set_global(self.me);
        a.repeat(|a| {
            a.repeat(|a| {
                a.get(BLOCK);
                a.atomic(atomic::I32_LOAD, JOB);
                a.tee(job);
                a.op(op::I32_EQZ);
                a.when(|a| {
                    self.sleeping(a, Some(BLOCK), JOB);
                    a.get(BLOCK);
                    a.i32(0);
                    a.i64(-1);
                    a.atomic(atomic::WAIT32, JOB);
                    a.op(op::DROP);
                    a.branch(1);
                });
            });
            if self.par {
                a.get(job);
                a.i32(SEARCH);
                a.op(op::I32_EQ);
                a.when(|a| a.call(self.function(Part::Search)));
            }
            self.refresh(a);
            a.i64(0);
            a.set_global(self.own);
            a.get(BLOCK);
            a.load(op::I32_LOAD, self.own_record() + CODE);
            a.op(op::I64_EXTEND_I32_U);
            a.get(BLOCK);
            a.i32(self.own_record());
            a.ops(&[op::I32_ADD, op::I64_EXTEND_I32_U]);
            a.call(self.run);
            // The next one who writes it is the one who makes the block busy.
            a.get(BLOCK);
            a.i32(0);
            a.store(op::I32_STORE, JOB);
            a.get(BLOCK);
            a.i32(0);
            a.atomic(atomic::I32_STORE, BUSY);
            a.branch(0);
        });
    }

    // ----- Queues -----

    /// From the queue word in local `q`: how many records are in use, and how many of them were
    /// taken.
    fn used(&self, a: &mut Asm, q: u32) {
        a.get(q);
        a.op(op::I32_WRAP_I64);
        a.i32(0xFFFF);
        a.op(op::I32_AND);
    }

    fn taken(&self, a: &mut Asm, q: u32) {
        a.get(q);
        a.op(op::I32_WRAP_I64);
        a.i32(16);
        a.op(op::I32_SHR_U);
    }

    fn open(&self, a: &mut Asm) {
        let (n, used) = (a.local(op::I64), a.local(op::I32));
        let nothing = |a: &mut Asm| {
            a.i64(0);
            a.op(op::RETURN);
        };
        // What another thread takes, this one would have to wait for.
        a.global(self.sleeps);
        a.op(op::I32_EQZ);
        a.when(nothing);
        a.global(self.me);
        a.op(op::I32_EQZ);
        a.when(|a| {
            // A thread that the host started for something else.
            a.call(self.function(Part::New));
            a.set_global(self.me);
            a.global(self.me);
            a.op(op::I32_EQZ);
            a.when(nothing);
        });
        a.global(self.me);
        a.atomic(atomic::I64_LOAD, QUEUE);
        a.set(n);
        self.used(a, n);
        a.set(used);
        a.get(0);
        a.get(used);
        a.ops(&[op::I64_EXTEND_I32_U, op::I64_ADD]);
        a.i64(i64::from(self.records));
        a.op(op::I64_GT_U);
        a.when(nothing);
        a.get(used);
        a.i32(self.size);
        a.op(op::I32_MUL);
        a.global(self.me);
        a.i32(RECORDS);
        a.ops(&[op::I32_ADD, op::I32_ADD, op::I64_EXTEND_I32_U]);
    }

    fn push(&self, a: &mut Asm) {
        let idle = a.local(op::I64);
        a.global(self.me);
        a.get(0);
        a.atomic(atomic::I64_ADD, QUEUE);
        a.op(op::DROP);
        a.i32(0);
        a.atomic(atomic::I64_LOAD, IDLE);
        a.set(idle);
        // Someone sleeps, and nobody searches.
        self.only_sleep(a, idle);
        a.when(|a| a.call(self.function(Part::WakePool)));
    }

    /// Whether the word `IDLE` in local `l` has threads that sleep and none that search.
    fn only_sleep(&self, a: &mut Asm, l: u32) {
        a.get(l);
        a.i64(1);
        a.op(op::I64_SUB);
        a.i64((1 << 32) - 1);
        a.op(op::I64_LT_U);
    }

    fn pop(&self, a: &mut Asm) {
        let q = a.local(op::I64);
        a.global(self.me);
        a.atomic(atomic::I64_LOAD, QUEUE);
        a.set(q);
        let left = |a: &mut Asm| {
            self.taken(a, q);
            self.used(a, q);
            a.op(op::I32_LT_U);
        };
        left(a);
        a.when(|a| {
            a.global(self.me);
            a.i64(-1);
            a.atomic(atomic::I64_ADD, QUEUE);
            a.set(q);
            left(a);
            a.when(|a| {
                a.i64(1);
                a.op(op::RETURN);
            });
            // Taken in between.
            a.global(self.me);
            a.i64(1);
            a.atomic(atomic::I64_ADD, QUEUE);
            a.op(op::DROP);
        });
        a.i64(0);
    }

    /// The record that was just taken from the block in local `b`, whose queue word was the one in
    /// `q`. It is marked with the block of this thread.
    fn taken_record(&self, a: &mut Asm, b: u32, q: u32, record: u32) {
        a.get(b);
        self.taken(a, q);
        a.i32(self.size);
        a.op(op::I32_MUL);
        a.i32(RECORDS);
        a.ops(&[op::I32_ADD, op::I32_ADD]);
        a.set(record);
        a.get(record);
        a.global(self.me);
        a.atomic(atomic::I32_STORE, THIEF);
        a.get(record);
    }

    /// Takes one record more from the block in local `b`, if its queue word is still the one in
    /// `q`: whether it was.
    fn take_from(&self, a: &mut Asm, b: u32, q: u32) {
        a.get(b);
        a.get(q);
        a.get(q);
        a.i64(1 << 16);
        a.op(op::I64_ADD);
        a.atomic(atomic::I64_CMPXCHG, QUEUE);
        a.get(q);
        a.op(op::I64_EQ);
    }

    fn take(&self, a: &mut Asm, takes: bool) {
        let (n, i, left, b, q, r) =
            (a.local(op::I32), a.local(op::I32), a.local(op::I32), a.local(op::I32), a.local(op::I64), a.local(op::I32));
        self.blocks(a);
        a.tee(n);
        a.set(left);
        a.global(self.me);
        a.i32(FIRST_BLOCK);
        a.op(op::I32_SUB);
        a.i32(self.block);
        a.op(op::I32_DIV_U);
        a.set(i);
        // From the one after this thread's round to the one before it.
        a.repeat(|a| {
            a.get(left);
            a.i32(1);
            a.op(op::I32_SUB);
            a.tee(left);
            a.i32(0);
            a.op(op::I32_GT_S);
            a.when(|a| {
                a.i32(0);
                a.get(i);
                a.i32(1);
                a.op(op::I32_ADD);
                a.tee(i);
                a.get(i);
                a.get(n);
                a.ops(&[op::I32_GE_U, op::SELECT]);
                a.set(i);
                self.block_at(a, i);
                a.tee(b);
                a.atomic(atomic::I64_LOAD, QUEUE);
                a.set(q);
                self.taken(a, q);
                self.used(a, q);
                a.op(op::I32_GE_U);
                a.branch_if(1);
                if takes {
                    self.take_from(a, b, q);
                    a.op(op::I32_EQZ);
                    a.branch_if(1);
                    self.taken_record(a, b, q, r);
                } else {
                    a.i32(1);
                }
                a.op(op::RETURN);
            });
        });
        a.i32(0);
    }

    fn task(&self, a: &mut Asm) {
        self.refresh(a);
        a.get(0);
        a.load(op::I32_LOAD, CODE);
        a.op(op::I64_EXTEND_I32_U);
        a.get(0);
        a.op(op::I64_EXTEND_I32_U);
        a.call(self.run);
        // Before the record is done: see "Waiting for a record that was taken" in `x86par.rs`.
        a.global(self.me);
        a.i64(1 << 32);
        a.atomic(atomic::I64_ADD, QUEUE);
        a.op(op::DROP);
        a.get(0);
        a.i32(DONE);
        a.atomic(atomic::I32_XCHG, STATUS);
        a.i32(OWNER_SLEEPS);
        a.op(op::I32_EQ);
        a.when(|a| {
            a.get(0);
            a.notify(STATUS, 1);
        });
    }

    fn wait_for_record(&self, a: &mut Asm) {
        let (r, thief, taken, left, q, nap) =
            (a.local(op::I32), a.local(op::I32), a.local(op::I32), a.local(op::I64), a.local(op::I64), a.local(op::I64));
        a.get(0);
        a.op(op::I32_WRAP_I64);
        a.set(r);
        a.i64(NAP);
        a.set(nap);
        let done = |a: &mut Asm| {
            a.get(r);
            a.atomic(atomic::I32_LOAD, STATUS);
            a.i32(DONE);
            a.op(op::I32_EQ);
        };
        a.block(|a| {
            a.repeat(|a| {
                a.i64(SPINS);
                a.set(left);
                a.repeat(|a| {
                    done(a);
                    a.branch_if(2);
                    a.block(|a| {
                        a.get(r);
                        a.atomic(atomic::I32_LOAD, THIEF);
                        a.tee(thief);
                        a.op(op::I32_EQZ);
                        a.branch_if(0); // taken a moment ago
                        a.get(thief);
                        a.atomic(atomic::I64_LOAD, QUEUE);
                        a.set(q);
                        self.taken(a, q);
                        self.used(a, q);
                        a.op(op::I32_GE_U);
                        a.branch_if(0);
                        done(a);
                        a.branch_if(3);
                        self.take_from(a, thief, q);
                        a.op(op::I32_EQZ);
                        a.branch_if(1);
                        self.taken_record(a, thief, q, taken);
                        a.call(self.function(Part::Task));
                        a.i64(NAP);
                        a.set(nap);
                        a.branch(2);
                    });
                    a.get(left);
                    a.i64(1);
                    a.op(op::I64_SUB);
                    a.tee(left);
                    a.i64(0);
                    a.op(op::I64_NE);
                    a.branch_if(0);
                });
                a.get(r);
                a.i32(0);
                a.i32(OWNER_SLEEPS);
                a.atomic(atomic::I32_CMPXCHG, STATUS);
                a.i32(DONE);
                a.op(op::I32_EQ);
                a.branch_if(1);
                self.sleeping(a, Some(r), STATUS);
                a.get(r);
                a.i32(OWNER_SLEEPS);
                a.get(nap);
                a.atomic(atomic::WAIT32, STATUS);
                a.op(op::DROP);
                a.get(nap);
                a.i64(LONGEST_NAP);
                a.op(op::I64_LT_S);
                a.when(|a| {
                    a.get(nap);
                    a.i64(1);
                    a.op(op::I64_SHL);
                    a.set(nap);
                });
                a.branch(0);
            });
        });
        // One less in use and one less taken.
        a.global(self.me);
        a.i64(-0x1_0001);
        a.atomic(atomic::I64_ADD, QUEUE);
        a.op(op::DROP);
        self.refresh(a);
    }

    // ----- The pool -----

    /// `IDLE += n`, with the old value on the stack.
    fn idle(&self, a: &mut Asm, n: i64) {
        a.i32(0);
        a.i64(n);
        a.atomic(atomic::I64_ADD, IDLE);
    }

    /// Tries to change `IDLE` so that a thread that sleeps searches, as long as `may` leaves a truth
    /// value that says so for the word in local `v`. Leaves whether it did.
    fn rise(&self, a: &mut Asm, v: u32, may: impl Fn(&mut Asm)) {
        let seen = a.local(op::I64);
        a.i32(0);
        a.atomic(atomic::I64_LOAD, IDLE);
        a.set(v);
        a.out.extend_from_slice(&[op::LOOP, op::I32]);
        may(a);
        a.out.extend_from_slice(&[op::IF, op::I32]);
        a.i32(0);
        a.get(v);
        a.get(v);
        a.i64(TO_SEARCH);
        a.op(op::I64_ADD);
        a.atomic(atomic::I64_CMPXCHG, IDLE);
        a.set(seen);
        a.get(seen);
        a.get(v);
        a.op(op::I64_EQ);
        a.get(seen);
        a.set(v);
        a.out.extend_from_slice(&[op::I32_EQZ, op::BR_IF, 1]);
        a.i32(1);
        a.op(op::ELSE);
        a.i32(0);
        a.ops(&[op::END, op::END]);
    }

    fn wake_pool(&self, a: &mut Asm) {
        let (v, n, b) = (a.local(op::I64), a.local(op::I32), a.local(op::I32));
        self.rise(a, v, |a| self.only_sleep(a, v));
        a.op(op::I32_EQZ);
        a.when(|a| a.op(op::RETURN));
        a.i32(0);
        a.i32(1);
        a.atomic(atomic::I32_XCHG, POOL);
        a.when(|a| {
            a.i32(0);
            a.i32(1);
            a.atomic(atomic::I32_ADD, TOKENS);
            a.op(op::DROP);
            a.i32(0);
            a.notify(TOKENS, 1);
            a.op(op::RETURN);
        });
        // Only the first push gets here. This thread is there already.
        a.global(self.processors);
        a.i32(1);
        a.op(op::I32_SUB);
        a.set(n);
        a.block(|a| {
            // One is counted as searching; before each other one is started, it is counted, too.
            a.repeat(|a| {
                a.get(n);
                a.i32(0);
                a.op(op::I32_LE_S);
                a.branch_if(1);
                a.call(self.function(Part::New));
                a.tee(b);
                a.op(op::I32_EQZ);
                a.branch_if(1);
                a.get(b);
                a.i32(SEARCH);
                a.atomic(atomic::I32_STORE, JOB);
                self.launch(a, b);
                a.op(op::I32_EQZ);
                a.branch_if(1);
                self.idle(a, ONE_SEARCHES);
                a.op(op::DROP);
                a.get(n);
                a.i32(1);
                a.op(op::I32_SUB);
                a.set(n);
                a.branch(0);
            });
        });
        self.idle(a, -ONE_SEARCHES);
        a.op(op::DROP);
    }

    /// What a thread of the pool does. It does not return.
    fn search(&self, a: &mut Asm) {
        let (left, r, v, t) = (a.local(op::I64), a.local(op::I32), a.local(op::I64), a.local(op::I32));
        a.repeat(|a| {
            a.i64(SPINS);
            a.set(left);
            a.repeat(|a| {
                a.call(self.function(Part::Take));
                a.tee(r);
                a.when(|a| {
                    // The last that searched wakes another.
                    self.idle(a, -ONE_SEARCHES);
                    a.i64(32);
                    a.op(op::I64_SHR_U);
                    a.i64(1);
                    a.op(op::I64_EQ);
                    a.when(|a| a.call(self.function(Part::WakePool)));
                    a.get(r);
                    a.call(self.function(Part::Task));
                    self.idle(a, ONE_SEARCHES);
                    a.op(op::DROP);
                    a.branch(2);
                });
                a.get(left);
                a.i64(1);
                a.op(op::I64_SUB);
                a.tee(left);
                a.i64(0);
                a.op(op::I64_NE);
                a.branch_if(0);
            });
            self.idle(a, -TO_SEARCH);
            a.op(op::DROP);
            a.call(self.function(Part::Look));
            a.when(|a| {
                // There is something. Back to searching, unless someone has seen to that already.
                self.rise(a, v, |a| {
                    a.get(v);
                    a.ops(&[op::I32_WRAP_I64, op::I32_EQZ, op::I32_EQZ]);
                });
                a.branch_if(1);
            });
            a.repeat(|a| {
                a.i32(0);
                a.atomic(atomic::I32_LOAD, TOKENS);
                a.tee(t);
                a.op(op::I32_EQZ);
                a.when(|a| {
                    self.sleeping(a, None, TOKENS);
                    a.i32(0);
                    a.i32(0);
                    a.i64(-1);
                    a.atomic(atomic::WAIT32, TOKENS);
                    a.op(op::DROP);
                    a.branch(1);
                });
                a.i32(0);
                a.get(t);
                a.get(t);
                a.i32(1);
                a.op(op::I32_SUB);
                a.atomic(atomic::I32_CMPXCHG, TOKENS);
                a.get(t);
                a.op(op::I32_NE);
                a.branch_if(0);
            });
            a.branch(0);
        });
    }
}

/// The instructions that leave the size of the program's memory on the stack.
pub(crate) fn memory_size() -> [u8; 6] {
    [op::I32_CONST, 0, atomic::PREFIX, atomic::I64_LOAD, atomic::align(atomic::I64_LOAD), SIZE as u8]
}

/// `run(which: i64, record: i64)` for the plain emitter: makes the call in a record. The
/// functions of the program are the Wasm functions `funcs`.
pub(crate) fn run_function(program: &Program, layout: &Layout, records: &Records, funcs: &[u32]) -> Vec<u8> {
    let mut a = Asm::new(2);
    let function = |f: FuncId| &program.funcs[f.0 as usize];
    let most = records.targets.iter().map(|f| layout.slots(function(*f).ret)).max().unwrap_or(0);
    let words: Vec<u32> = (0..most).map(|_| a.local(op::I64)).collect();
    let word = |i: u32| VALUES as u32 + 8 * i;
    for (k, target) in records.targets.iter().enumerate() {
        a.get(0);
        a.i64(k as i64);
        a.op(op::I64_EQ);
        a.when(|a| {
            let f = function(*target);
            let mut i = 0;
            for ty in &f.locals[..f.params as usize] {
                for _ in 0..layout.slots(*ty) {
                    a.get(1);
                    a.op(op::I32_WRAP_I64);
                    a.load(op::I64_LOAD, word(i) as i32);
                    if *ty == Ty::F64 {
                        a.op(op::F64_REINTERPRET_I64);
                    }
                    i += 1;
                }
            }
            a.call(funcs[target.0 as usize]);
            let results = values(layout, f.ret);
            for (i, ty) in results.iter().enumerate().rev() {
                if *ty == op::F64 {
                    a.op(op::I64_REINTERPRET_F64);
                }
                a.set(words[i]);
            }
            for (i, w) in words.iter().enumerate().take(results.len()) {
                a.get(1);
                a.op(op::I32_WRAP_I64);
                a.get(*w);
                a.store(op::I64_STORE, word(i as u32) as i32);
            }
            a.op(op::RETURN);
        });
    }
    a.finish()
}

/// The body of a function in the making.
struct Asm {
    out: Vec<u8>,
    params: usize,
    locals: Vec<u8>,
}

impl Asm {
    fn new(params: usize) -> Asm {
        Asm { out: Vec::new(), params, locals: Vec::new() }
    }

    /// The locals, the code and its end.
    fn finish(mut self) -> Vec<u8> {
        self.out.push(op::END);
        let mut body = Vec::with_capacity(self.out.len() + 2 * self.locals.len() + 2);
        uleb(&mut body, self.locals.len() as u64);
        self.locals.iter().for_each(|t| body.extend_from_slice(&[1, *t]));
        body.extend_from_slice(&self.out);
        body
    }

    /// A new local, 0 at the start.
    fn local(&mut self, ty: u8) -> u32 {
        self.locals.push(ty);
        (self.params + self.locals.len() - 1) as u32
    }

    fn op(&mut self, code: u8) {
        self.out.push(code);
    }

    fn ops(&mut self, code: &[u8]) {
        self.out.extend_from_slice(code);
    }

    fn with(&mut self, code: u8, n: u32) {
        self.out.push(code);
        uleb(&mut self.out, u64::from(n));
    }

    fn get(&mut self, l: u32) {
        self.with(op::LOCAL_GET, l);
    }

    fn set(&mut self, l: u32) {
        self.with(op::LOCAL_SET, l);
    }

    fn tee(&mut self, l: u32) {
        self.with(op::LOCAL_TEE, l);
    }

    fn global(&mut self, g: u32) {
        self.with(op::GLOBAL_GET, g);
    }

    fn set_global(&mut self, g: u32) {
        self.with(op::GLOBAL_SET, g);
    }

    fn i32(&mut self, k: i32) {
        self.out.push(op::I32_CONST);
        sleb(&mut self.out, i64::from(k));
    }

    fn i64(&mut self, k: i64) {
        self.out.push(op::I64_CONST);
        sleb(&mut self.out, k);
    }

    fn call(&mut self, f: u32) {
        self.with(op::CALL, f);
    }

    /// An ordinary load.
    fn load(&mut self, code: u8, offset: i32) {
        self.out.extend_from_slice(&[code, 0]);
        uleb(&mut self.out, offset as u64);
    }

    /// An ordinary store.
    fn store(&mut self, code: u8, offset: i32) {
        self.load(code, offset);
    }

    fn atomic(&mut self, code: u8, offset: i32) {
        self.out.extend_from_slice(&[atomic::PREFIX, code, atomic::align(code)]);
        uleb(&mut self.out, offset as u64);
    }

    /// Wakes up to `count` threads (-1: all) that sleep at the address on the stack.
    fn notify(&mut self, offset: i32, count: i32) {
        self.i32(count);
        self.atomic(atomic::NOTIFY, offset);
        self.out.push(op::DROP);
    }

    fn inside(&mut self, code: u8, inner: impl FnOnce(&mut Asm)) {
        self.out.extend_from_slice(&[code, op::BLOCK_EMPTY]);
        inner(self);
        self.out.push(op::END);
    }

    /// `inner` if the number on the stack is not 0.
    fn when(&mut self, inner: impl FnOnce(&mut Asm)) {
        self.inside(op::IF, inner);
    }

    fn either(&mut self, then: impl FnOnce(&mut Asm), els: impl FnOnce(&mut Asm)) {
        self.inside(op::IF, |a| {
            then(a);
            a.op(op::ELSE);
            els(a);
        });
    }

    fn block(&mut self, inner: impl FnOnce(&mut Asm)) {
        self.inside(op::BLOCK, inner);
    }

    /// `inner`, and again whenever it branches to it.
    fn repeat(&mut self, inner: impl FnOnce(&mut Asm)) {
        self.inside(op::LOOP, inner);
    }

    fn branch(&mut self, depth: u32) {
        self.with(op::BR, depth);
    }

    fn branch_if(&mut self, depth: u32) {
        self.with(op::BR_IF, depth);
    }
}
