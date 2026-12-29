//! The allocator of a program with threads. A program without `par let` and `spawn` gets
//! the one that the module `rt` describes, unchanged; this one is that allocator under a
//! lock, with stores of small blocks in front of it that each belong to one thread, so that
//! nearly all operations touch no memory another thread uses.
//!
//! # Levels
//!
//! 1. **Records.** Every thread that allocated something has an *area*, and in it, for each
//!    size below [`SMALL_LIMIT`], a list of blocks of exactly that size and how many more it
//!    takes. A list that is full, a *batch* of `BATCH / size` blocks, is put aside as the
//!    *spare* of its size, and a new one is started; when the current list is empty, the
//!    spare becomes the current one. So at least a batch of operations lies between two that
//!    need the next level, whatever their order.
//! 2. **The store** has, for each size and area, a list of full batches. A thread puts the
//!    spare that a new one displaces in the list of its own area. When it has neither list
//!    nor spare, it takes the last batch from there. When that list is empty and the store
//!    holds more than half of the heap, it first moves half of another area's list to it, or
//!    [`MOVED`] batches. (One list for all would do, but it mixes the memory of all threads.
//!    This way a thread that frees a structure and builds another gets its own blocks back,
//!    in the same order and still in the caches of its processor. If it took what another
//!    thread has just freed whenever there is something, threads that build and free large
//!    structures by turns would pass the same few blocks around for ever.)
//! 3. **The region** of a thread: a block of [`REGION`] bytes from which it cuts small
//!    blocks of any size when the store has none for it. Only the thread writes to it.
//! 4. **The heap**, as described in `rt`: free blocks that merge with their neighbours.
//!
//! Blocks of [`SMALL_LIMIT`] bytes and more come from level 4. Below [`KEPT_LIMIT`] bytes they stay with the
//! thread that frees them, in a list for each class of sizes, eight for each doubling. A request is
//! rounded up to where a class begins, so that every block in its list fits, and the first one of the next
//! [`KEPT_NEXT`] classes does, too. The classes begin at `32 + (8 + j) 2^k`: with the words in front of them,
//! `2^k` bytes of a string or a vector are the first size of a class. When a thread keeps more bytes than its area
//! allows, it gives half of them to the heap at once, the largest blocks first. It may keep [`KEPT_LEAST`] bytes,
//! or its part of a quarter of the heap if that is more.
//!
//! Blocks from there up to [`COMMON_LIMIT`] bytes are *common*: whoever frees one puts it in a list for all threads, eight for each doubling
//! again. Whoever needs one looks there first, at up to [`COMMON_TRIES`] blocks of each of two classes, for one that is large enough and at most
//! an eighth too large, as those that threads keep are. These lists have a lock of their own, at
//! [`COMMON_LOCK`], which is held for a few instructions, where that of the heap is held while blocks are merged and pages go back to the system. No thread has
//! blocks of these sizes for itself, because a few of them are as much as all else that it keeps. How many bytes there may be follows from how many the
//! program has in blocks of these sizes now ([`COMMON_HELD`]): a quarter of that, or [`COMMON_LEAST`] bytes for all threads together. If there are more, they go to
//! the heap until there is half as much as there may be. So after a program has freed what it had, a few MB are left, however much it was,
//! and the pages of the rest go back to the system. Whoever holds the lock of the heap may take this one, and never the other way round.
//!
//! Levels 2 and 4 are used only with the lock at [`HEAP_LOCK`] held. All blocks of the first
//! three levels, those that threads keep, and the common ones, are marked in use, as those of the quick lists are.
//!
//! A block may be freed by another thread than the one that allocated it: it goes to the
//! records of the thread that frees it. When one thread allocates and another frees for
//! ever, the second hands full batches to the store and the first takes them from there, so
//! the memory they need stays within two batches per size and thread, one region per
//! thread, and what the store may hold: `rt.more` gives the store back to the heap when the
//! heap top would rise although the store holds more than half of the heap (or anything, for
//! a request above [`REGION`] bytes). So while the heap grows, the store holds at most as
//! much as everything else: threads that keep what they free cost at most twice the memory.
//! And `rt.more` gives back the large blocks that the thread keeps which needs memory, if
//! they have more than [`KEPT_LEAST`] bytes or the request is not for a size that is kept, and the common ones if they have
//! more than [`COMMON_LEAST`] bytes. Where the system has no more memory, all of that goes back, and what else this thread has for later:
//! [`FnTable::more_shared`] says what follows from that.
//!
//! Cutting from fresh memory when many small free blocks lie about would let the heap grow
//! without need. A new region is therefore only taken when some free block has room for it,
//! or when less than a quarter of the heap is free; otherwise the blocks are taken
//! one by one, each where it fits. So they are where a region fits nowhere and there is no more memory.
//!
//! # What is shared
//!
//! - The header of a block in use belongs to its owner except for the flag [`PREV_FREE`],
//!   which the heap sets and clears, with the lock held, when the block before it becomes
//!   free or is taken. The owner reads the size from the header without the lock. Both do it
//!   with `StoreWord` and `LoadWord`, and every value the word has while the block is in use
//!   has the same size in it.
//! - The numbers of batches from [`STORE_BASE`] on are written with the lock held, and read without
//!   it by a thread that wants to know whether there is one: with `StoreWord` and `LoadWord`, too.
//! - What is about the common blocks from [`COMMON_BYTES`] on, and the first two words of each of them, belong to who holds their lock. Their sizes
//!   are read from the second word, and not from the header, in which the heap may be setting a flag.
//! - The first header of a region is the only one whose owner changes the size: with the lock
//!   held.
//! - [`EMPTY_STR`] and [`NOWHERE`] are never written.
//! - Everything else is written by one thread, or with the lock held, and read by that thread or
//!   with the lock held. Only `rt.settle` reads the records of all threads, for the counters: when
//!   threads still run at the end of the program, what it gets from them is any number, and so are
//!   the counters, which nothing but tests looks at.
//!
//! That a block passes from one thread to another in the program is no race either: every
//! way to pass one (a branch and its results, the arguments of `spawn`, a channel, the
//! store) orders what the first thread did before what the second does.
//!
//! # Memory map
//!
//! | Address | Content |
//! |---|---|
//! | [`NOWHERE`] (3456) .. | 1024 bytes that are always 0: the records of a thread without an area. No list has a block, and none takes one, so the first operation of a thread finds its way to `rt.area` without a test for it |
//! | [`HEAP_LOCK`] (4480) | the lock |
//! | [`STORE_BYTES`] (4544) | the bytes of the batches in the store |
//! | [`AREAS`] (4552) | the first area, or 0 |
//! | [`IDLE_AREAS`] (4560) | the first area that no thread has, or 0 |
//! | [`AREA_COUNT`] (4568) | how many areas there are |
//! | [`LAST_TRY`] (4576) | how far `rt.more` is when it tries again, else 0 |
//! | [`MAY_FAIL`] (4584) | 1 while who asks for a block can do with less |
//! | [`REFUSED`] (4592) | 1 if there was no more memory when it was last asked for |
//! | [`USES`] (4600) | how often a list of free blocks was changed, or a thread gave pages back, in a program with a [`rest`](super::rest) |
//! | [`STORE_BASE`] (4608) + s / 2 | the number of batches of blocks of `s` bytes in the store |
//! | [`COMMON_LOCK`] (5120) | the lock of the common lists |
//! | [`COMMON_BYTES`] (5184) | the bytes of the common blocks |
//! | [`COMMON_BLOCKS`] (5192) | their number |
//! | [`COMMON_HELD`] (5200) | the bytes of the blocks of these sizes that the program has |
//! | [`COMMON`] (5208) + 8 k | the first common block of class `k` + 65, or 0, for k from 0 to 23, and 0 behind them |
//! | [`SHARED_HEAP_START`] (5440) .. | blocks |
//!
//! The addresses below [`QUICK_BASE`] are used as `rt` says, with the lock held.
//! [`LIVE_BLOCKS`] and [`LIVE_BYTES`] count the blocks that the threads hold, those in their
//! records included, and the common ones; `rt.settle`, which runs when `main` is done, takes the latter off, so
//! that the counters are exact at the end.
//!
//! The thread's word (`PrimOp::Own`) is the address of its area less [`NOWHERE`], so that it
//! is 0 at first. An area `a`, on a cache line boundary, has:
//!
//! | Address | Content |
//! |---|---|
//! | `a` | the next area |
//! | `a + 8` | the next idle area |
//! | `a + 16` | where untouched memory began when the last large block was allocated |
//! | `a + 24` | the start of the region, or 0 |
//! | `a + s`, `a + s + 8` | the first block of the list for `s` bytes, or 0; how many it takes |
//! | `a + 1024` | the bytes of the large blocks that the thread keeps |
//! | `a + 1032` | the number of these blocks |
//! | `a + 1040` | how many bytes they may have |
//! | `a + 1024 + s` | the spare for `s` bytes, or 0 |
//! | `a + 2048 + s` | the first batch of the area's list in the store for `s` bytes, or 0 (used with the lock held) |
//! | `a + 3072 + 8 k` | the first kept block of class `k`, or 0, for k from 0 to 64, and 0 for the three behind them. No request takes one of class 0, which is below 1056 bytes: small blocks with a rest of 16 bytes |
//! | `a + 3616` | 192 bytes for what a [`rest`](super::rest) asks the system and what it answers |
//!
//! The first word of a block in a list is the next one, or 0; the second word of the first
//! block of a batch in the store is the first block of the next batch.

use super::rest::{BUSY, DONE, MORE, SEEN, USED};
use super::*;

pub const NOWHERE: i64 = ROOM;
pub const HEAP_LOCK: i64 = NOWHERE + SMALL_LIMIT;
pub const STORE_BYTES: i64 = HEAP_LOCK + 64;
pub const AREAS: i64 = STORE_BYTES + 8;
pub const IDLE_AREAS: i64 = STORE_BYTES + 16;
pub const AREA_COUNT: i64 = STORE_BYTES + 24;
/// How far `rt.more` is: 0, 1 when what is over its limit was given back, 2 when all was because there is no more memory.
const LAST_TRY: i64 = STORE_BYTES + 32;
/// 1 while who asks can do with less: then `rt.more` yields 0 where it would end the program.
const MAY_FAIL: i64 = STORE_BYTES + 40;
/// 1 if there was no more memory when it was last asked for.
const REFUSED: i64 = STORE_BYTES + 48;
const USES: i64 = REFUSED + 8;
pub const STORE_BASE: i64 = STORE_BYTES + 64;
pub const COMMON_LOCK: i64 = STORE_BASE + SMALL_LIMIT / 2;
pub const COMMON_BYTES: i64 = COMMON_LOCK + 64;
pub const COMMON_BLOCKS: i64 = COMMON_BYTES + 8;
/// The bytes of the blocks of these sizes that the program has.
pub const COMMON_HELD: i64 = COMMON_BYTES + 16;
pub const COMMON: i64 = COMMON_BYTES + 24;
pub const SHARED_HEAP_START: i64 = (COMMON + 8 * (COMMON_CLASSES + 1) + 63) & -64;
/// The bytes from which a thread cuts small blocks: 2^16, where a size class begins that is
/// the first of a group.
pub const REGION: i64 = 1 << 16;
/// A batch is this many bytes, or a little less. The larger it is, the less often a thread
/// needs the lock. (The tests of this module have small ones, to use the store often.)
pub const BATCH: i64 = if cfg!(test) { 4096 } else { 1 << 15 };
/// The most batches that a thread takes from another's list at once: 256 KiB.
pub const MOVED: i64 = (1 << 18) / BATCH;
/// New blocks are cut this many bytes at a time, or a little less, so that a thread that
/// needs a few blocks of a size does not write to the memory of a whole batch.
const CUT: i64 = 4096;
/// The offset of the spares in an area.
pub const SPARES: i64 = SMALL_LIMIT;
/// The offset of the area's lists in the store.
pub const STORED: i64 = 2 * SMALL_LIMIT;
/// The offset of the lists of large blocks that the thread keeps.
pub const KEPT: i64 = 3 * SMALL_LIMIT;
/// The bytes by which the classes of their sizes are moved up.
const KEPT_FIRST: i64 = 32;
/// Blocks below this size are kept: eight doublings above `SMALL_LIMIT`.
pub const KEPT_LIMIT: i64 = KEPT_FIRST + (SMALL_LIMIT << 8);
pub const KEPT_CLASSES: i64 = 65;
/// Blocks from [`KEPT_LIMIT`] up to this size are common: three doublings more.
pub const COMMON_LIMIT: i64 = KEPT_FIRST + (SMALL_LIMIT << 11);
pub const COMMON_CLASSES: i64 = 24;
/// What the common lists may have, however little the program has of such blocks.
pub const COMMON_LEAST: i64 = 1 << 22;
/// They may have the bytes that it has, divided by two so many times, if that is more.
const COMMON_PART: i64 = 2;
/// So many blocks of a common list are looked at.
const COMMON_TRIES: i64 = 4;
/// So many classes above that of a request are looked at.
const KEPT_NEXT: i64 = 2;
/// What each thread may keep in large blocks, however small the heap is: 4 MiB, about as much as in small ones.
const KEPT_LEAST: i64 = if cfg!(test) { 1 << 14 } else { 1 << 22 };
const ROOM_AT: i64 = KEPT + 8 * (KEPT_CLASSES + 1 + KEPT_NEXT);
const AREA_BYTES: i64 = ROOM_AT + super::rest::ROOM_BYTES;
/// The block of an area, with what it takes to place it on a cache line. It is a multiple of
/// 32 bytes, as [`SHARED_HEAP_START`] and [`REGION`] are, so that blocks of 32 bytes, the
/// most frequent size, lie in one cache line each, as in a program without threads.
const AREA_BLOCK: i64 = AREA_BYTES + 96;

/// Offsets in an area.
const NEXT: i64 = 0;
const NEXT_IDLE: i64 = 8;
const UNTOUCHED: i64 = 16;
pub const REGION_AT: i64 = 24;
pub const KEPT_BYTES: i64 = SPARES;
pub const KEPT_BLOCKS: i64 = SPARES + 8;
const KEPT_MOST: i64 = SPARES + 16;

const _: () = assert!(HEAP_LOCK % 64 == 0 && STORE_BYTES % 64 == 0 && COMMON_LOCK % 64 == 0);
const _: () = assert!(SHARED_HEAP_START == 5440 && SHARED_HEAP_START % 32 == 0 && AREA_BLOCK % 32 == 0);

fn own() -> Expr {
    prim(PrimOp::Own, vec![])
}

fn lock() -> Expr {
    prim(PrimOp::Lock, vec![int(HEAP_LOCK)])
}

fn unlock() -> Expr {
    prim(PrimOp::Unlock, vec![int(HEAP_LOCK)])
}

/// The record for `size` bytes in the area that the thread's word `own` stands for.
fn record(own: Expr, size: Expr) -> Expr {
    add(own, add(size, int(NOWHERE)))
}

/// The class of kept blocks to which `size >= SMALL_LIMIT` belongs: 0 below 1056 bytes. A binary64 number has the
/// doubling in its exponent and the eighth in the bits after it, and all sizes are such numbers.
fn kept_class(size: Expr) -> Expr {
    const ZERO: i64 = 8 * (1023 + SMALL_LIMIT.ilog2() as i64) - 1;
    let bits = prim(PrimOp::FToBits, vec![prim(PrimOp::FFromI64, vec![sub(size, int(KEPT_FIRST))])]);
    sub(prim(PrimOp::ShrU, vec![bits, int(52 - 3)]), int(ZERO))
}

/// The size with which class `k >= 1` begins.
fn kept_size(k: Expr) -> Expr {
    let k = sub(k, int(1));
    let eighths = add(and(k.clone(), 7), int(8));
    add(prim(PrimOp::Shl, vec![eighths, add(prim(PrimOp::ShrU, vec![k, int(3)]), int((SMALL_LIMIT / 8).ilog2().into()))]), int(KEPT_FIRST))
}

/// The list of class `k` in the area that the thread's word `own` stands for.
fn kept_list(own: Expr, k: Expr) -> Expr {
    add(own, add(mul(k, int(8)), int(NOWHERE + KEPT)))
}

/// The common list for blocks of `size` bytes, from [`KEPT_LIMIT`] up to [`COMMON_LIMIT`].
fn common_list(size: Expr) -> Expr {
    add(int(COMMON - 8 * KEPT_CLASSES), mul(kept_class(size), int(8)))
}

/// How many bytes the common lists may have now, with their lock held.
fn common_limit(fb: &mut Fb) -> Expr {
    max(fb, prim(PrimOp::ShrU, vec![load(int(COMMON_HELD)), int(COMMON_PART)]), int(COMMON_LEAST))
}

/// Takes the block `p`, to which the word at `at` points, out of a common list, with the lock of these lists held.
fn uncommon(at: Expr, p: Expr) -> Vec<Expr> {
    let size = load(add(p.clone(), int(8)));
    vec![store(at, load(p)), count(COMMON_BYTES, sub(int(0), size)), count(COMMON_BLOCKS, int(-1))]
}

fn lock_common() -> Expr {
    prim(PrimOp::Lock, vec![int(COMMON_LOCK)])
}

fn unlock_common() -> Expr {
    prim(PrimOp::Unlock, vec![int(COMMON_LOCK)])
}

/// `then`, an `I64`, with the lock of the common lists held.
fn in_common(fb: &mut Fb, then: Expr) -> Expr {
    let result = fb.let_(Ty::I64, then, |fb, r| fb.seq(unlock_common(), r));
    fb.seq(lock_common(), result)
}

/// Takes the first block `p` of `size` bytes out of the list of kept ones at `at`, in the area at `a`.
fn unlist(fb: &mut Fb, a: Expr, at: Expr, p: Expr, size: Expr) -> Expr {
    let word = |k: i64| add(a.clone(), int(k));
    let steps = vec![store(at, load(p)), bump_word(word(KEPT_BYTES), sub(int(0), size))];
    fb.seqs(steps, bump_word(word(KEPT_BLOCKS), int(-1)))
}

/// The number of blocks in a batch.
fn batch(size: Expr) -> Expr {
    prim(PrimOp::Div, vec![int(BATCH), size])
}

/// The number of blocks to cut at once.
fn cut_count(size: Expr) -> Expr {
    prim(PrimOp::Div, vec![int(CUT), size])
}

/// The most bytes that the store may keep while the heap grows, and that it holds before a
/// thread takes the batches of another: half of the heap.
fn store_limit() -> Expr {
    prim(PrimOp::ShrU, vec![load(int(HEAP_TOP)), int(1)])
}

/// The number of batches for `size` bytes in the store.
fn stored(size: Expr) -> Expr {
    add(int(STORE_BASE), prim(PrimOp::ShrU, vec![size, int(1)]))
}

/// Adds `n` to the number of batches for `size` bytes, which `rt.take_batch` also reads without the
/// lock.
fn bump_stored(size: Expr, n: i64) -> Expr {
    let at = stored(size);
    prim(PrimOp::StoreWord, vec![at.clone(), add(load(at), int(n))])
}

/// Adds the expression `n`, without effects, to the word at `at`.
fn bump_word(at: Expr, n: Expr) -> Expr {
    store(at.clone(), add(load(at), n))
}

/// `then` with the lock held; it is of type `I64`.
pub(super) fn locked(fb: &mut Fb, then: Expr) -> Expr {
    let result = fb.let_(Ty::I64, then, |fb, r| fb.seq(unlock(), r));
    fb.seq(lock(), result)
}

/// Takes the first block of the current list for `total < SMALL_LIMIT`, else `rt.refill`.
pub(super) fn pop(fb: &mut Fb, refill: FuncId, total: Expr) -> Expr {
    fb.let_(Ty::I64, record(own(), total.clone()), |fb, r| {
        fb.let_(Ty::I64, load(r.clone()), |fb, p| {
            let taken = vec![store(r.clone(), load(p.clone())), bump_word(add(r, int(8)), int(1))];
            let hit = fb.seqs(taken, p.clone());
            ne0(p, hit, call(refill, vec![total]), Ty::I64)
        })
    })
}

/// Puts the block with the contents at `p` in the current list for `size < SMALL_LIMIT`, or
/// calls `rt.spill` when it takes only one more.
pub(super) fn push(fb: &mut Fb, spill: FuncId, p: Expr, size: Expr) -> Expr {
    fb.let_(Ty::I64, record(own(), size.clone()), |fb, r| {
        fb.let_(Ty::I64, load(add(r.clone(), int(8))), |fb, room| {
            let put = fb.seqs(
                vec![store(p.clone(), load(r.clone())), store(r.clone(), p.clone()), store(add(r, int(8)), sub(room.clone(), int(1)))],
                Expr::Unit,
            );
            if_(le(room, int(1)), call(spill, vec![p, size]), put, Ty::Unit)
        })
    })
}

/// After an allocation: from which address on the new block `p` is untouched. A small block
/// is taken to have been used. Of the largest small size it may have been given a rest of 16 bytes
/// too, and then its header has [`SMALL_LIMIT`]: no `rt.large` was there to say what is untouched.
pub(super) fn untouched_after(fb: &mut Fb, p: Expr) -> Expr {
    const { assert!(MIN_BLOCK == 32, "a rest has 16 bytes at most") };
    let header = prim(PrimOp::LoadWord, vec![sub(p, int(8))]);
    fb.let_(Ty::I64, size_of(header), |_, size| {
        if_(le(size, int(SMALL_LIMIT)), int(i64::MAX), load(add(own(), int(NOWHERE + UNTOUCHED))), Ty::I64)
    })
}

/// The bytes of the common blocks and of the large ones that this thread keeps, with the lock held.
pub(super) fn kept_for_later(fb: &mut Fb) -> Expr {
    let common = in_common(fb, load(int(COMMON_BYTES)));
    add(common, ne0(own(), load(add(own(), int(NOWHERE + KEPT_BYTES))), int(0), Ty::I64))
}

/// The room for a rest of this thread, which has an area.
pub(super) fn room() -> Expr {
    add(own(), int(NOWHERE + ROOM_AT))
}

/// `then` if this thread has an area, else 0. To get one it may have to wait for the lock, and to put together whatever the store has.
pub(super) fn has_room(then: Expr) -> Expr {
    ne0(own(), then, int(0), Ty::I64)
}

/// A number that is nearly always another one after a thread has taken memory from the heap or the store, or given it back. The lock is held.
fn state(fb: &mut Fb) -> Expr {
    let common = in_common(fb, load(int(COMMON_BYTES)));
    add(load(int(LIVE_BYTES)), add(mul(load(int(STORE_BYTES)), int(3)), mul(common, int(5))))
}

/// Writes down in the block `own` of a rest what the heap looks like, with the lock held.
fn note(fb: &mut Fb, own: &Expr) -> Expr {
    let now = state(fb);
    fb.seq(store(add(own.clone(), int(SEEN)), now), store(add(own.clone(), int(USED)), load(int(USES))))
}

/// The same without the lock, for which it does not wait: whoever has it uses the heap.
pub(super) fn see(fb: &mut Fb, own: &Expr) -> Expr {
    let note = note(fb, own);
    let note = fb.seqs(vec![lock(), note], unlock());
    ne0(held(), store(add(own.clone(), int(USED)), int(-1)), note, Ty::Unit)
}

/// `then` with the lock held, if no other thread has used the heap since `own` was written, and `own` is written again; else [`BUSY`]. It is [`BUSY`],
/// too, when somebody waits for the lock: who gives it back and takes it again at once is faster than a thread that has to wake up.
///
/// [`USES`] is compared exactly, because the place in a list that `own` has is a place only as long as no list was changed.
fn unless_used(fb: &mut Fb, own: &Expr, then: Expr) -> Expr {
    let after = note(fb, own);
    let waited = eq(prim(PrimOp::LoadWord, vec![int(HEAP_LOCK)]), int(2));
    let then = fb.let_(Ty::I64, then, |fb, r| {
        let r = if_(eq(r.clone(), int(MORE)), if_(waited, int(BUSY), int(MORE), Ty::I64), r, Ty::I64);
        fb.seqs(vec![count(USES, int(1)), after], r)
    });
    let before = state(fb);
    let same = eq(load(add(own.clone(), int(SEEN))), before);
    let then = if_(same, then, int(BUSY), Ty::I64);
    let then = if_(eq(load(add(own.clone(), int(USED))), load(int(USES))), then, int(BUSY), Ty::I64);
    locked(fb, then)
}

/// Whether the lock of the heap is held at this moment.
pub(super) fn held() -> Expr {
    prim(PrimOp::LoadWord, vec![int(HEAP_LOCK)])
}

impl FnTable {
    /// Counts a change of the lists of free blocks, with the lock held. It is nothing in a program without a [`rest`](super::rest).
    pub(super) fn count_use(&mut self) -> Expr {
        if self.gives_back == 0 {
            return Expr::Unit;
        }
        call(self.uses(), vec![])
    }

    fn uses(&mut self) -> FuncId {
        self.memo("rt.uses", |_, _| Fb::new(&[]).finish("rt.uses", Ty::Unit, Expr::Unit))
    }

    /// From now on the program has a rest.
    pub(super) fn uses_count(&mut self) {
        let id = self.uses();
        self.funcs[id.0 as usize] = Some(Fb::new(&[]).finish("rt.uses", Ty::Unit, count(USES, int(1))));
    }

    /// `rt.tidy_own(own) -> I64`: gives the small blocks that this thread has for later to the heap: at most two batches of each size, and its region.
    pub(super) fn tidy_own(&mut self) -> FuncId {
        self.memo("rt.tidy_own", |t, _| {
            let mut fb = Fb::new(&[Ty::I64]);
            let rest = fb.p(0);
            let mine = t.small_to_heap(&mut fb, &add(own(), int(NOWHERE)));
            let mine = ne0(own(), fb.seqs(mine, Expr::Unit), Expr::Unit, Ty::Unit);
            let mine = fb.seq(mine, int(MORE));
            let mine = super::rest::uncounted(&mut fb, mine);
            let body = unless_used(&mut fb, &rest, mine);
            // Another thread that rests may have the lock, and would stop for one that waits for it.
            let body = ne0(held(), int(BUSY), body, Ty::I64);
            fb.finish("rt.tidy_own", Ty::I64, body)
        })
    }

    /// `rt.tidy(own) -> I64`: gives something of what is kept for later to the heap: `part` bytes and a block at most of the large blocks that this thread
    /// keeps, or of the common ones, or one batch of the store.
    pub(super) fn tidy_store(&mut self, part: i64) -> FuncId {
        let first = self.memo("rt.first_batch", |t, me| {
            let list = t.release_list();
            let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (a, size) = (fb.p(0), fb.p(1));
            let slot = add(a.clone(), add(size.clone(), int(STORED)));
            let here = fb.let_(Ty::I64, load(slot.clone()), |fb, b| {
                let gone = vec![
                    store(slot, load(add(b.clone(), int(8)))),
                    bump_stored(size.clone(), -1),
                    count(STORE_BYTES, sub(int(0), mul(batch(size.clone()), size.clone()))),
                    call(list, vec![b.clone()]),
                ];
                ne0(b, fb.seqs(gone, int(MORE)), call(me, vec![a.clone(), add(size.clone(), int(16))]), Ty::I64)
            });
            let next = call(me, vec![load(add(a.clone(), int(NEXT))), int(MIN_BLOCK)]);
            let body = ne0(a, if_(lt(size, int(SMALL_LIMIT)), here, next, Ty::I64), int(DONE), Ty::I64);
            fb.finish("rt.first_batch", Ty::I64, body)
        });
        self.memo("rt.tidy", |t, _| {
            let (kept, common) = (t.empty_kept(), t.empty_common());
            let mut fb = Fb::new(&[Ty::I64]);
            let rest = fb.p(0);
            let batches = call(first, vec![load(int(AREAS)), int(MIN_BLOCK)]);
            let shared = in_common(&mut fb, load(int(COMMON_BYTES)));
            let some = fb.seq(call(common, vec![int(0), int(part)]), int(MORE));
            let then = ne0(shared, some, batches, Ty::I64);
            let a = add(own(), int(NOWHERE));
            let mine = ne0(own(), load(add(a.clone(), int(KEPT_BYTES))), int(0), Ty::I64);
            let then = fb.let_(Ty::I64, mine, |fb, n| {
                let to = max(fb, int(0), sub(n.clone(), int(part)));
                let some = fb.seq(call(kept, vec![a.clone(), add(a, int(KEPT + 8 * (KEPT_CLASSES - 1))), to]), int(MORE));
                ne0(n, some, then, Ty::I64)
            });
            let then = super::rest::uncounted(&mut fb, then);
            let body = unless_used(&mut fb, &rest, then);
            fb.finish("rt.tidy", Ty::I64, body)
        })
    }

    /// `rt.give(own) -> I64` with the lock held.
    pub(super) fn give_shared(&mut self, give: FuncId) -> FuncId {
        self.memo("rt.give_shared", |_, _| {
            let mut fb = Fb::new(&[Ty::I64]);
            let rest = fb.p(0);
            let body = unless_used(&mut fb, &rest, call(give, vec![rest.clone()]));
            fb.finish("rt.give_shared", Ty::I64, body)
        })
    }

    /// `rt.area() -> own`: the thread's word, after giving it an area if it has none.
    fn area(&mut self) -> FuncId {
        self.memo("rt.area", |t, _| {
            let new = t.new_area();
            let mut fb = Fb::new(&[]);
            let body = fb.let_(Ty::I64, own(), |_, own| ne0(own.clone(), own, call(new, vec![]), Ty::I64));
            fb.finish("rt.area", Ty::I64, body)
        })
    }

    fn new_area(&mut self) -> FuncId {
        self.memo("rt.new_area", |t, _| {
            let (take, reset) = (t.take(), t.reset_records());
            let mut fb = Fb::new(&[]);
            let again = |a: Expr| store(int(IDLE_AREAS), load(add(a, int(NEXT_IDLE))));
            let fresh = fb.let_(Ty::I64, call(take, vec![int(AREA_BLOCK)]), |fb, b| {
                fb.let_(Ty::I64, and(add(b, int(8 + 63)), -64), |fb, a| {
                    let clear = prim(PrimOp::Fill64, vec![a.clone(), int(AREA_BYTES / 8), int(0)]);
                    let link = vec![
                        clear,
                        call(reset, vec![add(a.clone(), int(MIN_BLOCK)), int(MIN_BLOCK)]),
                        store(add(a.clone(), int(KEPT_MOST)), int(KEPT_LEAST)),
                        store(a.clone(), load(int(AREAS))),
                        store(int(AREAS), a.clone()),
                        bump_word(int(AREA_COUNT), int(1)),
                    ];
                    fb.seqs(link, a)
                })
            });
            let found = fb.let_(Ty::I64, load(int(IDLE_AREAS)), |fb, a| {
                let old = fb.seq(again(a.clone()), a.clone());
                ne0(a, old, fresh, Ty::I64)
            });
            let area = locked(&mut fb, found);
            let body = fb.let_(Ty::I64, area, |fb, a| {
                fb.let_(Ty::I64, sub(a, int(NOWHERE)), |fb, own| fb.seq(prim(PrimOp::SetOwn, vec![own.clone()]), own))
            });
            fb.finish("rt.new_area", Ty::I64, body)
        })
    }

    /// `rt.reset_records(r, size) -> Unit`: the lists from the one at `r`, for blocks of
    /// `size` bytes, take a batch each.
    fn reset_records(&mut self) -> FuncId {
        self.memo("rt.reset_records", |_, me| {
            let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (r, size) = (fb.p(0), fb.p(1));
            let one = store(add(r.clone(), int(8)), batch(size.clone()));
            let next = call(me, vec![add(r, int(16)), add(size.clone(), int(16))]);
            let step = fb.seq(one, next);
            let body = if_(lt(size, int(SMALL_LIMIT)), step, Expr::Unit, Ty::Unit);
            fb.finish("rt.reset_records", Ty::Unit, body)
        })
    }

    /// `rt.refill(total) -> p`: an allocation of `total < SMALL_LIMIT` bytes when the current
    /// list is empty. A block at `p`, and what comes with it becomes the current list.
    pub(super) fn refill(&mut self) -> FuncId {
        self.memo("rt.refill", |t, _| {
            let (area, take, cut) = (t.area(), t.take_batch(), t.cut());
            let mut fb = Fb::new(&[Ty::I64]);
            let total = fb.p(0);
            let body = fb.let_(Ty::I64, call(area, vec![]), |fb, own| {
                fb.let_(Ty::I64, record(own.clone(), total.clone()), |fb, r| {
                    // The rest of the batch `b` is the current list, and `b` is taken.
                    let first = |fb: &mut Fb, b: Expr| {
                        let rest = vec![store(r.clone(), load(b.clone())), store(add(r.clone(), int(8)), int(1))];
                        fb.seqs(rest, b)
                    };
                    let spare = add(r.clone(), int(SPARES));
                    fb.let_(Ty::I64, load(spare.clone()), |fb, b| {
                        let used = first(fb, b.clone());
                        let mine = fb.seq(store(spare, int(0)), used);
                        let other = fb.let_(Ty::I64, call(take, vec![r.clone(), total.clone()]), |fb, b| {
                            let used = first(fb, b.clone());
                            ne0(b, used, call(cut, vec![own, total.clone(), r.clone()]), Ty::I64)
                        });
                        ne0(b, mine, other, Ty::I64)
                    })
                })
            });
            fb.finish("rt.refill", Ty::I64, body)
        })
    }

    /// `rt.take_batch(r, size) -> p`: the first block of a full batch from the store, or 0,
    /// for the thread with the record `r` for `size` bytes. It is one that this thread put
    /// there, unless the store is so full that it must take from the others.
    fn take_batch(&mut self) -> FuncId {
        self.memo("rt.take_batch", |t, _| {
            let share = t.share_batches();
            let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (r, size) = (fb.p(0), fb.p(1));
            let slot = add(r, int(STORED));
            let others = call(share, vec![slot.clone(), size.clone()]);
            let others = if_(lt(store_limit(), load(int(STORE_BYTES))), others, Expr::Unit, Ty::Unit);
            let have = ne0(load(slot.clone()), Expr::Unit, others, Ty::Unit);
            let found = fb.let_(Ty::I64, load(slot.clone()), |fb, b| {
                let taken = fb.let_(Ty::I64, batch(size.clone()), |fb, n| {
                    fb.let_(Ty::I64, mul(n.clone(), size.clone()), |fb, bytes| {
                        let gone = vec![
                            store(slot, load(add(b.clone(), int(8)))),
                            bump_stored(size, -1),
                            count(STORE_BYTES, sub(int(0), bytes.clone())),
                            count(LIVE_BLOCKS, n),
                            count(LIVE_BYTES, bytes),
                        ];
                        fb.seqs(gone, b.clone())
                    })
                });
                ne0(b, taken, int(0), Ty::I64)
            });
            let found = fb.seq(have, found);
            // Most often there is none, and one word read without the lock says so. A batch
            // that another thread is just about to give is missed, as if it came later.
            let body = locked(&mut fb, found);
            let body = ne0(t.load_word(stored(fb.p(1))), body, int(0), Ty::I64);
            fb.finish("rt.take_batch", Ty::I64, body)
        })
    }

    /// `rt.share_batches(slot, size) -> Unit`: moves batches to the empty list at `slot` from
    /// that of another area, if one has any: the first half of its list, or [`MOVED`].
    fn share_batches(&mut self) -> FuncId {
        self.memo("rt.share_batches", |t, _| {
            let (find, middle) = (t.find_batch(), t.middle());
            let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (slot, size) = (fb.p(0), fb.p(1));
            let body = fb.let_(Ty::I64, call(find, vec![load(int(AREAS)), size]), |fb, from| {
                let half = fb.let_(Ty::I64, load(from.clone()), |fb, b| {
                    fb.let_(Ty::I64, call(middle, vec![b.clone(), b.clone(), int(MOVED)]), |fb, last| {
                        let link = add(last, int(8));
                        fb.seqs(vec![store(from.clone(), load(link.clone())), store(link, int(0))], store(slot, b))
                    })
                });
                ne0(from, half, Expr::Unit, Ty::Unit)
            });
            fb.finish("rt.share_batches", Ty::Unit, body)
        })
    }

    /// `rt.middle(slow, fast, steps) -> batch`: the batch in the middle of a list, or the one
    /// after `steps - 1` steps; `fast` is as far from `slow` as that is from the start.
    fn middle(&mut self) -> FuncId {
        self.memo("rt.middle", |_, me| {
            let mut fb = Fb::new(&[Ty::I64, Ty::I64, Ty::I64]);
            let (slow, fast, steps) = (fb.p(0), fb.p(1), fb.p(2));
            let next = |b: Expr| load(add(b, int(8)));
            let body = fb.let_(Ty::I64, next(fast), |fb, one| {
                let two = fb.let_(Ty::I64, next(one.clone()), |_, two| {
                    let further = call(me, vec![next(slow.clone()), two.clone(), sub(steps.clone(), int(1))]);
                    ne0(two, further, slow.clone(), Ty::I64)
                });
                if_(lt(int(1), steps.clone()), ne0(one, two, slow.clone(), Ty::I64), slow.clone(), Ty::I64)
            });
            fb.finish("rt.middle", Ty::I64, body)
        })
    }

    /// `rt.find_batch(a, size) -> slot`: the first list for `size` bytes that is not empty in
    /// the areas from `a` on, or 0.
    fn find_batch(&mut self) -> FuncId {
        self.memo("rt.find_batch", |_, me| {
            let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (a, size) = (fb.p(0), fb.p(1));
            let slot = add(a.clone(), add(size.clone(), int(STORED)));
            let here = fb.let_(Ty::I64, slot, |_, slot| {
                let next = call(me, vec![load(add(a.clone(), int(NEXT))), size]);
                ne0(load(slot.clone()), slot, next, Ty::I64)
            });
            let body = ne0(a, here, int(0), Ty::I64);
            fb.finish("rt.find_batch", Ty::I64, body)
        })
    }

    /// `rt.cut(own, total, r) -> p`: a block for `total` bytes from the region or the heap.
    /// Those that are cut with it become the current list of the record `r`, which is empty.
    fn cut(&mut self) -> FuncId {
        self.memo("rt.cut", |t, me| {
            let (slice, single, new) = (t.slice(), t.single(), t.new_region());
            let mut fb = Fb::new(&[Ty::I64, Ty::I64, Ty::I64]);
            let (own, total, r) = (fb.p(0), fb.p(1), fb.p(2));
            let at = add(own.clone(), int(NOWHERE + REGION_AT));
            let body = fb.let_(Ty::I64, load(at.clone()), |fb, region| {
                let again = call(me, vec![own.clone(), total.clone(), r.clone()]);
                let renewed = fb.let_(Ty::I64, call(new, vec![]), |fb, b| {
                    let there = fb.seq(store(at.clone(), b.clone()), again);
                    ne0(b, there, call(single, vec![total.clone(), r.clone()]), Ty::I64)
                });
                let from = call(slice, vec![region.clone(), total.clone(), r.clone(), at.clone()]);
                ne0(region, from, renewed, Ty::I64)
            });
            fb.finish("rt.cut", Ty::I64, body)
        })
    }

    /// `rt.take_or_none(total) -> block`: `rt.take`, but 0 where that would end the program because there is no more memory.
    fn take_or_none(&mut self) -> FuncId {
        self.memo("rt.take_or_none", |t, _| {
            let take = t.take();
            let mut fb = Fb::new(&[Ty::I64]);
            let taken = call(take, vec![fb.p(0)]);
            let taken = fb.let_(Ty::I64, taken, |fb, b| fb.seq(store(int(MAY_FAIL), int(0)), b));
            let body = fb.seq(store(int(MAY_FAIL), int(1)), taken);
            fb.finish("rt.take_or_none", Ty::I64, body)
        })
    }

    /// `rt.new_region() -> block`: [`REGION`] bytes of the heap (or 16 more), or 0 when the
    /// heap should be filled up first, or there is no room for so much and no more memory.
    fn new_region(&mut self) -> FuncId {
        self.memo("rt.new_region", |t, _| {
            let (take, scan) = (t.take_or_none(), t.scan());
            let mut fb = Fb::new(&[]);
            // The classes of `REGION` bytes and more are those of a group and the ones after.
            let class = 64 + 8 * i64::from((REGION / SMALL_LIMIT).ilog2());
            let fits = call(scan, vec![int(GROUP_BASE + class), add(load(int(HIGH_GROUP)), int(8))]);
            let heap = sub(load(int(HEAP_TOP)), int(SHARED_HEAP_START));
            let full = le(mul(load(int(FREE_BYTES)), int(4)), max(&mut fb, heap, int(0)));
            let full = if_(eq(load(int(REFUSED)), int(0)), full, Expr::Bool(false), Ty::Bool);
            // Where there is no more memory, single blocks may still fit where no region does.
            let got = call(take, vec![int(REGION)]);
            let new = if_(full, got.clone(), ne0(fits, got, int(0), Ty::I64), Ty::I64);
            let body = locked(&mut fb, new);
            fb.finish("rt.new_region", Ty::I64, body)
        })
    }

    /// `rt.slice(region, total, r, at) -> p`: cuts up to [`CUT`] bytes of blocks of `total` bytes
    /// from the front of the region. The last is the result, with what is left of the region
    /// when that is too small to be a block; the others become the list of `r`. The word at
    /// `at` gets the new start of the region, or 0.
    fn slice(&mut self) -> FuncId {
        self.memo("rt.slice", |t, _| {
            let chain = t.chain();
            let mut fb = Fb::new(&[Ty::I64, Ty::I64, Ty::I64, Ty::I64]);
            let (b, total, r, at) = (fb.p(0), fb.p(1), fb.p(2), fb.p(3));
            // The size in the header of the region is this thread's alone.
            let body = fb.let_(Ty::I64, size_of(t.load_word(b.clone())), |fb, size| {
                let fit = prim(PrimOp::Div, vec![size.clone(), total.clone()]);
                fb.let_(Ty::I64, fit, |fb, fit| {
                    let most = cut_count(total.clone());
                    let n = fb.let_(Ty::I64, most, |_, most| if_(lt(fit.clone(), most.clone()), fit, most, Ty::I64));
                    fb.let_(Ty::I64, n, |fb, n| {
                        // `total` is below 1024, and `REGION` a multiple of 16, so a region
                        // that is too small for one block is one that has less than that.
                        let end = add(b.clone(), mul(n.clone(), total.clone()));
                        let cut = fb.let_(Ty::I64, end, |fb, end| {
                            fb.let_(Ty::I64, sub(add(b.clone(), size.clone()), end.clone()), |fb, rest| {
                                fb.let_(Ty::Bool, lt(rest.clone(), int(MIN_BLOCK)), |fb, all| {
                                    let last = sub(end.clone(), total.clone());
                                    fb.let_(Ty::I64, last, |fb, last| {
                                        let extra = if_(all.clone(), rest.clone(), int(0), Ty::I64);
                                        let left = if_(all.clone(), Expr::Unit, store(end.clone(), rest), Ty::Unit);
                                        let next = if_(all, int(0), end, Ty::I64);
                                        fb.let_(Ty::I64, add(total.clone(), extra), |fb, given| {
                                            // Every header but the first, before the lock is
                                            // taken: a new page is not awaited with it held.
                                            let others = lt(b.clone(), last.clone());
                                            let set_last = store(last.clone(), given.clone());
                                            let list = call(chain, vec![b.clone(), total.clone(), last.clone()]);
                                            let many = fb.seqs(vec![set_last, list, store(r.clone(), add(b.clone(), int(8)))], Expr::Unit);
                                            let room = add(sub(batch(total.clone()), n.clone()), int(1));
                                            let first = if_(others.clone(), total.clone(), given.clone(), Ty::I64);
                                            // The size changes, the flag stays.
                                            let shrink = store(b.clone(), add(sub(load(b.clone()), size), first));
                                            let bytes = add(mul(sub(n.clone(), int(1)), total.clone()), given);
                                            fb.seqs(
                                                vec![
                                                    left,
                                                    if_(others, many, Expr::Unit, Ty::Unit),
                                                    store(add(r, int(8)), room),
                                                    store(at.clone(), next),
                                                    lock(),
                                                    shrink,
                                                    count(LIVE_BLOCKS, n.clone()),
                                                    count(LIVE_BYTES, bytes),
                                                    unlock(),
                                                ],
                                                add(last, int(8)),
                                            )
                                        })
                                    })
                                })
                            })
                        });
                        // Too small for a block of this size: back to the heap.
                        let give = t.give_block();
                        let refill = t.refill();
                        let small =
                            fb.seqs(vec![store(at.clone(), int(0)), call(give, vec![b.clone()])], call(refill, vec![total.clone()]));
                        ne0(n, cut, small, Ty::I64)
                    })
                })
            });
            fb.finish("rt.slice", Ty::I64, body)
        })
    }

    /// `rt.chain(b, total, last) -> Unit`: links the contents of the blocks of `total` bytes
    /// from `b` below `last` to a list, and writes the headers of all but the first.
    fn chain(&mut self) -> FuncId {
        self.memo("rt.chain", |_, me| {
            let mut fb = Fb::new(&[Ty::I64, Ty::I64, Ty::I64]);
            let (b, total, last) = (fb.p(0), fb.p(1), fb.p(2));
            let body = fb.let_(Ty::I64, add(b.clone(), total.clone()), |fb, next| {
                let link = add(b, int(8));
                let step = fb.seqs(
                    vec![store(link.clone(), add(next.clone(), int(8))), store(next.clone(), total.clone())],
                    call(me, vec![next.clone(), total, last.clone()]),
                );
                if_(lt(next, last), step, store(link, int(0)), Ty::Unit)
            });
            fb.finish("rt.chain", Ty::Unit, body)
        })
    }

    /// `rt.give_block(block) -> Unit`: `rt.release` with the lock.
    fn give_block(&mut self) -> FuncId {
        self.memo("rt.give_block", |t, _| {
            let release = t.release();
            let mut fb = Fb::new(&[Ty::I64]);
            let b = fb.p(0);
            let body = fb.seqs(vec![lock(), call(release, vec![b])], unlock());
            fb.finish("rt.give_block", Ty::Unit, body)
        })
    }

    /// `rt.single(total, r) -> p`: blocks for `total` bytes, each from where it fits best in
    /// the heap: as many as are cut at once, unless one turns out larger, which is then the
    /// result.
    fn single(&mut self) -> FuncId {
        self.memo("rt.single", |t, _| {
            let gather = t.gather();
            let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (total, r) = (fb.p(0), fb.p(1));
            let all = call(gather, vec![total.clone(), r, cut_count(total)]);
            let body = locked(&mut fb, all);
            fb.finish("rt.single", Ty::I64, body)
        })
    }

    /// `rt.gather(total, r, n) -> p`: `rt.single` for the `n` blocks that are left.
    fn gather(&mut self) -> FuncId {
        self.memo("rt.gather", |t, me| {
            let take = t.take();
            let mut fb = Fb::new(&[Ty::I64, Ty::I64, Ty::I64]);
            let (total, r, n) = (fb.p(0), fb.p(1), fb.p(2));
            let body = fb.let_(Ty::I64, call(take, vec![total.clone()]), |fb, b| {
                fb.let_(Ty::I64, size_of(load(b.clone())), |fb, size| {
                    let p = add(b.clone(), int(8));
                    let more = fb.seqs(
                        vec![store(p.clone(), load(r.clone())), store(r.clone(), p.clone()), bump_word(add(r.clone(), int(8)), int(-1))],
                        call(me, vec![total.clone(), r, sub(n.clone(), int(1))]),
                    );
                    let more = if_(eq(n, int(1)), p.clone(), more, Ty::I64);
                    let counts = vec![count(LIVE_BLOCKS, int(1)), count(LIVE_BYTES, size.clone())];
                    fb.seqs(counts, if_(eq(size, total), more, p, Ty::I64))
                })
            });
            fb.finish("rt.gather", Ty::I64, body)
        })
    }

    /// `rt.spill(p, size) -> Unit`: frees `p` when the thread has no area yet or the current
    /// list takes only one more: with it, the list is the new spare.
    pub(super) fn spill(&mut self) -> FuncId {
        self.memo("rt.spill", |t, _| {
            let (area, give) = (t.area(), t.give_batch());
            let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (p, size) = (fb.p(0), fb.p(1));
            let body = fb.let_(Ty::I64, record(call(area, vec![]), size.clone()), |fb, r| {
                fb.let_(Ty::I64, load(add(r.clone(), int(8))), |fb, room| {
                    let link = store(p.clone(), load(r.clone()));
                    let put = fb.seq(store(r.clone(), p.clone()), store(add(r.clone(), int(8)), sub(room.clone(), int(1))));
                    let spare = add(r.clone(), int(SPARES));
                    let full = fb.let_(Ty::I64, load(spare.clone()), |fb, old| {
                        let start = vec![store(spare, p), store(r.clone(), int(0)), store(add(r.clone(), int(8)), batch(size.clone()))];
                        fb.seqs(start, ne0(old.clone(), call(give, vec![old, r, size]), Expr::Unit, Ty::Unit))
                    });
                    fb.seq(link, if_(eq(room, int(1)), full, put, Ty::Unit))
                })
            });
            fb.finish("rt.spill", Ty::Unit, body)
        })
    }

    /// `rt.give_batch(p, r, size) -> Unit`: puts a full batch in the store, in the list that
    /// belongs to the record `r`.
    fn give_batch(&mut self) -> FuncId {
        self.memo("rt.give_batch", |_, _| {
            let mut fb = Fb::new(&[Ty::I64, Ty::I64, Ty::I64]);
            let (p, r, size) = (fb.p(0), fb.p(1), fb.p(2));
            let slot = add(r, int(STORED));
            let body = fb.let_(Ty::I64, batch(size.clone()), |fb, n| {
                fb.let_(Ty::I64, mul(n.clone(), size.clone()), |fb, bytes| {
                    fb.seqs(
                        vec![
                            lock(),
                            store(add(p.clone(), int(8)), load(slot.clone())),
                            store(slot, p),
                            bump_stored(size, 1),
                            count(STORE_BYTES, bytes.clone()),
                            count(LIVE_BLOCKS, sub(int(0), n)),
                            count(LIVE_BYTES, sub(int(0), bytes)),
                        ],
                        unlock(),
                    )
                })
            });
            fb.finish("rt.give_batch", Ty::Unit, body)
        })
    }

    /// `rt.take_common(own, total) -> p`: an allocation of `KEPT_LIMIT <= total < COMMON_LIMIT` bytes: a block from the list of its
    /// class or the next one that is large enough and at most an eighth too large, as those that threads keep are, or one from the heap. The
    /// size is not rounded up.
    fn take_common(&mut self) -> FuncId {
        self.memo("rt.take_common", |t, _| {
            let (fresh, fit) = (t.fresh_large(), t.fit_common());
            let mut fb = Fb::new(&[Ty::I64; 2]);
            let (own, total) = (fb.p(0), fb.p(1));
            let found = fb.let_(Ty::I64, common_list(total.clone()), |fb, at| {
                let within = |at: Expr| call(fit, vec![at, total.clone(), int(COMMON_TRIES)]);
                let link = fb.let_(Ty::I64, within(at.clone()), |_, here| ne0(here.clone(), here, within(add(at, int(8))), Ty::I64));
                fb.let_(Ty::I64, link, |fb, at| {
                    let taken = fb.let_(Ty::I64, load(at.clone()), |fb, p| {
                        let held = count(COMMON_HELD, load(add(p.clone(), int(8))));
                        fb.seqs([vec![held], uncommon(at.clone(), p.clone())].concat(), p)
                    });
                    ne0(at, taken, int(0), Ty::I64)
                })
            });
            let found = in_common(&mut fb, found);
            let body = fb.let_(Ty::I64, found, |fb, p| {
                // Somebody had it, so nothing in it is untouched.
                let used = store(add(own.clone(), int(NOWHERE + UNTOUCHED)), int(i64::MAX));
                ne0(p.clone(), fb.seq(used, p), call(fresh, vec![own, total.clone(), total]), Ty::I64)
            });
            fb.finish("rt.take_common", Ty::I64, body)
        })
    }

    /// `rt.fit_common(at, total, tries) -> at`: the address of the word that points to a block for `total` bytes, at most an eighth too large,
    /// among the first `tries` of the common list from the one on to which the word at `at` points, or 0.
    fn fit_common(&mut self) -> FuncId {
        self.memo("rt.fit_common", |_, me| {
            let mut fb = Fb::new(&[Ty::I64; 3]);
            let (at, total, tries) = (fb.p(0), fb.p(1), fb.p(2));
            let body = fb.let_(Ty::I64, load(at.clone()), |fb, p| {
                let look = fb.let_(Ty::I64, load(add(p.clone(), int(8))), |_, size| {
                    let most = add(total.clone(), prim(PrimOp::ShrU, vec![total.clone(), int(3)]));
                    let fits = if_(le(total.clone(), size.clone()), le(size, most), Expr::Bool(false), Ty::Bool);
                    // The first word of a block is the link to the next.
                    let next = call(me, vec![p.clone(), total.clone(), sub(tries.clone(), int(1))]);
                    if_(fits, at.clone(), if_(eq(tries.clone(), int(1)), int(0), next, Ty::I64), Ty::I64)
                });
                ne0(p, look, int(0), Ty::I64)
            });
            fb.finish("rt.fit_common", Ty::I64, body)
        })
    }

    /// `rt.give_common(p, size) -> Unit`: frees a block of `KEPT_LIMIT <= size < COMMON_LIMIT` bytes.
    fn give_common(&mut self) -> FuncId {
        self.memo("rt.give_common", |t, _| {
            let trim = t.trim_common();
            let mut fb = Fb::new(&[Ty::I64; 2]);
            let (p, size) = (fb.p(0), fb.p(1));
            let put = fb.let_(Ty::I64, common_list(size.clone()), |fb, at| {
                let steps = vec![
                    store(p.clone(), load(at.clone())),
                    store(at, p.clone()),
                    count(COMMON_BLOCKS, int(1)),
                    count(COMMON_BYTES, size.clone()),
                    count(COMMON_HELD, sub(int(0), size.clone())),
                ];
                let limit = common_limit(fb);
                fb.seqs(steps, sub(load(int(COMMON_BYTES)), limit))
            });
            let over = in_common(&mut fb, put);
            let body = fb.let_(Ty::I64, over, |_, over| if_(lt(int(0), over), call(trim, vec![]), Expr::Unit, Ty::Unit));
            // Before the lock is taken: a page that went back to the system is not awaited with it held.
            let body = fb.seq(store(add(p, int(8)), size), body);
            fb.finish("rt.give_common", Ty::Unit, body)
        })
    }

    /// `rt.trim_common() -> Unit`: gives common blocks to the heap until there are half as many bytes of them as there may be.
    fn trim_common(&mut self) -> FuncId {
        self.memo("rt.trim_common", |t, _| {
            let mut fb = Fb::new(&[]);
            let limit = common_limit(&mut fb);
            let half = in_common(&mut fb, prim(PrimOp::ShrU, vec![limit, int(1)]));
            let give = fb.let_(Ty::I64, half, |_, half| t.common_down_to(half));
            let body = fb.seqs(vec![lock(), give], unlock());
            fb.finish("rt.trim_common", Ty::Unit, body)
        })
    }

    /// `rt.empty_common(most, n) -> Unit`: gives common blocks to the heap, the largest first, until there are at most `most >= 0` bytes of them, or it has given `n`
    /// bytes: other threads put blocks there meanwhile, and a portion of a [`rest`](super::rest) does not become longer by that.
    /// The lock of the heap is held, that of the lists only to take each: others need not wait for the heap.
    pub(super) fn empty_common(&mut self) -> FuncId {
        // Only a rest has a bound for `n`, and a program without one no such parameter.
        let bounded = self.gives_back != 0;
        self.memo("rt.empty_common", |t, me| {
            let (release, last) = (t.release(), t.last_common());
            let mut fb = Fb::new(if bounded { &[Ty::I64, Ty::I64] } else { &[Ty::I64] });
            let most = fb.p(0);
            let n = bounded.then(|| fb.p(1));
            let any =
                if_(lt(most.clone(), load(int(COMMON_BYTES))), call(last, vec![int(COMMON + 8 * (COMMON_CLASSES - 1))]), int(0), Ty::I64);
            let any = in_common(&mut fb, any);
            let any = match &n {
                Some(n) => if_(lt(int(0), n.clone()), any, int(0), Ty::I64),
                None => any,
            };
            let body = fb.let_(Ty::I64, any, |fb, p| {
                let b = sub(p.clone(), int(8));
                let size = size_of(load(b.clone()));
                let gone = |fb: &mut Fb, size: Expr, next: Vec<Expr>| {
                    let mut steps = uncount(size);
                    steps.push(call(release, vec![b]));
                    fb.seqs(steps, call(me, next))
                };
                let gone = match n {
                    Some(n) => fb.let_(Ty::I64, size, |fb, size| gone(fb, size.clone(), vec![most, sub(n, size)])),
                    None => gone(fb, size, vec![most]),
                };
                ne0(p, gone, Expr::Unit, Ty::Unit)
            });
            fb.finish("rt.empty_common", Ty::Unit, body)
        })
    }

    /// The same without a bound for what is given.
    fn common_down_to(&mut self, most: Expr) -> Expr {
        let bound = (self.gives_back != 0).then(|| int(i64::MAX));
        call(self.empty_common(), [most].into_iter().chain(bound).collect())
    }

    /// `rt.last_common(at) -> p`: takes a block from the common list at `at` or, if that is empty, from one before it. There is one.
    fn last_common(&mut self) -> FuncId {
        self.memo("rt.last_common", |_, me| {
            let mut fb = Fb::new(&[Ty::I64]);
            let at = fb.p(0);
            let body = fb.let_(Ty::I64, load(at.clone()), |fb, p| {
                ne0(p.clone(), fb.seqs(uncommon(at.clone(), p.clone()), p), call(me, vec![sub(at, int(8))]), Ty::I64)
            });
            fb.finish("rt.last_common", Ty::I64, body)
        })
    }

    /// `rt.large(total) -> p`: an allocation of `SMALL_LIMIT <= total <= MAX_REQUEST` bytes.
    pub(super) fn large(&mut self) -> FuncId {
        self.memo("rt.large", |t, _| {
            let (area, taken, fresh, common) = (t.area(), t.take_kept(), t.fresh_large(), t.take_common());
            let mut fb = Fb::new(&[Ty::I64]);
            let total = fb.p(0);
            let body = fb.let_(Ty::I64, call(area, vec![]), |fb, own| {
                // The class that begins at `total` or above it.
                let class = add(kept_class(sub(total.clone(), int(1))), int(1));
                let kept = fb.let_(Ty::I64, class, |fb, k| {
                    fb.let_(Ty::I64, kept_list(own.clone(), k.clone()), |fb, at| {
                        let mut from = call(fresh, vec![own.clone(), kept_size(k), total.clone()]);
                        for next in (0..=KEPT_NEXT).rev() {
                            let at = add(at.clone(), int(8 * next));
                            from = fb.let_(Ty::I64, load(at.clone()), |_, p| {
                                ne0(p.clone(), call(taken, vec![own.clone(), at, p]), from, Ty::I64)
                            });
                        }
                        from
                    })
                });
                let theirs = call(common, vec![own.clone(), total.clone()]);
                let larger =
                    if_(lt(total.clone(), int(COMMON_LIMIT)), theirs, call(fresh, vec![own, total.clone(), total.clone()]), Ty::I64);
                if_(lt(total, int(KEPT_LIMIT)), kept, larger, Ty::I64)
            });
            fb.finish("rt.large", Ty::I64, body)
        })
    }

    /// `rt.take_kept(own, at, p) -> p`: takes the first block `p` of the list of kept ones at `at`.
    fn take_kept(&mut self) -> FuncId {
        self.memo("rt.take_kept", |_, _| {
            let mut fb = Fb::new(&[Ty::I64; 3]);
            let (own, at, p) = (fb.p(0), fb.p(1), fb.p(2));
            // Somebody had it, so nothing in it is untouched.
            let used = store(add(own.clone(), int(NOWHERE + UNTOUCHED)), int(i64::MAX));
            // The heap may be setting a flag in the header.
            let size = size_of(prim(PrimOp::LoadWord, vec![sub(p.clone(), int(8))]));
            let steps = vec![unlist(&mut fb, add(own, int(NOWHERE)), at, p.clone(), size), used];
            let body = fb.seqs(steps, p);
            fb.finish("rt.take_kept", Ty::I64, body)
        })
    }

    /// `rt.fresh_large(own, total, least) -> p`: `rt.large` from the heap: `total` bytes, or `least <= total` where there is no
    /// more memory for that.
    fn fresh_large(&mut self) -> FuncId {
        self.memo("rt.fresh_large", |t, _| {
            let (take, or_none) = (t.take(), t.take_or_none());
            let mut fb = Fb::new(&[Ty::I64; 3]);
            let (own, total, least) = (fb.p(0), fb.p(1), fb.p(2));
            let from = untouched(&mut fb);
            let taken = fb.let_(Ty::I64, from, |fb, from| {
                let exact = call(take, vec![least.clone()]);
                let rounded = fb.let_(Ty::I64, call(or_none, vec![total.clone()]), |_, b| ne0(b.clone(), b, exact.clone(), Ty::I64));
                fb.let_(Ty::I64, if_(lt(least, total), rounded, exact, Ty::I64), |fb, b| {
                    fb.let_(Ty::I64, size_of(load(b.clone())), |fb, size| {
                        // It may be larger than what was asked for, and it is its size that says where it goes when it is freed.
                        let held = vec![lock_common(), count(COMMON_HELD, size.clone()), unlock_common()];
                        let held = fb.seqs(held, Expr::Unit);
                        let held = if_(lt(size.clone(), int(COMMON_LIMIT)), held, Expr::Unit, Ty::Unit);
                        let done = vec![
                            store(add(own, int(NOWHERE + UNTOUCHED)), from),
                            if_(lt(size.clone(), int(KEPT_LIMIT)), Expr::Unit, held, Ty::Unit),
                            count(LIVE_BLOCKS, int(1)),
                            count(LIVE_BYTES, size),
                        ];
                        fb.seqs(done, add(b, int(8)))
                    })
                })
            });
            let body = locked(&mut fb, taken);
            fb.finish("rt.fresh_large", Ty::I64, body)
        })
    }

    /// `rt.free_large(p, size) -> Unit`: frees a block of `size >= SMALL_LIMIT` bytes.
    pub(super) fn free_large(&mut self) -> FuncId {
        self.memo("rt.free_large", |t, _| {
            let (area, give, give_half, common) = (t.area(), t.give_large(), t.give_half(), t.give_common());
            let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (p, size) = (fb.p(0), fb.p(1));
            let keep = fb.let_(Ty::I64, call(area, vec![]), |fb, own| {
                let word = |k: i64| add(own.clone(), int(NOWHERE + k));
                let put = fb.let_(Ty::I64, kept_list(own.clone(), kept_class(size.clone())), |fb, at| {
                    let first = vec![store(p.clone(), load(at.clone())), store(at, p.clone())];
                    fb.seqs(first, bump_word(word(KEPT_BLOCKS), int(1)))
                });
                let counted = fb.let_(Ty::I64, add(load(word(KEPT_BYTES)), size.clone()), |fb, bytes| {
                    let full = if_(le(bytes.clone(), load(word(KEPT_MOST))), Expr::Unit, call(give_half, vec![]), Ty::Unit);
                    fb.seq(store(word(KEPT_BYTES), bytes), full)
                });
                fb.seq(put, counted)
            });
            // A thread that has no area makes none for this: that needs memory, and there may be none left.
            let gives = call(give, vec![p.clone(), size.clone()]);
            let larger = if_(lt(size.clone(), int(COMMON_LIMIT)), call(common, vec![p, size.clone()]), gives.clone(), Ty::Unit);
            let body = if_(lt(size, int(KEPT_LIMIT)), ne0(own(), keep, gives, Ty::Unit), larger, Ty::Unit);
            fb.finish("rt.free_large", Ty::Unit, body)
        })
    }

    /// `rt.give_large(p, size) -> Unit`: gives a block to the heap.
    fn give_large(&mut self) -> FuncId {
        self.memo("rt.give_large", |t, _| {
            let release = t.release();
            let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (p, size) = (fb.p(0), fb.p(1));
            let mut steps = vec![lock()];
            steps.extend(uncount(size));
            steps.push(call(release, vec![sub(p, int(8))]));
            let body = fb.seqs(steps, unlock());
            fb.finish("rt.give_large", Ty::Unit, body)
        })
    }

    /// `rt.give_half() -> Unit`: gives half of the large blocks that the thread keeps to the heap. From then on it
    /// may keep its part of a quarter of the heap.
    fn give_half(&mut self) -> FuncId {
        self.memo("rt.give_half", |t, _| {
            let empty = t.empty_kept();
            let mut fb = Fb::new(&[]);
            let body = fb.let_(Ty::I64, add(own(), int(NOWHERE)), |fb, a| {
                let heap = sub(load(int(HEAP_TOP)), int(SHARED_HEAP_START));
                let part = prim(PrimOp::Div, vec![heap, mul(load(int(AREA_COUNT)), int(4))]);
                let most = max(fb, part, int(KEPT_LEAST));
                let half = prim(PrimOp::ShrU, vec![load(add(a.clone(), int(KEPT_BYTES))), int(1)]);
                let last = add(a.clone(), int(KEPT + 8 * (KEPT_CLASSES - 1)));
                let steps = vec![lock(), store(add(a.clone(), int(KEPT_MOST)), most), call(empty, vec![a, last, half])];
                fb.seqs(steps, unlock())
            });
            fb.finish("rt.give_half", Ty::Unit, body)
        })
    }

    /// `rt.empty_kept(a, at, most) -> Unit`: gives large blocks that the area at `a` keeps to the heap until
    /// they have at most `most >= 0` bytes, those in the list at `at` first and then those in the ones before it.
    fn empty_kept(&mut self) -> FuncId {
        self.memo("rt.empty_kept", |t, me| {
            let release = t.release();
            let mut fb = Fb::new(&[Ty::I64; 3]);
            let (a, at, most) = (fb.p(0), fb.p(1), fb.p(2));
            let bytes = || load(add(fb.p(0), int(KEPT_BYTES)));
            let more = lt(most.clone(), bytes());
            let one = fb.let_(Ty::I64, load(at.clone()), |fb, p| {
                let size = size_of(load(sub(p.clone(), int(8))));
                let gone = fb.let_(Ty::I64, size, |fb, size| {
                    let mut steps = uncount(size.clone());
                    steps.push(unlist(fb, a.clone(), at.clone(), p.clone(), size));
                    steps.push(call(release, vec![sub(p.clone(), int(8))]));
                    fb.seqs(steps, call(me, vec![a.clone(), at.clone(), most.clone()]))
                });
                ne0(p, gone, call(me, vec![a, sub(at, int(8)), most]), Ty::Unit)
            });
            fb.finish("rt.empty_kept", Ty::Unit, if_(more, one, Expr::Unit, Ty::Unit))
        })
    }

    /// `rt.uncount_kept(a) -> Unit`: the large blocks that the area at `a` keeps are not live.
    fn uncount_kept(&mut self) -> FuncId {
        self.memo("rt.uncount_kept", |_, _| {
            let mut fb = Fb::new(&[Ty::I64]);
            let less = |fb: &Fb, k: i64| sub(int(0), load(add(fb.p(0), int(k))));
            let body = [(LIVE_BLOCKS, KEPT_BLOCKS), (LIVE_BYTES, KEPT_BYTES)].map(|(to, k)| count(to, less(&fb, k)));
            let body = fb.seqs(body.to_vec(), Expr::Unit);
            fb.finish("rt.uncount_kept", Ty::Unit, body)
        })
    }

    /// `rt.more(total) -> block` with a store. First, what has more than it may is given back, whether or not there is memory above the heap
    /// top: the large blocks that this thread keeps, the common ones, and the store. Then the top rises.
    ///
    /// Where the system refuses the memory for that, all of these go back whatever they have, and all else that this thread has for
    /// later, and every free block is looked at. So this is what is promised: a program does not end as out of memory while a free block
    /// that is large enough is with the thread that asks, in the store, or of [`KEPT_LIMIT`] bytes and more. That holds for what the program asks for, and not only
    /// for what the allocator would like to have: a region ([`FnTable::new_region`]) or a size that is rounded up ([`FnTable::fresh_large`]) is
    /// asked for with [`MAY_FAIL`] set, and then the blocks themselves are. What other threads have in
    /// their own lists nobody can take from them without a lock for each of their operations. That is, for each thread, at most
    /// two batches of each small size, a region, and blocks below [`KEPT_LIMIT`] for [`KEPT_LEAST`] bytes or a part of a quarter of the heap.
    /// Free blocks that lie apart do not make a larger one.
    ///
    /// All of that is done only then, because it costs: at each growth, it is an eighth more instructions for a program that builds trees.
    pub(super) fn more_shared(&mut self) -> FuncId {
        self.memo("rt.more", |t, _| {
            let (bump, empty, kept, take) = (t.bump(), t.empty_store(), t.empty_kept(), t.take());
            let (common, own_all) = (t.common_down_to(int(0)), t.empty_own());
            let (slot_of, fit, carve) = (t.class_slot(), t.first_fit(), t.carve());
            let mut fb = Fb::new(&[Ty::I64]);
            let total = fb.p(0);
            let area = || add(own(), int(NOWHERE));
            let unless = |c: Expr, e: Expr| if_(c, Expr::Unit, e, Ty::Unit);
            let no_store = |fb: &mut Fb| fb.seq(call(empty, vec![load(int(AREAS))]), store(int(STORE_BYTES), int(0)));

            let limit = if_(lt(total.clone(), int(KEPT_LIMIT)), int(KEPT_LEAST), int(0), Ty::I64);
            let last = add(area(), int(KEPT + 8 * (KEPT_CLASSES - 1)));
            let mine = unless(le(load(add(area(), int(KEPT_BYTES))), limit), call(kept, vec![area(), last, int(0)]));
            // Without an area the word that would be read is the lock.
            let mine = ne0(own(), mine, Expr::Unit, Ty::Unit);
            let ours = in_common(&mut fb, load(int(COMMON_BYTES)));
            let ours = fb.let_(Ty::I64, ours, |_, n| unless(le(n, int(COMMON_LEAST)), common.clone()));
            let limit = max(&mut fb, store_limit(), int(QUICK_LIMIT));
            let limit = if_(le(total.clone(), int(REGION)), limit, int(0), Ty::I64);
            let stored = unless(le(load(int(STORE_BYTES)), limit), no_store(&mut fb));
            let again = fb.let_(Ty::I64, call(take, vec![total.clone()]), |fb, b| fb.seq(store(int(LAST_TRY), int(0)), b));
            let first = fb.seqs(vec![mine, ours, stored, store(int(LAST_TRY), int(1))], again);

            let end = |fb: &mut Fb| add(max(fb, load(int(HEAP_TOP)), int(SHARED_HEAP_START)), total.clone());
            let higher = fb.seq(store(int(REFUSED), int(0)), call(bump, vec![total.clone()]));
            let everything = vec![
                store(int(REFUSED), int(1)),
                ne0(own(), call(own_all, vec![area()]), Expr::Unit, Ty::Unit),
                common,
                no_store(&mut fb),
                store(int(LAST_TRY), int(2)),
            ];
            let everything = fb.seqs(everything, call(take, vec![total.clone()]));
            let there = end(&mut fb);
            let there = fb.let_(Ty::I64, there, |fb, end| reach(fb, end, GROW_MIN));
            let second = if_(there, higher, everything, Ty::I64);

            // `rt.take` has looked at the first few blocks of the class of `total`, and at whether there is one in those above.
            let over = oom(&mut fb, Ty::I64);
            let over = ne0(load(int(MAY_FAIL)), int(0), over, Ty::I64);
            let there = end(&mut fb);
            let there = fb.let_(Ty::I64, there, |fb, end| reach(fb, end, 0));
            let over = if_(there, call(bump, vec![total.clone()]), over, Ty::I64);
            let third = fb.let_(Ty::I64, call(slot_of, vec![total.clone()]), |fb, slot| {
                let any = call(fit, vec![load(slot.clone()), total.clone(), int(i64::MAX)]);
                fb.let_(Ty::I64, any, |_, b| ne0(b.clone(), call(carve, vec![b, total.clone(), slot]), over, Ty::I64))
            });

            let try_ = |k: i64| eq(load(int(LAST_TRY)), int(k));
            let body = if_(try_(0), first, if_(try_(1), second, third, Ty::I64), Ty::I64);
            fb.finish("rt.more", Ty::I64, body)
        })
    }

    /// Gives the small blocks that the thread with the area at `a` has for later to the heap.
    fn small_to_heap(&mut self, fb: &mut Fb, a: &Expr) -> Vec<Expr> {
        let (empty, release) = (self.empty_records(), self.release());
        let region = add(a.clone(), int(REGION_AT));
        vec![
            fb.let_(Ty::I64, load(region.clone()), |_, b| ne0(b.clone(), call(release, vec![b]), Expr::Unit, Ty::Unit)),
            store(region, int(0)),
            call(empty, vec![add(a.clone(), int(MIN_BLOCK)), int(MIN_BLOCK)]),
        ]
    }

    /// `rt.empty_own(a) -> Unit`: gives all that the thread with the area at `a` has for later to the heap.
    fn empty_own(&mut self) -> FuncId {
        self.memo("rt.empty_own", |t, _| {
            let kept = t.empty_kept();
            let mut fb = Fb::new(&[Ty::I64]);
            let a = fb.p(0);
            let steps = t.small_to_heap(&mut fb, &a);
            let body = fb.seqs(steps, call(kept, vec![a.clone(), add(a, int(KEPT + 8 * (KEPT_CLASSES - 1))), int(0)]));
            fb.finish("rt.empty_own", Ty::Unit, body)
        })
    }

    /// `rt.empty_store(a) -> Unit`: gives the batches of the areas from `a` on to the heap.
    fn empty_store(&mut self) -> FuncId {
        self.memo("rt.empty_store", |t, me| {
            let lists = t.empty_stored();
            let mut fb = Fb::new(&[Ty::I64]);
            let a = fb.p(0);
            let first = add(a.clone(), int(STORED + MIN_BLOCK));
            let one = fb.seq(call(lists, vec![first, int(MIN_BLOCK)]), call(me, vec![load(add(a.clone(), int(NEXT)))]));
            let body = ne0(a, one, Expr::Unit, Ty::Unit);
            fb.finish("rt.empty_store", Ty::Unit, body)
        })
    }

    /// `rt.empty_stored(slot, size) -> Unit`: gives the batches in the lists of an area from
    /// the one at `slot` on, for blocks of `size` bytes, to the heap.
    fn empty_stored(&mut self) -> FuncId {
        self.memo("rt.empty_stored", |t, me| {
            let list = t.release_list();
            let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (slot, size) = (fb.p(0), fb.p(1));
            let batches = fb.let_(Ty::I64, load(slot.clone()), |fb, b| {
                // The link to the next batch, before the block that holds it is gone.
                let first = fb.seqs(
                    vec![store(slot.clone(), load(add(b.clone(), int(8)))), bump_stored(size.clone(), -1), call(list, vec![b.clone()])],
                    call(me, vec![slot.clone(), size.clone()]),
                );
                ne0(b, first, call(me, vec![add(slot, int(16)), add(size.clone(), int(16))]), Ty::Unit)
            });
            let body = if_(lt(size, int(SMALL_LIMIT)), batches, Expr::Unit, Ty::Unit);
            fb.finish("rt.empty_stored", Ty::Unit, body)
        })
    }

    /// `rt.release_list(p) -> Unit`: gives the blocks of a list to the heap.
    fn release_list(&mut self) -> FuncId {
        self.memo("rt.release_list", |t, me| {
            let release = t.release();
            let mut fb = Fb::new(&[Ty::I64]);
            let p = fb.p(0);
            let one =
                fb.let_(Ty::I64, load(p.clone()), |fb, next| fb.seq(call(release, vec![sub(p.clone(), int(8))]), call(me, vec![next])));
            let body = ne0(p, one, Expr::Unit, Ty::Unit);
            fb.finish("rt.release_list", Ty::Unit, body)
        })
    }

    /// `rt.leave() -> Unit`: a thread gives everything back, its area to the next thread that
    /// needs one. It is the last thing a thread does: its word still names the area.
    pub(crate) fn leave(&mut self) -> FuncId {
        self.memo("rt.leave", |t, _| {
            let empty = t.empty_own();
            let mut fb = Fb::new(&[]);
            let body = fb.let_(Ty::I64, own(), |fb, own| {
                let gone = fb.let_(Ty::I64, add(own.clone(), int(NOWHERE)), |fb, a| {
                    fb.seqs(
                        vec![
                            lock(),
                            call(empty, vec![a.clone()]),
                            store(add(a.clone(), int(NEXT_IDLE)), load(int(IDLE_AREAS))),
                            store(int(IDLE_AREAS), a),
                        ],
                        unlock(),
                    )
                });
                ne0(own, gone, Expr::Unit, Ty::Unit)
            });
            fb.finish("rt.leave", Ty::Unit, body)
        })
    }

    /// `rt.empty_records(r, size) -> Unit`: gives the lists and spares from the record at `r`
    /// on, for blocks of `size` bytes, to the heap.
    fn empty_records(&mut self) -> FuncId {
        self.memo("rt.empty_records", |t, me| {
            let (list, uncount) = (t.release_list(), t.uncount_record());
            let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (r, size) = (fb.p(0), fb.p(1));
            let spare = add(r.clone(), int(SPARES));
            let step = fb.seqs(
                vec![
                    call(uncount, vec![r.clone(), size.clone()]),
                    call(list, vec![load(r.clone())]),
                    call(list, vec![load(spare.clone())]),
                    store(r.clone(), int(0)),
                    store(spare, int(0)),
                    store(add(r.clone(), int(8)), batch(size.clone())),
                ],
                call(me, vec![add(r, int(16)), add(size.clone(), int(16))]),
            );
            let body = if_(lt(size, int(SMALL_LIMIT)), step, Expr::Unit, Ty::Unit);
            fb.finish("rt.empty_records", Ty::Unit, body)
        })
    }

    /// `rt.uncount_record(r, size) -> Unit`: the blocks in the list and the spare of a record
    /// are not live.
    fn uncount_record(&mut self) -> FuncId {
        self.memo("rt.uncount_record", |_, _| {
            let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (r, size) = (fb.p(0), fb.p(1));
            let body = fb.let_(Ty::I64, batch(size.clone()), |fb, n| {
                let listed = sub(n.clone(), load(add(r.clone(), int(8))));
                let spare = ne0(load(add(r, int(SPARES))), n, int(0), Ty::I64);
                fb.let_(Ty::I64, add(listed, spare), |fb, held| {
                    fb.seq(count(LIVE_BLOCKS, sub(int(0), held.clone())), count(LIVE_BYTES, sub(int(0), mul(held, size))))
                })
            });
            fb.finish("rt.uncount_record", Ty::Unit, body)
        })
    }

    /// `rt.settle() -> Unit`: takes the blocks that all threads keep off the counters
    /// of live blocks. `main` calls it last. It keeps the lock: a thread that ends later would
    /// take its blocks off again.
    pub(crate) fn settle(&mut self) -> FuncId {
        self.memo("rt.settle", |t, _| {
            let (uncount, kept) = (t.uncount_record(), t.uncount_kept());
            let records = t.memo("rt.settle_records", |_, me| {
                let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
                let (r, size) = (fb.p(0), fb.p(1));
                let step =
                    fb.seq(call(uncount, vec![r.clone(), size.clone()]), call(me, vec![add(r, int(16)), add(size.clone(), int(16))]));
                let body = if_(lt(size, int(SMALL_LIMIT)), step, Expr::Unit, Ty::Unit);
                fb.finish("rt.settle_records", Ty::Unit, body)
            });
            let areas = t.memo("rt.settle_areas", |_, me| {
                let mut fb = Fb::new(&[Ty::I64]);
                let a = fb.p(0);
                let one = fb.seqs(
                    vec![call(records, vec![add(a.clone(), int(MIN_BLOCK)), int(MIN_BLOCK)]), call(kept, vec![a.clone()])],
                    call(me, vec![load(add(a.clone(), int(NEXT)))]),
                );
                let body = ne0(a, one, Expr::Unit, Ty::Unit);
                fb.finish("rt.settle_areas", Ty::Unit, body)
            });
            let mut fb = Fb::new(&[]);
            let less = |n: i64| sub(int(0), load(int(n)));
            let common =
                vec![lock_common(), count(LIVE_BLOCKS, less(COMMON_BLOCKS)), count(LIVE_BYTES, less(COMMON_BYTES)), unlock_common()];
            let steps = [vec![lock()], common].concat();
            let body = fb.seqs(steps, call(areas, vec![load(int(AREAS))]));
            fb.finish("rt.settle", Ty::Unit, body)
        })
    }
}

#[cfg(test)]
mod tests;
