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
//! Levels 2 and 4 are used only with the lock at [`HEAP_LOCK`] held. All blocks of the first
//! three levels, and those that threads keep, are marked in use, as those of the quick lists are.
//!
//! A block may be freed by another thread than the one that allocated it: it goes to the
//! records of the thread that frees it. When one thread allocates and another frees for
//! ever, the second hands full batches to the store and the first takes them from there, so
//! the memory they need stays within two batches per size and thread, one region per
//! thread, and what the store may hold: `rt.more` gives the store back to the heap when the
//! heap top would rise although the store holds more than half of the heap (or anything, for
//! a request above [`REGION`] bytes). So while the heap grows, the store holds at most as
//! much as everything else: threads that keep what they free cost at most twice the memory.
//! And `rt.more` first gives back the large blocks that the thread keeps which needs memory, if
//! they have more than [`KEPT_LEAST`] bytes or the request is not for a size that is kept.
//!
//! Cutting from fresh memory when many small free blocks lie about would let the heap grow
//! without need. A new region is therefore only taken when some free block has room for it,
//! or when less than a quarter of the heap is free; otherwise the blocks are taken
//! one by one, each where it fits.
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
//! | [`STORE_BASE`] (4608) + s / 2 | the number of batches of blocks of `s` bytes in the store |
//! | [`SHARED_HEAP_START`] (5120) .. | blocks |
//!
//! The addresses below [`QUICK_BASE`] are used as `rt` says, with the lock held.
//! [`LIVE_BLOCKS`] and [`LIVE_BYTES`] count the blocks that the threads hold, those in their
//! records included; `rt.settle`, which runs when `main` is done, takes the latter off, so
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
//! | `a + 3072 + 8 k` | the first kept block of class `k`, or 0, for k below [`KEPT_CLASSES`], and 0 for the three behind them. No request takes one of class 0, which is below 1056 bytes: small blocks with a rest of 16 bytes |
//!
//! The first word of a block in a list is the next one, or 0; the second word of the first
//! block of a batch in the store is the first block of the next batch.

use super::*;

pub const NOWHERE: i64 = HEAP_START;
pub const HEAP_LOCK: i64 = NOWHERE + SMALL_LIMIT;
pub const STORE_BYTES: i64 = HEAP_LOCK + 64;
pub const AREAS: i64 = STORE_BYTES + 8;
pub const IDLE_AREAS: i64 = STORE_BYTES + 16;
pub const AREA_COUNT: i64 = STORE_BYTES + 24;
pub const STORE_BASE: i64 = STORE_BYTES + 64;
pub const SHARED_HEAP_START: i64 = STORE_BASE + SMALL_LIMIT / 2;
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
/// The doublings above `SMALL_LIMIT` of which blocks are kept: up to 2 MiB, half of what every thread may keep.
const DOUBLINGS: i64 = 11;
/// (The tests of this module have small heaps, and blocks of both kinds in them.)
const KEPT_DOUBLINGS: i64 = if cfg!(test) { 8 } else { DOUBLINGS };
/// Blocks below this size are kept.
pub const KEPT_LIMIT: i64 = KEPT_FIRST + (SMALL_LIMIT << KEPT_DOUBLINGS);
pub const KEPT_CLASSES: i64 = 8 * KEPT_DOUBLINGS + 1;
/// So many classes above that of a request are looked at.
const KEPT_NEXT: i64 = 2;
/// What each thread may keep in large blocks, however small the heap is: 4 MiB, about as much as in small ones.
const KEPT_LEAST: i64 = if cfg!(test) { 1 << 14 } else { 1 << 22 };
const AREA_BYTES: i64 = KEPT + 8 * (KEPT_CLASSES + 1 + KEPT_NEXT);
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

const _: () = assert!(HEAP_LOCK % 64 == 0 && STORE_BYTES % 64 == 0 && SHARED_HEAP_START % 32 == 0 && AREA_BLOCK % 32 == 0);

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
fn locked(fb: &mut Fb, then: Expr) -> Expr {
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

impl FnTable {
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

    /// `rt.new_region() -> block`: [`REGION`] bytes of the heap (or 16 more), or 0 when the
    /// heap should be filled up first.
    fn new_region(&mut self) -> FuncId {
        self.memo("rt.new_region", |t, _| {
            let (take, scan) = (t.take(), t.scan());
            let mut fb = Fb::new(&[]);
            // The classes of `REGION` bytes and more are those of a group and the ones after.
            let class = 64 + 8 * i64::from((REGION / SMALL_LIMIT).ilog2());
            let fits = call(scan, vec![int(GROUP_BASE + class), add(load(int(HIGH_GROUP)), int(8))]);
            let heap = sub(load(int(HEAP_TOP)), int(SHARED_HEAP_START));
            let full = le(mul(load(int(FREE_BYTES)), int(4)), max(&mut fb, heap, int(0)));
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

    /// `rt.large(total) -> p`: an allocation of `SMALL_LIMIT <= total <= MAX_REQUEST` bytes.
    pub(super) fn large(&mut self) -> FuncId {
        self.memo("rt.large", |t, _| {
            let (area, taken, fresh) = (t.area(), t.take_kept(), t.fresh_large());
            let mut fb = Fb::new(&[Ty::I64]);
            let total = fb.p(0);
            let body = fb.let_(Ty::I64, call(area, vec![]), |fb, own| {
                // The class that begins at `total` or above it.
                let class = add(kept_class(sub(total.clone(), int(1))), int(1));
                let kept = fb.let_(Ty::I64, class, |fb, k| {
                    fb.let_(Ty::I64, kept_list(own.clone(), k.clone()), |fb, at| {
                        let mut from = call(fresh, vec![own.clone(), kept_size(k)]);
                        for next in (0..=KEPT_NEXT).rev() {
                            let at = add(at.clone(), int(8 * next));
                            from = fb.let_(Ty::I64, load(at.clone()), |_, p| {
                                ne0(p.clone(), call(taken, vec![own.clone(), at, p]), from, Ty::I64)
                            });
                        }
                        from
                    })
                });
                if_(lt(total.clone(), int(KEPT_LIMIT)), kept, call(fresh, vec![own, total]), Ty::I64)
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

    /// `rt.fresh_large(own, total) -> p`: `rt.large` from the heap.
    fn fresh_large(&mut self) -> FuncId {
        self.memo("rt.fresh_large", |t, _| {
            let take = t.take();
            let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (own, total) = (fb.p(0), fb.p(1));
            let from = untouched(&mut fb);
            let taken = fb.let_(Ty::I64, from, |fb, from| {
                fb.let_(Ty::I64, call(take, vec![total]), |fb, b| {
                    let size = size_of(load(b.clone()));
                    let done = vec![store(add(own, int(NOWHERE + UNTOUCHED)), from), count(LIVE_BLOCKS, int(1)), count(LIVE_BYTES, size)];
                    fb.seqs(done, add(b, int(8)))
                })
            });
            let body = locked(&mut fb, taken);
            fb.finish("rt.fresh_large", Ty::I64, body)
        })
    }

    /// `rt.free_large(p, size) -> Unit`: frees a block of `size >= SMALL_LIMIT` bytes.
    pub(super) fn free_large(&mut self) -> FuncId {
        self.memo("rt.free_large", |t, _| {
            let (area, give, give_half) = (t.area(), t.give_large(), t.give_half());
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
            let gives = call(give, vec![p, size.clone()]);
            let kept = if_(lt(size, int(KEPT_LIMIT)), keep, gives.clone(), Ty::Unit);
            let body = ne0(own(), kept, gives, Ty::Unit);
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

    /// `rt.more(total) -> block` with a store: it is given back first when it holds more than
    /// it may while the heap top rises. Before that, the large blocks that this thread keeps are.
    pub(super) fn more_shared(&mut self) -> FuncId {
        self.memo("rt.more", |t, _| {
            let (bump, empty, kept, take) = (t.bump(), t.empty_store(), t.empty_kept(), t.take());
            let mut fb = Fb::new(&[Ty::I64]);
            let total = fb.p(0);
            let limit = max(&mut fb, store_limit(), int(QUICK_LIMIT));
            let limit = if_(le(total.clone(), int(REGION)), limit, int(0), Ty::I64);
            let first = call(empty, vec![load(int(AREAS))]);
            let again = fb.seqs(vec![first, store(int(STORE_BYTES), int(0))], call(take, vec![total.clone()]));
            let store = if_(lt(limit, load(int(STORE_BYTES))), again, call(bump, vec![total.clone()]), Ty::I64);
            let body = fb.let_(Ty::I64, own(), |fb, own| {
                let a = add(own.clone(), int(NOWHERE));
                let last = add(a.clone(), int(KEPT + 8 * (KEPT_CLASSES - 1)));
                let given_back = fb.seq(call(kept, vec![a.clone(), last, int(0)]), call(take, vec![total.clone()]));
                // Without an area the word that would be read is the lock.
                let keeps = ne0(own, load(add(a, int(KEPT_BYTES))), int(0), Ty::I64);
                let limit = if_(lt(total.clone(), int(KEPT_LIMIT)), int(KEPT_LEAST), int(0), Ty::I64);
                if_(lt(limit, keeps), given_back, store, Ty::I64)
            });
            fb.finish("rt.more", Ty::I64, body)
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
            let (empty, kept, release) = (t.empty_records(), t.empty_kept(), t.release());
            let mut fb = Fb::new(&[]);
            let body = fb.let_(Ty::I64, own(), |fb, own| {
                let gone = fb.let_(Ty::I64, add(own.clone(), int(NOWHERE)), |fb, a| {
                    let region = fb.let_(Ty::I64, load(add(a.clone(), int(REGION_AT))), |_, b| {
                        ne0(b.clone(), call(release, vec![b]), Expr::Unit, Ty::Unit)
                    });
                    fb.seqs(
                        vec![
                            lock(),
                            region,
                            store(add(a.clone(), int(REGION_AT)), int(0)),
                            call(empty, vec![add(a.clone(), int(MIN_BLOCK)), int(MIN_BLOCK)]),
                            call(kept, vec![a.clone(), add(a.clone(), int(KEPT + 8 * (KEPT_CLASSES - 1))), int(0)]),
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
            let body = fb.seq(lock(), call(areas, vec![load(int(AREAS))]));
            fb.finish("rt.settle", Ty::Unit, body)
        })
    }
}

#[cfg(test)]
mod tests;
