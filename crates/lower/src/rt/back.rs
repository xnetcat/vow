//! Memory that goes back to the system. Free blocks and what is above the heap top stay part of the heap, but
//! once blocks of [`EVERY`] pages in all have become free, `rt.give_back` tells the system that nobody needs the pages
//! inside of all large ones ([`SysOp::Discard`]). They cost no memory until the program writes there again.
//!
//! Getting a page again costs about as much as filling it several times (0.05 ns for each byte on an Apple M4). So that a
//! program that allocates and frees the same large blocks in a loop does not pay that each time, there is a budget: for
//! each byte that was given back and is needed again four nanoseconds have to pass before more is given back, and the budget may run
//! ahead of that by three quarters of the bytes of the heap ([`NEXT`], [`CREDIT`]). What is allocated is taken to be memory that was given
//! back as long as there is any ([`CLEAN`]), but for what the heap has grown by, which is new ([`USED`]).
//! So a loop that frees the whole heap in each round gets all of it again once at the start.
//!
//! A program that grows, for example by copying its vectors into larger ones, frees blocks on the way and needs them again soon. If that used up
//! the budget, nothing would go back when it drops everything. So until less is in use than before it last became more ([`LOW`]), memory
//! is given back only if the budget could still pay for all of it being needed again ([`kept_for_the_drop`]). Then what was
//! charged and what can still be is never more than the three quarters, however often blocks are copied on the way.
//! A program that drops what it has and does not allocate any more pays nothing for that.
//!
//! What is refused, and the small blocks, go back when the program waits ([`rest`](super::rest)).
//!
//! With threads all of this runs with the lock held. Blocks in quick lists, in the store and those that
//! threads keep are in use for the heap, so they stay. A library for C has all of this, and a program for
//! WebAssembly none: a module cannot give memory back.

use super::*;
use vow_ir::{SysOp, DISCARD};

/// The bytes that became free since it was last looked whether to give memory back.
pub const FREED: i64 = QUICK_BASE + SMALL_LIMIT / 2;
/// [`LIVE_BYTES`] at the look before it last became more from one look to the next.
const LOW: i64 = FREED + 8;
/// Where the clock writes seconds and nanoseconds. Both words are read before that and written after it.
const NOW: i64 = FREED;
/// The time, in nanoseconds of the monotonic clock, at which what was needed again so far is made up for, or that of the last look
/// if that is later.
pub const NEXT: i64 = FREED + 16;
/// [`LIVE_BYTES`] when it was last looked.
const LIVED: i64 = FREED + 24;
/// The bytes that were given back and, as far as is known, not needed again.
pub(super) const CLEAN: i64 = FREED + 32;
/// The end of what was ever used of the heap, when it was last looked.
const USED: i64 = FREED + 40;
/// The time from which on there may be another [`rest`](super::rest). Its last bit is 1 if the last one was not finished.
pub(super) const AGAIN: i64 = FREED + 48;
const _: () = assert!(AGAIN + 8 <= HEAP_START);
/// A program for tests does not wait: its clock stands still, and its blocks are small.
const NS_PER_BYTE: i64 = if cfg!(test) { 0 } else { 4 };
/// How far the budget may run ahead, for each byte of the heap: as if three quarters of them were needed again.
const CREDIT: i64 = NS_PER_BYTE / 4 * 3;
/// So many pages become free between two times: 16 MiB.
const EVERY: i64 = if cfg!(test) { 32 } else { 1 << 8 };
/// Smaller blocks are left as they are. It is where a size class begins.
pub const LEAST: i64 = if cfg!(test) { 1 << 10 } else { 1 << 20 };
/// The pages of every system are of this size, or it is a multiple of theirs: [`FnTable::gives_back`] of real programs.
pub(crate) const PAGE: i64 = 1 << 16;
/// The list of the class that begins at [`LEAST`].
const FIRST: i64 = CLASS_BASE + 8 * (64 + 8 * (LEAST / 1024).ilog2() as i64);

/// The bytes for which there has to be credit left if memory is given back now, so that a program that grows does not use up what it
/// needs when it drops everything: all that is free and can be needed again before that. It is 0 while the program drops what it has:
/// less is in use than before it last became more, or less than a quarter of the heap. That less is in use than when it was last looked says
/// nothing: a program that first makes larger copies of all its arrays and then drops the old ones is growing.
fn kept_for_the_drop(heap: &Expr, low: Expr) -> Expr {
    let live = || load(int(LIVE_BYTES));
    let grows = if_(lt(mul(live(), int(4)), heap.clone()), int(0), sub(heap.clone(), live()), Ty::I64);
    if_(lt(live(), low), int(0), grows, Ty::I64)
}

/// Gives back what was used above the heap top, up to `heap`.
fn give_above(fb: &mut Fb, discard: FuncId, heap: Expr) -> Expr {
    fb.let_(Ty::I64, load(int(HEAP_TOP)), |_, top| {
        if_(le(add(top.clone(), int(LEAST)), heap.clone()), call(discard, vec![top, heap]), Expr::Unit, Ty::Unit)
    })
}

impl FnTable {
    /// Gives back what was used above the heap top.
    pub(super) fn give_above(&mut self, fb: &mut Fb) -> Expr {
        let discard = self.discard();
        let heap = untouched(fb);
        fb.let_(Ty::I64, heap, |fb, heap| give_above(fb, discard, heap))
    }

    /// Gives back what is inside of the free blocks in the list at `slot` and in those behind it.
    pub(super) fn give_lists(&mut self, slot: i64) -> Expr {
        call(self.give_back(), vec![int(slot), load(int(slot))])
    }

    /// After `size` bytes have become free. The bookkeeping of the heap is done, and with threads its lock is held.
    pub(super) fn count_free(&mut self, size: Expr) -> Expr {
        if self.gives_back == 0 {
            return Expr::Unit;
        }
        call(self.give_back(), vec![int(0), size])
    }

    /// `rt.give_back(0, n) -> Unit`: counts `n` bytes that became free, and gives memory back if it is time for it.
    /// `rt.give_back(slot, b) -> Unit`: gives back what is inside of the block `b` and those behind it in the list at `slot`, and of
    /// all lists after that. These are one function because one that calls itself is never copied to where it is
    /// called, and every function that frees blocks calls this one.
    fn give_back(&mut self) -> FuncId {
        self.memo("rt.give_back", |t, me| {
            let (discard, every) = (t.discard(), EVERY * t.gives_back);
            let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (slot, b) = (fb.p(0), fb.p(1));

            // The first three words of a free block and the last one are in use.
            let end = add(b.clone(), sub(size_of(load(b.clone())), int(8)));
            let inside = call(discard, vec![add(b.clone(), int(24)), end]);
            let block = fb.seq(inside, call(me, vec![slot.clone(), load(add(b.clone(), int(8)))]));
            let next = add(slot.clone(), int(8));
            let next = call(me, vec![next.clone(), load(next)]);
            let next = if_(lt(slot.clone(), int(CLASS_BASE + 8 * (CLASSES - 1))), next, Expr::Unit, Ty::Unit);
            let walk = ne0(b.clone(), block, next, Ty::Unit);

            let start = fb.let_(Ty::I64, add(load(int(FREED)), b), |fb, n| {
                const MONOTONIC: i64 = 1;
                let clock = prim(PrimOp::Sys(SysOp::ClockGettime), vec![int(MONOTONIC), int(NOW)]);
                let clock = fb.let_(Ty::I64, clock, |_, _| Expr::Unit);
                let now = add(mul(load(int(NOW)), int(1_000_000_000)), load(int(NOW + 8)));
                // What `LOW` is from now on. As much in use as before is not more.
                let becomes = if_(lt(load(int(LIVED)), load(int(LIVE_BYTES))), load(int(LIVED)), load(int(LOW)), Ty::I64);
                let local = fb.fresh(Ty::I64);
                let low = loc(local);
                let heap = untouched(fb);
                let look = fb.let_(Ty::I64, heap, |fb, heap| {
                    fb.let_(Ty::I64, now, |fb, now| {
                        // What was allocated since it was last looked is what became free and what there is more of. What the heap
                        // has grown by is new.
                        let more = add(n.clone(), sub(load(int(LIVE_BYTES)), load(int(LIVED))));
                        let more = sub(more, sub(heap.clone(), load(int(USED))));
                        let again = max(fb, int(0), more);
                        let again = fb.let_(Ty::I64, again, |_, a| if_(lt(load(int(CLEAN)), a.clone()), load(int(CLEAN)), a, Ty::I64));
                        let charge = fb.let_(Ty::I64, again, |fb, again| {
                            // `NEXT` was the time of the last look or later. So the time since then counts for what was needed again since then.
                            let next = max(fb, add(load(int(NEXT)), mul(again.clone(), int(NS_PER_BYTE))), now.clone());
                            let next = store(int(NEXT), next);
                            let looked = vec![next, store(int(LIVED), load(int(LIVE_BYTES))), store(int(USED), heap.clone())];
                            fb.seqs(looked, store(int(CLEAN), sub(load(int(CLEAN)), again)))
                        });
                        let give = {
                            // What is above the used part was never touched.
                            let above = give_above(fb, discard, heap.clone());
                            let clean = store(int(CLEAN), sub(heap.clone(), load(int(LIVE_BYTES))));
                            let all = call(me, vec![int(FIRST), load(int(FIRST))]);
                            let ahead = add(load(int(NEXT)), mul(kept_for_the_drop(&heap, low.clone()), int(NS_PER_BYTE)));
                            let time = le(ahead, add(now, mul(heap, int(CREDIT))));
                            if_(time, fb.seqs(vec![clean, above], all), Expr::Unit, Ty::Unit)
                        };
                        fb.seqs(vec![store(int(FREED), int(0)), store(int(LOW), low.clone()), charge], give)
                    })
                });
                let look = fb.seq(clock, look);
                let look = Expr::Let { local, val: Box::new(becomes), body: Box::new(look) };
                if_(lt(n.clone(), int(every)), store(int(FREED), n), look, Ty::Unit)
            });
            fb.finish("rt.give_back", Ty::Unit, ne0(slot, walk, start, Ty::Unit))
        })
    }

    /// `rt.discard(a, end) -> Unit`: gives the whole pages between two addresses back.
    fn discard(&mut self) -> FuncId {
        self.memo("rt.discard", |t, _| {
            let page = t.gives_back;
            let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (a, end) = (and(add(fb.p(0), int(page - 1)), -page), and(fb.p(1), -page));
            let body = fb.let_(Ty::I64, a, |fb, a| {
                fb.let_(Ty::I64, sub(end, a.clone()), |fb, n| {
                    // A system that refuses keeps the pages, and what is in them does not matter.
                    let give = prim(PrimOp::Sys(SysOp::Discard), vec![a, n.clone(), int(DISCARD)]);
                    let give = fb.let_(Ty::I64, give, |_, _| Expr::Unit);
                    if_(lt(int(0), n), give, Expr::Unit, Ty::Unit)
                })
            });
            fb.finish("rt.discard", Ty::Unit, body)
        })
    }
}
