//! Memory that goes back to the system. Free blocks and what is above the heap top stay part of the heap, but
//! once blocks of [`EVERY`] pages in all have become free, `rt.give_back` tells the system that nobody needs the pages
//! inside of all large ones ([`SysOp::Discard`]). They cost no memory until the program writes there again.
//!
//! Getting a page again costs about as much as filling it several times (0.05 ns for each byte on an Apple M4). So that a
//! program that allocates and frees the same large blocks in a loop does not pay that each time, there is a budget: for
//! each byte that became free four nanoseconds have to pass, and it may run ahead of that by four times the bytes of the heap
//! ([`NEXT`]). That is enough for a program whose vectors grow by copying and that then frees all it has at once.
//!
//! With threads all of this runs with the lock held. Blocks in quick lists, in the store and those that
//! threads keep are in use for the heap, so they stay. A program for WebAssembly has none of this: a module cannot
//! give memory back.

use super::*;
use vow_ir::{SysOp, DISCARD};

/// The bytes that became free since it was last looked whether to give memory back.
pub const FREED: i64 = QUICK_BASE + SMALL_LIMIT / 2;
/// The time, in nanoseconds of the monotonic clock, at which what was given back so far is made up for.
pub const NEXT: i64 = FREED + 8;
/// Where the clock writes seconds and nanoseconds.
const NOW: i64 = FREED + 16;
const _: () = assert!(NOW + 16 <= HEAP_START);
/// A program for tests does not wait: its clock stands still, and its blocks are small.
const NS_PER_BYTE: i64 = if cfg!(test) { 0 } else { 4 };
/// So many pages become free between two times: 16 MiB.
const EVERY: i64 = if cfg!(test) { 32 } else { 1 << 8 };
/// Smaller blocks are left as they are. It is where a size class begins.
pub const LEAST: i64 = if cfg!(test) { 1 << 10 } else { 1 << 20 };
/// The pages of every system are of this size, or it is a multiple of theirs: [`FnTable::gives_back`] of real programs.
pub(crate) const PAGE: i64 = 1 << 16;
/// The list of the class that begins at [`LEAST`].
const FIRST: i64 = CLASS_BASE + 8 * (64 + 8 * (LEAST / 1024).ilog2() as i64);

impl FnTable {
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
                let look = fb.let_(Ty::I64, now, |fb, now| {
                    // What is above the used part was never touched.
                    let above = fb.let_(Ty::I64, load(int(HEAP_TOP)), |_, top| {
                        let used = load(int(USED_END));
                        if_(le(add(top.clone(), int(LEAST)), used.clone()), call(discard, vec![top, used]), Expr::Unit, Ty::Unit)
                    });
                    let next = max(fb, load(int(NEXT)), now.clone());
                    let next = store(int(NEXT), add(next, mul(n.clone(), int(NS_PER_BYTE))));
                    let ahead = mul(untouched(fb), int(4 * NS_PER_BYTE));
                    let all = call(me, vec![int(FIRST), load(int(FIRST))]);
                    if_(le(load(int(NEXT)), add(now, ahead)), fb.seqs(vec![next, above], all), Expr::Unit, Ty::Unit)
                });
                let look = fb.seqs(vec![store(int(FREED), int(0)), clock], look);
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
