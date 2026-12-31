//! Memory that goes back to the system while the program has nothing to do.
//!
//! Small blocks that a program frees stay in lists for their sizes, where the next request finds them, and [`back`](super::back) gives only large
//! free blocks back, and those not always at once. So a program that once needed much and then only waits would keep all of it. To put the small ones together takes
//! about as long as it took to free them, and that must not make an allocation or an answer slower.
//!
//! So it is done when a thread is about to wait for something outside of it: for something to read from a pipe or several
//! sockets, for a time, for a channel. If there
//! are [`WORTH`] bytes or more that could go back (`rt.worth`), it does not yet wait for as long as it wants to, but for [`QUIET`]. When nothing has
//! come by then, it puts free blocks together, a portion at a time (`rt.tidy`). After
//! the last one, the pages inside of all free blocks from [`LARGE`] on go back. Then it waits as it would have. A wait for a time
//! begins with the portions, since nothing can come, and any wait with a limit keeps half of what is left of it.
//!
//! A program that is never idle for so long makes a few loads more for each such wait, and with threads takes the lock of the heap for them. One that is idle now and then
//! works for this at most a part of the time: until [`SHARE`] times as long as the last one took have passed ([`AGAIN`]), there is no other.
//!
//! **A rest uses only time that nobody wants.** Whatever it does, it does in portions that take less than a millisecond, and after each it looks whether
//! something has come, or half of the time that there is has passed. It asks for no memory ([`ROOM_BYTES`]). Pages go back a portion at a time, too, [`PART`] bytes of them, also those of one large
//! block, and the next portion goes on in the list where the last one stopped.
//!
//! With threads the store, the common blocks and what the waiting thread keeps go back, if no other thread has used the heap since the wait began.
//! Otherwise the waiting thread would take the lock and the free blocks away from those that work; it stops, and tries again after twice the time
//! ([`QUIET_BUSY`]). It gives the lock back after each portion, and stops as well when another thread waits for it. Whether a rest is worth it is only asked
//! when the lock is free, and not at all in a program that has less memory than that. What other threads keep stays with them until they wait themselves.
//!
//! A read is not known to wait: whoever opened the file, or started the program, may have said that it does not. [`FnTable::rest_for`] asks the system.
//!
//! A program that computes for hours and never waits gets nothing of this, nor does one for WebAssembly, which cannot give memory back.

use super::back::{AGAIN, CLEAN};
use super::*;
use vow_ir::SysOp;

/// How long it has to be quiet, in nanoseconds.
const QUIET: i64 = 50_000_000;
/// The same for a wait for a time, during which only other threads can do something.
const QUIET_NAP: i64 = 10_000_000;
/// If other threads use the heap, the next try waits twice as long as this one, up to this.
const QUIET_BUSY: i64 = 1_600_000_000;
/// The longest that is waited for this at once.
const LONGEST: i64 = 1_000_000_000_000;
/// After a rest there is none for so many times what it took.
const SHARE: i64 = 32;
/// So many bytes have to be there to go back.
const WORTH: i64 = if cfg!(test) { 1 << 12 } else { 1 << 24 };
/// After a rest that was not finished it takes so many. Otherwise nearly [`WORTH`] bytes could stay for good.
const WORTH_THE_REST: i64 = WORTH / 8;
/// So many blocks are put together between two looks: that takes a fraction of a millisecond.
const PORTION: i64 = if cfg!(test) { 8 } else { 2048 };
/// So many bytes go back between two looks, and as many of the large blocks that are kept are put together. Small pages take the longest: this many take half a millisecond.
const PART: i64 = if cfg!(test) { 1 << 11 } else { 1 << 22 };
/// Free blocks from this size on have a whole page of [`back::PAGE`] bytes in them, wherever they are.
const LARGE: i64 = if cfg!(test) { back::LEAST } else { 2 * back::PAGE };
/// The list of the class that begins there.
const FIRST: i64 = CLASS_BASE + 8 * (64 + 8 * (LARGE / 1024).ilog2() as i64);

/// The room that a rest needs, first for what the system says of a file, and then for these words: two questions for `poll`, the time, with threads what the heap looked like, and how far the pages are given
/// back: 0 or the end of what is done above the heap top; or the list, the block in it, and the end of what is done in that.
const TIME: i64 = 16;
pub(super) const SEEN: i64 = 32;
pub(super) const USED: i64 = 40;
const LIST: i64 = 48;
const AT: i64 = 56;
const FROM: i64 = 64;
/// The room is there from the start. A request for memory could have to put all small blocks together first, and that can take long.
pub const ROOM_BYTES: i64 = 192;
const _: () = assert!(FROM + 8 <= ROOM_BYTES && vow_ir::STAT_BYTES <= ROOM_BYTES);

/// What `rt.tidy` says: nothing is left to put together, there is more, or another thread has used the heap.
pub(super) const DONE: i64 = 0;
pub(super) const MORE: i64 = 1;
pub(super) const BUSY: i64 = 2;
/// Something came, or the time is over, before everything was put together.
const LEFT: i64 = 3;

fn sys(op: SysOp, args: Vec<Expr>) -> Expr {
    prim(PrimOp::Sys(op), args)
}

/// The time in nanoseconds of the monotonic clock, by way of the two words at `at`.
pub(super) fn clock(fb: &mut Fb, at: Expr) -> Expr {
    const MONOTONIC: i64 = 1;
    let read = sys(SysOp::ClockGettime, vec![int(MONOTONIC), at.clone()]);
    fb.let_(Ty::I64, read, |_, _| add(mul(load(at.clone()), int(1_000_000_000)), load(add(at, int(8)))))
}

/// What a thread waits for.
#[derive(Clone, Copy)]
enum For {
    /// What the two parameters ask of `poll`.
    Files,
    /// Only the time.
    Time,
    /// That the word at the first parameter is not the second any more: an event of a channel, or a token.
    Word,
    /// One of the files whose entries, as many as the second parameter says, are behind the 16 bytes at the first one.
    Many,
}

impl For {
    fn name(self) -> &'static str {
        match self {
            For::Files => "rt.rest",
            For::Time => "rt.rest_time",
            For::Word => "rt.rest_word",
            For::Many => "rt.rest_many",
        }
    }

    /// How long it has to be quiet before the first portion.
    fn quiet(self, threaded: bool) -> i64 {
        match self {
            For::Time if threaded => QUIET_NAP,
            For::Time => 0,
            _ => QUIET,
        }
    }

    /// 0 if nothing has come yet.
    fn came(self, fb: &mut Fb, a: &Expr, b: &Expr, own: &Expr) -> Expr {
        match self {
            For::Time => int(0),
            _ => self.wait(fb, a, b, own, int(0)),
        }
    }

    /// Waits for at most `ns` nanoseconds. 0 if nothing came.
    fn wait(self, fb: &mut Fb, a: &Expr, b: &Expr, own: &Expr, ns: Expr) -> Expr {
        match self {
            For::Files => {
                let asked = vec![store(own.clone(), a.clone()), store(add(own.clone(), int(8)), b.clone())];
                fb.seqs(asked, sys(SysOp::Poll, vec![own.clone(), int(2), div(ns, 1_000_000)]))
            }
            // Two files that are none.
            For::Time => For::Files.wait(fb, &int(-1), &int(-1), own, ns),
            For::Word => {
                let wait = prim(PrimOp::Wait, vec![a.clone(), b.clone(), ns]);
                fb.seq(wait, if_(eq(prim(PrimOp::LoadWord, vec![a.clone()]), b.clone()), int(0), int(1), Ty::I64))
            }
            For::Many => {
                let asked = set_time(a, ns);
                let args = vec![add(a.clone(), int(16)), b.clone(), a.clone(), int(0), int(0)];
                fb.seqs(asked, sys(SysOp::Watch, args))
            }
        }
    }
}

/// Writes `ns` as seconds and nanoseconds to `at`.
fn set_time(at: &Expr, ns: Expr) -> Vec<Expr> {
    vec![store(at.clone(), div(ns.clone(), 1_000_000_000)), store(add(at.clone(), int(8)), rem(ns, 1_000_000_000))]
}

/// `then`, which releases blocks that nobody had: they are not free since the program freed them, so [`back`] does not count them, and it does not give
/// back pages at that moment.
///
/// Every rest begins with this. What went back earlier may have been in use since, so none of it counts any more until the last portion: what a rest that is
/// stopped leaves could stay for good otherwise. The next one is quick where nothing is left to give.
pub(super) fn uncounted(fb: &mut Fb, then: Expr) -> Expr {
    fb.let_(Ty::I64, load(int(back::FREED)), |fb, freed| {
        fb.let_(Ty::I64, load(int(LIVE_BYTES)), |fb, live| {
            let then = fb.let_(Ty::I64, then, |fb, r| {
                let lived = count(back::LIVED, sub(load(int(LIVE_BYTES)), live));
                fb.seqs(vec![lived, store(int(back::FREED), freed)], r)
            });
            // However much it is, that is less than nothing.
            fb.seqs(vec![store(int(CLEAN), int(0)), store(int(back::FREED), int(i64::MIN / 2))], then)
        })
    })
}

impl FnTable {
    /// Before a thread reads `n` bytes from the file `h`. If that is 0 nothing waits. Only a pipe that waits is known to wait for as long as nothing comes. A socket and a terminal can have a time
    /// after which they do not (`net.set_timeouts`, `stty time`), and nothing else waits. A language server waits at such a pipe for hours.
    pub(crate) fn rest_for(&mut self, h: Expr, n: Expr) -> Expr {
        if self.gives_back == 0 {
            return int(0);
        }
        let f = self.memo("rt.rest_for", |t, _| {
            const IN: i64 = 1 << 32;
            const MODE: i64 = 24;
            const KIND: i64 = 0xF000;
            const PIPE: i64 = 0x1000;
            const AT_ONCE: i64 = 2048;
            let (worth, room) = (t.worth(), t.room());
            let mut fb = Fb::new(&[Ty::I64]);
            let h = fb.p(0);
            let stat = sys(SysOp::Fstat, vec![h.clone(), room.clone()]);
            let kind = prim(PrimOp::And, vec![load(add(room, int(MODE))), int(KIND)]);
            let kind = fb.let_(Ty::I64, stat, |_, r| ne0(r, int(0), kind, Ty::I64));
            let file = prim(PrimOp::Or, vec![h.clone(), int(IN)]);
            let rest = t.rest(file, int(-1), int(-1));
            // An error is a negative number, which has this bit, or is no answer.
            let flags = sys(SysOp::Flags, vec![h, int(vow_ir::GET_FLAGS)]);
            let waits = fb.let_(Ty::I64, flags, |_, f| {
                let waits = eq(prim(PrimOp::And, vec![f.clone(), int(AT_ONCE)]), int(0));
                if_(lt(f, int(0)), int(0), if_(waits, rest, int(0), Ty::I64), Ty::I64)
            });
            let some = fb.let_(Ty::I64, kind, |_, k| if_(eq(k, int(PIPE)), waits, int(0), Ty::I64));
            let body = ne0(call(worth, vec![]), some, int(0), Ty::I64);
            fb.finish("rt.rest_for", Ty::I64, body)
        });
        ne0(n, call(f, vec![h]), int(0), Ty::I64)
    }

    /// Before a thread asks `poll` these two questions for `ns` nanoseconds, or for ever if that is negative: how many of them are over then.
    pub(super) fn rest(&mut self, a: Expr, b: Expr, ns: Expr) -> Expr {
        self.rests(For::Files, vec![a, b, ns])
    }

    /// Before a thread waits until the word at `at` is not `seen`, as [`FnTable::rest`].
    pub(super) fn rest_word(&mut self, at: Expr, seen: Expr, ns: Expr) -> Expr {
        self.rests(For::Word, vec![at, seen, ns])
    }

    fn rests(&mut self, what: For, args: Vec<Expr>) -> Expr {
        if self.gives_back == 0 {
            return int(0);
        }
        call(self.rest_fn(what), args)
    }

    /// Before a thread waits until the time whose seconds and nanoseconds are at `at`.
    pub(crate) fn rest_until(&mut self, at: Expr) -> Expr {
        if self.gives_back == 0 {
            return int(0);
        }
        let f = self.memo("rt.rest_until", |t, _| {
            let room = t.room();
            let mut fb = Fb::new(&[Ty::I64]);
            let at = fb.p(0);
            let end = add(mul(load(at.clone()), int(1_000_000_000)), load(add(at, int(8))));
            let now = clock(&mut fb, room);
            let some = fb.let_(Ty::I64, now, |fb, now| {
                fb.let_(Ty::I64, sub(end, now), |_, ns| {
                    if_(lt(int(0), ns.clone()), t.rests(For::Time, vec![int(0), int(0), ns]), int(0), Ty::I64)
                })
            });
            let some = if t.threaded { shared::has_room(some) } else { some };
            fb.finish("rt.rest_until", Ty::I64, if_(lt(prim(PrimOp::MemSize, vec![]), int(WORTH)), int(0), some, Ty::I64))
        });
        call(f, vec![at])
    }

    /// Before a thread waits for one of the `n` files whose entries are behind the time for which it wants to wait at `at`. What has passed of that is
    /// taken off.
    pub(crate) fn rest_many(&mut self, at: Expr, n: Expr) -> Expr {
        if self.gives_back == 0 {
            return int(0);
        }
        let f = self.memo("rt.rest_times", |t, _| {
            let (worth, rest) = (t.worth(), t.rest_fn(For::Many));
            let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (at, n) = (fb.p(0), fb.p(1));
            let more = add(at.clone(), int(8));
            let some = fb.let_(Ty::I64, load(at.clone()), |fb, s| {
                fb.let_(Ty::I64, load(more.clone()), |fb, sub_ns| {
                    // More than thirty years are for ever: in nanoseconds they might not be a number.
                    let long = lt(int(1_000_000_000), s.clone());
                    let ever = fb.let_(Ty::I64, call(rest, vec![at.clone(), n.clone(), int(-1)]), |fb, r| {
                        fb.seqs(vec![store(at.clone(), s.clone()), store(more.clone(), sub_ns.clone())], r)
                    });
                    let ns = add(mul(s.clone(), int(1_000_000_000)), sub_ns.clone());
                    let some = fb.let_(Ty::I64, ns, |fb, ns| {
                        fb.let_(Ty::I64, call(rest, vec![at.clone(), n, ns.clone()]), |fb, r| {
                            let left = max(fb, int(0), sub(ns, r.clone()));
                            fb.let_(Ty::I64, left, |fb, left| fb.seqs(set_time(&at, left), r))
                        })
                    });
                    // A time that is none is for the system to refuse, so it stays as it is. After a rest it could have become one.
                    let wrong = prim(PrimOp::Or, vec![s.clone(), sub_ns.clone()]);
                    let some = if_(lt(sub_ns.clone(), int(1_000_000_000)), if_(long, ever, some, Ty::I64), int(0), Ty::I64);
                    let some = if_(lt(wrong, int(0)), int(0), some, Ty::I64);
                    let some = ne0(call(worth, vec![]), some, int(0), Ty::I64);
                    let short = if_(eq(s, int(0)), lt(sub_ns, int(QUIET)), Expr::Bool(false), Ty::Bool);
                    if_(short, int(0), some, Ty::I64)
                })
            });
            fb.finish("rt.rest_times", Ty::I64, some)
        });
        call(f, vec![at, n])
    }

    /// `rt.rest*(a, b, ns) -> I64`: before a thread waits for this, for `ns` nanoseconds or for ever if that is negative. How many are over then.
    fn rest_fn(&mut self, what: For) -> FuncId {
        self.memo(what.name(), |t, _| {
            let (worth, room, looking) = (t.worth(), t.room(), t.looking(what));
            let mut fb = Fb::new(&[Ty::I64; 3]);
            let (a, b, ns) = (fb.p(0), fb.p(1), fb.p(2));
            let some = fb.let_(Ty::I64, room, |fb, own| {
                let begin = clock(fb, add(own.clone(), int(TIME)));
                fb.let_(Ty::I64, begin, |fb, begin| {
                    let end = if_(lt(ns.clone(), int(0)), int(i64::MAX), add(begin.clone(), ns.clone()), Ty::I64);
                    let look = call(looking, vec![a, b, own.clone(), end, int(what.quiet(t.threaded))]);
                    let now = clock(fb, add(own.clone(), int(TIME)));
                    fb.seq(look, sub(now, begin))
                })
            });
            let long = fb.let_(Ty::I64, call(worth, vec![]), |_, w| ne0(w, some, int(0), Ty::I64));
            let short = if_(lt(ns.clone(), int(0)), Expr::Bool(false), lt(ns, int(QUIET)), Ty::Bool);
            fb.finish(what.name(), Ty::I64, if_(short, int(0), long, Ty::I64))
        })
    }

    /// `(a, b, own, end, quiet) -> Unit`: waits quietly and tidies after that, again and again as long as other threads use the heap.
    fn looking(&mut self, what: For) -> FuncId {
        self.memo(&format!("{}.looking", what.name()), |t, me| {
            let (worth, tidying) = (t.worth(), t.tidying(what));
            let again = if t.threaded { t.load_word(int(AGAIN)) } else { load(int(AGAIN)) };
            let mut fb = Fb::new(&[Ty::I64; 5]);
            let (a, b, own, end, quiet) = (fb.p(0), fb.p(1), fb.p(2), fb.p(3), fb.p(4));
            let now = clock(&mut fb, add(own.clone(), int(TIME)));
            let body = fb.let_(Ty::I64, now, |fb, now| {
                let q = max(fb, quiet.clone(), sub(again, now.clone()));
                let q = fb.let_(Ty::I64, q, |_, q| if_(lt(q.clone(), int(LONGEST)), q, int(LONGEST), Ty::I64));
                fb.let_(Ty::I64, q, |fb, q| {
                    let over = add(now.clone(), q.clone());
                    // Half of what is left then, for whatever takes longer than it should.
                    let until = add(over.clone(), div(sub(end.clone(), over), 2));
                    let next = match what {
                        // A nap has one wait more than it would have without all this, unless it is a long one.
                        For::Time => int(QUIET_BUSY),
                        _ => fb.let_(Ty::I64, mul(quiet, int(2)), |_, q| if_(lt(q.clone(), int(QUIET_BUSY)), q, int(QUIET_BUSY), Ty::I64)),
                    };
                    let next = call(me, vec![a.clone(), b.clone(), own.clone(), end.clone(), next]);
                    let tidy = call(tidying, vec![a.clone(), b.clone(), own.clone(), until]);
                    let tidy = fb.let_(Ty::I64, tidy, |_, r| if_(eq(r, int(BUSY)), next, Expr::Unit, Ty::Unit));
                    let tidy = fb.let_(Ty::I64, call(worth, vec![]), |_, w| ne0(w, tidy, Expr::Unit, Ty::Unit));
                    let first = what.wait(fb, &a, &b, &own, q.clone());
                    let mut first = fb.let_(Ty::I64, first, |_, r| ne0(r, Expr::Unit, tidy, Ty::Unit));
                    if t.threaded {
                        let see = shared::see(fb, &own);
                        first = fb.seq(see, first);
                    }
                    if_(lt(sub(end, now), mul(q, int(2))), Expr::Unit, first, Ty::Unit)
                })
            });
            fb.finish("rt.looking", Ty::Unit, body)
        })
    }

    /// `(a, b, own, until) -> I64`: puts everything together and gives it back, unless something comes or it is `until` before that. [`BUSY`] if
    /// another thread has used the heap.
    fn tidying(&mut self, what: For) -> FuncId {
        let portions = self.memo(&format!("{}.portions", what.name()), |t, me| {
            let portion = t.portion();
            let mut fb = Fb::new(&[Ty::I64; 4]);
            let (a, b, own, until) = (fb.p(0), fb.p(1), fb.p(2), fb.p(3));
            let now = clock(&mut fb, add(own.clone(), int(TIME)));
            let next = call(me, vec![a.clone(), b.clone(), own.clone(), until.clone()]);
            let next = if_(lt(now, until), next, int(LEFT), Ty::I64);
            let came = what.came(&mut fb, &a, &b, &own);
            let more = fb.let_(Ty::I64, came, |_, r| ne0(r, int(LEFT), next, Ty::I64));
            let body = fb.let_(Ty::I64, call(portion, vec![own]), |_, r| if_(eq(r.clone(), int(MORE)), more, r, Ty::I64));
            fb.finish("rt.portions", Ty::I64, body)
        });
        self.memo(&format!("{}.tidying", what.name()), |t, _| {
            let own_first = t.threaded.then(|| t.tidy_own());
            let mut fb = Fb::new(&[Ty::I64; 4]);
            let (own, until) = (fb.p(2), fb.p(3));
            let at = add(own.clone(), int(TIME));
            let all = call(portions, (0..4).map(|k| fb.p(k)).collect());
            let begin = clock(&mut fb, at.clone());
            let body = fb.let_(Ty::I64, begin, |fb, begin| {
                let late = lt(until, begin.clone());
                let mut all = fb.let_(Ty::I64, all, |fb, r| {
                    let end = clock(fb, at);
                    let took = fb.let_(Ty::I64, end, |_, end| t.rested(r.clone(), begin, end));
                    fb.seq(took, r)
                });
                if let Some(f) = own_first {
                    // Then this rest has not begun, and what the last one left is still left.
                    let first = call(f, vec![own.clone()]);
                    all = fb.let_(Ty::I64, first, |_, r| if_(eq(r, int(BUSY)), int(BUSY), all, Ty::I64));
                }
                let all = fb.seq(store(add(own, int(LIST)), int(0)), all);
                // The wait before this may have taken longer than it was asked to.
                if_(late, int(LEFT), all, Ty::I64)
            });
            fb.finish("rt.tidying", Ty::I64, body)
        })
    }

    /// Writes down when there may be another rest after one that ended with `r`, and in the last bit whether it left a part.
    fn rested(&self, r: Expr, begin: Expr, end: Expr) -> Expr {
        let again = add(end.clone(), mul(sub(end, begin), int(SHARE)));
        let left = if_(eq(r, int(DONE)), int(0), int(1), Ty::I64);
        self.store_word(int(AGAIN), prim(PrimOp::Or, vec![prim(PrimOp::And, vec![again, int(-2)]), left]))
    }

    /// The room of this thread.
    fn room(&self) -> Expr {
        if self.threaded {
            shared::room()
        } else {
            int(ROOM)
        }
    }

    /// `rt.worth() -> I64`: 1 if there is enough that could go back, and this thread has [`FnTable::room`], else 0. While another thread has the lock it is 1, and to be asked again.
    fn worth(&mut self) -> FuncId {
        self.memo("rt.worth", |t, _| {
            let again = if t.threaded { t.load_word(int(AGAIN)) } else { load(int(AGAIN)) };
            let mut fb = Fb::new(&[]);
            // What is neither live nor free: the quick lists, or the store (and the static strings).
            let apart = sub(sub(sub(load(int(HEAP_TOP)), int(t.heap_start())), load(int(LIVE_BYTES))), load(int(FREE_BYTES)));
            let apart = if t.threaded { add(apart, shared::kept_for_later(&mut fb)) } else { apart };
            // What is not live, and has not gone back as far as is known.
            let heap = untouched(&mut fb);
            let dirty = sub(sub(heap, load(int(LIVE_BYTES))), load(int(CLEAN)));
            let most = max(&mut fb, apart, dirty);
            let least = if_(eq(prim(PrimOp::And, vec![again, int(1)]), int(0)), int(WORTH), int(WORTH_THE_REST), Ty::I64);
            let body = if_(lt(most, least), int(0), int(1), Ty::I64);
            // Nobody waits for the lock before it is known that there is time.
            let body =
                if t.threaded { shared::has_room(ne0(shared::held(), int(1), shared::locked(&mut fb, body), Ty::I64)) } else { body };
            let body = if_(lt(prim(PrimOp::MemSize, vec![]), int(WORTH)), int(0), body, Ty::I64);
            fb.finish("rt.worth", Ty::I64, body)
        })
    }

    /// `rt.tidy(own) -> I64`: gives some of the small blocks that are kept for later to the free lists.
    fn tidy(&mut self) -> FuncId {
        if self.threaded {
            return self.tidy_store(PART);
        }
        let some = self.memo("rt.tidy_lists", |t, me| {
            let release = t.release();
            let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (slot, n) = (fb.p(0), fb.p(1));
            let list = fb.let_(Ty::I64, load(slot.clone()), |fb, p| {
                let first = fb.seqs(
                    vec![store(slot.clone(), load(p.clone())), call(release, vec![sub(p.clone(), int(8))])],
                    call(me, vec![slot.clone(), sub(n.clone(), int(1))]),
                );
                let first = ne0(n.clone(), first, int(MORE), Ty::I64);
                ne0(p, first, call(me, vec![add(slot.clone(), int(8)), n]), Ty::I64)
            });
            let body = if_(lt(slot, int(QUICK_BASE + SMALL_LIMIT / 2)), list, int(DONE), Ty::I64);
            fb.finish("rt.tidy_lists", Ty::I64, body)
        });
        self.memo("rt.tidy", |_, _| {
            let mut fb = Fb::new(&[Ty::I64]);
            let body = uncounted(&mut fb, call(some, vec![int(QUICK_BASE + MIN_BLOCK / 2), int(PORTION)]));
            fb.finish("rt.tidy", Ty::I64, body)
        })
    }

    /// `rt.portion(own) -> I64`: the next portion of a rest. First everything is put together, and then the pages go back.
    fn portion(&mut self) -> FuncId {
        let give = self.give();
        self.memo("rt.portion", |t, _| {
            let tidy = t.tidy();
            let give = if t.threaded {
                t.uses_count();
                t.give_shared(give)
            } else {
                give
            };
            let mut fb = Fb::new(&[Ty::I64]);
            let own = fb.p(0);
            let gives = call(give, vec![own.clone()]);
            // The first portion of pages is one that puts nothing together any more.
            let begins = fb.let_(Ty::I64, call(tidy, vec![own.clone()]), |_, r| if_(eq(r.clone(), int(DONE)), gives.clone(), r, Ty::I64));
            fb.finish("rt.portion", Ty::I64, ne0(load(add(own, int(LIST))), gives, begins, Ty::I64))
        })
    }

    /// `rt.give(own) -> I64`: gives back [`PART`] bytes, first above the heap top, and then inside of the free blocks from [`LARGE`] on.
    fn give(&mut self) -> FuncId {
        // `(own, list, b, from, n)`: gives back `n` bytes of the block `b` from the address `from` on, and of those behind it.
        let blocks = self.memo("rt.give_part", |t, me| {
            let discard = t.discard();
            let mut fb = Fb::new(&[Ty::I64; 5]);
            let (own, list, b, from, n) = (fb.p(0), fb.p(1), fb.p(2), fb.p(3), fb.p(4));
            // The first three words of a free block and the last one are in use.
            let block = fb.let_(Ty::I64, sub(add(b.clone(), size_of(load(b.clone()))), int(8)), |fb, end| {
                let begin = max(fb, from.clone(), add(b.clone(), int(24)));
                fb.let_(Ty::I64, begin, |fb, begin| {
                    // A part ends where a page does.
                    let to = prim(PrimOp::And, vec![add(begin.clone(), n.clone()), int(-t.gives_back)]);
                    let part = fb.seqs(
                        vec![
                            call(discard, vec![begin.clone(), to.clone()]),
                            store(add(own.clone(), int(LIST)), list.clone()),
                            store(add(own.clone(), int(AT)), b.clone()),
                            store(add(own.clone(), int(FROM)), to),
                        ],
                        int(MORE),
                    );
                    let left = sub(n.clone(), sub(end.clone(), begin.clone()));
                    let next = call(me, vec![own.clone(), list.clone(), load(add(b.clone(), int(8))), int(0), left]);
                    let whole = fb.seq(call(discard, vec![begin.clone(), end.clone()]), next);
                    if_(lt(n.clone(), sub(end, begin)), part, whole, Ty::I64)
                })
            });
            let after = add(list.clone(), int(8));
            let next = call(me, vec![own, after.clone(), load(after), int(0), n]);
            let heap = untouched(&mut fb);
            let clean = fb.seq(store(int(CLEAN), sub(heap, load(int(LIVE_BYTES)))), int(DONE));
            let next = if_(lt(list, int(CLASS_BASE + 8 * (CLASSES - 1))), next, clean, Ty::I64);
            fb.finish("rt.give_part", Ty::I64, ne0(b, block, next, Ty::I64))
        });
        self.memo("rt.give", |t, _| {
            /// In the place of a list while it is about what is above the heap top.
            const ABOVE: i64 = 1;
            let discard = t.discard();
            let mut fb = Fb::new(&[Ty::I64]);
            let own = fb.p(0);
            let word = |at: i64| add(own.clone(), int(at));
            let goes_on = call(blocks, vec![own.clone(), load(word(LIST)), load(word(AT)), load(word(FROM)), int(PART)]);
            let heap = untouched(&mut fb);
            let above = fb.let_(Ty::I64, heap, |fb, heap| {
                let begun = ne0(load(word(LIST)), load(word(FROM)), int(0), Ty::I64);
                let from = max(fb, begun, load(int(HEAP_TOP)));
                fb.let_(Ty::I64, from, |fb, from| {
                    let to = prim(PrimOp::And, vec![add(from.clone(), int(PART)), int(-t.gives_back)]);
                    let part = vec![call(discard, vec![from.clone(), to.clone()]), store(word(FROM), to), store(word(LIST), int(ABOVE))];
                    let part = fb.seqs(part, int(MORE));
                    let n = sub(heap.clone(), from.clone());
                    let first = call(blocks, vec![own.clone(), int(FIRST), load(int(FIRST)), int(0), sub(int(PART), n.clone())]);
                    let rest = fb.seq(call(discard, vec![from, heap]), first);
                    if_(lt(int(PART), n), part, rest, Ty::I64)
                })
            });
            let body = if_(lt(int(ABOVE), load(word(LIST))), goes_on, above, Ty::I64);
            fb.finish("rt.give", Ty::I64, body)
        })
    }

    /// The room of a rest that begins now, for tests.
    #[cfg(test)]
    fn begin_rest(&mut self, fb: &mut Fb, then: impl FnOnce(&mut FnTable, &mut Fb, Expr) -> Expr) -> Expr {
        let room = self.room();
        fb.let_(Ty::I64, room, |fb, own| {
            let mut steps = vec![store(add(own.clone(), int(LIST)), int(0))];
            steps.extend(self.threaded.then(|| shared::see(fb, &own)));
            let then = then(self, fb, own);
            fb.seqs(steps, then)
        })
    }

    /// `rt.rest_at_once() -> Unit`: what a rest does when nothing comes, without a clock. Another thread may stop it.
    #[cfg(test)]
    pub(super) fn rest_at_once(&mut self) -> FuncId {
        let portions = self.memo("rt.portions_at_once", |t, me| {
            let portion = t.portion();
            let mut fb = Fb::new(&[Ty::I64]);
            let own = fb.p(0);
            let next = call(portion, vec![own.clone()]);
            let body = fb.let_(Ty::I64, next, |_, r| if_(eq(r, int(MORE)), call(me, vec![own]), Expr::Unit, Ty::Unit));
            fb.finish("rt.portions_at_once", Ty::Unit, body)
        });
        self.memo("rt.rest_at_once", |t, _| {
            let mut fb = Fb::new(&[]);
            let body = t.begin_rest(&mut fb, |t, fb, own| {
                let all = call(portions, vec![own.clone()]);
                if t.threaded {
                    let first = call(t.tidy_own(), vec![own]);
                    fb.let_(Ty::I64, first, |_, r| if_(eq(r, int(BUSY)), Expr::Unit, all, Ty::Unit))
                } else {
                    all
                }
            });
            let body = if t.threaded { ne0(shared::has_room(int(1)), body, Expr::Unit, Ty::Unit) } else { body };
            fb.finish("rt.rest_at_once", Ty::Unit, body)
        })
    }
}

#[cfg(test)]
mod tests;
