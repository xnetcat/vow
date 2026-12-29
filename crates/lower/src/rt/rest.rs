//! Memory that goes back to the system while the program has nothing to do.
//!
//! Small blocks that a program frees stay in lists for their sizes, where the next request finds them, and [`back`](super::back) gives only large
//! free blocks back, and those not always at once. So a program that once needed much and then only waits would keep all of it. To put the small ones together takes
//! about as long as it took to free them, and that must not make an allocation or an answer slower.
//!
//! So it is done when a thread is about to wait for something outside of it: for something to read, for a connection, for a time, for a channel. If there
//! are [`WORTH`] bytes or more that could go back (`rt.worth`), it does not yet wait for as long as it wants to, but for [`QUIET`]. When nothing has
//! come by then, it puts free blocks together, a portion at a time (`rt.tidy`), and looks between two portions whether something has come. After
//! the last one, the pages inside of all free blocks from [`LARGE`] on go back. Then it waits as it would have. A wait for a time
//! begins with the portions, since nothing can come, and any wait with a limit keeps half of what is left of it.
//!
//! A program that is never idle for so long makes a few loads more for each such wait, and with threads takes the lock of the heap for them. One that is idle now and then
//! works for this at most a part of the time: until [`SHARE`] times as long as the last one took have passed ([`AGAIN`]), there is no other.
//!
//! With threads the store, the common blocks and what the waiting thread keeps go back, if no other thread has used the heap since the wait began.
//! Otherwise the waiting thread would take the lock and the free blocks away from those that work; it stops, and tries again after twice the time
//! ([`QUIET_BUSY`]). The lock is held for one batch at a time, and for all pages that go back in the end. What other threads keep stays with them
//! until they wait themselves.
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
const PORTION: i64 = if cfg!(test) { 8 } else { 4096 };
/// Free blocks from this size on have a whole page of [`back::PAGE`] bytes in them, wherever they are.
const LARGE: i64 = if cfg!(test) { back::LEAST } else { 2 * back::PAGE };
/// The list of the class that begins there.
const FIRST: i64 = CLASS_BASE + 8 * (64 + 8 * (LARGE / 1024).ilog2() as i64);

/// The words of the block that a rest needs: two questions for `poll`, the time, and with threads what the heap looked like.
const TIME: i64 = 16;
const SEEN: i64 = 32;
/// With the header.
const BLOCK: i64 = 48;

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
fn clock(fb: &mut Fb, at: Expr) -> Expr {
    const MONOTONIC: i64 = 1;
    let read = sys(SysOp::ClockGettime, vec![int(MONOTONIC), at.clone()]);
    fb.let_(Ty::I64, read, |_, _| add(mul(load(at.clone()), int(1_000_000_000)), load(add(at, int(8)))))
}

/// What a thread waits for.
#[derive(Clone, Copy)]
enum For {
    /// What the two parameters ask of `poll`.
    Files,
    /// The same, before something that may turn out not to wait at all.
    Maybe,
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
            For::Maybe => "rt.rest_maybe",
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
            For::Files | For::Maybe => {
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

impl FnTable {
    /// Before a thread waits until there is something to read from the file `h`, or a connection. Whether it will wait at all is not known here: see
    /// [`FnTable::define_reads`].
    pub(crate) fn rest_for(&mut self, h: Expr) -> Expr {
        if self.gives_back == 0 {
            return int(0);
        }
        let f = match self.reads {
            Some(f) => f,
            None => self.reserve(),
        };
        self.reads = Some(f);
        call(f, vec![h])
    }

    /// Defines what [`FnTable::rest_for`] calls, when the whole program is known. If it `asks` anywhere that a file does not wait (`net.blocking_once`) or not
    /// for longer than a time (`net.option_once`), there is no rest before a read, which could take longer then. A program that was started
    /// with such a file does not know that; there is one short wait at most, and the read says what it would have said ([`For::Maybe`]).
    pub(crate) fn define_reads(&mut self, asks: bool) {
        const IN: i64 = 1 << 32;
        let Some(f) = self.reads else { return };
        let fb = Fb::new(&[Ty::I64]);
        let file = prim(PrimOp::Or, vec![fb.p(0), int(IN)]);
        let body = if asks { int(0) } else { self.rests(For::Maybe, vec![file, int(-1), int(-1)]) };
        self.define(f, fb.finish("rt.rest_for", Ty::I64, body));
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
            let (worth, new, free) = (t.worth(), t.alloc_known(BLOCK), t.free());
            let mut fb = Fb::new(&[Ty::I64]);
            let at = fb.p(0);
            let end = add(mul(load(at.clone()), int(1_000_000_000)), load(add(at, int(8))));
            let now = fb.let_(Ty::I64, new, |fb, own| {
                let now = clock(fb, own.clone());
                fb.let_(Ty::I64, now, |fb, now| fb.seq(call(free, vec![own]), now))
            });
            let some = fb.let_(Ty::I64, now, |fb, now| {
                fb.let_(Ty::I64, sub(end, now), |_, ns| {
                    if_(lt(int(0), ns.clone()), t.rests(For::Time, vec![int(0), int(0), ns]), int(0), Ty::I64)
                })
            });
            let body = ne0(call(worth, vec![]), some, int(0), Ty::I64);
            fb.finish("rt.rest_until", Ty::I64, body)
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
                    // A time that is none is for the system to refuse.
                    let wrong = prim(PrimOp::Or, vec![s.clone(), sub_ns.clone()]);
                    let some = if_(lt(wrong, int(0)), int(0), if_(long, ever, some, Ty::I64), Ty::I64);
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
            let (worth, new, free, looking) = (t.worth(), t.alloc_known(BLOCK), t.free(), t.looking(what));
            let mut fb = Fb::new(&[Ty::I64; 3]);
            let (a, b, ns) = (fb.p(0), fb.p(1), fb.p(2));
            let some = fb.let_(Ty::I64, new, |fb, own| {
                let begin = clock(fb, add(own.clone(), int(TIME)));
                let elapsed = fb.let_(Ty::I64, begin, |fb, begin| {
                    let end = if_(lt(ns.clone(), int(0)), int(i64::MAX), add(begin.clone(), ns.clone()), Ty::I64);
                    let look = call(looking, vec![a, b, own.clone(), end, int(what.quiet(t.threaded))]);
                    let now = clock(fb, add(own.clone(), int(TIME)));
                    fb.seq(look, sub(now, begin))
                });
                fb.let_(Ty::I64, elapsed, |fb, e| fb.seq(call(free, vec![own]), e))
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
                    let next = if matches!(what, For::Maybe) {
                        Expr::Unit
                    } else {
                        let twice = mul(quiet, int(2));
                        let next = fb.let_(Ty::I64, twice, |_, q| if_(lt(q.clone(), int(QUIET_BUSY)), q, int(QUIET_BUSY), Ty::I64));
                        let next = call(me, vec![a.clone(), b.clone(), own.clone(), end.clone(), next]);
                        fb.let_(Ty::I64, call(worth, vec![]), |_, w| ne0(w, next, Expr::Unit, Ty::Unit))
                    };
                    let tidy = call(tidying, vec![a.clone(), b.clone(), own.clone(), until]);
                    let tidy = fb.let_(Ty::I64, tidy, |_, r| if_(eq(r, int(BUSY)), next, Expr::Unit, Ty::Unit));
                    let first = what.wait(fb, &a, &b, &own, q.clone());
                    let mut first = fb.let_(Ty::I64, first, |_, r| ne0(r, Expr::Unit, tidy, Ty::Unit));
                    if t.threaded {
                        let state = shared::state(fb);
                        let seen = shared::locked(fb, state);
                        first = fb.seq(store(add(own.clone(), int(SEEN)), seen), first);
                    }
                    let too_long = if matches!(what, For::Maybe) { lt(int(QUIET), q) } else { lt(sub(end, now), mul(q, int(2))) };
                    if_(too_long, Expr::Unit, first, Ty::Unit)
                })
            });
            fb.finish("rt.looking", Ty::Unit, body)
        })
    }

    /// `(a, b, own, until) -> I64`: puts everything together and gives it back, unless something comes or it is `until` before that. [`BUSY`] if
    /// another thread has used the heap.
    fn tidying(&mut self, what: For) -> FuncId {
        let portions = self.memo(&format!("{}.portions", what.name()), |t, me| {
            let (tidy, give) = (t.tidy(), t.give_all());
            let mut fb = Fb::new(&[Ty::I64; 4]);
            let (a, b, own, until) = (fb.p(0), fb.p(1), fb.p(2), fb.p(3));
            let seen = add(own.clone(), int(SEEN));
            let now = clock(&mut fb, add(own.clone(), int(TIME)));
            let next = call(me, vec![a.clone(), b.clone(), own.clone(), until.clone()]);
            let next = if_(lt(now, until), next, int(LEFT), Ty::I64);
            let came = what.came(&mut fb, &a, &b, &own);
            let more = fb.let_(Ty::I64, came, |_, r| ne0(r, int(LEFT), next, Ty::I64));
            let body = fb.let_(Ty::I64, call(tidy, vec![seen.clone()]), |_, r| {
                let rest = if_(eq(r.clone(), int(DONE)), call(give, vec![seen]), more, Ty::I64);
                if_(eq(r, int(BUSY)), int(BUSY), rest, Ty::I64)
            });
            fb.finish("rt.portions", Ty::I64, body)
        });
        self.memo(&format!("{}.tidying", what.name()), |t, _| {
            let own_first = t.threaded.then(|| t.tidy_own());
            let mut fb = Fb::new(&[Ty::I64; 4]);
            let own = fb.p(2);
            let at = add(own.clone(), int(TIME));
            let mut all = call(portions, (0..4).map(|k| fb.p(k)).collect());
            if let Some(f) = own_first {
                let first = call(f, vec![add(own, int(SEEN))]);
                all = fb.let_(Ty::I64, first, |_, r| if_(eq(r, int(BUSY)), int(BUSY), all, Ty::I64));
            }
            let begin = clock(&mut fb, at.clone());
            let body = fb.let_(Ty::I64, begin, |fb, begin| {
                fb.let_(Ty::I64, all, |fb, r| {
                    let end = clock(fb, at);
                    let took = fb.let_(Ty::I64, end, |_, end| {
                        let again = add(end.clone(), mul(sub(end, begin), int(SHARE)));
                        // The last bit says that there is a part left.
                        let left = if_(eq(r.clone(), int(LEFT)), int(1), int(0), Ty::I64);
                        let again = prim(PrimOp::Or, vec![prim(PrimOp::And, vec![again, int(-2)]), left]);
                        t.store_word(int(AGAIN), again)
                    });
                    fb.seq(took, r)
                })
            });
            fb.finish("rt.tidying", Ty::I64, body)
        })
    }

    /// `rt.worth() -> I64`: 1 if there is enough that could go back, else 0.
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
            let body = if t.threaded { shared::locked(&mut fb, body) } else { body };
            fb.finish("rt.worth", Ty::I64, body)
        })
    }

    /// `rt.tidy(seen) -> I64`: gives some of the small blocks that are kept for later to the free lists. With threads the word at `seen` says what the heap
    /// looked like before.
    fn tidy(&mut self) -> FuncId {
        if self.threaded {
            return self.tidy_store();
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
            let fb = Fb::new(&[Ty::I64]);
            fb.finish("rt.tidy", Ty::I64, call(some, vec![int(QUICK_BASE + MIN_BLOCK / 2), int(PORTION)]))
        })
    }

    /// `rt.give_all(seen) -> I64`: gives back what is inside of all free blocks from [`LARGE`] on, and what was used above the heap top.
    fn give_all(&mut self) -> FuncId {
        self.memo("rt.give_all", |t, _| {
            let mut fb = Fb::new(&[Ty::I64]);
            let seen = fb.p(0);
            let (above, walk) = (t.give_above(&mut fb), t.give_lists(FIRST));
            let heap = untouched(&mut fb);
            let clean = store(int(CLEAN), sub(heap, load(int(LIVE_BYTES))));
            let body = fb.seqs(vec![above, walk, clean], int(DONE));
            let body = if t.threaded { shared::unless_used(&mut fb, seen, body) } else { body };
            fb.finish("rt.give_all", Ty::I64, body)
        })
    }

    /// `rt.rest_at_once() -> Unit`: what a rest does when nothing comes, without a clock. Another thread may stop it.
    #[cfg(test)]
    pub(super) fn rest_at_once(&mut self) -> FuncId {
        let portions = self.memo("rt.portions_at_once", |t, me| {
            let (tidy, give) = (t.tidy(), t.give_all());
            let mut fb = Fb::new(&[Ty::I64]);
            let seen = fb.p(0);
            let body = fb.let_(Ty::I64, call(tidy, vec![seen.clone()]), |_, r| {
                let more = if_(eq(r.clone(), int(MORE)), call(me, vec![seen.clone()]), r.clone(), Ty::I64);
                if_(eq(r, int(DONE)), call(give, vec![seen]), more, Ty::I64)
            });
            fb.finish("rt.portions_at_once", Ty::I64, body)
        });
        self.memo("rt.rest_at_once", |t, _| {
            let (new, free) = (t.alloc_known(BLOCK), t.free());
            let mut fb = Fb::new(&[]);
            let body = fb.let_(Ty::I64, new, |fb, own| {
                let seen = add(own.clone(), int(SEEN));
                let mut steps = vec![];
                let mut all = call(portions, vec![seen.clone()]);
                if t.threaded {
                    let state = shared::state(fb);
                    steps.push(store(seen.clone(), shared::locked(fb, state)));
                    let first = call(t.tidy_own(), vec![seen]);
                    all = fb.let_(Ty::I64, first, |_, r| if_(eq(r, int(BUSY)), int(BUSY), all, Ty::I64));
                }
                let all = fb.seqs(steps, all);
                fb.let_(Ty::I64, all, |_, _| call(free, vec![own]))
            });
            fb.finish("rt.rest_at_once", Ty::Unit, body)
        })
    }
}
