//! Channels (docs/THREADS.md, section 3). Both kinds of ends are the address of one block,
//! which is freed when the last end is given back:
//!
//! | Offset | Content |
//! |---|---|
//! | [`LOCK`] | the lock; every other word is used with it held, but for the numbers of the events |
//! | [`SENDERS`], [`RECEIVERS`] | the numbers of ends |
//! | [`CAP`], [`HEAD`], [`LEN`] | a ring of `CAP` values, of which `LEN` from number `HEAD` on are in use |
//! | [`REFUSES`] | 1 when the last receiver is being stopped |
//! | [`READY`], [`ROOM`] | two events: something was put into an empty ring or the last sender was closed; something was taken from a full one or the last receiver stops |
//! | [`VALUES`] .. | the values, as in a vector |
//!
//! An event is two words: a number that changes each time the event happens (by a `StoreWord`, since `Wait` looks at
//! it without the lock), and how many threads wait. A thread waits like this: with the lock held it
//! reads the number; it gives the lock back, looks for a moment whether the number changes, and takes the lock.
//! If the number is another one, it looks at everything again. If not, it counts itself, gives the lock back, sleeps until the number is
//! another one, takes the lock, and looks at everything again. A thread that makes something
//! happen changes the number with the lock held, and wakes afterwards if somebody is counted. So a waiting thread
//! that has seen the state from before the change has also seen the number from before it,
//! and `Wait` returns: no wake-up is lost. (The number would have to change 2^32 times
//! between the two steps of the waiting thread to be mistaken for the old one.)
//!
//! One value wakes one thread. It may find the value gone, taken by a thread that never
//! waited; then nobody misses it.
//!
//! The thread that gives the last end back frees the block with the lock still taken: there
//! is nobody left who could want it. Another thread may just then be at the end of
//! `Unlock` or `Wake`, where only the address counts, and not what is there: at worst a
//! later user of the memory is woken once too often, which `Wait` allows.

use super::*;

const LOCK: i64 = 0;
pub(super) const SENDERS: i64 = 8;
const RECEIVERS: i64 = 16;
pub(super) const CAP: i64 = 24;
const HEAD: i64 = 32;
pub(super) const LEN: i64 = 40;
pub(super) const REFUSES: i64 = 48;
pub(super) const READY: i64 = 56;
pub(super) const ROOM: i64 = 72;
/// The second word of an event.
pub(super) const WAITING: i64 = 8;
const VALUES: i64 = 88;

pub(super) fn at(c: &Expr, offset: i64) -> Expr {
    add(c.clone(), int(offset))
}

pub(super) fn field(c: &Expr, offset: i64) -> Expr {
    load(at(c, offset))
}

pub(super) fn change(c: &Expr, offset: i64, by: i64) -> Expr {
    store(at(c, offset), add(field(c, offset), int(by)))
}

pub(super) fn lock(c: &Expr) -> Expr {
    prim(PrimOp::Lock, vec![at(c, LOCK)])
}

pub(super) fn unlock(c: &Expr) -> Expr {
    prim(PrimOp::Unlock, vec![at(c, LOCK)])
}

/// `n` modulo the capacity, for `0 <= n < 2 CAP`.
fn wrapped(fb: &mut Fb, c: &Expr, n: Expr) -> Expr {
    fb.let_(Ty::I64, n, |fb, n| fb.let_(Ty::I64, field(c, CAP), |_, cap| if_(lt(n.clone(), cap.clone()), n.clone(), sub(n, cap), Ty::I64)))
}

/// The first constructor of a result type of `std/chan.vow`, which has no fields.
fn without(ty: TypeId) -> Expr {
    Expr::Ctor { ty, ctor: 0, args: vec![] }
}

/// The second constructor, whose first field is a value, unless that is erased.
fn with(ty: TypeId, args: Vec<Expr>) -> Expr {
    Expr::Ctor { ty, ctor: 1, args }
}

impl FnTable {
    /// `chan.new(room)`: the block, with one sender and one receiver.
    pub(crate) fn chan_new(&mut self, types: &Types, elem: Ty) -> FuncId {
        let stride = vec::vec_stride(types, elem);
        let name = format!("Chan.new.{stride}");
        self.memo(&name.clone(), |t, _| {
            let alloc = t.alloc();
            let mut fb = Fb::new(&[Ty::I64]);
            let room = fb.p(0);
            let size = block_size(&mut fb, add(int(VALUES), mul(room.clone(), int(stride))));
            let make = fb.let_(Ty::I64, call(alloc, vec![size]), |fb, c| {
                let mut steps: Vec<Expr> = (0..VALUES / 8).map(|i| store(at(&c, 8 * i), int(0))).collect();
                for (offset, value) in [(SENDERS, int(1)), (RECEIVERS, int(1)), (CAP, room.clone())] {
                    steps[(offset / 8) as usize] = store(at(&c, offset), value);
                }
                fb.seqs(steps, c)
            });
            let fail = oom(&mut fb, Ty::I64);
            let body = if_(le(room, int(MAX_REQUEST / stride)), make, fail, Ty::I64);
            fb.finish(&name, Ty::I64, body)
        })
    }

    /// `chan.clone_sender(c)`, `chan.clone_receiver(c)`: one more of the ends.
    pub(crate) fn chan_clone(&mut self, sender: bool) -> FuncId {
        let (name, count) = if sender { ("Chan.clone_sender", SENDERS) } else { ("Chan.clone_receiver", RECEIVERS) };
        self.memo(name, |_, _| {
            let mut fb = Fb::new(&[Ty::I64]);
            let c = fb.p(0);
            let body = fb.seqs(vec![lock(&c), change(&c, count, 1), unlock(&c)], c);
            fb.finish(name, Ty::I64, body)
        })
    }

    /// `Chan.happens(c, event, n) -> Unit`: gives the lock back and wakes up to `n` threads
    /// that wait for the event at the offset `event`.
    pub(super) fn chan_happens(&mut self) -> FuncId {
        self.memo("Chan.happens", |_, _| {
            let mut fb = Fb::new(&[Ty::I64, Ty::I64, Ty::I64]);
            let (c, event, n) = (fb.p(0), fb.p(1), fb.p(2));
            let body = fb.let_(Ty::I64, add(c.clone(), event), |fb, e| {
                let changed = prim(PrimOp::StoreWord, vec![e.clone(), add(load(e.clone()), int(1))]);
                let wake = fb.seq(unlock(&c), prim(PrimOp::Wake, vec![e.clone(), n]));
                let wake = ne0(load(at(&e, WAITING)), wake, unlock(&c), Ty::Unit);
                fb.seq(changed, wake)
            });
            fb.finish("Chan.happens", Ty::Unit, body)
        })
    }

    /// `Chan.await(c, event) -> Unit`: gives the lock back, waits for the event, and takes the
    /// lock again. It may also return without the event.
    pub(super) fn chan_await(&mut self) -> FuncId {
        self.memo("Chan.await", |t, _| {
            let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (c, event) = (fb.p(0), fb.p(1));
            let body = fb.let_(Ty::I64, add(c.clone(), event), |fb, e| {
                fb.let_(Ty::I64, load(e.clone()), |fb, seen| {
                    let wait = |ns: i64| prim(PrimOp::Wait, vec![e.clone(), seen.clone(), int(ns)]);
                    let rest = t.rest_word(e.clone(), seen.clone(), int(-1));
                    let rest = fb.let_(Ty::I64, rest, |_, _| wait(-1));
                    let sleep = fb.seqs(vec![change(&e, WAITING, 1), unlock(&c), rest, lock(&c)], change(&e, WAITING, -1));
                    let still = if_(eq(load(e.clone()), seen.clone()), sleep, Expr::Unit, Ty::Unit);
                    fb.seqs(vec![unlock(&c), wait(0), lock(&c)], still)
                })
            });
            fb.finish("Chan.await", Ty::Unit, body)
        })
    }

    /// Puts `x` into the ring, which has room, with the lock held, gives that back, and is `then`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn chan_put(&mut self, types: &Types, elem: Ty, fb: &mut Fb, c: &Expr, x: &Expr, happens: FuncId, then: Expr) -> Expr {
        let stride = vec::vec_stride(types, elem);
        let slot = wrapped(fb, c, add(field(c, HEAD), field(c, LEN)));
        fb.let_(Ty::I64, slot, |fb, i| {
            let value = self.store_val(types, elem, add(at(c, VALUES), mul(i, int(stride))), x.clone());
            let steps = vec![value, change(c, LEN, 1), call(happens, vec![c.clone(), int(READY), int(1)])];
            fb.seqs(steps, then)
        })
    }

    /// `chan.send(c, x)`, of the type `sent`.
    pub(crate) fn chan_send(&mut self, types: &Types, elem: Ty, erased: bool, sent: TypeId) -> FuncId {
        let name = format!("Chan.send({})", sent.0);
        let (happens, wait) = (self.chan_happens(), self.chan_await());
        // With the lock held.
        let locked = self.memo(&format!("{name}.locked"), |t, me| {
            let mut fb = Fb::new(&[Ty::I64, elem]);
            let (c, x) = (fb.p(0), fb.p(1));
            let full = fb.seq(call(wait, vec![c.clone(), int(ROOM)]), call(me, vec![c.clone(), x.clone()]));
            let put = t.chan_put(types, elem, &mut fb, &c, &x, happens, without(sent));
            let back = if erased { vec![] } else { vec![x] };
            let refused = fb.seq(unlock(&c), with(sent, back));
            let ty = Ty::Data(sent);
            let body = if_(lt(field(&c, LEN), field(&c, CAP)), put, full, ty);
            let body = ne0(field(&c, REFUSES), refused, body, ty);
            fb.finish(&format!("{name}.locked"), ty, body)
        });
        self.memo(&name.clone(), |_, _| {
            let mut fb = Fb::new(&[Ty::I64, elem]);
            let (c, x) = (fb.p(0), fb.p(1));
            let body = fb.seq(lock(&c), call(locked, vec![c, x]));
            fb.finish(&name, Ty::Data(sent), body)
        })
    }

    /// `Chan.take(c) -> value`: the first value, which there is; the lock is held.
    pub(super) fn chan_take(&mut self, types: &Types, elem: Ty) -> FuncId {
        let name = format!("Chan.take({elem:?})");
        let stride = vec::vec_stride(types, elem);
        self.memo(&name.clone(), |t, _| {
            let mut fb = Fb::new(&[Ty::I64]);
            let c = fb.p(0);
            let body = fb.let_(Ty::I64, field(&c, HEAD), |fb, i| {
                let value = t.load_val(types, elem, add(at(&c, VALUES), mul(i.clone(), int(stride))));
                fb.let_(elem, value, |fb, x| {
                    let next = wrapped(fb, &c, add(i, int(1)));
                    fb.seqs(vec![store(at(&c, HEAD), next), change(&c, LEN, -1)], x)
                })
            });
            fb.finish(&name, elem, body)
        })
    }

    /// `chan.recv(c)`, of the type `got`.
    pub(crate) fn chan_recv(&mut self, types: &Types, elem: Ty, erased: bool, got: TypeId) -> FuncId {
        let name = format!("Chan.recv({})", got.0);
        let (happens, wait, take) = (self.chan_happens(), self.chan_await(), self.chan_take(types, elem));
        let locked = self.memo(&format!("{name}.locked"), |_, me| {
            let mut fb = Fb::new(&[Ty::I64]);
            let c = fb.p(0);
            let ty = Ty::Data(got);
            let empty = fb.seq(call(wait, vec![c.clone(), int(READY)]), call(me, vec![c.clone()]));
            let over = fb.seq(unlock(&c), without(got));
            let some = fb.let_(elem, call(take, vec![c.clone()]), |fb, x| {
                let value = if erased { vec![] } else { vec![x] };
                fb.seq(call(happens, vec![c.clone(), int(ROOM), int(1)]), with(got, value))
            });
            let none = ne0(field(&c, SENDERS), empty, over, ty);
            let body = ne0(field(&c, LEN), some, none, ty);
            fb.finish(&format!("{name}.locked"), ty, body)
        });
        self.memo(&name.clone(), |_, _| {
            let mut fb = Fb::new(&[Ty::I64]);
            let c = fb.p(0);
            let body = fb.seq(lock(&c), call(locked, vec![c]));
            fb.finish(&name, Ty::Data(got), body)
        })
    }

    /// `chan.close(c)`.
    pub(crate) fn chan_close(&mut self) -> FuncId {
        let (happens, free) = (self.chan_happens(), self.free());
        self.memo("Chan.close", |_, _| {
            let mut fb = Fb::new(&[Ty::I64]);
            let c = fb.p(0);
            let last = call(happens, vec![c.clone(), int(READY), int(i64::MAX)]);
            let last = ne0(field(&c, RECEIVERS), last, call(free, vec![c.clone()]), Ty::Unit);
            let left = ne0(field(&c, SENDERS), unlock(&c), last, Ty::Unit);
            let body = fb.seqs(vec![lock(&c), change(&c, SENDERS, -1)], left);
            fb.finish("Chan.close", Ty::Unit, body)
        })
    }

    /// `chan.stop(c)`, of the type `stopped`.
    pub(crate) fn chan_stop(&mut self, types: &Types, elem: Ty, erased: bool, stopped: TypeId) -> FuncId {
        let name = format!("Chan.stop({})", stopped.0);
        let (happens, free, take) = (self.chan_happens(), self.free(), self.chan_take(types, elem));
        self.memo(&name.clone(), |_, _| {
            let mut fb = Fb::new(&[Ty::I64]);
            let c = fb.p(0);
            let ty = Ty::Data(stopped);
            let done = without(stopped);
            // Whoever waits for room is to find out that there is no use in it.
            let everyone = || call(happens, vec![c.clone(), int(ROOM), int(i64::MAX)]);
            let some = fb.let_(elem, call(take, vec![c.clone()]), |fb, x| {
                let mut value = if erased { vec![] } else { vec![x] };
                value.push(c.clone());
                fb.seq(everyone(), with(stopped, value))
            });
            let gone = ne0(field(&c, SENDERS), everyone(), call(free, vec![c.clone()]), Ty::Unit);
            let none = fb.seqs(vec![store(at(&c, RECEIVERS), int(0)), gone], done.clone());
            let last = ne0(field(&c, LEN), some, none, ty);
            let last = fb.seq(store(at(&c, REFUSES), int(1)), last);
            let others = fb.seqs(vec![change(&c, RECEIVERS, -1), unlock(&c)], done);
            let body = if_(eq(field(&c, RECEIVERS), int(1)), last, others, ty);
            let body = fb.seq(lock(&c), body);
            fb.finish(&name, ty, body)
        })
    }
}
