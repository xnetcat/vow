//! Tokens that say "stop", waiting that ends with one, and threads that are waited for
//! (docs/THREADS.md, section 7). A `task.Stop` is the address of a block, freed with its last handle:
//!
//! | Offset | Content |
//! |---|---|
//! | [`LOCK`] | the lock of what follows, but for [`FLAG`], [`UNTIL`] and the links of this token, which are its parent's |
//! | [`FLAG`] | 0, or 1 once it was stopped; written with `StoreWord` and read without the lock; threads that sleep sleep here |
//! | [`COUNT`] | the handles, and the children |
//! | [`UNTIL`] | when it ends by itself, on the monotonic clock: never changed, and only read by the library |
//! | [`PARENT`], [`LINK`] | the parent or 0, and the neighbours in its list |
//! | [`CHILDREN`], [`WAITERS`] | two lists; an entry is the address of two words, the next entry and the one before |
//! | [`PIPE`] | the ends of a pipe, 32 bits each, once somebody waited for a descriptor. Its other end is closed when the token stops, so from then on the first one is ready |
//! | [`NEXT`] | the number that `task.ticket` gives next |
//!
//! **Waiting for a channel or a token.** A thread sleeps at an event of the channel as `chan.recv` does, and
//! before that puts the event into the list of the token. Who stops the token writes the flag, and then makes every
//! event in the list happen. The thread looks at the flag with the channel's lock held, after it counted itself
//! among those who wait. So either it sees the flag, or the event happens after it read the number of the event, and
//! `Wait` returns: nothing is lost.
//!
//! One value wakes one thread, so a thread that was woken must not leave a value behind that is there: another one
//! would sleep on beside it. That is why it looks at the channel once more before it gives up, whatever the
//! token says.
//!
//! **Locks** are taken in one order: a token's before those of its children and before those of channels. Nobody
//! who holds the lock of a channel takes one of a token, and nobody who holds that of a child takes its parent's. The
//! end of a channel in the list is borrowed by the thread that waits, so its block is there as long as the entry is.
//!
//! **The end of a token.** With the count at 0 there is no handle and no child, but the parent may just be stopping
//! it. So it is taken out of the parent's list first, under the parent's lock, and freed then.

use super::chan::{at, change, field, lock, unlock, CAP, LEN, READY, REFUSES, ROOM, SENDERS, WAITING};
use super::*;
use vow_ir::{SysOp, POLL_BYTES};

const FLAG: i64 = 8;
const COUNT: i64 = 16;
const UNTIL: i64 = 24;
const PARENT: i64 = 32;
const LINK: i64 = 40;
const CHILDREN: i64 = 56;
const WAITERS: i64 = 64;
const PIPE: i64 = 72;
const NEXT: i64 = 80;
const TOKEN_BYTES: i64 = 88;

/// An entry in the list of those who wait: after the links the channel and the offset of the event.
const CHANNEL: i64 = 16;
const EVENT: i64 = 24;
const ENTRY_BYTES: i64 = 32;

/// `POLLIN` and `POLLOUT`, `O_CLOEXEC`, `O_NONBLOCK`. The last says that no other program gets the pipe: Windows then makes one that a thread can
/// wait for together with a socket.
const IN: i64 = 1;
const OUT: i64 = 4;
const CLOEXEC: i64 = 0o2_000_000;
const NONBLOCK: i64 = 0o4_000;
/// `-EINTR`: a signal came, and nothing else happened.
const INTERRUPTED: i64 = -4;
/// The longest that `poll` waits at a time, in milliseconds.
const LONGEST: i64 = 1 << 30;

/// The size of the block for so many bytes.
const fn block_bytes(n: i64) -> i64 {
    (n + 23) & -16
}

/// `then` with what is left of `ns` after `rest`, which says how many of them are over, in the local `left`. A negative `ns` is for ever.
fn after_rest(fb: &mut Fb, rest: Expr, ns: Expr, left: LocalId, then: Expr) -> Expr {
    let val = fb.let_(Ty::I64, rest, |fb, over| {
        let some = max(fb, int(0), sub(ns.clone(), over));
        if_(lt(ns.clone(), int(0)), ns, some, Ty::I64)
    });
    Expr::Let { local: left, val: Box::new(val), body: Box::new(then) }
}

fn flag(s: &Expr) -> Expr {
    prim(PrimOp::LoadWord, vec![at(s, FLAG)])
}

fn low(x: Expr) -> Expr {
    prim(PrimOp::And, vec![x, int(0xFFFF_FFFF)])
}

fn high(x: Expr) -> Expr {
    prim(PrimOp::ShrU, vec![x, int(32)])
}

fn sys(op: SysOp, args: Vec<Expr>) -> Expr {
    prim(PrimOp::Sys(op), args)
}

fn ctor(ty: TypeId, ctor: u32, args: Vec<Expr>) -> Expr {
    Expr::Ctor { ty, ctor, args }
}

impl FnTable {
    /// `Task.link(head, entry)`: puts the entry at the front of a list.
    fn task_link(&mut self) -> FuncId {
        self.memo("Task.link", |_, _| {
            let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (head, e) = (fb.p(0), fb.p(1));
            let body = fb.let_(Ty::I64, load(head.clone()), |fb, next| {
                let back = ne0(next.clone(), store(at(&next, 8), e.clone()), Expr::Unit, Ty::Unit);
                fb.seqs(vec![store(e.clone(), next), store(at(&e, 8), int(0)), back], store(head, e))
            });
            fb.finish("Task.link", Ty::Unit, body)
        })
    }

    /// `Task.unlink(head, entry)`
    fn task_unlink(&mut self) -> FuncId {
        self.memo("Task.unlink", |_, _| {
            let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (head, e) = (fb.p(0), fb.p(1));
            let body = fb.let_(Ty::I64, load(e.clone()), |fb, next| {
                fb.let_(Ty::I64, load(at(&e, 8)), |fb, before| {
                    let here = ne0(before.clone(), store(before.clone(), next.clone()), store(head, next.clone()), Ty::Unit);
                    fb.seq(here, ne0(next.clone(), store(at(&next, 8), before), Expr::Unit, Ty::Unit))
                })
            });
            fb.finish("Task.unlink", Ty::Unit, body)
        })
    }

    /// `task.make(until)`
    pub(crate) fn task_make(&mut self) -> FuncId {
        self.memo("Task.make", |t, _| {
            let block = t.alloc_known(block_bytes(TOKEN_BYTES));
            let mut fb = Fb::new(&[Ty::I64]);
            let until = fb.p(0);
            let body = fb.let_(Ty::I64, block, |fb, s| {
                let mut steps: Vec<Expr> = (0..TOKEN_BYTES / 8).map(|i| store(at(&s, 8 * i), int(0))).collect();
                steps[(COUNT / 8) as usize] = store(at(&s, COUNT), int(1));
                steps[(UNTIL / 8) as usize] = store(at(&s, UNTIL), until);
                fb.seqs(steps, s)
            });
            fb.finish("Task.make", Ty::I64, body)
        })
    }

    /// `task.sprout(parent, until)`: a child, which ends no later than its parent. One of a token that was stopped
    /// is stopped from the start, and has no parent.
    pub(crate) fn task_sprout(&mut self) -> FuncId {
        let (make, link) = (self.task_make(), self.task_link());
        self.memo("Task.sprout", |_, _| {
            let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (p, until) = (fb.p(0), fb.p(1));
            let first = if_(lt(field(&p, UNTIL), until.clone()), field(&p, UNTIL), until, Ty::I64);
            let body = fb.let_(Ty::I64, call(make, vec![first]), |fb, s| {
                let over = prim(PrimOp::StoreWord, vec![at(&s, FLAG), int(1)]);
                let steps = vec![change(&p, COUNT, 1), store(at(&s, PARENT), p.clone())];
                let under = fb.seqs(steps, call(link, vec![at(&p, CHILDREN), at(&s, LINK)]));
                let join = ne0(flag(&p), over, under, Ty::Unit);
                fb.seqs(vec![lock(&p), join, unlock(&p)], s)
            });
            fb.finish("Task.sprout", Ty::I64, body)
        })
    }

    /// `task.share(s)`: one more handle.
    pub(crate) fn task_share(&mut self) -> FuncId {
        self.memo("Task.share", |_, _| {
            let mut fb = Fb::new(&[Ty::I64]);
            let s = fb.p(0);
            let body = fb.seqs(vec![lock(&s), change(&s, COUNT, 1), unlock(&s)], s);
            fb.finish("Task.share", Ty::I64, body)
        })
    }

    /// `task.ticket(s)`: 0, 1, 2 and so on, each once.
    pub(crate) fn task_ticket(&mut self) -> FuncId {
        self.memo("Task.ticket", |_, _| {
            let mut fb = Fb::new(&[Ty::I64]);
            let s = fb.p(0);
            let body = fb.let_(Ty::I64, field(&s, NEXT), |fb, n| fb.seqs(vec![change(&s, NEXT, 1), unlock(&s)], n));
            let body = fb.seq(lock(&s), body);
            fb.finish("Task.ticket", Ty::I64, body)
        })
    }

    /// `task.drop(s)`
    pub(crate) fn task_drop(&mut self) -> FuncId {
        let (free, unlink) = (self.free(), self.task_unlink());
        self.memo("Task.drop", |_, me| {
            let mut fb = Fb::new(&[Ty::I64]);
            let s = fb.p(0);
            // Who stopped it has closed the end to write to.
            let writer = ne0(flag(&s), int(0), sys(SysOp::Close, vec![high(field(&s, PIPE))]), Ty::I64);
            let reader = sys(SysOp::Close, vec![low(field(&s, PIPE))]);
            let writer = fb.let_(Ty::I64, writer, |_, _| Expr::Unit);
            let reader = fb.let_(Ty::I64, reader, |_, _| Expr::Unit);
            let pipe = fb.seq(writer, reader);
            let pipe = ne0(field(&s, PIPE), pipe, Expr::Unit, Ty::Unit);
            let last = fb.let_(Ty::I64, field(&s, PARENT), |fb, p| {
                let out = fb.seqs(vec![lock(&p), call(unlink, vec![at(&p, CHILDREN), at(&s, LINK)])], unlock(&p));
                let out = ne0(p.clone(), out, Expr::Unit, Ty::Unit);
                let parent = ne0(p.clone(), call(me, vec![p]), Expr::Unit, Ty::Unit);
                fb.seqs(vec![out, pipe, call(free, vec![s.clone()])], parent)
            });
            let count = fb.let_(Ty::I64, sub(field(&s, COUNT), int(1)), |fb, n| {
                let steps = vec![store(at(&s, COUNT), n.clone()), unlock(&s)];
                fb.seqs(steps, ne0(n, Expr::Unit, last, Ty::Unit))
            });
            let body = fb.seq(lock(&s), count);
            fb.finish("Task.drop", Ty::Unit, body)
        })
    }

    /// `task.stop(s)`
    pub(crate) fn task_stop(&mut self) -> FuncId {
        let happens = self.chan_happens();
        let waiters = self.memo("Task.wake", |_, me| {
            let mut fb = Fb::new(&[Ty::I64]);
            let e = fb.p(0);
            let some = fb.let_(Ty::I64, field(&e, CHANNEL), |fb, c| {
                let steps = vec![lock(&c), call(happens, vec![c, field(&e, EVENT), int(i64::MAX)])];
                fb.seqs(steps, call(me, vec![load(e.clone())]))
            });
            let body = ne0(e, some, Expr::Unit, Ty::Unit);
            fb.finish("Task.wake", Ty::Unit, body)
        });
        self.memo("Task.stop", |t, stop| {
            let children = t.memo("Task.stop_all", |_, me| {
                let mut fb = Fb::new(&[Ty::I64]);
                let e = fb.p(0);
                let one = call(stop, vec![sub(e.clone(), int(LINK))]);
                let some = fb.seq(one, call(me, vec![load(e.clone())]));
                let body = ne0(e, some, Expr::Unit, Ty::Unit);
                fb.finish("Task.stop_all", Ty::Unit, body)
            });
            let mut fb = Fb::new(&[Ty::I64]);
            let s = fb.p(0);
            let close = fb.let_(Ty::I64, sys(SysOp::Close, vec![high(field(&s, PIPE))]), |_, _| Expr::Unit);
            let steps = vec![
                prim(PrimOp::StoreWord, vec![at(&s, FLAG), int(1)]),
                prim(PrimOp::Wake, vec![at(&s, FLAG), int(i64::MAX)]),
                call(waiters, vec![field(&s, WAITERS)]),
                ne0(field(&s, PIPE), close, Expr::Unit, Ty::Unit),
            ];
            let first = fb.seqs(steps, call(children, vec![field(&s, CHILDREN)]));
            let body = ne0(flag(&s), Expr::Unit, first, Ty::Unit);
            let body = fb.seqs(vec![lock(&s), body], unlock(&s));
            fb.finish("Task.stop", Ty::Unit, body)
        })
    }

    /// `Task.enter(s, c, event) -> entry`: from now on a stop of `s` makes the event of the channel happen. 0 if
    /// it was stopped already.
    fn task_enter(&mut self) -> FuncId {
        let (block, link) = (self.alloc_known(block_bytes(ENTRY_BYTES)), self.task_link());
        self.memo("Task.enter", |_, _| {
            let mut fb = Fb::new(&[Ty::I64, Ty::I64, Ty::I64]);
            let (s, c, event) = (fb.p(0), fb.p(1), fb.p(2));
            let make = fb.let_(Ty::I64, block, |fb, e| {
                let steps = vec![store(at(&e, CHANNEL), c), store(at(&e, EVENT), event), call(link, vec![at(&s, WAITERS), e.clone()])];
                fb.seqs(steps, e)
            });
            let entry = ne0(flag(&s), int(0), make, Ty::I64);
            let entry = fb.let_(Ty::I64, entry, |fb, e| fb.seq(unlock(&s), e));
            let body = fb.seq(lock(&s), entry);
            fb.finish("Task.enter", Ty::I64, body)
        })
    }

    /// `Task.leave(s, entry)`
    fn task_leave(&mut self) -> FuncId {
        let (free, unlink) = (self.free(), self.task_unlink());
        self.memo("Task.leave", |_, _| {
            let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (s, e) = (fb.p(0), fb.p(1));
            let steps = vec![lock(&s), call(unlink, vec![at(&s, WAITERS), e.clone()]), unlock(&s)];
            let body = fb.seqs(steps, call(free, vec![e]));
            fb.finish("Task.leave", Ty::Unit, body)
        })
    }

    /// `Task.await(s, c, event, ns)`, with the lock of `c` held: waits for the event, for the stop of `s`, or for
    /// `ns` nanoseconds if that is not negative, and holds the lock again. It may return at any other time.
    fn task_await(&mut self) -> FuncId {
        self.memo("Task.await", |t, _| {
            let mut fb = Fb::new(&[Ty::I64, Ty::I64, Ty::I64, Ty::I64]);
            let (s, c, event, ns) = (fb.p(0), fb.p(1), fb.p(2), fb.p(3));
            let sleep = fb.let_(Ty::I64, add(c.clone(), event), |fb, e| {
                fb.let_(Ty::I64, load(e.clone()), |fb, seen| {
                    let left = fb.fresh(Ty::I64);
                    let wait = prim(PrimOp::Wait, vec![e.clone(), seen.clone(), loc(left)]);
                    let rest = t.rest_word(e.clone(), seen, ns.clone());
                    let wait = after_rest(fb, rest, ns, left, wait);
                    let steps = vec![change(&e, WAITING, 1), unlock(&c), wait, lock(&c)];
                    fb.seqs(steps, change(&e, WAITING, -1))
                })
            });
            let body = ne0(flag(&s), Expr::Unit, sleep, Ty::Unit);
            fb.finish("Task.await", Ty::Unit, body)
        })
    }

    /// `task.recv_once(c, s, ns)`, of the type `got`: `stopped`, which says only that nothing came, `closed`, `got`.
    pub(crate) fn task_recv(&mut self, types: &Types, elem: Ty, erased: bool, got: TypeId) -> FuncId {
        let name = format!("Task.recv({})", got.0);
        let (happens, take) = (self.chan_happens(), self.chan_take(types, elem));
        let (enter, leave, wait) = (self.task_enter(), self.task_leave(), self.task_await());
        let ty = Ty::Data(got);
        // What there is now. The lock is held, and given back.
        let now = self.memo(&format!("{name}.now"), |_, _| {
            let mut fb = Fb::new(&[Ty::I64]);
            let c = fb.p(0);
            let some = fb.let_(elem, call(take, vec![c.clone()]), |fb, x| {
                let value = if erased { vec![] } else { vec![x] };
                fb.seq(call(happens, vec![c.clone(), int(ROOM), int(1)]), ctor(got, 2, value))
            });
            let none = if_(eq(field(&c, SENDERS), int(0)), int(1), int(0), Ty::I64);
            let none = fb.let_(Ty::I64, none, |fb, over| fb.seq(unlock(&c), ne0(over, ctor(got, 1, vec![]), ctor(got, 0, vec![]), ty)));
            let body = ne0(field(&c, LEN), some, none, ty);
            fb.finish(&format!("{name}.now"), ty, body)
        });
        self.memo(&name.clone(), |_, _| {
            let mut fb = Fb::new(&[Ty::I64, Ty::I64, Ty::I64]);
            let (c, s, ns) = (fb.p(0), fb.p(1), fb.p(2));
            let empty = |yes: Expr, no: Expr, ty: Ty| ne0(field(&c, LEN), no.clone(), ne0(field(&c, SENDERS), yes, no, ty), ty);
            let slow = fb.let_(Ty::I64, call(enter, vec![s.clone(), c.clone(), int(READY)]), |fb, e| {
                let again = empty(call(wait, vec![s.clone(), c.clone(), int(READY), ns.clone()]), Expr::Unit, Ty::Unit);
                let look = fb.let_(ty, call(now, vec![c.clone()]), |fb, r| fb.seq(call(leave, vec![s, e.clone()]), r));
                let some = fb.seqs(vec![lock(&c), again], look);
                ne0(e, some, ctor(got, 0, vec![]), ty)
            });
            let slow = fb.seq(unlock(&c), slow);
            let at_once = call(now, vec![c.clone()]);
            let body = empty(ne0(ns, slow, at_once.clone(), ty), at_once, ty);
            let body = fb.seq(lock(&c), body);
            fb.finish(&name, ty, body)
        })
    }

    /// `task.send_once(c, s, x, ns)`, of the type `sent`: `sent`, `stopped`, which says only that there was no room, `refused`.
    pub(crate) fn task_send(&mut self, types: &Types, elem: Ty, erased: bool, sent: TypeId) -> FuncId {
        let name = format!("Task.send({})", sent.0);
        let happens = self.chan_happens();
        let (enter, leave, wait) = (self.task_enter(), self.task_leave(), self.task_await());
        let ty = Ty::Data(sent);
        let back = |x: Expr| if erased { vec![] } else { vec![x] };
        let now = self.memo(&format!("{name}.now"), |t, _| {
            let mut fb = Fb::new(&[Ty::I64, elem]);
            let (c, x) = (fb.p(0), fb.p(1));
            let some = t.chan_put(types, elem, &mut fb, &c, &x, happens, ctor(sent, 0, vec![]));
            let full = fb.seq(unlock(&c), ctor(sent, 1, back(x.clone())));
            let refused = fb.seq(unlock(&c), ctor(sent, 2, back(x)));
            let body = ne0(field(&c, REFUSES), refused, if_(lt(field(&c, LEN), field(&c, CAP)), some, full, ty), ty);
            fb.finish(&format!("{name}.now"), ty, body)
        });
        self.memo(&name.clone(), |_, _| {
            let mut fb = Fb::new(&[Ty::I64, Ty::I64, elem, Ty::I64]);
            let (c, s, x, ns) = (fb.p(0), fb.p(1), fb.p(2), fb.p(3));
            let full =
                |yes: Expr, no: Expr, ty: Ty| ne0(field(&c, REFUSES), no.clone(), if_(lt(field(&c, LEN), field(&c, CAP)), no, yes, ty), ty);
            let slow = fb.let_(Ty::I64, call(enter, vec![s.clone(), c.clone(), int(ROOM)]), |fb, e| {
                let again = full(call(wait, vec![s.clone(), c.clone(), int(ROOM), ns.clone()]), Expr::Unit, Ty::Unit);
                let look = fb.let_(ty, call(now, vec![c.clone(), x.clone()]), |fb, r| fb.seq(call(leave, vec![s, e.clone()]), r));
                let some = fb.seqs(vec![lock(&c), again], look);
                ne0(e, some, ctor(sent, 1, back(x.clone())), ty)
            });
            let slow = fb.seq(unlock(&c), slow);
            let at_once = call(now, vec![c.clone(), x]);
            let body = full(ne0(ns, slow, at_once.clone(), ty), at_once, ty);
            let body = fb.seq(lock(&c), body);
            fb.finish(&name, ty, body)
        })
    }

    /// `Task.ready(s, h, writing, ns) -> i64`: waits until reading from the descriptor `h` or writing to it does not
    /// wait, for the stop of `s`, or for `ns` nanoseconds if that is not negative. 1 in the first case, 0 in the
    /// others, or minus the number of an error.
    pub(crate) fn task_ready(&mut self) -> FuncId {
        let (block, free) = (self.alloc_known(block_bytes(POLL_BYTES)), self.free());
        let handle = self.handle();
        // 1 more than the end of the pipe to read from, or minus the number of an error, or 0 when the token is stopped.
        let ear = self.memo("Task.ear", |_, _| {
            let mut fb = Fb::new(&[Ty::I64]);
            let s = fb.p(0);
            let ends = |s: &Expr| add(low(field(s, PIPE)), int(1));
            // None of the numbers 0 to 2, as for everything that is opened.
            let keep = fb.let_(Ty::I64, call(handle, vec![low(field(&s, PIPE))]), |fb, a| {
                fb.let_(Ty::I64, call(handle, vec![high(field(&s, PIPE))]), |fb, b| {
                    let both = prim(PrimOp::Or, vec![a.clone(), prim(PrimOp::Shl, vec![b.clone(), int(32)])]);
                    let good = fb.seq(store(at(&s, PIPE), both), ends(&s));
                    let closed = |fb: &mut Fb, h: &Expr| fb.let_(Ty::I64, sys(SysOp::Close, vec![h.clone()]), |_, _| Expr::Unit);
                    let gone = vec![closed(fb, &a), closed(fb, &b), store(at(&s, PIPE), int(0))];
                    let bad = fb.seqs(gone, if_(lt(a.clone(), b.clone()), a.clone(), b.clone(), Ty::I64));
                    if_(lt(prim(PrimOp::Or, vec![a, b]), int(0)), bad, good, Ty::I64)
                })
            });
            let make = fb.let_(Ty::I64, sys(SysOp::Pipe, vec![at(&s, PIPE), int(CLOEXEC | NONBLOCK)]), |_, r| {
                if_(lt(r.clone(), int(0)), r, keep, Ty::I64)
            });
            let some = ne0(field(&s, PIPE), ends(&s), make, Ty::I64);
            let some = ne0(flag(&s), int(0), some, Ty::I64);
            let some = fb.let_(Ty::I64, some, |fb, r| fb.seq(unlock(&s), r));
            let body = fb.seq(lock(&s), some);
            fb.finish("Task.ear", Ty::I64, body)
        });
        self.memo("Task.ready", |t, _| {
            let mut fb = Fb::new(&[Ty::I64, Ty::I64, Ty::Bool, Ty::I64]);
            let (s, h, writing, ns) = (fb.p(0), fb.p(1), fb.p(2), fb.p(3));
            let asked = |h: Expr, what: Expr| prim(PrimOp::Or, vec![h, prim(PrimOp::Shl, vec![what, int(32)])]);
            let body = fb.let_(Ty::I64, call(ear, vec![s]), |fb, ear| {
                let file = asked(h, if_(writing, int(OUT), int(IN), Ty::I64));
                let stop = asked(sub(ear.clone(), int(1)), int(IN));
                let rest = t.rest(file.clone(), stop.clone(), ns.clone());
                let wait_ns = fb.fresh(Ty::I64);
                let left = loc(wait_ns);
                let wait = fb.let_(Ty::I64, block, |fb, b| {
                    let ask = vec![store(b.clone(), file), store(at(&b, 8), stop)];
                    // Rounded up: at the end of the time it is over.
                    let ms = add(prim(PrimOp::Div, vec![left.clone(), int(1_000_000)]), int(1));
                    let ms = if_(lt(int(LONGEST), ms.clone()), int(LONGEST), ms, Ty::I64);
                    let ms = if_(eq(left.clone(), int(0)), int(0), if_(lt(left.clone(), int(0)), int(-1), ms, Ty::I64), Ty::I64);
                    let poll = fb.let_(Ty::I64, sys(SysOp::Poll, vec![b.clone(), int(2), ms]), |fb, r| {
                        let so = prim(PrimOp::ShrU, vec![load(b.clone()), int(48)]);
                        fb.let_(Ty::I64, so, |fb, so| {
                            let ready = ne0(so, int(1), int(0), Ty::I64);
                            let failed = if_(eq(r.clone(), int(INTERRUPTED)), int(0), r.clone(), Ty::I64);
                            fb.seq(call(free, vec![b]), if_(lt(r, int(0)), failed, ready, Ty::I64))
                        })
                    });
                    fb.seqs(ask, poll)
                });
                let wait = after_rest(fb, rest, ns, wait_ns, wait);
                if_(lt(int(0), ear.clone()), wait, ear, Ty::I64)
            });
            fb.finish("Task.ready", Ty::I64, body)
        })
    }

    /// `Task.threads(captures.., n)`: calls `run(captures.., i)` for the `i` from 0 to `n - 1`, each on a thread of its own, the
    /// first on this one, and waits for all.
    ///
    /// Every new thread has a sender of a channel through which nothing is sent, and gives it back when its call has
    /// returned. When the last one is back everything that the threads did is visible here (the lock of the channel), and
    /// nothing that they borrowed is used any more.
    pub(crate) fn task_threads(&mut self, types: &Types, run: FuncId, captured: &[Ty]) -> FuncId {
        let name = format!("Task.threads.{}", run.0);
        let (new, clone, close) = (self.chan_new(types, Ty::Unit), self.chan_clone(true), self.chan_close());
        let (wait, free) = (self.chan_await(), self.free());
        let k = captured.len() as u32;
        let with = |more: &[Ty]| -> Vec<Ty> { captured.iter().copied().chain(more.iter().copied()).collect() };
        let held = |fb: &Fb, more: Vec<Expr>| -> Vec<Expr> { (0..k).map(|i| fb.p(i)).chain(more).collect() };
        let one = self.memo(&format!("{name}.one"), |_, _| {
            let mut fb = Fb::new(&with(&[Ty::I64, Ty::I64]));
            let (i, c) = (fb.p(k), fb.p(k + 1));
            let args = held(&fb, vec![i]);
            let body = fb.seq(call(run, args), call(close, vec![c]));
            fb.finish(&format!("{name}.one"), Ty::Unit, body)
        });
        let start = self.memo(&format!("{name}.start"), |t, me| {
            let mut fb = Fb::new(&with(&[Ty::I64, Ty::I64, Ty::I64]));
            let (i, n, c) = (fb.p(k), fb.p(k + 1), fb.p(k + 2));
            let args = held(&fb, vec![i.clone(), call(clone, vec![c.clone()])]);
            let next = held(&fb, vec![add(i.clone(), int(1)), n.clone(), c]);
            let first = t.spawn(types, (one, &with(&[Ty::I64, Ty::I64])), args, &mut |ty| fb.fresh(ty));
            let some = fb.seq(first, call(me, next));
            let body = if_(lt(i, n), some, Expr::Unit, Ty::Unit);
            fb.finish(&format!("{name}.start"), Ty::Unit, body)
        });
        let all = self.memo("Task.all_back", |_, me| {
            let mut fb = Fb::new(&[Ty::I64]);
            let c = fb.p(0);
            let more = fb.seq(call(wait, vec![c.clone(), int(READY)]), call(me, vec![c.clone()]));
            let body = ne0(field(&c, SENDERS), more, unlock(&c), Ty::Unit);
            fb.finish("Task.all_back", Ty::Unit, body)
        });
        self.memo(&name.clone(), |_, _| {
            let mut fb = Fb::new(&with(&[Ty::I64]));
            let n = fb.p(k);
            let some = fb.let_(Ty::I64, call(new, vec![int(1)]), |fb, c| {
                let started = held(fb, vec![int(1), n.clone(), c.clone()]);
                let mine = held(fb, vec![int(0)]);
                let steps = vec![call(start, started), call(run, mine), call(close, vec![c.clone()]), lock(&c), call(all, vec![c.clone()])];
                fb.seqs(steps, call(free, vec![c]))
            });
            let body = if_(lt(int(0), n.clone()), some, Expr::Unit, Ty::Unit);
            fb.finish(&name, Ty::Unit, body)
        })
    }

    /// `task.until(s)`
    pub(crate) fn task_until(s: &Expr) -> Expr {
        field(s, UNTIL)
    }

    /// `task.flag(s)`: one atomic load.
    pub(crate) fn task_flag(s: &Expr) -> Expr {
        if_(eq(flag(s), int(0)), Expr::Bool(false), Expr::Bool(true), Ty::Bool)
    }

    /// `task.pause_once(s, ns)`: sleeps until the token is stopped, or for `ns` nanoseconds if that is not negative, or
    /// less.
    pub(crate) fn task_pause(&mut self) -> FuncId {
        self.memo("Task.pause", |t, _| {
            let mut fb = Fb::new(&[Ty::I64, Ty::I64]);
            let (s, ns) = (fb.p(0), fb.p(1));
            let left = fb.fresh(Ty::I64);
            let wait = prim(PrimOp::Wait, vec![at(&s, FLAG), int(0), loc(left)]);
            let rest = t.rest_word(at(&s, FLAG), int(0), ns.clone());
            let body = after_rest(&mut fb, rest, ns, left, wait);
            fb.finish("Task.pause", Ty::Unit, body)
        })
    }
}
