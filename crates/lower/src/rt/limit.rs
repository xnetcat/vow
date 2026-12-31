//! What is left of the time limit of a socket after a signal.
//!
//! The system ends an operation with such a limit when a signal comes, and the same operation again would have all of its time again: with a
//! signal in each second it would never be over. So who was interrupted waits here first, by one deadline, until the operation has something to
//! do. Nothing is asked before that, so an operation that no signal ends costs nothing more. The time counts from the first
//! signal, because nobody looked at the clock before the operation. A write that then finds room for a part of what it has waits for
//! more with its own limit once more. And the time counts anew when another thread takes what there was to do, such as
//! the connection that came to a listener: then the operation waits again, and nobody remembers the first signal.

use super::rest::clock;
use super::*;
use vow_ir::{SysOp, IO_WAIT, POLL_BYTES};

/// `-EINTR`, `EINTR` and `EAGAIN`
const INTERRUPTED: i64 = -AGAIN;
const AGAIN: i64 = 4;
const OVER: i64 = 11;
/// The longest that `poll` waits at a time, in milliseconds.
const LONGEST: i64 = 1 << 30;
/// A limit of more seconds, 136 years, is this one, so that it fits in nanoseconds together with the time.
const MOST: i64 = 1 << 32;
/// Of the block: what `poll` is asked, two words that take a time, and the length of an option.
const WORDS: i64 = POLL_BYTES;
const LENGTH: i64 = WORDS + 16;
const BLOCK: i64 = (LENGTH + 8 + 23) & -16;

const FAILED: &str = "Io.failed";

fn sys(op: SysOp, args: Vec<Expr>) -> Expr {
    prim(PrimOp::Sys(op), args)
}

/// The body of `Io.failed` where nothing waits.
fn number_only() -> Func {
    let fb = Fb::new(&[Ty::I64, Ty::I64, Ty::Bool]);
    let body = sub(int(0), fb.p(1));
    fb.finish(FAILED, Ty::I64, body)
}

impl FnTable {
    /// `Io.failed(h, r, writing)`: the number of the error of an operation on `h` that gave `r`, which is negative. After a signal it is `EINTR`
    /// when the operation is to be done again, and `EAGAIN` when its time is over.
    pub(crate) fn failed(&mut self) -> FuncId {
        // In a component there are no signals, and it imports no clock for them.
        if self.host_of_two {
            return self.memo(FAILED, |_, _| number_only());
        }
        let (block, free) = (self.alloc_known(BLOCK), self.free());
        // (block, what is asked, when it is over)
        let until = self.memo("Io.until", |_, me| {
            let mut fb = Fb::new(&[Ty::I64, Ty::I64, Ty::I64]);
            let (b, asked, end) = (fb.p(0), fb.p(1), fb.p(2));
            let now = clock(&mut fb, add(b.clone(), int(WORDS)));
            let body = fb.let_(Ty::I64, now, |fb, now| {
                let left = max(fb, int(0), sub(end.clone(), now));
                fb.let_(Ty::I64, left, |fb, left| {
                    // Rounded up: at the end of the time it is over.
                    let ms = prim(PrimOp::Div, vec![add(left.clone(), int(999_999)), int(1_000_000)]);
                    let ms = if_(lt(int(LONGEST * 1_000_000), left.clone()), int(LONGEST), ms, Ty::I64);
                    let ask = vec![store(b.clone(), asked.clone()), store(add(b.clone(), int(8)), int(0xFFFF_FFFF))];
                    let poll = fb.let_(Ty::I64, sys(SysOp::Poll, vec![b.clone(), int(2), ms]), |_, r| {
                        let not_ready = if_(eq(left, int(0)), int(OVER), call(me, vec![b, asked, end]), Ty::I64);
                        let none = if_(eq(r.clone(), int(0)), Expr::Bool(true), eq(r, int(INTERRUPTED)), Ty::Bool);
                        // After another error the operation itself says what is wrong.
                        if_(none, not_ready, int(AGAIN), Ty::I64)
                    });
                    fb.seqs(ask, poll)
                })
            });
            fb.finish("Io.until", Ty::I64, body)
        });
        let wait = self.memo(IO_WAIT, |_, _| {
            let mut fb = Fb::new(&[Ty::I64, Ty::Bool]);
            let (h, writing) = (fb.p(0), fb.p(1));
            let body = fb.let_(Ty::I64, block, |fb, b| {
                let words = add(b.clone(), int(WORDS));
                // `SO_SNDTIMEO` or `SO_RCVTIMEO`, a `struct timeval`. macOS has 32 bits for the microseconds.
                let option = if_(writing.clone(), int(21), int(20), Ty::I64);
                let ask = sys(SysOp::Getsockopt, vec![h.clone(), int(1), option, words.clone(), add(b.clone(), int(LENGTH))]);
                let so = fb.let_(Ty::I64, ask, |fb, r| {
                    let more = prim(PrimOp::And, vec![load(add(words.clone(), int(8))), int(0xFFFF_FFFF)]);
                    let s = fb.let_(Ty::I64, load(words.clone()), |_, s| if_(lt(int(MOST), s.clone()), int(MOST), s, Ty::I64));
                    let us = add(mul(s, int(1_000_000)), more);
                    let limited = fb.let_(Ty::I64, us, |fb, us| {
                        // `POLLIN` or `POLLOUT`
                        let what = if_(writing, int(4 << 32), int(1 << 32), Ty::I64);
                        let asked = prim(PrimOp::Or, vec![h, what]);
                        let now = clock(fb, words);
                        let end = add(now, mul(us.clone(), int(1000)));
                        let wait = call(until, vec![b.clone(), asked, end]);
                        if_(eq(us, int(0)), int(AGAIN), wait, Ty::I64)
                    });
                    if_(lt(r, int(0)), int(AGAIN), limited, Ty::I64)
                });
                let so = fb.seq(store(add(b.clone(), int(LENGTH)), int(16)), so);
                fb.let_(Ty::I64, so, |fb, r| fb.seq(call(free, vec![b]), r))
            });
            fb.finish(IO_WAIT, Ty::I64, body)
        });
        self.memo(FAILED, |_, _| {
            let fb = Fb::new(&[Ty::I64, Ty::I64, Ty::Bool]);
            let (h, r, writing) = (fb.p(0), fb.p(1), fb.p(2));
            let body = if_(eq(r.clone(), int(INTERRUPTED)), call(wait, vec![h, writing]), sub(int(0), r), Ty::I64);
            fb.finish(FAILED, Ty::I64, body)
        })
    }

    /// In a program without sockets nothing has a time limit, and this gives [`FnTable::failed`] a body that says only the number of the error.
    pub(crate) fn without_limits(&mut self) {
        if let Some(f) = self.memo.get(FAILED).copied() {
            self.define(f, number_only());
        }
    }
}
