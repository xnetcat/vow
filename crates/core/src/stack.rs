//! Running recursive term work on a thread with a large stack.
//!
//! The checker, the evaluator, the printers, the serialiser and lowering all recurse over
//! terms, and the parser may produce terms nested thousands deep. Rather than rewrite
//! every traversal with an explicit stack, each crate's entry points run on a thread
//! whose stack is large enough for the deepest term the kernel accepts.
//!
//! Such a thread is marked with a thread-local flag. Work started on a marked thread runs
//! directly. Any other thread starts a big-stack thread at its first call and hands it this
//! call and all later ones, until it ends itself: starting one for each call took a millisecond,
//! and far more on a loaded machine. This module is the one implementation every crate shares,
//! so that a marked thread is recognised by all of them: a driver wraps its whole run in
//! [`run_program`] once and no crate starts another.

use std::any::Any;
use std::cell::{Cell, RefCell};
use std::panic::{catch_unwind, resume_unwind, AssertUnwindSafe};
use std::sync::mpsc::{channel, Sender};
use std::sync::{Mutex, PoisonError};
use std::thread::Builder;

/// The stack of a big-stack thread. Only the pages actually touched are committed.
pub const STACK_SIZE: usize = 1 << 30;

/// Where address space is limited (`ulimit -v`), a big-stack thread gets half as much, or a
/// quarter, and so on down to this, so that at least as much is left for everything else.
/// Only terms nested thousands deep need more.
const LEAST_STACK_SIZE: usize = 1 << 26;

thread_local! {
    /// Set on threads started by this module.
    static ON_BIG_STACK: Cell<bool> = const { Cell::new(false) };

    /// The big-stack thread that works for this one, once it has been needed. It ends when this
    /// thread does, because then nobody can send it anything any more.
    static WORKER: RefCell<Option<Sender<Job>>> = const { RefCell::new(None) };
}

/// A call to be made on a big-stack thread.
type Job = Box<dyn FnOnce() + Send>;

/// Whether the current thread was started by this module.
pub fn is_big_stack() -> bool {
    ON_BIG_STACK.with(Cell::get)
}

/// Runs `f` with a stack large enough for any declaration the kernel accepts.
///
/// On a thread already started by this module, `f` runs directly. Otherwise `f` runs on
/// a thread with a large stack, and all term work made inside it, in any crate, runs
/// directly on that thread. A panic in `f` propagates to the caller.
pub fn with_big_stack<R: Send>(f: impl FnOnce() -> R + Send) -> R {
    // SAFETY: `f` and `R` are `Send`, so `f` may run on any thread.
    unsafe { on_big_stack(f) }
}

/// Lets values that are not `Send` (terms use `Rc` throughout) cross to the worker.
struct AssertSend<T>(T);

// SAFETY: `spawn_big` hands the wrapped values to exactly one other thread and blocks the
// calling thread until that thread is done with them (it waits for the message that is sent
// after the last use). Sending and receiving order every access, so nothing the closure
// captures is touched by two threads at once. What remains is the caller's obligation, stated
// on `on_big_stack`.
unsafe impl<T> Send for AssertSend<T> {}

impl<T> AssertSend<T> {
    // A method, so the closure below captures the whole wrapper rather than its field.
    fn into_inner(self) -> T {
        self.0
    }
}

/// [`with_big_stack`] for closures that are not `Send`.
///
/// # Safety
///
/// `f` may run on another thread while the calling thread is blocked until it finishes.
/// `f`, the values it captures and its result must therefore not depend on which thread
/// they are used on: no thread-local state, no lock guards, nothing tied to a thread's
/// identity. Data that is not `Send` only because of non-atomic reference counts or
/// interior mutability (`Rc`, `RefCell`: the compiler's terms, declarations and
/// environments) is fine, because the two threads never run at the same time.
pub unsafe fn on_big_stack<R>(f: impl FnOnce() -> R) -> R {
    // WebAssembly has one thread here, whose stack is that of the engine. When it is too small, that
    // ends the instance, and `crates/play` starts a new one.
    if cfg!(target_arch = "wasm32") || is_big_stack() {
        f()
    } else {
        spawn_big(f)
    }
}

/// Runs `f` on the big-stack thread of this thread and returns its result. If there is no room
/// for one, `f` runs on the current thread. A panic in `f` is resumed on the current thread.
fn spawn_big<R>(f: impl FnOnce() -> R) -> R {
    // `Err` when this thread is ending and has no thread-local values left.
    let Ok(Some(worker)) = WORKER.try_with(|w| {
        let mut w = w.borrow_mut();
        if w.is_none() {
            *w = start_worker();
        }
        w.clone()
    }) else {
        return f();
    };
    let mut result: Option<Result<R, Box<dyn Any + Send>>> = None;
    let (done, finished) = channel::<()>();
    let work = AssertSend((f, &mut result));
    let job: Box<dyn FnOnce() + Send + '_> = Box::new(move || {
        let (f, result) = work.into_inner();
        *result = Some(catch_unwind(AssertUnwindSafe(f)));
        // From here on nothing of the caller is touched. It waits without a time limit, so there is
        // a receiver.
        let _ = done.send(());
    });
    // SAFETY: only the lifetime is changed. The job borrows from this call, which does not return
    // before the job is over: `finished.recv()` ends when the job has sent, as the last thing it
    // does, or when `done` is dropped, which is with the job, whether it has run or not. Between
    // here and there nothing can unwind.
    let job = unsafe { std::mem::transmute::<Box<dyn FnOnce() + Send + '_>, Job>(job) };
    let sent = worker.send(job);
    let _ = finished.recv();
    // The thread waits for work as long as there is a sender, and jobs do not unwind.
    assert!(sent.is_ok(), "the big-stack thread is gone");
    match result {
        Some(Ok(r)) => r,
        Some(Err(payload)) => resume_unwind(payload),
        None => unreachable!("the big-stack thread dropped a job"),
    }
}

/// Starts a marked thread that does the jobs it is sent. `None` when not even the least stack can be had.
fn start_worker() -> Option<Sender<Job>> {
    with_room(|thread| {
        let (jobs, work) = channel::<Job>();
        thread.spawn(move || {
            ON_BIG_STACK.with(|b| b.set(true));
            while let Ok(job) = work.recv() {
                job();
            }
        })?;
        Ok(jobs)
    })
}

/// Runs a whole program, for `main`: `f` on a thread with a large stack, which has ended when this returns. A panic in `f`
/// propagates to the caller.
///
/// The thread of [`with_big_stack`] is still there then, about to wait for more work. Windows ends a process by killing its other
/// threads and dropping the thread-local values of the last one after that. When it killed that thread in the lock of its
/// channel, dropping [`WORKER`] waited for the lock for ever, and the program never ended.
pub fn run_program<R: Send>(f: impl FnOnce() -> R + Send) -> R {
    if cfg!(target_arch = "wasm32") || is_big_stack() {
        return f();
    }
    // A thread that could not be started must not take `f` with it.
    let program = Mutex::new(Some(f));
    let run = || {
        let f = program.lock().unwrap_or_else(PoisonError::into_inner).take();
        f.expect("only one thread runs the program")()
    };
    std::thread::scope(|scope| {
        let started = with_room(|thread| {
            thread.spawn_scoped(scope, || {
                ON_BIG_STACK.with(|b| b.set(true));
                run()
            })
        });
        match started {
            Some(thread) => thread.join().unwrap_or_else(|payload| resume_unwind(payload)),
            None => run(),
        }
    })
}

/// Has `start` start a thread for [`marked`] with a stack of [`STACK_SIZE`] and no smaller one, so that what is nested too deep for the
/// others is so for this one, too. `false` if the system has no room for it.
pub(crate) fn start_full<T>(start: impl FnOnce(Builder) -> std::io::Result<T>) -> bool {
    let Some(rest) = room_for(STACK_SIZE) else { return false };
    let started = start(Builder::new().stack_size(STACK_SIZE));
    drop(rest);
    started.is_ok()
}

/// Runs `f` on a thread of [`start_full`].
pub(crate) fn marked(f: impl FnOnce()) {
    ON_BIG_STACK.with(|b| b.set(true));
    f();
}

/// Has `start` start a thread with a `STACK_SIZE` stack, or the largest there is room for. `None` when not even the least can be
/// had.
fn with_room<T>(start: impl Fn(Builder) -> std::io::Result<T>) -> Option<T> {
    let sizes = std::iter::successors(Some(STACK_SIZE), |n| Some(n / 2)).take_while(|n| *n >= LEAST_STACK_SIZE);
    for size in sizes {
        let Some(rest) = room_for(size) else { continue };
        let started = start(Builder::new().stack_size(size));
        drop(rest);
        if let Ok(started) = started {
            return Some(started);
        }
    }
    None
}

/// `size` bytes that are reserved and never touched, to see that a stack leaves as much again. Nothing on Windows, which has no limit
/// for addresses: there it would be memory that nobody else can have meanwhile, and a stack only gets what it touches.
fn room_for(size: usize) -> Option<Vec<u8>> {
    let mut rest = Vec::<u8>::new();
    if !cfg!(windows) && rest.try_reserve_exact(size).is_err() {
        return None;
    }
    std::hint::black_box(&rest); // or the optimiser takes it out
    Some(rest)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicBool, Ordering};

    #[test]
    fn nested_calls_stay_on_the_first_big_thread() {
        assert!(!is_big_stack());
        let (outer, inner) = with_big_stack(|| {
            let outer = std::thread::current().id();
            let rc = std::rc::Rc::new(5);
            // SAFETY: an `Rc` is the documented permitted case.
            let inner = unsafe { on_big_stack(|| (std::thread::current().id(), *rc)) };
            assert!(is_big_stack());
            (outer, inner.0)
        });
        assert_eq!(outer, inner);
        assert_ne!(outer, std::thread::current().id());
    }

    #[test]
    fn a_panic_reaches_the_caller() {
        let r = std::panic::catch_unwind(|| with_big_stack(|| panic!("boom")));
        assert_eq!(r.expect_err("a panic").downcast_ref::<&str>(), Some(&"boom"));
        // And the thread goes on working.
        assert_eq!(with_big_stack(|| 7), 7);
    }

    /// Also its thread-local values are gone, so nothing of it is left that the end of the process could cut off.
    #[test]
    fn the_thread_of_a_program_has_ended_when_the_program_has() {
        static ENDED: AtomicBool = AtomicBool::new(false);
        struct Slow;
        impl Drop for Slow {
            fn drop(&mut self) {
                std::thread::sleep(std::time::Duration::from_millis(100));
                ENDED.store(true, Ordering::SeqCst);
            }
        }
        thread_local!(static VALUE: Slow = const { Slow });
        let here = std::thread::current().id();
        let (there, nested) = run_program(|| {
            VALUE.with(|_| ());
            (std::thread::current().id(), with_big_stack(|| std::thread::current().id()))
        });
        assert!(ENDED.load(Ordering::SeqCst), "it still runs");
        assert_ne!(there, here);
        assert_eq!(there, nested, "no second thread is started inside");
        let r = std::panic::catch_unwind(|| run_program(|| panic!("boom")));
        assert_eq!(r.expect_err("a panic").downcast_ref::<&str>(), Some(&"boom"));
    }

    #[test]
    fn one_thread_does_all_calls_of_another() {
        let ids: Vec<_> = (0..100).map(|_| with_big_stack(|| std::thread::current().id())).collect();
        assert!(ids.iter().all(|id| *id == ids[0]));
        let other = std::thread::spawn(|| with_big_stack(|| std::thread::current().id())).join().expect("no panic");
        assert_ne!(other, ids[0]);
    }

    /// Values that are borrowed and not `Send`, changed and dropped on the other side, from many
    /// threads at once.
    #[test]
    fn what_a_call_borrows_comes_back() {
        std::thread::scope(|s| {
            for t in 0..8u64 {
                s.spawn(move || {
                    let shared = std::rc::Rc::new(std::cell::RefCell::new(Vec::new()));
                    for i in 0..500 {
                        let owned = shared.clone();
                        // SAFETY: an `Rc` is the documented permitted case.
                        let n = unsafe {
                            on_big_stack(move || {
                                owned.borrow_mut().push(t * i);
                                owned.borrow().len()
                            })
                        };
                        assert_eq!((n as u64, std::rc::Rc::strong_count(&shared)), (i + 1, 1));
                    }
                    assert_eq!(shared.borrow().iter().sum::<u64>(), t * (499 * 500 / 2));
                });
            }
        });
    }

    #[test]
    fn a_thread_that_ends_can_still_call() {
        struct Last;
        impl Drop for Last {
            fn drop(&mut self) {
                assert_eq!(with_big_stack(|| 3), 3);
            }
        }
        thread_local!(static LAST: Last = const { Last });
        std::thread::spawn(|| {
            LAST.with(|_| ());
            with_big_stack(|| ());
        })
        .join()
        .expect("no panic");
    }

    #[test]
    fn deep_recursion_fits() {
        fn depth(n: u64) -> u64 {
            if n == 0 {
                0
            } else {
                1 + std::hint::black_box(depth(n - 1))
            }
        }
        assert_eq!(with_big_stack(|| depth(1_000_000)), 1_000_000);
    }
}
