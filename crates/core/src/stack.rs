//! Running recursive term work on a thread with a large stack.
//!
//! The checker, the evaluator, the printers, the serialiser and lowering all recurse over
//! terms, and the parser may produce terms nested thousands deep. Rather than rewrite
//! every traversal with an explicit stack, each crate's entry points run on a thread
//! whose stack is large enough for the deepest term the kernel accepts.
//!
//! Such a thread is marked with a thread-local flag. Work started on a marked thread runs
//! directly; otherwise a big-stack thread is spawned for that one call, which costs about
//! a millisecond and far more on a loaded machine. This module is the one implementation
//! every crate shares, so that a marked thread is recognised by all of them: a driver
//! wraps its whole run in [`with_big_stack`] once and no crate spawns again.

use std::cell::{Cell, RefCell};

/// The stack of a big-stack thread. Only the pages actually touched are committed.
pub const STACK_SIZE: usize = 1 << 30;

/// Where address space is limited (`ulimit -v`), a big-stack thread gets half as much, or a
/// quarter, and so on down to this, so that at least as much is left for everything else.
/// Only terms nested thousands deep need more.
const LEAST_STACK_SIZE: usize = 1 << 26;

thread_local! {
    /// Set on threads started by this module.
    static ON_BIG_STACK: Cell<bool> = const { Cell::new(false) };
}

/// Whether the current thread was started by this module.
pub fn is_big_stack() -> bool {
    ON_BIG_STACK.with(Cell::get)
}

/// Runs `f` with a stack large enough for any declaration the kernel accepts.
///
/// On a thread already started by this module, `f` runs directly. Otherwise `f` runs on
/// a new thread with a large stack, and all term work made inside it, in any crate, runs
/// directly on that thread. A panic in `f` propagates to the caller.
pub fn with_big_stack<R: Send>(f: impl FnOnce() -> R + Send) -> R {
    // SAFETY: `f` and `R` are `Send`, so `f` may run on any thread.
    unsafe { on_big_stack(f) }
}

/// Lets values that are not `Send` (terms use `Rc` throughout) cross to the worker.
struct AssertSend<T>(T);

// SAFETY: `spawn_big` hands the wrapped references to exactly one other thread and blocks
// the calling thread until that thread has finished (the scope joins it). Spawning and
// joining order every access, so nothing the closure captures is touched by two threads
// at once. What remains is the caller's obligation, stated on `on_big_stack`.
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
    if is_big_stack() {
        f()
    } else {
        spawn_big(f)
    }
}

/// Runs `f` on a fresh marked thread with a `STACK_SIZE` stack, or the largest there is room
/// for, and returns its result. If not even the least can be had, `f` runs on the current
/// thread. A panic in `f` is resumed on the current thread.
fn spawn_big<R>(f: impl FnOnce() -> R) -> R {
    let slot = RefCell::new(Some(f));
    let out: RefCell<Option<R>> = RefCell::new(None);
    let joined = std::thread::scope(|s| {
        let sizes = std::iter::successors(Some(STACK_SIZE), |n| Some(n / 2)).take_while(|n| *n >= LEAST_STACK_SIZE);
        for size in sizes {
            // Reserved and never touched, to see that the stack leaves as much again.
            let mut rest = Vec::<u8>::new();
            if rest.try_reserve_exact(size).is_err() {
                continue;
            }
            std::hint::black_box(&rest); // or the optimiser takes it out
            let shared = AssertSend((&slot, &out));
            let spawned = std::thread::Builder::new().stack_size(size).spawn_scoped(s, move || {
                let (slot, out) = shared.into_inner();
                ON_BIG_STACK.with(|b| b.set(true));
                let job = slot.borrow_mut().take();
                if let Some(job) = job {
                    let r = job();
                    *out.borrow_mut() = Some(r);
                }
            });
            drop(rest);
            if let Ok(h) = spawned {
                return h.join();
            }
        }
        Ok(())
    });
    if let Err(payload) = joined {
        std::panic::resume_unwind(payload);
    }
    match (out.into_inner(), slot.into_inner()) {
        (Some(r), _) => r,
        (None, Some(job)) => job(),
        // The job was taken but produced nothing: only a panic does that, resumed above.
        (None, None) => unreachable!("big-stack thread finished without a result"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
        assert!(r.is_err());
    }

    #[test]
    fn deep_recursion_fits() {
        fn depth(n: u64) -> u64 {
            if n == 0 { 0 } else { 1 + std::hint::black_box(depth(n - 1)) }
        }
        assert_eq!(with_big_stack(|| depth(1_000_000)), 1_000_000);
    }
}
