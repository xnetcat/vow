//! Running recursive term work on a thread with a large stack. Serialising,
//! deserialising and dropping terms all recurse, and terms may be nested thousands deep.

/// Runs `f` with a big stack: directly on a big-stack thread (see `vow_core::stack`),
/// otherwise on a new one while the caller waits. A panic in `f` is resumed here.
pub(crate) fn on_big_stack<R>(f: impl FnOnce() -> R) -> R {
    // SAFETY: the closures passed here encode, decode and drop terms and declarations
    // (`Rc` data) and touch no thread-local state and no locks.
    unsafe { vow_core::stack::on_big_stack(f) }
}
