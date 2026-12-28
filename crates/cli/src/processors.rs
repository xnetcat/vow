//! How many threads a run of `vow` works with. What it says and writes is the same with any number.

use std::sync::OnceLock;

use vow_backend::Workers;

/// The environment variable that says how many.
pub const THREADS_VAR: &str = "VOW_THREADS";
/// More than these are not used unless somebody asks for them.
const MOST: usize = 8;

static WORKERS: OnceLock<Workers> = OnceLock::new();

/// How many there are to work with: 1 in a process that did not call [`choose`].
pub fn workers() -> Workers {
    WORKERS.get().copied().unwrap_or_default()
}

/// As many threads as [`THREADS_VAR`] says, else as this process may use at once, as far as its affinity and the limits of its group
/// say that, up to 8. For the whole process. The error is about the value of the variable.
pub fn choose() -> Result<(), String> {
    let said = std::env::var_os(THREADS_VAR).filter(|v| !v.is_empty());
    let number = match &said {
        Some(v) => v.to_str().and_then(|v| v.parse().ok()).filter(|n| *n > 0),
        None => Some(usual()),
    };
    let wrong = || format!("{THREADS_VAR} has to be a number of threads, 1 or more: `{}`", said.unwrap_or_default().to_string_lossy());
    let _ = WORKERS.set(Workers(number.ok_or_else(wrong)?));
    Ok(())
}

fn usual() -> usize {
    std::thread::available_parallelism().map_or(1, |n| n.get()).min(MOST)
}

/// For a process that works again and again while somebody does something else: one processor is left to them. `None` when the
/// user has said how many threads there are.
pub fn all_but_one() -> Option<usize> {
    let said = std::env::var_os(THREADS_VAR).is_some_and(|v| !v.is_empty());
    let may = std::thread::available_parallelism().map_or(1, |n| n.get());
    (!said).then(|| (may.saturating_sub(1)).clamp(1, MOST))
}
