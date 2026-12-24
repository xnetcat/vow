# ARM64, phases 2 and 3: how far it is

This file goes away with the last step. Branch `feat/arm64-2`.

## Done

- Part A, the merge with TLS. The whole suite on macOS 27 (M4) and on Linux in a container: 1383 tests pass
  on each, and `ci/examples.py` has no failure on either. `umulh`, `ror` of the lower half and the rule for
  half registers work as written. The tests of TLS start programs with threads, so they were skipped until part B.

## Next

- Part B: `a64par.rs`, one design for both systems. `x29` holds the address of the thread's block. Linux: `clone`,
  `futex`. macOS: `pthread_create` with a stack of our own, and words to sleep at made from a mutex and
  a condition variable per thread. Then the operations of `a64mac.rs` that share state (made-up files, `accept`).
- Part C: vectors, after `feat/slp` is merged into `main` (it was not when this was written).

## Ruled out

- `os_sync_wait_on_address`: macOS 14.4 or later. `__ulock_wait`: not documented.
  `pthread_cond_timedwait_relative_np`: in the header, but without a manual page.
