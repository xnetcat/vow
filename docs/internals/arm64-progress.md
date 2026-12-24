# ARM64, phases 2 and 3: how far it is

This file goes away with the last step. Branch `feat/arm64-2`.

## Done

- Part A, the merge with TLS. The whole suite on macOS 27 (M4) and on Linux in a container: 1383 tests pass
  on each, and `ci/examples.py` has no failure on either. `umulh`, `ror` of the lower half and the rule for
  half registers work as written. The tests of TLS start programs with threads, so they were skipped until part B.
- Part B, threads: `a64par.rs` for both systems; [`arm64.md`](arm64.md#threads) has the decisions, the table of the shared words and
  how the orders were checked. A million short threads and a million tasks take the same memory as ten thousand, on both.

## Next

- Part C: loops in vectors. `Isa::Neon` in `vector.rs` and `lower.rs`, a file `vector/arm.rs` for the kernels. Then the loops that
  clang leaves scalar and writes out four times (`matmul`, `sieve`), and the choice in the heap of `path`.
- `feat/slp` is not in `main` yet, so changes in `mir.rs`, `mopt.rs` and `ra.rs` stay small.

## Ruled out

- `os_sync_wait_on_address`: macOS 14.4 or later. `__ulock_wait`: not documented.
  `pthread_cond_timedwait_relative_np`: in the header, but without a manual page.
- `ldadd`, `swp` and `cas` on macOS: not faster than `ldxr` and `stxr` on an M4, and slower for a contended lock.
