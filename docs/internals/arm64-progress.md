# ARM64, phases 2 and 3: how far it is

This file goes away with the last step. Branch `feat/arm64-2`.

## Done

- Part A, the merge with TLS. The whole suite on macOS 27 (M4) and on Linux in a container: 1383 tests pass
  on each, and `ci/examples.py` has no failure on either. `umulh`, `ror` of the lower half and the rule for
  half registers work as written. The tests of TLS start programs with threads, so they were skipped until part B.
- Part B, threads: `a64par.rs` for both systems; [`arm64.md`](arm64.md#threads) has the decisions, the table of the shared words and
  how the orders were checked. A million short threads and a million tasks take the same memory as ten thousand, on both.
- Part C, the code: loops in vectors (`vector/arm.rs`, `a64/neon.rs`), pairs of general registers for products of 64 bits
  (`vector/words.rs`), and one side for branches whose sides are alike (`a64twins.rs`). Against `clang -O3`: 0.74 on average,
  1.24 at most (`sieve`), on an M4.

## Next

- The tests of part C on Linux; the output for x86-64 and WebAssembly has to stay the same as before.
- The documents (`arm64.md`, `vectors.md`, LANGUAGE, README, ROADMAP, CHANGELOG, the agent guide, `bench/`) and `bench/results/arm64.json`.
- The whole suite on both systems. Then this file goes.
- `feat/slp` is not in `main` yet, so changes in `mir.rs`, `mopt.rs` and `ra.rs` stay small.

## Ruled out

- `os_sync_wait_on_address`: macOS 14.4 or later. `__ulock_wait`: not documented.
  `pthread_cond_timedwait_relative_np`: in the header, but without a manual page.
- `ldadd`, `swp` and `cas` on macOS: not faster than `ldxr` and `stxr` on an M4, and slower for a contended lock.
- Small counted loops written out two to four times (`matmul`, `bigint`, `ordmap` tried): 0.67 for `matmul`, which pairs of registers
  do as well, 0.955 for `bigint`, up to 1.05 for the others, for 200 more trusted lines.
- Products of 64 bits made of NEON's of 32: about 1.2 by the count of instructions, and slower on cores that multiply slowly.
