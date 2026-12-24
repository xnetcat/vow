# ARM64, phase 4: where the work is

For whoever goes on. This file goes away at the end of the phase.

## Done

- The merge: whole suite on macOS (153 targets, 1485 passed) and on Linux (1486 passed, 2 failed: one needs an init in the
  container, one collected endless output in one string). `ci/examples.py`, `ci/arm_orders.py`.
- Threads in WebAssembly trapped in up to 4% of the runs of one test: V8 and the size of a memory (threads.md).
- Pairs and saves on ARM64. Costs in `slp.rs`: a division 4, `Min`/`Max` 2, no early start of divisions.

## Ruled out, with numbers (cycles on an Apple M4)

- `ldp q, q`: in no program of `bench/`; copies 1.69 -> 1.73 per round.
- Pairs of updates in memory (`Slp::updates` off): 2.10 -> 1.98 per round over an array, 3.4 -> 8.7 at one address.
- Constants in memory with their full weight in `ra.rs`: nbody 2% fewer instructions, the same time.
- Loads and stores of pairs that count nothing: the same for all programs but copies, which lose 3 to 46%.

## Next

- All programs of `bench/` against clang with many runs. sieve. Random seeds, planted errors, documents, the suite once more.
