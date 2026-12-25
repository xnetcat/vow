### Changed

- ARM64: sums of small numbers, counts and products in loops take up to a third fewer instructions: `wc` in `bench/`
  runs 1.7 times as fast, `matmul` tuned 1.2 times.
- Programs with threads no longer wait for each other when they allocate and free blocks of 1 to 256 KB. Each thread keeps
  what it freed, at most 4 MB (or its part of a quarter of the heap), for its next requests. On all targets.
- ARM64: threads use the atomic instructions of ARMv8.1, on Linux where the processor has them. On an Apple M4, 3 million
  numbers through a channel take 41 ms and not 142, and a `par let` in every call of a recursion costs half as much.
- A thread that waits for a channel looks for a moment before it sleeps, and its sender makes no call of the system for it: on
  Linux a stream of numbers through a channel is about five times as fast. On all targets.

### Fixed

- `vow test` said that a program is stuck when its running thread only slept for a time while calls of a `par let` waited to
  begin.
