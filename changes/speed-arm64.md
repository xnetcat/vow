### Changed

- ARM64: sums of small numbers, counts and products in loops take up to a third fewer instructions: `wc` in `bench/`
  runs 1.7 times as fast, `matmul` tuned 1.2 times.
- Programs with threads no longer wait for each other when they allocate and free blocks of 1 to 256 KB. Each thread keeps
  what it freed, at most 4 MB (or its part of a quarter of the heap), for its next requests. On all targets.
