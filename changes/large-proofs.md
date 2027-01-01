### The language and its checkers

- `vow check` of large proofs takes less time and memory. `apps/vcheck/read.vow`, 2,081 declarations with those of the library: 31 s of processor time and 0.7 GB with both checkers, where it took 83 s and 2.9 GB. What is accepted and refused is the same.
  A table of `std/laws` takes 12 to 16 % less time and a third less memory.
  `docs/internals/checking.md` says where the time and the memory went.
