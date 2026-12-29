### The standard library

- `sorted.vec` takes a third to a half of the time for 5 to 80 whole numbers: 12 cycles for each of 20 random numbers (38 before, 47 with `sort_unstable`
  of Rust) and 20 for each of 48 (40 before, 23 with Rust). A program with it is 3 KB smaller. New names: `sorted.few`, `sorted.pair`, `sorted.pair_in`, `sorted.eight`,
  `sorted.eights`, `sorted.across`, `sorted.ones`, `sorted.twos`, `sorted.fours`, `sorted.halving`, `sorted.merges` and `sorted.doubling`.
