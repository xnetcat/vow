### The standard library

- `sorted.vec` takes a third to a half of the time for 5 to 80 whole numbers: 12 cycles for each of 20 random numbers (38 before, 47 with `sort_unstable`
  of Rust) and 20 for each of 48 (40 before, 23 with Rust). A program with it is 3 KB smaller. New names: `sorted.few`, `sorted.pair`, `sorted.pair_in`, `sorted.eight`,
  `sorted.eights`, `sorted.across`, `sorted.ones`, `sorted.twos`, `sorted.fours`, `sorted.halving`, `sorted.merges` and `sorted.doubling`.
- The search for two or three words of three bytes or more (`search.words`, and with it a `regex` such as `unlikely|likely|barrier`) takes 0.5 cycles for each byte on an x86-64
  processor without AVX2, where it took 17. With AVX2 it is as fast as before. A program with such a search is 5 to 8 KB larger. New names: `search.Few`, `search.Bytes`, `search.Byte`,
  `search.all_three`, `search.few_at`, `search.few_from`, `search.few_of`, `search.lanes`, `search.place_of_three`, `search.skip_few` and `search.spread`, and the constructor `few`
  of `search.Search`.
- `regex` stays in its loop where a match may begin and comes to nothing, and looks for rare places of a match with vectors where up to 5 of 100 places fit (2 before).
  `[A-Z][a-z]+ [A-Z][a-z]+` takes 1.9 cycles for each byte of C headers (9.6 before, 6.3 with Rust's crate), `[a-z]+[0-9]+ [a-z]+` 10 (15 before, 6.3 with Rust).
  `(?m)^#define\s+\w+` takes 1 % more instructions and no more cycles. New names: `regex.Trace`, `regex.traced` and `regex.halts`.
- `gzip.Level.fast` packs 4 to 9 % smaller, as well as the first level of libdeflate, in 14 to 27 % more instructions. On texts that takes up to 1.2 times
  the cycles, on random bytes 1.5 to 1.7 times and on zeros 1.9 times. `Level.usual` takes 16 to 27 % fewer
  instructions for texts of 1 to 10 KB, which come out 0.1 to 0.9 % larger. A program that packs is 4 to 5 KB larger. New names: `deflate.alike_near`, `deflate.alike_far`, `deflate.enter_one`,
  `deflate.enter` and `deflate.Chosen`.
