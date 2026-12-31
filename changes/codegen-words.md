### The compiler and the tools

- An `f32` outside of vector loops is computed with instructions for 32 bits on x86-64 and ARM64, without conversions. A sum in which each step waits for the last one takes 29 % of the time it took.
- Whole numbers become text in half the time (`$"{n}"`, `std.push_i64`) and are read in 0.6 of it (`i64.parse`); an `i128` becomes text in half the time.
- `u64.div_wide(high, low, d)` divides 128 bits by 64. On x86-64 that is one instruction, also in `i128.mul_div` and `i128.div_rem`, which take 0.6 of the time.
- A loop that appends to a text or a vector keeps the length in a register, and what makes room stands outside of it. Programs are 8 % smaller on average.
- A loop with `new = min(a, min(b, old) + 1)`, as in the table of an edit distance, takes 0.77 of the time, and one with `max(a, max(b, old) - 3)` 0.58.
- New names in the library, which a program can no longer declare: `std.eight_digits`, `std.push_low`, `text.eight`, `text.few`, `text.eights`, `float.push_words`, `float.window`, `u64.fewer`, `u64.below`, `u64.digit`,
  `u64.quotient`, `u64.div_wide`, `i128.padded`. `std.push_first`, `float.point`, `float.digits`, `i128.low`, `i128.digit`, `i128.below`, `i128.fewer` and `i128.zeros` are gone. `std.push_short` takes at most eight digits.
