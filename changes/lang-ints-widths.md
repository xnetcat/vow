### The standard library

- `std/u8.vow`, `u16`, `u32`, `i8`, `i16`, `i32` and `usize`: numbers of a fixed width, as refinements of `i64`. A number goes in where its bounds are proved;
  `u8.check(x)` tests, `u8.wrap(x)` keeps the lowest bits, and `u8.sat(x)` takes the nearest one. `u16.swap` and `u32.swap` change the order of the bytes.
- `std/u64.vow`: whole numbers from 0 to 2^64 - 1 with their own comparison, division and decimal text.
- `derive (row)`: a field with a type of `u8` to `usize` is a column `integer`, and a cell outside of its bounds is an error when it is read. `u64` and `i128` are refused.
- `std/i128.vow`: the exact product of two `i64`, its quotients and its text. `i128.mul_div(a, b, d)` is `a * b / d` also where `a * b` is no `i64`.
