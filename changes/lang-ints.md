### The language and its checkers

- `a + b`, `a - b`, `a * b` and `-a` no longer wrap around. Where the compiler proves that the result is an `i64`, nothing changes. Where it does not,
  the program tests the result and ends with status 134 and the place: ``main.vow:3:11: the sum does not fit into an `i64` ``. One that never fits is the error
  `E1150`.
- `overflow prove` in `vow.pkg` accepts only results that are proved to fit, `overflow trap` is what holds without the line, and `overflow wrap` is what was
  before. The line holds for the files of its own package. **A program that wants its sums to wrap around needs `+%`, `-%`, `*%` or this line.**
- `a +% b`, `a -% b` and `a *% b` wrap around in every package.
- `i64.add_fits(a, b)`, `i64.sub_fits` and `i64.mul_fits` tell whether the exact result is an `i64`, and `auto` knows what they mean.
  `i64.add_or_stop(a, b)` and so on end the program under every setting.
- In a condition `+`, `-` and `*` still wrap around, and so they do where `T.check`, `from_json`, `gen` or a test with parameters computes it.
  `start + nights <= 365` alone holds for the largest `start`: bound each number first.

### The compiler and the tools

- `vow.js`: a `VowAbort` says which sum of which line did not fit, in its message and as `reason`, and `app.main()` writes it to the standard error.
- `vow lint` has the rule `condition-may-wrap`: a sum in the condition of a type that wraps around for some values, so that the condition holds for them.
- `vow test` says which sum did not fit instead of `out of memory (status 134)`.
- The released compiler stops with an internal error where a computation of its own does not fit, instead of going on with a wrong number.
- `vow test` waits for the last answers of a test that ended its process. On a busy machine it named the wrong case, with "out of memory".

### The standard library

- `option.try_add`, `option.try_sub` and `option.try_mul` give an `Option`, `std.sat_add`, `std.sat_sub` and `std.sat_mul` the nearest number that fits.
- `std/sqlite.vow`: `order by .. limit 9223372036854775807 offset 1` gives the rows and not none, and a very large negative `pragma cache_size` is a
  large cache and not the smallest.
