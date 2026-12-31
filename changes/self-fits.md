### The language and its checkers

- `apps/vcheck`, the checker in Vow, judges more: that a sum, difference or product fits into an `i64`, goals whose types have to be computed first, numbers that are an `if`, `i64.and`, shifts, `i64.div` and `i64.rem` by a constant,
  and `fn`s with `decreases`. Of the declarations of `examples/` it proves 16,059 outright; there were 15,159. For 306 the reason not to judge them is `auto`, before 2,167, and for none it is `decreases`, before 3,111. Most of the latter wait for linear values now.
- The first line of the file that `vow core` writes is now `vow-core 3`. The calls of a function with a measure are written with the two reasons why the measure falls ([the format](../docs/internals/self.md#the-format)).
