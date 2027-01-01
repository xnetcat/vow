### The language and its checkers

- The checker in Vow, `apps/vcheck`, judges procs and loops. It is proved to follow written rules for statements, tests, loop variables and their conditions, `continue` and `break`, what a loop takes from outside, and why a loop or a proc ends: a measure that gets smaller, or a variable that each round takes apart.
  Of the 11,917 procs with a body in `examples/` it proves 11,110. `vow check` does not use this checker.
- It knows texts: what `Str.len` and `Str.byte` of one are, when two are equal, and that nobody has to own one that is lent.
- It has bounds for `x / k`, `x >> k` and `x & y` by `x`, where `x` is not below 0. So it proves that the middle of `lo` and `hi` lies between them, and that `(at + 1) & (n - 1)` is a place in a ring of `n`.
  In `examples/`, 1,770 declarations have an `auto` that it cannot follow, and 2,327 had one before.
- `vow core` writes version 5 of its format, in which each loop says why it ends and each `continue` has the reason why the measure is less. `vcheck` refuses a file of an older version and says that `vow core` has to write it again.
- The checker in Vow takes a data type whose argument is a name with a computed type, such as `Box(T())` after `fn K() -> Type(1) { Type }` and `fn T() -> K() { i64 }`. It was refused.
