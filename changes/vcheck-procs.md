### The language and its checkers

- The checker in Vow, `apps/vcheck`, judges procs and loops. It is proved to follow written rules for statements, tests, loop variables and their conditions, `continue` and `break`, and what a loop takes from outside. Of the 11,917 procs with a body in `examples/` it proves 6,390.
  2,661 more have types and ownership that follow the rules, and say that they end for a reason that the file does not have: they are `not judged`. `vow check` does not use this checker.
- The checker in Vow takes a data type whose argument is a name with a computed type, such as `Box(T())` after `fn K() -> Type(1) { Type }` and `fn T() -> K() { i64 }`. It was refused.
