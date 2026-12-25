# What need not be written

- **Types and sizes that the other arguments say**: `vec.push(v, x)` is short for `vec.push(Item, v, x)`. E2070 says which one is missing.
- **Proofs**: they are the last parameters, and `auto` finds them. Patterns leave them out, too.
- **`vec.at`, `Array.get`, `Str.byte`** are `v[i]`, `a[i]`, `s[i]`.
- **`Eq(Bool, c, true)`** is written `c` where a type stands. `where 0 <= i, i < n` after a result type, after `loop (..) -> R` or after the fields of a
  constructor demands these facts; `where ok: 0 <= i` gives the fact a name.
- **Types of the parameters of a lambda** in a call: `vec.fold(v, 0, fn(sum, ref x) => sum + x)`. The `ref` stays.

A name that is used in a type is a parameter itself, which calls leave out: `fn first(ghost n: i64, ref a: Array(i64, n)) -> i64 where 0 < n { a[0] }`.
