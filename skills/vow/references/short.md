# What need not be written

- **The first arguments, when the others say them**: types and sizes. `vec.push(v, x)` is `vec.push(Item, v, x)`, because the type of
  `v` says `Item`. Leave out all that follow or none. Where nothing says them they are written: `vec.new(Item)`, or
  `let v: vec.Vec(Item) = vec.new();`. E2070 says which one is missing and shows the call in full.
- **The proofs at the end**: `auto` finds them. A call that gives a proof gives all its arguments. A pattern may leave them out, too.
- **`Array.get`, `vec.at`, `Str.byte`** and the like: `a[i]`, with the same proofs. Writing is `Array.set(a, i, x)`.
- **`Eq(Bool, c, true)`**: where a type stands, the condition `c` means it: `ghost ok: 0 <= i`. In front of the body,
  `where 0 <= i, i < n` are such `ghost` parameters without a name, `where ok: 0 <= i` is one with a name. `where` also stands after
  `loop (..) -> R` and, with one condition, after a constructor's fields. That `c` is false is `!c`.
- **Parameter types of a lambda** that is passed to a function: `vec.fold(v, 0, fn(sum, ref x) => sum + x)`; `ref` stays.
- **Texts**: `$"{name}: {n + 1}\n"` is a new `Str` of the values, which are only lent: `Str`, `i64`, `Bool`, `f64` (with `std/float.vow`) and
  types with `derive (show)`; `{{` is a brace. `print(x)` and `print_line(x)` write any such value and free what they made.

A name used in a type is a parameter itself, also when calls leave it out: `fn first(ghost n: i64, ref a: Array(i64, n)) -> i64`.
