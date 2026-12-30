# Types and operators

Arithmetic is on `i64`: a result of `+` `-` `*` that does not fit **stops the program**; `+%` `-%` `*%` wrap, and so does `+` in a condition. `u8` to `i32` and `usize` are ranges of it (`std/u8.vow`: `u8.check`, `u8.wrap`); `u64` and `i128` have the operators too, and stop. The others are `f64`, `Bool`, `Unit`, `Str` (owned bytes), `Array(T, n)`, `Bytes(n)`,
your own types, `vec.Vec(T)` and the other containers.

Operators from the loosest: `||`, `&&`, comparisons (`a < b < c` is an error), `+ -`, `*`, `!a -a`. For `f64` they are `+. -. *. /. <. <=. ==.` and so on.

- For your own types: `instance std.Ord(D) by derive` gives `<=`, `sort.vec(v)`, `ordmap.new(D, i64)` and `heap.new(D)`, `instance std.Add(D) { fn add(a, b) { .. } }` gives `+` (also `std.Equal`, `std.Sub`, `std.Mul`, `std.Show`); `fn f(..) where T: std.Ord` compares a `T` ([Interfaces and instances](https://xnetcat.github.io/vow/docs/types.md#interfaces-and-instances)).
- Numbers: `std.min(a, b)`, `std.max(a, b)`, `std.abs(n)`. Bits: `i64.and(a, b)`, `i64.or`, `i64.xor`, `i64.shl`, `i64.shr_u`, `i64.shr_s`. `vow guide i64` has them all.
- `'a'` is the number 97, so `s[i] == 'a'` compares a byte. `n in 1..=12` and `c in 'a'..='z'` test a range, `c in "+-*/"` one of several bytes.
- Floats: `1.0`, `2.5e-3`; `f64.from_i64(n)`, `f64.to_i64(x)`, `f64.sqrt(x)`; `float.parse` and `float.to_fixed` are in `std/float.vow`, `math.sin` in `std/math.vow`.
