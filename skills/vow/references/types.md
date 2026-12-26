# Types and operators

`i64` is the only whole number. A result of `+` `-` `*` that does not fit **stops the program**; `+%` `-%` `*%` wrap, and so does `+` in a condition. The others are `f64`, `Bool`, `Unit`, `Str` (owned bytes), `Array(T, n)`, `Bytes(n)`,
your own types, `vec.Vec(T)` and the other containers.

Operators from the loosest: `||`, `&&`, comparisons (`a < b < c` is an error), `+ -`, `*`, `!a -a`. For `f64` they are `+. -. *. /. <. <=. ==.` and so on.

- Numbers: `std.min(a, b)`, `std.max(a, b)`, `std.abs(n)`. Bits: `i64.and(a, b)`, `i64.or`, `i64.xor`, `i64.shl`, `i64.shr_u`, `i64.shr_s`. `vow guide i64` has them all.
- `'a'` is the number 97, so `s[i] == 'a'` compares a byte. `n in 1..=12` and `c in 'a'..='z'` test a range, `c in "+-*/"` one of several bytes.
- Floats: `1.0`, `2.5e-3`; `f64.from_i64(n)`, `f64.to_i64(x)`, `f64.sqrt(x)`; `float.parse` and `float.to_fixed` are in `std/float.vow`, `math.sin` in `std/math.vow`.
