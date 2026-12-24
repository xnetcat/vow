# Types and operators

`i64` (the only integer; arithmetic **wraps silently**), `f64`, `Bool`, `Unit` (value `Unit.unit`),
`Str` (owned byte string), `Array(T, n)`, `Bytes(n)`, your data types, `vec.Vec(T)` and the other
containers. There are no tuples: declare a type.

| Loosest to tightest | |
|---|---|
| `a \|\| b`, `a && b` | short-circuit |
| `==` `!=` `<` `<=` `>` `>=` | on `i64` only; `a < b < c` is an error. `==.` `<.` `<=.` `>.` `>=.` for `f64` |
| `+` `-`, `+.` `-.` | |
| `*`, `*.` `/.` | |
| `!a`, `-a` | |

- **No `/` or `%`**: `i64.div(a, b)` and `i64.rem(a, b)` (toward zero), with `b != 0` proved: a
  literal divisor or a surrounding `if b != 0` is enough.
- No `==` on `Str` or `Bool`: `Str.eq(a, b)`, or `match` on the string. `'a'` is the byte 97.
- Bits: `i64.and/or/xor(a, b)`, `i64.shl/shr_u/shr_s(a, b)`.
- Floats: literals need digits on both sides (`1.0`, `2.5e-3`); convert with `f64.from_i64(n)`, `f64.to_i64(x)`.
  `float.print(x)` needs `import "std/float.vow";`, `math.sin` and the like `std/math.vow`; `f64.sqrt` is built in.
