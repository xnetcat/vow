### The language and its checkers

- `u64` and `i128` have the operators of `i64`: `==`, `!=`, `<`, `<=`, `>`, `>=`, `+`, `-` and `*`, and `$"{x}"`. A result that does not fit ends the program with status 134.
- A number is a `u64` or an `i128` where one is expected or compared with: `x + 1`, `x == 5`, `5 < x`, `x in 1..=12`. `-1` is no `u64`.

### The standard library

- `u64` and `i128` are instances of `std.Ord`, `std.Equal`, `std.Show`, `std.Add`, `std.Sub`, `std.Mul` and `sorted.Order`, so `sorted.vec(v)` and every function with `where T: std.Ord` take them.
- `derive (hash, json, schema, gen, cli, api)` takes fields of the types `u64` and `i128`, and `vow test` makes values of them. In JSON they are texts of digits.
- `std.min_of(a, b)` and `std.max_of(a, b)` for every type with `std.Ord` that is copied.
- `i128.le`, `cmp`, `least`, `largest`, `mul_wraps`, `try_mul` and `parse`; `gen.bits` and `gen.words`; `json.read_digits` and `json.schema_digits`.
