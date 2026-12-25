### The language and its checkers

- Refinement types: `type Month = i64 where 1 <= self && self <= 12`, also over records, owned types and other refinements, and
  with parameters. A value whose condition `auto` proves goes in as it is, `Month.check(x)` tests one when the program runs, and
  a `Month` takes the same memory as an `i64`.
- `for i in 0..n { .. }` and `for x in v { .. }`, with `with sum: i64 = 0` for a value from round to round. `auto` knows the bounds.
- `x with { field = e }`, `match ref x { .. }` that leaves `x` whole, and `other => ..` as the last arm, a name for the whole value.
- `==` for `Bool`, `Str` and every type with an `eq`, such as the one of `derive (eq)`. `x in 0..n`, `b in "+-*/"`.
- Strings over several lines (`"""`) and without escapes (`r"\d+"`).
- `put(v, i, f(v[i]))`: what a call reads of a value that it also consumes is read first. `break(x)` may consume an owned `x` from outside
  of the loop, and `a && { .. }` an owned value in its second part.
