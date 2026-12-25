### The language and its checkers

- Refinement types: `type Month = i64 where 1 <= self && self <= 12`, also over records, owned types and other refinements, and
  with parameters. A value whose condition `auto` proves goes in as it is, `Month.check(x)` tests one when the program runs, and
  a `Month` takes the same memory as an `i64`.
- `for i in 0..n { .. }` and `for x in v { .. }`, with `with sum: i64 = 0` for a value from round to round. `auto` knows the bounds.
- `x with { field = e }`, `match ref x { .. }` that leaves `x` whole, and `other => ..` as the last arm, a name for the whole value.
- `==` for `Bool`, `Str` and every type with an `eq`, such as the one of `derive (eq)`. `x in 0..n`, `b in "+-*/"`.
- `auto` proves equations about functions with these forms, and `a == b` with a derived `eq` is an equation for it.
- Strings over several lines (`"""`) and without escapes (`r"\d+"`).
- `put(v, i, f(v[i]))`: what a call reads of a value that it also consumes is read first. `break(x)` may consume an owned `x` from outside
  of the loop, and `a && { .. }` an owned value in its second part.

### Repaired

- A type may have a constructor `rest`: a match with a nested pattern on it was `E1102`, because the compiler had a variable of that name.

- The cache kept a proof about `p.x` when the fields of the type had changed their names: after `P { p(x: i64, y: i64) }` became
  `P { p(y: i64, x: i64) }`, `vow check` still accepted what it had proved about `p.x`, and `vow run` took the old field. The names
  of fields are now a part of what a type is in the cache. `vow check --no-cache` was right all the time.
- A declaration with `for x in v` or `x with { .. }` gets an entry in the cache like any other. It was checked again in each run.
- `match n { 5 => 1, m => match m { 6 => 2, k => k } }` in a function that has an `m` of its own took that `m` in the inner match.
