### The language and its checkers

- An argument can have the name of its parameter: `transfer(bank, from = 0, to = 1, amount = 60)`. The name is compared with the
  declaration and moves nothing. So can the values of a `continue`.
- `Array.new(3, 100)` and other calls that leave out a type take a refinement type from the type that is expected.
- `const` declares a constant: a number, a text, a record, or a table such as `const PRIMES: vec.Table(i64, _) = [2, 3, 5];`. A table is a part
  of the program file, its length is in its type, so `auto` proves the bounds of an index, and it is used like any `vec.Vec` that is lent.
  A variable hides a constant, also one with a dotted name: `server.port` is the field of a variable `server`. The name of a constant in
  a pattern is an error (`E0128`), because it would match everything.
- `vow expand` also writes out `for`, `with`, a last arm `other => ..` and the values that go into a refinement type.
- `vow fmt --light` writes `for` and `p with { .. }` where a `loop` or a call of a constructor means exactly the same.
- `match w.k { .., other => .. }`: `auto` knows in the last arm what the value is not, also when it is a field.
