### The language and its checkers

- An argument can have the name of its parameter: `transfer(bank, from = 0, to = 1, amount = 60)`. The name is compared with the
  declaration and moves nothing. So can the values of a `continue`.
- `Array.new(3, 100)` and other calls that leave out a type take a refinement type from the type that is expected.
