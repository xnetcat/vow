### The language and its checkers

- Interfaces with laws. `interface Rank(T: Own) { fn le(ref a: T, ref b: T) -> Bool; law le_total(a: T, b: T) -> le(a, b) || le(b, a); }`
  says what a type has to have, `instance Rank(Seat) { fn le(a, b) { .. } }` gives it for one, and
  `fn least(ghost T: Type, a: T, b: T) -> T where T: Rank` asks for it. An instance with a law that is not proved does not compile. There is one instance for each type and
  interface, in the file of one of them, and calls cost nothing: they are specialised like all functions that are given as arguments.
- A type parameter without `ghost` in a function that runs is `E3006` at that parameter, also in a function with `where T: ..`, and the message says what to write.
- A name that comes twice among the parameters of a member or of the type in `instance I(Pair(A: Own, A: Own))` is an error at the second one, and so is an instance of
  an interface for `T: Type` for an owned type.

### The compiler and the tools

- In an instance the language server knows the members of an interface of another file by their short names, and `where x: Eq(..)` names a condition also when a
  parameter is called `x`.
