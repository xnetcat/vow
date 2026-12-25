### The language and its checkers

- Interfaces with laws. `interface Rank(T: Own) { fn le(ref a: T, ref b: T) -> Bool; law le_total(a: T, b: T) -> le(a, b) || le(b, a); }`
  says what a type has to have, `instance Rank(Seat) { fn le(a, b) { .. } }` gives it for one, and
  `fn least(T: Type, a: T, b: T) -> T where T: Rank` asks for it. An instance with a law that is not proved does not compile. There is one instance for each type and
  interface, in the file of one of them, and calls cost nothing: they are specialised like all functions that are given as arguments.
