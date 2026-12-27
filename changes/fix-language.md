### The language and its checkers

- A line ends with a line feed, or with a carriage return and a line feed, for the parser, the second checker and the language server alike. A carriage
  return alone is `E0001` everywhere in a file. Before, a comment ran on behind it, over text that an editor shows as lines of their own.
- The characters that change the direction of what an editor shows (U+202a to U+202e, U+2066 to U+2069), and U+2028 and U+2029, are `E0001` in comments and
  strings too. The message has the escape that a string can write instead, such as `\u{202e}`. What `derive.quote` makes has these characters as escapes.
- A byte order mark at the start of a file is still `E0001`, and the message says what it is.
- `instance std.Ord(T) by derive` and `instance std.Equal(T) by derive` accept a field that is a refinement and that the `where` of its constructor names,
  as in `type T { t(m: M) where 0 < m.self }`. It was `E2022`.
- `instance std.Equal(V) by derive` is proved for a type without constructors, and for a type with a field `Box(P)` of a refinement `P` if `Box` has an instance.
- A proc can be given by its name where only its type says what a type parameter is: `ap(run, 4)` for
  `proc ap(ghost A: Own, f: proc(x: A) -> A, a: A) -> A`, and `fun.new(env, call, free)`. It was `E2015`.
- A signature in a `rec` group reads the field of a parameter also where a later member of the group has that path as its name. It was `E1008`.
- `auto` proves a condition that stands in the same words among the facts, however many parts it has. With more than about 95 it did not, so `T.check` and
  `derive (json)` of a type with such a condition were `E2035`.
- The second checker compares for which type `I.f(a, b)`, or a function with `where T: I`, is called in a statement also if no type is written there. Of a type and a
  refinement of it that both have an instance of the same interface it could have been the other one.

### The library

- `query.Args.args`, the constructor of the arguments of a checked query, asks for the proof that each value is of its type. A program could put values there that the
  query does not ask for.

### The compiler and the tools

- The counterexample of a failed `auto` has no value for a term without variables that the checker does not compute, such as `f64.to_i64(0.0 /. 0.0)`. The
  message says that the value is unknown.
- An error in the argument of an option, as in `@default(nope)`, is told at that argument if a `derive` of a program or of the library copies it. It was
  told at the word of the `derive`.
- A function given by name that takes fewer parameters than the one that is wanted is told as that, with the call to write: `par.tabulate(i64, 10, 4, square)`
  spoke of a call with three arguments that nobody had written.
- `vow expand` writes `type M = i64 where 0 < self;` without the `;`, which a type with constructors does not have.
