### What has to be changed in a program from 0.4

- `vow check` asks generic code whether it could keep a function that borrows, or one that waits for more and holds a text, behind its `T`. A declaration that makes such a call is refused with `E2509` where it gets a type
  with a function in it: `keep((n: i64) -> i64, ..)` for a `keep` that calls its `k: (f: (n: i64) -> i64) -> T` with a lambda that borrows. It could call that after the text was freed. Let the call give a value that is no
  function, or write the code for the function type. Refused in the generic code itself are such a call inside of a lambda that has the type as its own parameter, in a loop with a type as its variable, and with a type from a
  field, and the name of such a declaration as an argument. `vec.fold(i64, (n: i64) -> i64, v, ..)`, whose result is called at once, is refused like the same with a `let`.
  A `compile fn` from a function that takes all types to one that does not is `E2720`. `fun.call` and `fun.run` in generic code ask for a type that is no function, too.
  Only proofs can meet this: code that runs with such types could not be built before either. Nothing in the library, the examples and the apps had to change.

### The language and its checkers

- The known gap of 0.4.0 is closed, as far as we know: a function that borrows does not get out of a call behind a type that the code does not see, in `vow check` too. This holds for a field of a data type, for a type that is
  computed, given in part or an axiom, for functions that hand it on, for `fun.call` and `fun.run`, and for a `compile fn`. Both checkers ask for it, each on its own. A generic function that cannot do this harm takes a function type as
  before. `docs/internals/hidden.md` has the rule and why it is enough. A function can still be kept until the program is built in a `fun.Proc`, by a thread and in a channel (`docs/LANGUAGE.md` 7.2).
- A lambda with a name that borrows a text can give a value with a function in it that borrows nothing. It was `E4107`, a disagreement of the two checkers.
- A lambda that mentions a borrowed text only in a `ghost let` or a ghost argument does not borrow it.
- `k((n: i64) -> i64, s)` with a `k: (ghost R: Type, a: Str) -> R` is `E2509`. Only the second checker saw this, and the message said that the two disagree.
