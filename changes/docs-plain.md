### The language and its checkers

- Calls may leave out the element type of a map, `map.len(m)` and `let m: map.Map(i64) = map.new();`: a `fn` that is another name for a type
  shows its arguments as the type does.

### The compiler and the tools

- `vow guide vec` (or `std/vec.vow`) prints the functions of a file of the library that programs use, with their signatures, a sentence about each
  and the types of what they give; `vow guide vec.push` prints one with its whole comment, and `vow guide i64` the functions of numbers.
- `vow guide instead`: a table of what to write in Vow, with what people and models write by habit beside it.
- Messages name the repair in more cases: a constructor without its type (`Colour.red`), a name of an import written with a second one before it,
  `==` on a type of your own, `option.Option.none` without `()`, a `proc` where a `fn` is wanted, a loop in a `fn`, `ref` written at a call, an import that
  needs a relative path or is in the library, a value never freed (`map.free(m, Str.drop)`), and an owned value where one is copied.
- For an index that goes on by an unknown number, `auto` says the whole condition that is missing, `0 <= k && k <= Str.len(s) - i`.

### Around it

- The README has 114 lines instead of 255, and nine documents a third fewer words. The site lists them as Start, Guide, Reference, Library,
  Tools and Internals.
- `docs/COOKBOOK.md`: 30 tasks, each a complete program that the tests run.
- `docs/FROM.md` has tables for people who come from Rust, Python, TypeScript, Go, C and Blood, with what is missing in Vow.
- `docs/TRUST.md` says what has to be right for a proof to mean something.
- `agents.txt` on the site leads an agent from nothing to a program that runs. `bench/agents` measures the texts for agents: 12 tasks with hidden
  tests for a small model.
