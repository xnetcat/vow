### The language and its checkers

- `derive` takes words that a program declares: `derive (cli)` with `import "std/cli.vow";` calls `cli.derive`, a Vow function that gets the type as data and returns the text of
  the new functions. It runs in the compiler, ends after a limit that all of a program share, cannot reach the system, and gives the same answer each time. What it makes is checked like other code, and an error in it shows the
  line. `vow effects` and the `allow` lines count it for the package that has the `derive`. `docs/DERIVE.md` says how to write one.
- Options behind fields, constructors and types: `port: i64 @default(8080)`. An option that nothing reads is an error (`E1089`).
- `derive (json)` reads `@rename("userId")`, `@omit_empty` and `@default(5)`.
- A pattern variable with the name of its own field is no longer an error (`E2083`) in every case where it was one by mistake.
- `vow expand` writes `for x in v[i].f` in full as a program that checks. For a type that a `derive` of the program reads it leaves the parts that this
  `derive` may say as they are.

### The standard library

- `std/cli.vow`: a type is the command line of a program. Fields are arguments and options, constructors are commands, comments are the help text, and conditions are tested. With `--help`, `--version`,
  variables of the environment, choices, and completions for bash, zsh and fish. `examples/todo.vow` uses it.
- `std/args.vow` says `did you mean `--width`?` for an unknown option that is nearly a known one.
