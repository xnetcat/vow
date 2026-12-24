# Changelog

## 0.1.0 (24 December 2026)

The first published version.

### The language and its checkers

- A small dependent type theory: preconditions are ghost arguments, invariants are ghost fields
  and ghost loop variables, specifications are result types. `fn` is total, `proc` may loop.
- Linear ownership checked at compile time, so there is no garbage collector.
- A kernel and a second checker, written separately, that both check every declaration.
- `auto`, an arithmetic solver that proves bounds and shows values when it cannot.
- Data types, pattern matching, generics over copied and linear values, functions passed as
  arguments, functions that are stored and returned (`std/fun.vow`), `f64`.
- `derive (free, clone, eq, cmp, hash, show, json)` after a type writes these functions for it as ordinary declarations,
  which both checkers check, and `vow expand` prints them. `gen` makes random values of a type for tests.
- `rec { proc .. proc .. }`: procs that call each other. Data types may contain themselves through lists, options and other types
  that only contain their parameter, so `Expr` can contain a `List(Stmt(Expr))`.
- A syntax with infix operators, `&&`, `||`, patterns, `let .. else`, and facts that calls may
  leave out. A `ref` argument of a type that may be copied is any expression: `ordmap.get(i64, V, le, m, 5, other)`.
  Characters by number in literals: `"\u{fffd}"`. Patterns may leave out any proofs at the end.
- Short forms, each the same core term as the long one: conditions as types (`ghost ok: 0 <= i`) and after `where`, types and sizes
  that a call leaves out because its other arguments say them (`vec.push(v, x)`), `a[i]`, texts with values (`$"seat {i}: {name}"`),
  `print` and `print_line`, lambdas without parameter types, procs without a result, `proc main() { .. }`, `0xff`. `vow expand` prints a file in
  full, `vow fmt --light` writes it short, and messages show `i < n` instead of `Eq(Bool, i < n, true)`.
- In the arms of `match x`, `auto` knows what `x` is, so facts about `x` are facts about its fields. It knows the length of a
  string literal, and finds laws about a function of a call by their names, such as `Str.len_push` and `vec.len_push`.
- What a proc asks of the world in its signature: `proc save(..) -> io.Done needs fs.Files`, given by `main` for real or by a test with
  `provide`. The library has services for files, clocks, random numbers, the environment, the log and HTTP, and a fake of each
  (`std/fake.vow`). They are parameters after parsing: no checker has a rule about them, and they cost nothing at run time.
  An operation may have a condition, `read(at: i64) -> i64 where 0 <= at`.
- `let s = fs.read(path)?;` passes a failure on, after freeing everything owned that is alive. The compiler writes that `match` out before
  the checkers see it, and `vow expand` shows it.
- A lambda may borrow linear variables when it is an argument of a call or the value of a `let`.

### The compiler and the tools

- Executables for Linux (x86-64 and ARM64, static) and macOS (ARM64), WebAssembly modules and
  browser pages, from every system, with no external toolchain and no runtime library. `--loader` writes `vow.js` beside a
  WebAssembly module, which runs it in Node, Bun, Deno or a page; a module of `export`s alone needs no `main`.
- Recursion under a constructor, `cons(x, f(rest))`, is a loop on every target, with or without the optimiser.
- An optimiser for all targets, tested against a reference interpreter, with loops turned into
  vector instructions (SSE2 and AVX2, NEON, `simd128`) and straight-line code computed two numbers at a time.
- Vectors that a program names: `std/simd.vow` (16 bytes) and `std/simd32.vow` (32), whose loads and stores are proved to be inside their
  arrays. On x86-64 one program has the code for processors with and without AVX2. The results are the same on every target.
- `vow check`, `build`, `run`, `test`, `fmt`, `expand`, and packages from paths or git commits, locked by
  SHA-256. Checked declarations are cached.
- Tests with parameters: `vow test` makes values for them, and shows the smallest for which the test fails, crashes or never
  ends, with a line to run them again (`std/gen.vow`, [how small](docs/internals/properties.md)).
- `vow test` does not run a test again that can only pass again, because nothing it reaches has changed. `--rerun` runs all.
- `vow test --schedules N` runs a test with threads in up to `N` orders of them, in all if there are no more, with made up time. It finds results that are wrong in
  some orders, and deadlocks exactly, and tells the simplest order that fails step by step, with a line to run it again.
- `vow effects` says what a program and each of its dependencies reach of the system: files, network, clock and so on. With `allow` in
  `vow.pkg`, a program or a dependency that reaches more is refused.
- `vow lsp`, a language server, with an extension for VS Code and setups for other editors, and
  `vow query`, which gives the same facts to agents: types, goals, what is in scope. A rename changes nothing but names:
  what is found by its name, such as `T.free` by `?`, goes along, or the rename is refused with the reason.
- `vow fmt` writes the same text again for what it wrote, wherever there are comments.
- `vow guide`: the guide for agents out of the compiler, whole or in parts, and for the usual codes of errors a program that has it
  with its repair; diagnostics end with the command. `vow help CMD` has the options of one command and an example. `vow new`
  writes an `AGENTS.md`. A skill in `skills/vow`.
- The site at https://xnetcat.github.io/vow/, whose pages a Vow program makes from the documents (`site/build.vow`).
- Documents for people who are new: installing, a first program, a tour in ten steps, how to prove things, tests, and tables for those
  who know Python, TypeScript, Rust, Go or C (`docs/INSTALL.md` to `docs/FROM.md`).
- The compiler and both checkers as a WebAssembly module, for a page that checks and runs programs without a server
  ([`site/play`](site/play/README.md)).

### The standard library

- Strings, arrays, narrow arrays, vectors, lists, hash maps with a secret per process, sorting.
- Queues, heaps, sets and ordered maps; big whole numbers, decimal numbers, calendar dates.
- `std/search.vow`: words and bytes in a text, 32 places at once. `std/regex.vow` looks with it for the words that every match must have,
  which makes such expressions 20 to 60 times as fast, and `std/json.vow` goes over strings and white space with vectors.
- Regular expressions in linear time, URLs, base64, CSV, gzip, UUIDs, versions, paths, logs, command lines with `--help`.
- Markdown as on GitHub, to a tree, to HTML that is safe for texts from others, and to plain text (`std/md.vow`).
- The shortest list of changes between two sequences or texts, with a proof that it leads from the one to the other, and patches in
  the unified format, made and applied (`std/diff.vow`).
- TOML 1.0: reading with the line and column of what is wrong, and writing (`std/toml.vow`).
- Files, arguments, time, random numbers, TCP and UDP, TLS 1.3, an HTTP/1.1 server and client with HTTPS, JSON,
  HTML.
- `par let`, `spawn` and channels, without data races, on every native target and in WebAssembly, where threads are
  workers of the browser, Node, Bun or Deno. `std/shared.vow`: a value that several threads use in turn, and
  `http.serve_with`, a server whose threads each have a state.
- `std/task.vow`: tokens with deadlines that end every wait (channels, cells, sleeping, sockets), and groups that return when all their calls have:
  all results, the first error, the first success, the first of all, a queue of jobs. `http.serve_until` finishes what it has begun and ends, such as at Ctrl-C.
- `std/model.vow`, a model checker: it goes through every state of a protocol and prints a shortest way to one that is wrong or
  has no next one.
- A page in the browser and its server from one program.
- `examples/tools`: `vgrep`, which prints what ripgrep prints, and `vjq`, which prints what jq prints, with measurements against both
  (`bench/tools`).

### Around it

- Licence: Apache-2.0 with the LLVM exception, so that built programs can be distributed without
  the notices of the compiler.
- Release archives for Linux and macOS on x86-64 and ARM64, with an install script, CI, and
  highlighting for VS Code.
