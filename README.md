# Vow

Vow is a programming language meant to be written by AI agents. Every program is checked
by a small dependent type theory before it is compiled, and proofs are ordinary terms of
that theory: a precondition is a ghost argument whose type is a proposition, an
invariant is a ghost field or a ghost loop variable, and a specification is the result
type. An arithmetic solver (`auto`) proves the linear facts that make up most bounds
proofs. Memory is managed by linear ownership, checked at compile time: strings, arrays
and recursive data are freed exactly once, with no garbage collector. Proofs and types
are erased, and the compiler emits WebAssembly modules and static x86-64 Linux
executables directly, with no external toolchain and no runtime library.

```vow
// Every element read is proved in bounds: `lo` is a loop invariant carried as a ghost
// loop variable, `h` is the bound branch condition, `auto` proves `0 <= i + 1`.
proc sum(n: i64, ref a: Array(i64, n)) -> i64 {
  loop (i: i64 = 0, ghost lo: Eq(Bool, 0 <= i, true) = refl(Bool, true), acc: i64 = 0) -> i64 {
    if i < n with h { continue(i + 1, auto, acc + Array.get(i64, n, a, i, lo, h)) } else { break(acc) }
  }
}

proc main() -> i64 {
  let a = Array.new(i64, 4, 10, refl(Bool, true));   // `ref a` above only borrows it,
  let s = sum(4, a);                                 // so main still owns it
  Array.drop(i64, 4, a);                             // and must free it
  std.print_line(std.push_i64("sum = ", s));
  0
}
```

## Quick start

```sh
cargo build --release -p vow-cli          # the binary is target/release/vow
vow check examples/search.vow             # type-check; lists the axioms the program assumes
vow run examples/strings.vow              # build a native executable and run it
vow build examples/gcd.vow --target wasm -o gcd.wasm
vow build examples/ledger/main.vow --target linux-x86_64 -o ledger
vow check examples/rejected/use_after_move.vow --json   # machine-readable diagnostics
```

```
vow check FILE [--json] [--no-cache] [--no-recheck]
vow build FILE --target wasm|linux-x86_64 [-o OUT] [--json] [--no-cache] [--no-recheck] [--no-opt] [--no-simd]
vow build FILE --target web [-o DIR] [--title TEXT] [--lang TAG] [--style FILE] [--script FILE] [--base PATH] [..]
vow run FILE [--no-cache] [--no-recheck] [--no-opt] [--no-simd] [-- ARG...]
```

`FILE` is the root file of the program; the files it imports (`import "lib.vow";`,
relative to the importing file) are loaded with it, and the standard library
(`std/builtins.vow`, `std/std.vow`, and modules such as `import "std/option.vow";`) is built
into the binary. `--json` prints one JSON
document instead of text, `--no-cache` checks every declaration without reading or
writing the proof cache (`$VOW_CACHE_DIR`, default `.vow-cache`), `--no-recheck` checks
with the kernel alone (see below), `--no-opt` turns code optimisation off, and `--no-simd`
compiles for WebAssembly engines without vector instructions (`docs/v2/vectors.md`). Every
declaration the kernel accepts is re-checked, in its elaborated form, by the independent
second checker before it counts as verified; the summary line (and `rechecked` in the
JSON) says how many were, and a disagreement is an error. Exit status: 0 success, 1 diagnostics, 2 usage or IO error.
`vow run` exits with `main`'s result modulo 256, or 125 when the program does not check
or build and 126 when its input cannot be read or its executable cannot be started.

Agents should read [`docs/AGENT_GUIDE.md`](docs/AGENT_GUIDE.md), one document with
everything needed to write Vow, before writing it. The language is specified in
[`docs/LANGUAGE.md`](docs/LANGUAGE.md).

## Layout

| Path | Contents |
|---|---|
| `crates/core` | shared data: spans, diagnostics, core terms, declarations, builtin names |
| `crates/syntax` | lexer, parser, desugaring (proc call and loop hoisting), name resolution |
| `crates/kernel` | the trusted type checker: bidirectional, normalisation by evaluation |
| `crates/arith` | the arithmetic solver behind `auto` and `decreases` |
| `crates/linear` | the ownership checker, run by the kernel on every function body |
| `crates/recheck` | an independent second checker of the kernel's output, run on every declaration |
| `crates/cache` | caching of checked declarations between runs |
| `crates/lower` | erasure, instantiation, ownership-aware lowering to the IR, the allocator |
| `crates/ir` | the first-order, monomorphic IR the backends consume |
| `crates/backend` | IR validation, optimisation, a reference interpreter, Wasm and x86-64 ELF emitters |
| `crates/cli` | the `vow` command: loading imports, diagnostics in text and JSON |
| `std/` | `builtins.vow` (strings, arrays and their laws), `std.vow` (proved lemmas, helpers) and the modules a program imports by name, such as `option.vow` |
| `web/` | `vow.js`, the loader for a compiled Wasm module in a browser or Node |
| `bench/` | ten apps in Vow, C, Rust, C#, JavaScript and Python, and common mistakes in each |
| `examples/` | programs with expected outputs, a multi-file program, rejected programs |
| `docs/` | the language reference and the agent guide |

The workspace has no dependencies outside itself. `examples/README.md` lists what each
example proves; every one runs natively and as WebAssembly, optimised and not, in the
tests, which also check that no heap block is left allocated.

## What is trusted

A program that checks is only as correct as the parts between its source and the
machine code:

- **The kernel** (`crates/kernel`) decides what is a proof, and **the second checker**
  (`crates/recheck`), written separately from the specification, re-checks every
  declaration the kernel accepts, in its elaborated form; a declaration is verified only
  when both accept it. So a kernel bug accepts a false theorem only if the second checker
  has the same bug. The limits: both share the term definitions (`crates/core`) and the
  arithmetic solver, turning the parsed program into its elaborated form is the kernel's
  work alone, and the second checker does not re-check linear ownership. `--no-recheck`
  drops the second checker, leaving the kernel alone in the trusted base. The parser
  (`crates/syntax`) feeds both; a bug there makes them check something other than what
  you wrote.
- **The arithmetic solver** (`crates/arith`): every `auto` and every `decreases` measure
  is accepted on its word, by both checkers (each translates the facts itself). It reasons
  about 64-bit wrapping arithmetic; a bug accepts a false fact.
- **The ownership checker** (`crates/linear`): memory safety (no use after free, no double
  free, no leak) rests on it and on lowering implementing what it checked. It is the only
  check of ownership: the second checker does not repeat it.
- **The axioms in `std/builtins.vow`**: the 20 laws of arrays, byte buffers and strings
  (`Array.get_set_same`, `Bytes.get_hi`, ...), which a test evaluates in the intended
  model, and the trusted signatures of the builtin functions themselves.
  `std/std.vow` has no axioms. `vow check` lists the laws a program uses, and separately
  every axiom its own files declare.
- **Lowering** (`crates/lower`): erasure of proofs and types, instantiation, the layout of
  linear values and the allocator.
- **The two backends** (`crates/backend`): the Wasm and x86-64 emitters and the optimiser,
  each tested against the reference interpreter. Optimised machine code has no bounds
  checks, because every index is proved (a program that declares an axiom of its own gets
  them back), so a mistake in any of the parts above can become a bad memory access.
- **The cache directory** (`.vow-cache` or `$VOW_CACHE_DIR`): a reused declaration is
  trusted to be one the kernel (and, unless it was stored with `--no-recheck`, the second
  checker) accepted, so anyone who can write there can make a program "check". Entries
  are keyed by whether the second checker ran and by its version, so one stored by the
  kernel alone is never reused as verified by both. `--no-cache` checks everything from
  scratch.

## What is missing

- Input other than through a host: a native program reads nothing; a Wasm module gets
  values only through `export` parameters and `extern` calls.
- Polymorphism over linear types at run time, arrays of strings or other linear values,
  closures at run time, mutual recursion, universe polymorphism.
- In `auto`: division and remainder by anything but a non-zero literal, products of two
  unknowns and function calls are unknown values, so it cannot show, for instance, that
  `g * (a + b)` is `(g * a) + (g * b)`.
- Vector instructions and threads. C or Rust written for speed by an expert, with loops the
  compiler can vectorise, is several times faster ([`bench/RESULTS.md`](bench/RESULTS.md)).
- Field access syntax, operator precedence, pattern wildcards.
- A package system: imports are relative file paths in one flat namespace.
