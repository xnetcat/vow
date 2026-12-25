# Vow

[![CI](https://github.com/xnetcat/vow/actions/workflows/ci.yml/badge.svg)](https://github.com/xnetcat/vow/actions/workflows/ci.yml)
[![License: Apache-2.0 with LLVM exception](https://img.shields.io/badge/license-Apache--2.0%20WITH%20LLVM--exception-blue)](LICENSE)

Vow is a programming language meant to be written by AI agents. Every program is checked by a small
dependent type theory before it is compiled. Proofs are ordinary terms of that theory: a precondition
is a ghost argument whose type is a proposition, an invariant is a ghost field or a ghost loop variable,
a specification is the result type. An arithmetic solver (`auto`) proves most bounds on its own, and
says what it could not prove, with values that show why. Memory is managed by linear ownership,
checked at compile time, so there is no garbage collector. Proofs and types are erased, and the compiler
emits executables for Linux (static) and macOS, each for x86-64 and ARM64, libraries for C, WebAssembly modules and browser
pages itself, with no external toolchain and no runtime library.

It is for programs that AI agents write and people have to rely on: an agent gets a precise diagnostic to work
from, and a program that checks has no access out of bounds, no use of freed memory and no division by zero, as
far as the checkers and the other [trusted parts](#what-is-trusted) are right.

**State:** young. No outside party has audited it, and you should expect compiler errors. See [Status and limits](#status-and-limits) and [What is trusted](#what-is-trusted).

## Install

A release holds one program, `vow`, with the standard library in it, for Linux and macOS, each on x86-64 and ARM64.
This puts it into `~/.local/bin`, after checking its SHA-256, without `sudo` ([`install.sh`](install.sh) says what
else it can be told):

```sh
curl -fsSL https://raw.githubusercontent.com/xnetcat/vow/main/install.sh | sh
```

Or build it from source with Rust 1.100; there are no dependencies to download:

```sh
git clone https://github.com/xnetcat/vow && cd vow
cargo install --path crates/cli
```

## A first program

```sh
cat > hello.vow <<'EOF'
proc main() {
  let primes = Array.new(3, 7);
  print_line($"the last one: {primes[2]}");
  Array.drop(primes);
}
EOF
vow run hello.vow      # prints: the last one: 7
```

The index is proved to be in bounds, not tested at run time: write `3` instead of `2` and the program does not
compile. Next: [a first program](docs/FIRST.md) and [a tour](docs/TOUR.md) if this is new to you,
[how to write Vow](docs/AGENT_GUIDE.md) for agents and people in a hurry, [the reference](docs/LANGUAGE.md),
[examples](examples/README.md), [editors](docs/EDITORS.md), [contributing](CONTRIBUTING.md),
[security](SECURITY.md), [changelog](CHANGELOG.md).

## A proof that catches a mistake

A function that adds up `len` numbers of an array from position `from` on, where the caller, say a
request from the network, chooses `from` and `len`. It checks its arguments before the loop:

```vow
proc window(n: i64, ref a: Array(i64, n), from: i64, len: i64) -> i64 {
  if 0 <= from && from < n && 0 <= len && from + len <= n {
    loop (i: i64 = 0, sum: i64 = 0) -> i64 where 0 <= i {
      if i < len { continue(i + 1, sum + a[from + i]) } else { break(sum) }
    }
  } else {
    -1
  }
}

proc main() {
  let a = Array.new(8, 10);
  print_line(window(a, 2, 3)); // 30
  print_line(window(a, 2, 9223372036854775807)); // -1
  Array.drop(a);
}
```

The check looks right and is wrong, and `vow check` says so (without the lines that show the place and what to do;
`a[i]` is short for `Array.get(a, i)`):

```text
window.vow:4:44: error[E2035]: the arithmetic solver could not prove `lo`, argument 5 of `Array.get`
  = goal: 0 <= from + i
  = fact: 0 <= from && from < n && 0 <= len && from + len <= n
  = fact: 0 <= i
  = fact: i < len
  = fact: Array.len_nonneg: 0 <= n
  = the goal is false, and the facts hold, when from = 3, i = 9223372036854775805, len = 9223372036854775807, n = 4
  = `from + i` does not fit into an `i64` then: it wraps around to -9223372036854775808
```

`from + len` wraps around for a huge `len`, passes the check, and the loop reads outside of the array. Writing
the check as `len <= n - from` cannot overflow; the program then checks, has no bounds checks at run time,
and prints `30` and `-1`.

## Commands

From a clone, without installing. `vow run`, `vow test` and `vow build` make programs for the machine they run on;
with `--target` each machine builds for all of them, without an assembler, a linker or `codesign`. With `--loader` the
WebAssembly module comes with `vow.js`, which runs it in Node or a page ([how](docs/WEB.md#a-module-for-javascript)).

```sh
cargo build --release -p vow-cli          # the binary is target/release/vow
target/release/vow check examples/search.vow
target/release/vow run examples/strings.vow   # ends with status 59: what its `main` returns
target/release/vow build examples/gcd.vow --target wasm --loader -o gcd.wasm
target/release/vow build examples/ledger/main.vow -o ledger
target/release/vow check examples/rejected/use_after_move.vow --json
```

```text
vow check FILE                      type-check, prove, and list what the program assumes
vow run FILE [-- ARG...]            build a native executable and run it
vow build FILE [--target TARGET] [-o OUT] [--loader]
                                    an executable, a WebAssembly module or a page
vow test [FILE...]                  run every `proc test.NAME(..) -> Bool`
vow effects FILE                    what the program and its dependencies reach: files, network, clock, ..
vow fmt FILE... [--light] [--check] the one canonical layout; `--light`: with the short forms
vow expand FILE                     the file in full: what each `derive` and each short form stands for
vow new NAME, vow add NAME .., vow fetch
                                    packages, from paths or git commits, locked by SHA-256
vow guide [TOPIC | CODE]            the guide for agents, one part of it, or an error explained
vow help COMMAND                    the options of one command, and an example
```

`vow help` lists all options. Checked declarations are cached in `$VOW_CACHE_DIR` (default
`.vow-cache`). The standard library is built into the compiler and imported by name, as in
`import "std/http.vow";`.

An agent should read [`docs/AGENT_GUIDE.md`](docs/AGENT_GUIDE.md), one document with what is needed to write
Vow, before writing it; `vow guide` prints the same text. `vow new` puts an `AGENTS.md` into a package, and
[`skills/vow`](skills/vow/SKILL.md) is a skill for agents that take them.

## Targets

| `--target` | makes | threads | vector instructions |
|---|---|---|---|
| `linux-x86_64` | a static executable | yes | yes |
| `linux-arm64` | a static executable | yes | yes |
| `macos-arm64` | an executable that uses only `libSystem`, signed ad hoc | yes | yes |
| `macos-x86_64` | the same for Macs with an Intel processor | yes | yes |
| `wasm` | a WebAssembly module and nothing else | in workers | yes |
| `web` | a directory for a web server: the module, its scripts and `index.html` | in workers | yes |

In WebAssembly `par let` runs in order unless the program is built with `--threads`. Everything else is the same:
a program prints the same bytes on each of them.

## What there is

- Integers, `f64`, strings, arrays, growable vectors, lists, hash maps, sorting; data types, pattern matching,
  generics over values that are copied and over linear values.
- Files, arguments, time, random numbers, TCP and UDP, TLS 1.3, an HTTP/1.1 server and client with HTTPS, JSON, HTML.
- `par let`, `spawn` and channels, without data races; loops turned into vector instructions, and vectors that a program names, with every access proved to be in bounds.
- A page in the browser and its server from one program.

## Status and limits

Vow is young: one implementation, written for this language and its examples, with no users yet to have
found what its tests did not. Expect to meet errors in the compiler. Besides:

- Arithmetic wraps around. An overflow that does not break a bound that is stated is not an error.
- A `fn` is total; a `proc` may loop for ever, deadlock on channels or overflow the stack. `vow test --schedules` runs a test in many orders of its threads, or all, and finds deadlocks in them.
- `auto` does no induction and does not look into recursive functions; such facts need lemmas.
- Pure functions are passed down but not stored or returned (procs can be); there are no traits, `fn`s that call each other (procs can), universe
  polymorphism or integer types besides `i64`.
- Native code is for Linux and macOS, on x86-64 and ARM64. WebAssembly has no sockets.
- The cryptography for TLS is written in Vow and tested against OpenSSL, but nobody from outside has audited it
  ([`docs/TLS.md`](docs/TLS.md)).

The full list of what is open is [`docs/ROADMAP.md`](docs/ROADMAP.md).

## What is trusted

A program that checks is only as correct as these. Line counts are of Rust without blank lines, comment
lines and test modules.

| Part | Size | What a mistake in it can do |
|---|---:|---|
| `crates/kernel`, the type checker | 7,479 lines | accept a false proof, if the second checker does too |
| `crates/recheck`, the second checker | 3,221 lines | written separately; re-checks every declaration the kernel accepts |
| `crates/arith`, the solver behind `auto` | 3,295 lines | accept a false fact; both checkers take its word |
| `crates/linear`, ownership | 1,285 lines | use after free, double free, leak; not re-checked |
| `axiom`s in `std/` | 69 | 46 on arrays, byte buffers and strings, 21 on vectors (two of these name model functions), 2 on `i64.ctz` |
| trusted `builtin`s in `std/` | 444 functions, 26 types; 295 and 12 of them are vectors, with no law about them | a signature that promises more than the code does |
| the code between a program and C: calls, libraries, the tables of the loader (`TO_C` in `ci/trusted.py`) | 3,442 lines | in a program that calls C, or in a library: read or write anywhere |

A program that calls C ([`docs/FFI.md`](docs/FFI.md)) also trusts every `extern "C"` declaration, which `vow check` lists, and the library behind it: a mistake in one of them can
read or write anywhere, too.
A library for C (`vow build --emit`) trusts its caller: a function tests its conditions where a program can test them, and the header lists the others.

Also trusted are the parser and desugaring (both checkers see their output), lowering with the runtime code
of the builtins, the backends and the optimiser (tested against a reference interpreter), and whoever
can write to the proof cache (`--no-cache` checks everything again). `--no-recheck` leaves the kernel alone.
`vow check` lists the library laws a program uses and every axiom its own files declare.

## Speed and safety

Seventeen programs, each written in Vow, C and Rust and printing the same bytes. The numbers are CPU cycles relative to plain C built with `clang -O3`;
below 1 is faster, and the mean is the geometric one ([`bench/RESULTS.md`](bench/RESULTS.md)).

| | Vow | Rust | C | Vow, tuned | Rust, tuned | C, tuned |
|---|---:|---:|---:|---:|---:|---:|
| x86-64 (AMD EPYC) | 0.67 | 0.96 | 1 | 0.27 | 0.36 | 0.34 |
| ARM64 (Apple M4) | 0.73 | 1.06 | 1 | 0.41 | 0.44 | 0.42 |

"Tuned" is another port of the same program, written for speed with better algorithms and vector instructions. In Vow all proofs are checked there, too.
As WebAssembly under Node, Vow takes 0.48 of the cycles of the module that clang makes from the plain C port. Checking all proofs and compiling takes 0.12 CPU seconds
in the mean, half of what `clang -O3` takes, and an executable has 11 KiB.

Where Vow loses:

- `maps` takes 1.6 times the cycles of C, which has a map written for the program; `json` and `queens` 1.1 times, unless tuned.
- Against C that is compiled for one processor alone (`-march=native`, mean 0.29), Vow is behind in `mandelbrot` and `wordcount`, by 10 and 16%.
- Library modules against Rust's: a queue takes twice the cycles, `base64` and regular expressions 1.6 to 1.9 times.
- With four processors `trees` speeds up 2.0 times, where C manages 2.7 and Rust 2.4; it is still the fastest.
- The browser page takes five to ten times as long as hand-written DOM code for a small change
  ([`bench/WEB.md`](bench/WEB.md)).

Of 14 common mistakes, 11 do not compile in Vow, a data race among them. Not caught: an overflow that only
makes a number wrong, endless recursion that the optimiser turns into a loop, and an endless loop in a
`proc` ([`bench/safety/`](bench/safety/README.md)).

## Documents

| Document | Contents |
|---|---|
| [`docs/INSTALL.md`](docs/INSTALL.md), [`docs/FIRST.md`](docs/FIRST.md), [`docs/TOUR.md`](docs/TOUR.md) | installing; a first program; a tour in ten steps |
| [`docs/PROOFS.md`](docs/PROOFS.md), [`docs/TESTING.md`](docs/TESTING.md) | how to prove things, for people who have never seen a proof; tests |
| [`docs/FROM.md`](docs/FROM.md) | what is different for somebody who knows Python, TypeScript, Rust, Go or C |
| [`docs/AGENT_GUIDE.md`](docs/AGENT_GUIDE.md) | how to write Vow, for an agent |
| [`docs/LANGUAGE.md`](docs/LANGUAGE.md) | the reference: syntax, types, ownership, proofs, runtime, targets, diagnostics |
| [`docs/LIBRARY.md`](docs/LIBRARY.md) | the library: containers, text, numbers and dates, programs |
| [`docs/IO.md`](docs/IO.md), [`docs/WEB.md`](docs/WEB.md) | input and output; pages and servers |
| [`docs/THREADS.md`](docs/THREADS.md), [`docs/FLOATS.md`](docs/FLOATS.md), [`docs/VECTORS.md`](docs/VECTORS.md) | threads; floating point; vector loops and narrow arrays |
| [`docs/FFI.md`](docs/FFI.md) | calling C, SQLite and macOS frameworks; libraries for C, Rust, Python and Swift |
| [`docs/internals/`](docs/internals) | for work on the compiler: threads, vector pass, Wasm, speed |
| [`docs/ROADMAP.md`](docs/ROADMAP.md) | what is open |
| [`examples/README.md`](examples/README.md), [`bench/README.md`](bench/README.md) | example programs; how benchmarks are run |

## Layout

| Path | Contents |
|---|---|
| `crates/core`, `crates/syntax` | terms and diagnostics; lexer, parser, desugaring, names |
| `crates/kernel`, `crates/recheck`, `crates/arith`, `crates/linear` | the checkers |
| `crates/cache` | caching of checked declarations |
| `crates/lower`, `crates/ir`, `crates/backend` | erasure and lowering, the IR, optimiser, interpreter, emitters |
| `crates/cli` | the `vow` command |
| `crates/play`, `site/play/` | the compiler as a WebAssembly module, and the JavaScript with which a page uses it |
| `std/`, `web/` | the standard library; the JavaScript that loads modules and runs pages |
| `examples/`, `bench/` | programs with expected outputs; benchmarks |

License: [Apache-2.0 WITH LLVM-exception](LICENSE), the licence of LLVM. The compiler puts parts of its runtime and
standard library into the programs it builds; the exception lets you distribute what was compiled from your source
without carrying our licence notices. The JavaScript that goes into pages is under [0BSD](web/LICENSE), which asks for
nothing.
