# Vow

[![CI](https://github.com/xnetcat/vow/actions/workflows/ci.yml/badge.svg)](https://github.com/xnetcat/vow/actions/workflows/ci.yml)
[![License: Apache-2.0 with LLVM exception](https://img.shields.io/badge/license-Apache--2.0%20WITH%20LLVM--exception-blue)](LICENSE)

Vow is a programming language whose compiler proves that every array index is in range, that no divisor is zero, and that all memory is freed
exactly once. It finds most of these proofs itself, and it writes executables for Linux, macOS, Windows and FreeBSD, WebAssembly and web pages without another compiler or linker.

It is made for code that AI agents write: when something cannot be proved, the message says what, and for which values it is false.

This is version 0.3.1. Expect errors in the compiler; nobody outside of the project has audited it.

## Install

```sh
curl -fsSL https://raw.githubusercontent.com/xnetcat/vow/main/install.sh | sh
```

This puts one program, `vow`, into `~/.local/bin`, for Linux and macOS on x86-64 and ARM64. On Windows, in PowerShell:

```powershell
irm https://raw.githubusercontent.com/xnetcat/vow/main/install.ps1 | iex
```

[Install](docs/INSTALL.md) has the other ways, and how to
remove it.

## A program with a mistake

`window` adds up `len` numbers of an array, beginning at `from`. Both come from outside, so it tests them first:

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
  print_line(window(a, 2, 3));
  print_line(window(a, 2, 9223372036854775807));
  Array.drop(a);
}
```

`vow check window.vow` does not accept it:

```text
window.vow:4:44: error[E2035]: the arithmetic solver could not prove `hi`, argument 6 of `Array.get`
  = goal: from + i < n
  = fact: 0 <= from && from < n && 0 <= len && from + len <= n
  = fact: 0 <= i
  = fact: i < len
  = fact: Array.len_nonneg: 0 <= n
  = fact: i64.add_fits(from, i)
  = the goal is false, and the facts hold, when from = 9223372036854775805, i = 1, n = 9223372036854775806, len = 3
  = `from + len` does not fit into an `i64` then: it wraps around to -9223372036854775808
```

For a huge `len` the sum `from + len` does not fit into an `i64`. As a number that wraps around it is negative and passes the test. The program would
end at such a sum, but behind `&&` a sum need not have been computed, so no proof relies on that. With `len <= n - from` instead, the program checks, and `vow run window.vow` prints `30` and `-1`. The loop in the executable has no bounds checks.

## What it can do

| | |
|---|---|
| [Proofs](docs/PROOFS.md) | bounds, divisors and what you state about your own types and functions, also as laws of an [interface](docs/LANGUAGE.md#514-interfaces-and-instances); two separate checkers |
| [Memory](docs/TOUR.md#4-who-frees-the-memory) | one owner for each value, checked by the compiler; no garbage collector |
| [Threads](docs/THREADS.md) | `par let`, tasks, channels and shared values; a data race does not compile |
| [Files and network](docs/IO.md) | files, TCP, UDP, [TLS 1.3](docs/TLS.md), an [HTTP/1.1 and HTTP/2](docs/HTTP.md) server and client, WebSocket |
| [Web pages](docs/WEB.md) | a page and its server in one program |
| [User interfaces](docs/UI.md) | forms, tables, dialogs, dates and charts for pages, and tests of them without a browser |
| [The terminal](docs/TERMINAL.md) | the same controls in a terminal, questions of scripts, starting other programs |
| [C](docs/FFI.md) | calls libraries of C and frameworks of macOS; libraries in Vow for C, Rust, Python and Swift |
| [Library](docs/LIBRARY.md) | vectors, maps, sorting, JSON, CSV, TOML, Markdown, regular expressions, dates, large numbers, gzip, zstd and other formats, tar, zip, pictures |
| [Databases](docs/DATABASES.md) | SQLite files, PostgreSQL, Redis, a store of keys and values; a query that does not fit the schema does not compile |
| [Tests](docs/TESTING.md) | made-up values that shrink when a test fails, a clock and files that a test sets, every order of threads, [benchmarks](docs/TOOLS.md) |
| [`derive`](docs/DERIVE.md) | JSON, a command line, equality and more from a type; write your own in Vow: it runs in the compiler and cannot reach the system |
| [Tools](docs/LANGUAGE.md#10-tools) | formatter, packages, [lint, profiler, documentation](docs/TOOLS.md), [language server](docs/EDITORS.md), and for [agents](docs/AGENT_SETUP.md) a guide in the compiler, a skill and `vow mcp` |
| [Targets](docs/LANGUAGE.md#9-runtime-and-targets) | Linux and macOS on x86-64 and ARM64, Windows and FreeBSD on x86-64, WebAssembly, a browser page; each machine builds for all |

The [cookbook](docs/COOKBOOK.md) has 30 short programs to copy.

## Limits

- A sum that does not fit into an `i64` ends the program where nothing proves that it fits. With `overflow prove` in `vow.pkg` it does not compile.
- A loop may run for ever, and threads may wait for each other for ever.
- Arithmetic is on `i64`, and on `u64` and `i128` of the library; `u8` to `usize` are ranges of `i64`. There are no methods or exceptions.
- Nothing proves what a C library does. WebAssembly in a browser has no sockets. A program for FreeBSD cannot call C yet, and one for Windows or FreeBSD has no windows of its own (`--window`). There is no package registry.
- The cryptography for TLS is written in Vow and tested against OpenSSL, but not audited.

[Roadmap](docs/ROADMAP.md) has what is missing.

## What is trusted

The two checkers, the solver, 38 axioms about memory, strings and vectors, and the code generator have to be right for a proof to mean something. [The
list](docs/TRUST.md) has the size of each, and what a check does not say.

## Speed

CPU cycles of seventeen programs that print the same bytes in each language, as a geometric mean relative to plain C with `clang -O3`, measured on 24
and 25 December 2026 with version 0.1.0. Lower is faster.
"Tuned" is a second version of each program, written for speed.

| | Vow | Rust | C | Vow, tuned | Rust, tuned | C, tuned |
|---|---:|---:|---:|---:|---:|---:|
| x86-64 (AMD EPYC) | 0.67 | 0.96 | 1 | 0.27 | 0.36 | 0.34 |
| ARM64 (Apple M4) | 0.71 | 1.06 | 1 | 0.40 | 0.44 | 0.42 |

Vow is slower than C where a program is mostly hash maps (1.6 times the cycles), and a small change of a page made with `std/ui.vow` takes five to ten times
as long as hand-written DOM code. [Results](bench/RESULTS.md) has each program and what it loses. Of [14 common mistakes](bench/safety/README.md), 11 do not compile and 2 end the program.

## Where to read on

- [A first program](docs/FIRST.md) and [a tour](docs/TOUR.md), for a start.
- [Coming from](docs/FROM.md) Rust, Python, TypeScript, Go, C or Blood.
- [Guide for agents](docs/AGENT_GUIDE.md): the language on one page. `vow guide` prints it.
- [Reference](docs/LANGUAGE.md), [examples](examples/README.md), [changelog](CHANGELOG.md).
- [Contributing](CONTRIBUTING.md) and [security](SECURITY.md).

The licence is [Apache-2.0 WITH LLVM-exception](LICENSE): programs that you build need no notice of ours. The JavaScript that goes into pages is under
[0BSD](web/LICENSE). A program that imports `std/brotli.vow` has the words of that format in it, which are under the
[MIT licence of the brotli library](std/LICENSE-brotli): pass its text on with the program.
