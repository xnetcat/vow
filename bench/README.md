# Benchmarks

Seventeen programs, each written in Vow, C, Rust, C#, JavaScript and Python
(`apps/NAME/NAME.*`), and most of them once more in Vow, C and Rust, as an expert would tune
them (`apps/NAME/NAME.tuned.*`). Two, `maps` and
`sorting`, measure the standard libraries. `blur` (a picture of bytes) and `saxpy` (`y = a x + y`
on 4-byte floats) are for vector instructions. `run.py` builds them, checks that every language
prints the same bytes, and measures them.

`apps/` has seven more, for one module of the library each: `base64`, `bigint`, `deque`, `gzip`, `heap`, `ordmap` and `regex`, in
Vow, Rust and Blood only, against the crates that people use for it or the language's own library. `run.py` does not build them, because
the crates have to be there; the first lines of each say what it does and what its arguments are.

All programs also exist in [Blood](https://github.com/anomalyco/blood). [`compare/`](compare/README.md) measures the languages with each other, with their
libraries, compilers, mistakes and features, and writes [`docs/COMPARE.md`](../docs/COMPARE.md).

## Running

Needs Linux with `perf` (user-mode counters allowed) and GNU time at `/usr/bin/time`, or macOS,
whose own `time -l` counts cycles and instructions; and the toolchains to be compared; a language
whose toolchain is missing is skipped with a message.

```sh
python3 bench/run.py                      # everything, 5 runs of each program
python3 bench/run.py --quick              # about a minute: fewer languages, 1 run
python3 bench/run.py --apps sieve,vm --langs vow,c-O2,rust --runs 7
VOW=/path/to/vow python3 bench/run.py     # another compiler
python3 bench/run.py --json new.json      # where to write the results
python3 bench/run.py --apps wc --input F  # the program that reads a file, with another file
```

The Vow compiler is `$VOW`, or `target/release/vow` (`cargo build --release`). Programs are built under
`target/bench` (`--out`), and the results are written there as `results.json` unless
`--json` says otherwise. The run that counts is `results/release.json`, with `results/release_engines.json` for what runs in an engine:
version 0.1.0 with all 17 programs. The others are older: `results/baseline.json` (version 1 of the
compiler), `results/current.json` (every language), `results/vow-c-rust.json` (Vow, clang
and Rust, 15 runs), `results/float.json` (`nbody` and `mandelbrot`, every language),
`results/wc.json` (the program that reads a file), `results/library.json` (`maps` and
`sorting`), `results/wasm.json` (Wasm and JavaScript), `results/threads.json` (several processors),
`results/wasm_threads.json` (the same in WebAssembly),
`results/speed.json` (before and after the work on the library and scalar code),
`results/vectors.json` (all programs with vector instructions, native and in Wasm) and
`results/maps.json` (`maps` and `wordcount` before and after the secret in the hashes of the maps) and
`results/arm64.json` (Vow, clang and Rust on an Apple M4, see [`arm64.md`](../docs/internals/arm64.md)) and `results/arm64_library.json`
(the seven programs that `run.py` does not build, there), and
`results/x86.json` (Vow before and after the work on x86-64 code of 25 December 2026, clang and Rust);
[`RESULTS.md`](RESULTS.md) explains them.
`--jobs` (at most 3) is how many programs are built or measured at once.

Languages: `vow`, `vow-wasm` (under Node with `crates/cli/tests/run_wasm.mjs`, which also
fails a program that leaves a heap block live), `c-O2`, `c-O3` (clang), `gcc-O2`, `rust`,
`blood` (its compiler is `$BLOOD`, or the one in the `PATH`), `cs` (.NET, JIT), `node`, `bun`, `deno`, `python`; and the tuned ports, which are not in the
quick mode: `c-tuned` (clang -O3), `c-native` (the same file with `-march=native`) and
`rust-tuned`. Where there is no tuned port, because no change helped or because the program
measures a library, it is the plain port, and the output says so. `c-wasm` is the C port
compiled by clang for Wasm with the small C library in `wasm/`, under Node like `vow-wasm`.
Not in the quick mode either: `vow-tuned` and `vow-tuned-wasm` (`NAME.tuned.vow`, with the ideas of the tuned C
port and every proof checked), `vow-simd` (`NAME.simd.vow` for `nbody`, `mandelbrot` and `json`, with the vectors of
`std/simd.vow` and `std/simd32.vow`, which the other tuned ports do without), and for vector instructions `c-O3-native` (the plain C port with clang `-O3 -march=native`), and
`c-wasm-simd` and `c-tuned-wasm` (the plain and the tuned C port for Wasm with clang
`-O3 -msimd128`).

## What is measured

- `cycles:u`, `instructions:u` and user CPU seconds of the whole process (`perf stat`),
  including the start of a runtime, its JIT compiler and its garbage collector on all
  threads. The minimum over the runs is reported, with the spread. Wall time is not
  measured. Kernel time (page faults) is not counted, except on macOS, where the cycles and
  instructions have it, too. For what runs in a JavaScript engine
  also the cycles without those of an empty program there.
- Peak resident memory (GNU time).
- The size of the built file, without symbols. A C# assembly and a Wasm module need a
  runtime that is not counted.
- Compile CPU seconds of one build. Vow checks every proof, with no proof cache.

Cycles depend on what else the machine is doing (shared cores and caches); instructions
hardly do. Compare results from one run, or repeat the baseline on the same machine.

## The HTTP server

```sh
python3 bench/http/run.py                 # 5 runs of each case; needs clang
```

`http/server.vow` uses `std/http.vow`; `http/server.c` is a server in C that does the same work for each
request with the same limits (its first lines say what). Both have one thread, serve one
connection at a time, and give the same answer of 13 bytes. `http/load.c` is the client, on
127.0.0.1: it checks the status, length and body of every answer. The table shows requests per second of
wall time, which include the client, and the CPU time of the server alone. On macOS one run (`--runs 1`)
takes most of the 16,384 ports there are for connections, and they are free again after half a minute.

```sh
python3 bench/http/run.py --many --runs 3   # many connections at once; Linux, clang and Node
```

`http/many.vow` is `http.serve` with 8 threads and `http/many.mjs` is `node:http` with 8 processes. `http/many.c` asks both
over connections that stay open, each of which sends its next request when it has the answer. `idle` are connections
that are open besides and ask only at the beginning and the end. `silent` counts connections that never got an answer.

| Connections | Idle | | Requests/s | CPU of the server per request, us | Slowest of 100, ms | Silent | Memory, MB |
|---:|---:|---|---:|---:|---:|---:|---:|
| 16 | 0 | Vow | 9,548 | 62 | 18 | 0 | 2 |
| | | Node | 961 | 728 | 258 | 0 | 576 |
| 64 | 0 | Vow | 8,539 | 65 | 78 | 0 | 2 |
| | | Node | 1,206 | 746 | 385 | 0 | 583 |
| 1000 | 0 | Vow | 3,596 | 121 | 670 | 0 | 2 |
| | | Node | 1,228 | 1,205 | 1,870 | 524 | 597 |
| 64 | 2000 | Vow | 1,898 | 345 | 191 | 0 | 3 |
| | | Node | 229 | 6,725 | 304 | 1,593 | 592 |

This is the middle of 3 runs of 2 seconds on 8 processors that also ran the client and other builds (load average 28 to 42), so
the rates say what is left under such a load and vary by a factor of three between runs. The CPU time in the last two rows contains
opening the 2000 idle connections.

## The page in a browser

`web/run.mjs` measures the table of js-framework-benchmark in a headless Chromium: Vow with `std/ui.vow`, the same
page by hand in JavaScript, and React and Preact where a copy is at hand. [`WEB.md`](WEB.md) has the numbers and how to
run it.

## Several processors

```sh
python3 bench/threads/run.py                          # 1, 2 and 4 processors, 15 runs of each
python3 bench/threads/run.py --cycles                 # also the cycles of all threads; needs perf
python3 bench/threads/run.py --threads 1,2,4,8 --runs 40 --langs vow,c
python3 bench/threads/run.py --langs vow,node,bun,deno --runs 10                          # Vow as WebAssembly with threads
python3 bench/threads/run.py --langs vow,node,bun,deno --runs 7 --apps start,pingpong --threads 2,4
```

Two programs in Vow, C (pthreads), Rust (`std::thread::scope`) and C# (`Parallel`), which use
as many threads as there are processors for the process; `run.py` allows each run 1, 2 or 4,
those that did least in the moment before.

- `threads/trees` is `apps/trees`, with four times as many trees: one large tree is made, walked
  and freed by several threads (a fork at each of its first levels), and then many small ones
  are, each by one.
- `threads/mandelbrot` is a loop over rows that take very different times.
- `threads/blocks` gives buffers of 1 to 32 KB back and takes new ones, on every thread at the same time (not in C#).
- `threads/start` and `threads/pingpong` are only in Vow, to compare its WebAssembly modules with the native program:
  one thread is started and heard from, and two threads hand a number to and fro 100,000 times over two channels, so that at
  each step one of them waits for the other.

`node`, `bun` and `deno` are the engines that run the program of `vow build --target wasm --threads`. Their times contain the
start of the engine and of its workers, which `threads/start` shows alone.

Every port divides the work as is usual in its language. C and Rust start a thread for each
fork and each loop, as many as there are processors, and take the next piece of a loop from an atomic
counter; Vow and C# have a pool. What is measured is wall time, the minimum over the runs, because
that is what threads are for, and the CPU time of all threads. Wall time suffers from
everything else the machine does, and more so with more threads: a program that waits for its
slowest thread waits for the busiest processor. So read a speed-up as a lower bound, and the
growth of the CPU time as what the threads cost. With `--cycles` each case also runs under
`perf stat`, which counts the cycles of all threads in user mode, whatever else ran in between.
When they stay the same, the threads do not disturb each other; that they wait for each other
is not in them.

## Rules of fairness

- The same algorithm, the same data structure shapes, the same input generator and the
  same sizes in every language. Inputs are generated inside the program; `wc` reads a file
  of 100 MiB that `run.py` makes, given as its argument, with reads of 64 KiB.
- `maps` and `sorting` are the exception: each language uses the hash map and the sort of its
  own standard library, so the algorithms differ. C has a sort (`qsort`) but no hash map;
  its port has one with open addressing, written for it. All sorts are hybrids of quicksort
  or merge sort; the result of Vow's is proved to be in order.
- Each port is written as a competent programmer of that language would write it for
  speed: bytes and flags are bytes in every language that has them. A port is never
  weakened to make Vow look better.
- Rust has no `unsafe`. C is ordinary code, without `restrict`.
- The tuned ports show how much of a ratio to `c-O2` or `rust` is only the way the plain
  port is written. They do the same work with the same algorithm on the same input, with the
  same output: no threads, intrinsics, inline assembly, precomputed answers or closed forms,
  no allocator of their own in `trees`, and safe Rust with the standard library only.
  Anything else goes: narrower integers, other layouts, branch-free or vectorisable loops,
  `restrict`, blocking, another order of the same steps, computed goto.
- The default flags of a release build: no `-march=native` (but for `c-native` and
  `c-O3-native`), no profile-guided optimisation, no runtime tuning variables.
- Every Vow array index is proved in bounds; a test added only for the checker is marked
  `// RUNTIME CHECK:`. No user `axiom`s. Every Vow program frees everything.
- All outputs must be byte-identical. A change of size is made in every language.
- Where Python would be too slow it runs a smaller size, given as an argument; its output
  is compared with the JavaScript port run at that size, and the tables mark it with `*`
  and leave it out of ratios and means.

## Stored functions

`python3 bench/stored/run.py` measures calls of stored functions (`std/fun.vow`) against function pointers in C and
`Box<dyn Fn>` in Rust, in about a minute.
