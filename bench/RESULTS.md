# Results

Seventeen programs, each written in every language and printing the same bytes in all of them, are the measure. The numbers are
CPU cycles in user mode, divided by those of plain C built with `clang -O3`: below 1 is faster than C. How they are measured, and the
rules for the sources, are in [`README.md`](README.md). **This first part is the state of version 0.1.0**, 24 December 2026; the parts
after it say how it got there, each with the compiler of its day.

- Written the obvious way, Vow takes **0.67** of the cycles of clang, and safe Rust 0.96. Vow is ahead of clang by more than 5% in 11 of
  the 17 programs, behind by more than 5% in 3 (`maps`, `json`, `queens`), and level in 3.
- Tuned by hand, Vow takes **0.27**, C 0.34 (0.29 with `-march=native`, for this processor only) and Rust 0.36. Vow is ahead of the
  tuned C in 11 of the 14 programs that have such a port in both, and behind in `nbody` and slightly in `json` and `wordcount`. With the vectors
  of `std/simd.vow` it is ahead in `nbody` and `json`, too.
- Every Vow program was built with all its proofs checked, and no read or write in it is tested for its bounds unless the source does so.

## Native programs

The least of 7 runs, one at a time on a machine with nothing else to do (`results/release.json`). "Native" is `-march=native`,
which Vow does not need, because its programs look for AVX2 when they start. "-" is where there is no such port: no change helped, or the program
measures a library. The mean counts the plain port there.

| App | Vow | Vow, tuned | Vow, named vectors | clang -O3, native | gcc -O2 | tuned C | tuned C, native | Rust | tuned Rust |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| life | 0.07 | 0.04 | - | 1.15 | 1.13 | 0.06 | 0.04 | 1.42 | 0.05 |
| blur | 0.24 | 0.18 | - | 0.48 | 1.91 | 0.31 | 0.25 | 0.34 | 0.27 |
| trees | 0.32 | 0.32 | - | 1.01 | 1.00 | 0.64 | 0.59 | 0.92 | - |
| matmul | 0.57 | 0.08 | - | 0.49 | 1.95 | 0.10 | 0.11 | 1.00 | 0.12 |
| sorting | 0.61 | - | - | 0.95 | 1.04 | - | - | 0.58 | - |
| saxpy | 0.64 | - | - | 0.71 | 4.89 | - | - | 1.14 | - |
| vm | 0.81 | 0.63 | - | 1.02 | 1.05 | 0.68 | 0.70 | 0.96 | 0.88 |
| sieve | 0.82 | 0.11 | - | 0.98 | 1.17 | 0.14 | 0.13 | 0.97 | 0.16 |
| nbody | 0.86 | 0.88 | 0.62 | 0.85 | 0.99 | 0.79 | 0.64 | 1.01 | 0.98 |
| wc | 0.88 | 0.05 | - | 1.02 | 0.92 | 0.07 | 0.06 | 0.95 | 0.05 |
| path | 0.92 | 0.60 | - | 1.05 | 1.08 | 0.63 | 0.67 | 0.91 | 0.63 |
| wordcount | 0.95 | 0.56 | - | 0.93 | 1.40 | 0.52 | 0.48 | 0.94 | 0.56 |
| editdist | 0.96 | 0.06 | - | 0.93 | 0.93 | 0.12 | 0.06 | 1.04 | 0.11 |
| mandelbrot | 1.01 | 0.24 | 0.24 | 0.95 | 0.98 | 0.38 | 0.21 | 1.00 | 0.37 |
| queens | 1.07 | 0.15 | - | 1.02 | 1.04 | 0.16 | 0.15 | 1.11 | 0.16 |
| json | 1.11 | 0.79 | 0.65 | 1.09 | 1.03 | 0.75 | 0.73 | 1.02 | 0.79 |
| maps | 1.61 | - | - | 1.08 | 1.06 | - | - | 2.00 | - |
| **geometric mean** | **0.67** | **0.27** | **0.58** | **0.90** | **1.24** | **0.34** | **0.29** | **0.96** | **0.36** |

**Where Vow loses.**

- `maps` takes 1.6 times the cycles of C, where the map is written for the program. Rust's own map takes 2.0 times.
- `sorting`: Rust's sort takes 5% fewer cycles than the one in Vow's library.
- Tuned ports: `nbody` takes 1.11 times the cycles of tuned C, unless it names its vectors (0.79 times). Compared with C
  for this processor alone, `mandelbrot` takes 1.10 and `wordcount` 1.16 times as many.
- Seven more programs use one module of the library each and are compared with Rust [below](#arm64-24-december-2026): Vow takes 1.4 times the
  cycles there, and twice as many for a queue.

The same program differs from run to run by 14% in the median, those that wait for memory (`trees`, `wordcount`) by half; the least of
them is what counts here. Differences of a few percent are noise.

## Languages with an engine

The least of 5 runs, two at a time (`results/release_engines.json`), relative to native clang -O3. The start of the engine, its compiler and its garbage
collector are included. The JavaScript is the same program for all three engines.

| App | Vow as Wasm | C# | Bun | Deno | Node |
|---|---:|---:|---:|---:|---:|
| life | 0.36 | 1.67 | 1.83 | 2.17 | 2.27 |
| trees | 0.55 | 0.80 | 0.99 | 0.78 | 0.89 |
| nbody | 0.80 | 1.20 | 2.08 | 1.61 | 1.62 |
| blur | 0.94 | 3.62 | 5.19 | 4.62 | 6.47 |
| sorting | 1.12 | 1.57 | 5.47 | 4.09 | 4.37 |
| mandelbrot | 1.22 | 1.20 | 1.09 | 1.24 | 1.21 |
| queens | 1.24 | 1.69 | 0.93 | 0.99 | 1.48 |
| matmul | 1.31 | 1.60 | 2.62 | 2.40 | 3.54 |
| wc | 1.40 | 1.49 | 1.32 | 1.91 | 1.62 |
| path | 1.48 | 1.65 | 1.38 | 1.35 | 1.51 |
| sieve | 1.48 | 1.54 | 1.49 | 1.49 | 1.72 |
| editdist | 1.54 | 2.72 | 1.41 | 2.09 | 3.87 |
| json | 1.57 | 2.26 | 2.92 | 3.01 | 3.22 |
| vm | 1.87 | 1.49 | 1.98 | 2.64 | 3.79 |
| wordcount | 2.00 | 1.99 | 3.58 | 3.28 | 4.03 |
| maps | 2.44 | 1.84 | 3.08 | 5.54 | 5.81 |
| saxpy | 2.67 | 6.60 | 11.57 | 12.38 | 16.00 |
| **geometric mean** | **1.27** | **1.81** | **2.23** | **2.36** | **2.82** |

## WebAssembly

The same run, under Node without what an empty module needs, relative to the plain C port built by clang -O2 for Wasm:

| App | Vow | Vow, tuned | clang -O3 -msimd128 | tuned C | JavaScript |
|---|---:|---:|---:|---:|---:|
| life | 0.08 | 0.06 | 1.04 | 0.09 | 1.07 |
| blur | 0.10 | 0.07 | 0.58 | 0.19 | 1.07 |
| saxpy | 0.16 | - | 0.28 | - | 1.13 |
| nbody | 0.25 | 0.46 | 0.87 | 0.53 | 0.57 |
| matmul | 0.46 | 0.07 | 0.70 | 0.24 | 1.35 |
| wc | 0.48 | 0.07 | 0.99 | 0.06 | 0.60 |
| sieve | 0.52 | 0.13 | 0.54 | 0.21 | 0.68 |
| editdist | 0.56 | 0.08 | 1.07 | 0.21 | 1.62 |
| vm | 0.62 | 0.56 | 1.00 | 0.94 | 1.39 |
| wordcount | 0.62 | 0.38 | 0.88 | 0.49 | 1.56 |
| trees | 0.63 | 0.72 | 1.06 | 0.74 | 1.14 |
| mandelbrot | 0.68 | 0.34 | 1.00 | 0.69 | 0.74 |
| sorting | 0.78 | - | 1.01 | - | 3.62 |
| path | 0.95 | 0.65 | 0.91 | 0.84 | 1.04 |
| queens | 0.99 | 0.17 | 1.00 | 0.15 | 1.26 |
| json | 1.03 | 0.79 | 1.01 | 0.70 | 2.32 |
| maps | 1.33 | - | 0.91 | - | 3.27 |
| **geometric mean** | **0.48** | **0.25** | **0.84** | **0.36** | **1.25** |

## Compiling, size and memory

Geometric means over the 17 programs. Vow checks every proof, with no cache; Rust's executables contain its standard library.

| | Vow | clang -O3 | Rust |
|---|---:|---:|---:|
| compiling, CPU seconds | 0.12 | 0.25 | 0.85 |
| size of the executable, KiB | 11 | 16 | 4394 |
| memory at most, MiB | 1.5 | 3.9 | 4.7 |

## How it got there

The parts from here on are older. What they say about speed was true of the compiler of their day.

## Ten programs, 22 December 2026

Ten programs, each printing the same bytes in every language. The numbers are CPU cycles
in user mode divided by those of plain C built with `clang -O2`: below 1 is faster than C.
How they are measured, and the rules for the sources, are in [`README.md`](README.md).

- Vow takes **0.87** of the cycles of clang -O2 in the geometric mean; safe Rust takes 1.06.
  Version 1 of the compiler took 2.52.
- Vow is ahead of clang in 6 of the 10 programs and ahead of Rust in 7. Ratios within about
  5% of each other (`sieve`, `editdist`, `queens`, `path` against clang; `json` and
  `wordcount` against Rust) are ties at the precision of this machine.
- Against the better of clang and Rust in each program, the mean is 0.90.
- **C and Rust tuned by an expert are about three times as fast as Vow** (0.28 and 0.32). That compares them with
  plain Vow; ports in Vow with the same ideas are [below](#tuned-programs-in-every-language-24-december-2026), and level.
- Every Vow program was built with all its proofs checked and has no run-time bounds
  checks. Building one took 0.04 to 0.19 CPU seconds.

### Vow, C and Rust

The minimum of 15 interleaved runs (`results/vow-c-rust.json`). The first column is version
1 of the compiler against clang in its own run of 5 (`results/baseline.json`).

| App | Vow, version 1 | Vow now | Rust |
|---|---:|---:|---:|
| trees | 1.58 | 0.37 | 0.89 |
| life | 2.79 | 0.60 | 1.33 |
| vm | 4.68 | 0.78 | 1.06 |
| json | 2.94 | 0.93 | 0.93 |
| sieve | 2.63 | 0.98 | 1.07 |
| editdist | 1.75 | 0.99 | 1.14 |
| queens | 1.47 | 1.04 | 1.14 |
| path | 1.98 | 1.04 | 0.89 |
| matmul | 4.63 | 1.19 | 1.04 |
| wordcount | 2.70 | 1.20 | 1.21 |
| geometric mean | 2.52 | 0.87 | 1.06 |

### The other languages

The minimum of 5 runs (`results/current.json`), again relative to clang -O2. In that run
Vow's own mean was 0.87 too. "Tuned" is `NAME.tuned.c` with clang -O3 and `NAME.tuned.rs`;
the same C with `-march=native` has a mean of 0.25, and plain C with clang -O3 0.99.

| App | gcc -O2 | C# | Bun | Deno | Node | Vow as Wasm | tuned C | tuned Rust |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| trees | 1.01 | 0.74 | 0.80 | 0.74 | 0.83 | 0.93 | 0.63 | 0.99 |
| life | 1.05 | 1.67 | 1.91 | 2.16 | 2.46 | 3.57 | 0.06 | 0.05 |
| vm | 1.06 | 1.40 | 1.85 | 2.53 | 3.62 | 8.30 | 0.66 | 0.88 |
| json | 0.92 | 1.93 | 3.01 | 2.66 | 3.06 | 2.70 | 0.62 | 0.72 |
| sieve | 1.09 | 1.43 | 1.36 | 1.31 | 1.84 | 2.31 | 0.16 | 0.17 |
| editdist | 0.88 | 2.72 | 1.42 | 2.27 | 3.97 | 3.13 | 0.11 | 0.11 |
| queens | 1.02 | 1.53 | 0.88 | 0.97 | 1.48 | 1.76 | 0.33 | 0.37 |
| path | 1.12 | 1.61 | 1.47 | 1.38 | 1.50 | 2.26 | 0.63 | 0.62 |
| matmul | 2.01 | 1.69 | 2.76 | 2.38 | 3.92 | 4.33 | 0.10 | 0.13 |
| wordcount | 1.54 | 1.97 | 3.79 | 3.75 | 4.17 | 3.90 | 0.58 | 0.61 |
| geometric mean | 1.14 | 1.59 | 1.72 | 1.81 | 2.39 | 2.85 | 0.28 | 0.32 |

The runtimes of C#, Bun, Deno and Node are included, with their start and JIT compiler.
Python takes 10 to 67 times Vow's cycles in the six programs it runs at full size, and is
left out of the table because the other four run at a smaller size.

### Floating point

`nbody` and `mandelbrot` were added with `f64` and measured on 23 December, in a run of their
own (`results/float.json`, the minimum of 5 runs, relative to clang -O2). They are not part of
the tables and means above, which are of the ten programs before them.

| App | Vow | Rust | gcc -O2 | C# | Bun | Deno | Node | Vow as Wasm | tuned C | tuned C, native | tuned Rust |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| nbody | 1.11 | 1.01 | 1.01 | 1.20 | 2.13 | 1.68 | 1.67 | 2.80 | 0.81 | 0.64 | 0.98 |
| mandelbrot | 1.01 | 1.00 | 0.98 | 1.19 | 1.10 | 1.25 | 1.22 | 1.19 | 0.45 | 0.24 | 0.38 |

In `nbody` clang, gcc and rustc do two of the three coordinates at once with vector
instructions, which Vow does not have. With that turned off in them, all are within 7% of each
other (millions of cycles, the minimum of 9 interleaved runs):

| App | Vow | clang -O2, scalar | gcc -O2, scalar | rustc -O3, scalar |
|---|---:|---:|---:|---:|
| nbody | 1278 | 1275 | 1231 | 1308 |
| mandelbrot | 691 | 687 | 673 | 687 |

Scalar is `-fno-vectorize -fno-slp-vectorize`, `-fno-tree-vectorize -fno-tree-slp-vectorize` and
`-C no-vectorize-loops -C no-vectorize-slp`. The machine code of the ten earlier programs did not
change by a byte when `f64` was added.

### Maps and sorting

Two programs that spend their time in the standard library (`results/library.json`, the
minimum of 5 runs, relative to clang -O2). They are not part of the means above, because every
language runs an algorithm of its own.

| App | Vow | gcc -O2 | Rust | C# | Bun | Deno | Node | Vow as Wasm | Python |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| maps | 1.48 | 1.08 | 1.95 | 1.70 | 3.16 | 5.23 | 5.82 | 2.62 | 12.06 |
| sorting | 0.64 | 0.97 | 0.58 | 1.78 | 5.65 | 3.84 | 4.04 | 1.02 | 9.56 |

- `maps` updates, looks up and removes numbers in a map of up to 250,000 keys. **Vow loses to C here.** Its map keeps
  the keys and the values in two vectors in the order in which they came, next to the index, so
  it needs two accesses to memory, one after the other, where the C port, whose table holds the entries
  themselves, needs one. A model of Vow's layout in C takes as long as Vow. Rust's `HashMap` hashes with SipHash, which
  resists keys chosen by an attacker; Vow's fixed hash and the one of the C port do not.
- `sorting` sorts 300,000 records by a number and then by a string. Vow's sort is a quicksort whose result is
  checked to be in order, with a heapsort behind it that bounds the worst case. It takes a tenth more cycles than
  Rust's `sort_unstable_by` and two thirds of glibc's merge sort.
- The Vow programs are 18 and 15 KiB and need the least memory of all, 12 and 18 MiB. Building one,
  with the library's proofs checked again, takes 0.3 and 1.2 CPU seconds.

### Compile time, size and memory

| | Vow | clang | Rust | C# | Node |
|---|---:|---:|---:|---:|---:|
| Compile, CPU seconds (Vow: with every proof checked) | 0.04 to 0.19 | 0.20 to 0.60 | 0.29 to 0.93 | 8.10 to 19.48 | - |
| File, KiB (without symbols) | 6 to 28 | 14 to 18 | 330 to 342 | 4 to 10 | - |
| Peak memory, MiB | 0.2 to 25.8 | 1.4 to 20.6 | 1.8 to 21.1 | 28.4 to 60.9 | 49.3 to 97.2 |

The range is over the ten programs. A C# assembly needs the .NET runtime, which is not
counted. Peak memory of `sieve` fell from 152 MiB to 19 MiB since version 1 and that of
`path` from 240 to 19, because flags and small numbers can now be stored in bytes.

### Reading the numbers

**Where Vow wins.** `trees` is allocation: Vow's allocator is compiled into the program,
while C and Rust call glibc's `malloc`. A faster `malloc` would narrow that gap. Without
`trees`, Vow's mean is 0.95. In `life` and `vm` Vow executes 5 to 10% more instructions
than clang's code from the plain C, but in 40% and 22% fewer cycles. The tuned C shows what
is still possible in `life` (0.06) when the loop is written so that it can be vectorised.

**Where Vow loses.** clang vectorises the inner loop of `matmul`; Vow had no vector
instructions in this run (see "Vector instructions" below). `wordcount` depends on the shared cache and varies most between runs (Vow's
slowest was 80% above its fastest, against 5 to 36% in the other programs); Vow and Rust are
both about 1.2 there. Rust is ahead in `path` (0.89 against 1.04). In `queens` Bun
(0.88) and Deno (0.97) are ahead of Vow, C and Rust.

**Wasm.** In this run the Wasm backend did not use the new optimiser yet (see "WebAssembly"
below). It ran under Node, including Node's start, and was slower than the JavaScript port under
Node in seven of the ten programs.

**What is not equal.**

- The machine was busy: a load of 50 to 70 on 12 logical CPUs, from other work. That is why
  the minimum is reported. The ratio of medians has a mean of 0.84 for Vow and 1.01 for Rust.
- The Vow sources of `life`, `path` and `wordcount` changed since version 1, because the
  language gained byte arrays and records in arrays. Their improvement is partly the
  source, not only the compiler.
- The Vow sources are plain, like the C and Rust ones; there was no expert-tuned Vow in this run.
- These are small programs without threads; [below](#several-processors-23-december-2026) are two with them.
- The proofs in these programs are about memory: every access is in bounds, everything is
  freed exactly once. That the answers are right is checked by comparing the outputs.

## Input and output, 23 December 2026

`wc` counts the lines, words and bytes of a file of 100 MiB, read 64 KiB at a time. The minimum of 7
runs (`results/wc.json`), relative to clang -O2, at a load of 13 to 24:

| Vow | gcc -O2 | clang -O3 | Rust | C# | Bun | Deno | Node | Python | Vow as Wasm | tuned C | tuned Rust |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0.84 | 0.87 | 0.97 | 0.89 | 1.41 | 1.29 | 1.88 | 1.51 | 2.84 | 1.34 | 0.06 | 0.05 |

All of them look at one byte at a time. Vow is ahead of plain C and Rust because its loop has no
branch that depends on the text; it was a fifth behind when it had one. The tuned ports look at
many bytes at once with vector instructions, which this version of Vow does not have. Python's port uses the string functions of its
runtime, which are written in C. Cycles are those in user mode: the 1600 reads of the file are not
counted, and are the same in every language.

The HTTP server (`http/run.py`, the best of 5 runs at a load of 60 to 80):

| | | requests per second | CPU of the server for a request: user | system |
|---|---|---:|---:|---:|
| One request at a time | Vow | 6,125 | 5.1 us | 28.7 us |
| | C | 13,883 | 3.9 us | 21.9 us |
| 16 requests at a time | Vow | 20,756 | 3.2 us | 16.3 us |
| | C | 14,982 | 3.5 us | 18.4 us |
| A connection for each | Vow | 4,574 | 10.7 us | 81.9 us |
| | C | 3,158 | 11.1 us | 94.6 us |

The requests per second say little here. Client and server take turns, so with this load they
measure when each got a processor: in an earlier run the first case gave 11,031 for Vow and
11,990 for C. The times of the server's processor are steadier. Both servers make the same system
calls, except that Vow asks for the time of the `date` field with one more, which C reads from memory
the kernel shares. Nearly all the time is the kernel's, and the two are equal within the noise,
except that Vow needs about 1.3 times the user time when requests come one at a time.

## Several processors, 23 December 2026

`threads/run.py --runs 20 --cycles` (`results/threads.json`) at a load of 11 to 26 on 12 processors. The time is the best of 20
runs, in milliseconds; the cycles are those of all threads in user mode, in 10^9, the fewest of
20 other runs.

| | | 1 processor | 2 | 4 | speed-up with 2 | with 4 | cycles with 1 | 2 | 4 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `trees` | Vow | 653 | 362 | 328 | 1.8 | 2.0 | 2.0 | 2.2 | 2.3 |
|  | C | 2,029 | 1,273 | 749 | 1.6 | 2.7 | 6.4 | 7.4 | 7.3 |
|  | Rust | 1,770 | 1,239 | 726 | 1.4 | 2.4 | 5.3 | 6.5 | 6.6 |
|  | C# | 2,653 | 2,335 | 2,634 | 1.1 | 1.0 | 6.8 | 5.3 | 6.5 |
| `mandelbrot` | Vow | 857 | 427 | 272 | 2.0 | 3.1 | 2.8 | 2.8 | 2.8 |
|  | C | 826 | 454 | 241 | 1.8 | 3.4 | 2.7 | 2.7 | 2.7 |
|  | Rust | 868 | 462 | 228 | 1.9 | 3.8 | 2.7 | 2.8 | 2.8 |
|  | C# | 2,055 | 652 | 438 | 3.2 | 4.7 | 6.3 | 3.5 | 3.3 |

- **`trees`**: Vow is the fastest with any number of processors, and **gains less from four than C
  and Rust do**: 2.0 times against 2.7 and 2.4. Four threads need 1.17 times the cycles of one,
  so at most 3.4 would be possible. In separate runs the four threads had equal shares of the work, and
  each was busy for 73 to 89% of the time; the rest it waited at the ends of the program's parallel
  steps, of which there are 13 in a third of a second. The machine adds to that: it is virtual, and
  the same work took a thread 230 to 820 ms from run to run.
- With one processor Vow needs a third of the time of C here, because its allocator is that much
  faster than `malloc`.
- C# does not gain at all in `trees`, with .NET's garbage collector for servers either. Why was not examined.
- **`mandelbrot`** allocates nothing. The cycles stay the same in Vow, C and Rust, so dividing the work costs
  nothing that can be measured. Vow gets 3.1 times as fast with four processors, C 3.4 and Rust 3.8. The
  speed-ups of C# are too good: with one processor its optimising compiler must wait for the program,
  which runs in a slower version meanwhile. With that turned off (`DOTNET_TieredCompilation=0`) one processor
  takes 1.1 s and 3.0 x 10^9 cycles, and four are 2.6 times as fast.
- Before the last change to the allocator, four threads needed a third more cycles than one in `trees`.
  The reason was not the lock but blocks that went from one thread to another and back.

### In WebAssembly, 24 December 2026

The same programs built with `--target wasm --threads`, run by Node 22.24, Bun 1.4.5 and Deno 2.9.9, and the native ones at the
same time (`results/wasm_threads.json`). The load was 24 to 62 on 12 processors, so all numbers are worse than above, and
differences below a third say little. The best of 10 runs, in milliseconds, with the start of the engine and of the workers:

| | | 1 processor | 2 | 4 | speed-up with 4 |
|---|---|---:|---:|---:|---:|
| `trees` | native | 782 | 666 | 527 | 1.5 |
|  | Node | 1,542 | 1,239 | 944 | 1.6 |
|  | Bun | 1,682 | 1,268 | 929 | 1.8 |
|  | Deno | 1,645 | 1,167 | 1,337 | 1.2 |
| `mandelbrot` | native | 888 | 538 | 364 | 2.4 |
|  | Node | 1,009 | 855 | 687 | 1.5 |
|  | Bun | 1,104 | 669 | 607 | 1.8 |
|  | Deno | 1,065 | 779 | 804 | 1.3 |

What a program pays before anything is faster (`start`, `pingpong`; 7 runs):

| | native | Node | Bun | Deno |
|---|---:|---:|---:|---:|
| Start a program, start a thread, hear from it: best, ms | 7 | 338 | 117 | 287 |
| 100,000 times to another thread and back: median with 4 processors, us for each | 22 | 35 | 40 | 24 |
| the best run with 4 processors, us for each | 17 | 27 | 37 | 21 |

- **`par let`** brings about as much as natively once the start is paid: without the 338 ms that Node needs for it, four processors
  are 2.0 times as fast as one in `trees`, and 1.9 times in `mandelbrot`. So a program that computes for less than a few tenths of a
  second is better off without threads, which is one reason why `par let` alone needs `--threads`.
- **A channel** where each value is waited for costs 1.1 to 1.8 times what it does natively. Nearly all of it is
  the system putting a thread to sleep and waking another, which is the same in both.

## Safety

[`safety/`](safety/README.md) builds one small program for each of 14 common mistakes in
Vow, C, C with sanitizers, Rust, C# and JavaScript. In Vow, 11 do not compile, the data race
among them. Three are not caught:

- an overflow that only makes a number wrong, unless the program states a bound for it;
- endless recursion that the optimiser turns into a loop (recursion that is only too deep
  stops with `stack overflow`);
- an endless loop in a `proc`. A `fn` must be total, so there it is an error.

## WebAssembly, 23 December 2026

`--target wasm` now has an optimiser of its own on top of the one for x86-64
([`docs/internals/wasm.md`](../docs/internals/wasm.md)). The minimum of 7 runs (`results/wasm.json`) at a load of
30 to 45. The first column is what the Vow module needs under Node, in millions of cycles; the
others are that of clang's module under Node, and of the JavaScript ports, as multiples of it, so
**above 1 Vow is faster**. "Own" is without what the same engine needs for an empty program, which
is 107 million cycles for a module and 69 for a script under Node. `wc` and `sorting` have become faster since
([below](#the-library-and-scalar-code-23-december-2026)).

| App | Vow | clang | clang, own | Node | Node, own | Bun | Deno | Vow, KB | clang, KB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| sieve | 598 | 1.68 | 1.83 | 1.14 | 1.25 | 0.98 | 1.01 | 3.3 | 2.3 |
| matmul | 2443 | 1.09 | 1.09 | 1.39 | 1.43 | 1.02 | 0.93 | 4.0 | 3.1 |
| json | 1109 | 1.02 | 1.02 | 2.10 | 2.26 | 2.01 | 1.96 | 15.7 | 10.5 |
| wordcount | 608 | 1.21 | 1.26 | 1.77 | 2.01 | 1.57 | 1.50 | 6.4 | 4.3 |
| vm | 1076 | 1.55 | 1.61 | 2.05 | 2.21 | 1.06 | 1.40 | 4.6 | 2.1 |
| trees | 987 | 1.29 | 1.33 | 1.31 | 1.39 | 1.29 | 1.16 | 6.1 | 3.5 |
| queens | 1248 | 0.95 | 0.95 | 1.19 | 1.24 | 0.73 | 0.77 | 3.9 | 2.1 |
| life | 753 | 2.09 | 2.27 | 2.16 | 2.41 | 1.61 | 1.93 | 3.9 | 3.2 |
| editdist | 890 | 1.67 | 1.76 | 2.60 | 2.87 | 0.97 | 1.43 | 5.7 | 3.1 |
| path | 1035 | 1.07 | 1.08 | 1.05 | 1.10 | 1.06 | 1.00 | 5.6 | 3.5 |
| nbody | 1544 | 2.19 | 2.28 | 1.24 | 1.29 | 1.56 | 1.23 | 10.7 | 3.7 |
| mandelbrot | 820 | 1.40 | 1.46 | 1.01 | 1.07 | 0.91 | 0.99 | 0.5 | 2.0 |
| wc | 1180 | 1.80 | 1.87 | 1.08 | 1.12 | 0.89 | 1.31 | 9.9 | 2.3 |
| maps | 3036 | 0.76 | 0.76 | 2.35 | 2.41 | 1.22 | 2.17 | 8.2 | 4.1 |
| sorting | 1109 | 0.92 | 0.91 | 2.48 | 2.68 | 3.23 | 2.19 | 6.7 | 3.4 |

Vow's modules are ahead of the JavaScript ports under Node in all 15 programs, and of clang's in 12.
`maps` and `sorting` measure the library, whose algorithms do more than the C ones here, as they do on
x86-64. Bun and Deno run the script of `queens` faster than Node does any of the modules, Deno is
ahead in `matmul`, and Bun, which starts in 8 million cycles, is slightly ahead in `sieve`, `editdist`,
`mandelbrot` and `wc` with the start included. `mandelbrot` and `path` are level with Node.

The modules are 1.2 to 4.3 times the size of clang's, except for `mandelbrot`. Together they are a
third smaller than what the compiler made before it had this optimiser.

## The library and scalar code, 23 December 2026

What faster library code and work on scalar code in the optimiser changed ([`docs/internals/speed.md`](../docs/internals/speed.md)).
Two runs, one after the other, with the compiler before and after (`results/speed.json`, the minimum of 9 runs, at a
load of 13 to 34). Millions of cycles, and ratios of them; clang and Rust are those of the second run, and clang's Wasm runs under
Node like Vow's. Start-up of Node is included.

| App | before | now | now / before | now / clang -O2 | now / Rust | Wasm before | now | now / before | now / clang's Wasm |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| sieve | 379 | 362 | 0.96 | 0.85 | 0.89 | 656 | 600 | 0.92 | 0.55 |
| matmul | 1113 | 997 | 0.90 | 1.05 | 1.06 | 2355 | 2120 | 0.90 | 0.82 |
| json | 731 | 722 | 0.99 | 0.97 | 0.99 | 1102 | 1045 | 0.95 | 0.94 |
| wordcount | 272 | 227 | 0.84 | 0.89 | 0.83 | 586 | 545 | 0.93 | 0.70 |
| vm | 458 | 465 | 1.01 | 0.79 | 0.77 | 1064 | 1102 | 1.04 | 0.69 |
| trees | 550 | 532 | 0.97 | 0.35 | 0.37 | 928 | 1041 | 1.12 | 0.88 |
| queens | 1003 | 1026 | 1.02 | 1.04 | 0.95 | 1224 | 1250 | 1.02 | 1.05 |
| life | 389 | 386 | 0.99 | 0.56 | 0.44 | 736 | 726 | 0.99 | 0.48 |
| editdist | 544 | 530 | 0.97 | 0.89 | 0.85 | 895 | 893 | 1.00 | 0.60 |
| path | 731 | 709 | 0.97 | 0.95 | 1.08 | 1010 | 1018 | 1.01 | 0.91 |
| nbody | 1257 | 1286 | 1.02 | 1.12 | 1.12 | 1525 | 1543 | 1.01 | 0.46 |
| mandelbrot | 696 | 696 | 1.00 | 1.01 | 1.01 | 808 | 811 | 1.00 | 0.71 |
| wc | 962 | 671 | 0.70 | 0.81 | 0.90 | 1155 | 1107 | 0.96 | 0.53 |
| maps | 2142 | 1940 | 0.91 | 1.52 | 0.79 | 3065 | 3196 | 1.04 | 1.39 |
| sorting | 908 | 411 | 0.45 | 0.65 | 1.10 | 1171 | 658 | 0.56 | 0.68 |
| geometric mean | | | 0.90 | 0.86 | 0.84 | | | 0.95 | 0.72 |

- Against clang the mean was 0.96 before, against Rust 0.96, and against clang's Wasm 0.76.
- The same binary of clang or Rust differs by up to 11% between the two runs, so ratios to the version before between 0.9
  and 1.1 say nothing by themselves. With the two compilers' programs run in turns, 30 to 40 times each, `sieve`,
  `trees`, `editdist`, `nbody` and `queens` were within 1.3% of the version before. The 1.12 of `trees` as Wasm did
  not come back: two copies of one module differed by 5% there, and the instructions are the same.
- Still behind clang: `maps`, for the reason [above](#maps-and-sorting), also as Wasm; `nbody`, which clang does with
  vector instructions; and `queens`, `matmul` and `mandelbrot`, by no more than the noise.
- Peak memory fell from 28 to 14 MiB in `wordcount` and from 8.0 to 3.2 in `json`, where C needs 13.1 and 4.6.
  The others need what they needed.
- Checking the proofs of the new sort costs a build of `sorting` about 0.7 CPU seconds more.

## Vector instructions, 23 December 2026

The compiler now turns loops into vector loops on its own, on x86-64 and in Wasm
([`docs/VECTORS.md`](../docs/VECTORS.md)). The minimum of 7 runs of all 17 programs
(`results/vectors.json`) at a load of 11 to 13, relative to clang -O2 with the plain C port. "Tuned" is
`NAME.tuned.vow`, `NAME.tuned.c` with clang -O3, and `NAME.tuned.rs`; "native" is
`-march=native`, which Vow does not need, because its programs look for AVX2 when they start. Where
there is no tuned port, the mean counts the plain one.

| App | Vow | Vow, tuned | clang -O3 | clang -O3 native | tuned C | tuned C, native | Rust | tuned Rust |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| sieve | 0.85 | - | 0.95 | 0.94 | 0.15 | 0.15 | 1.01 | 0.16 |
| matmul | 0.54 | 0.08 | 0.95 | 0.45 | 0.09 | 0.10 | 0.90 | 0.12 |
| json | 0.83 | - | 0.99 | 0.94 | 0.60 | 0.57 | 0.85 | 0.67 |
| wordcount | 1.04 | - | 0.89 | 0.91 | 0.59 | 0.57 | 1.06 | 0.59 |
| vm | 0.80 | - | 0.98 | 1.06 | 0.66 | 0.72 | 1.04 | 0.89 |
| trees | 0.35 | - | 0.94 | 0.99 | 0.64 | 0.61 | 0.93 | - |
| queens | 1.02 | - | 0.98 | 0.97 | 0.33 | 0.33 | 1.07 | 0.37 |
| life | 0.07 | 0.04 | 0.96 | 1.09 | 0.06 | 0.03 | 1.31 | 0.05 |
| editdist | 0.94 | 0.05 | 1.03 | 0.87 | 0.11 | 0.06 | 1.01 | 0.11 |
| path | 0.98 | - | 0.98 | 0.97 | 0.61 | 0.65 | 0.89 | 0.63 |
| nbody | 1.10 | 0.91 | 0.99 | 0.84 | 0.79 | 0.65 | 0.99 | 0.97 |
| mandelbrot | 1.02 | 0.39 | 1.01 | 0.95 | 0.39 | 0.25 | 1.00 | 0.37 |
| wc | 1.29 | 0.04 | 1.01 | 0.99 | 0.07 | 0.06 | 0.97 | 0.05 |
| maps | 1.62 | - | 0.99 | 1.08 | - | - | 1.91 | - |
| sorting | 1.25 | - | 0.98 | 0.98 | - | - | 0.60 | - |
| blur | 0.21 | - | 0.97 | 0.51 | 0.32 | 0.25 | 0.35 | 0.28 |
| saxpy | 0.70 | - | 1.02 | 0.69 | - | - | 0.99 | - |
| geometric mean | 0.72 | 0.41 | 0.98 | 0.87 | 0.35 | 0.31 | 0.95 | 0.37 |

- **The loops over arrays and bytes reach the tuned C with clang -O3.** Vow's best port takes 0.90
  of its cycles in `matmul`, 0.76 in `life`, 0.53 in `editdist`, 1.00 in `mandelbrot`, 0.59 in `wc`,
  0.66 in `blur` and 0.68 in `saxpy`. With `-march=native` clang is ahead in `life` (Vow takes 1.26
  times as many) and `mandelbrot` (1.56 times), behind in the others or level.
- **`nbody` does not**: 1.16 of the tuned C, 1.41 with `-march=native`. It has no long loops. clang
  joins the assignments for two or four coordinates into one instruction, which Vow does not
  do. The tuned port does the ten square roots and divisions in a vector loop.
- In `life` and `matmul` the plain port, written the obvious way, has the vector instructions
  already: 0.13 and 0.49 of the cycles it took before. In `editdist`, `mandelbrot`, `wc` and `nbody`
  the obvious loop carries something from turn to turn, in C as in Vow, and the tuned port is
  another loop.
- `mandelbrot` with AVX2 is held back by one loop of vectors for each iteration of 16 points, where
  clang keeps the points in registers from one iteration to the next.
- The programs without such loops stayed as they were: `json` takes 1% fewer instructions than without
  vectors, `sorting` 2% and `wordcount` 5% more, because short strings are compared with a few
  more. Their cycles changed by less than they vary from run to run.

In WebAssembly, under Node and without what an empty module needs, relative to the plain C port with
clang -O2:

| App | Vow | Vow, tuned | clang -O3 -msimd128 | tuned C, -msimd128 | JavaScript |
|---|---:|---:|---:|---:|---:|
| sieve | 0.58 | - | 0.58 | 0.22 | 0.84 |
| matmul | 0.47 | 0.07 | 0.66 | 0.25 | 1.35 |
| json | 1.04 | - | 0.99 | 0.73 | 2.24 |
| wordcount | 0.73 | - | 0.84 | 0.51 | 1.66 |
| vm | 0.62 | - | 0.93 | 0.87 | 1.34 |
| trees | 0.80 | - | 1.03 | 0.77 | 1.22 |
| queens | 1.01 | - | 0.96 | 0.43 | 1.22 |
| life | 0.08 | 0.05 | 0.99 | 0.10 | 1.11 |
| editdist | 0.57 | 0.07 | 1.04 | 0.21 | 1.60 |
| path | 0.88 | - | 0.96 | 0.91 | 1.01 |
| nbody | 0.46 | 0.46 | 0.89 | 0.54 | 0.58 |
| mandelbrot | 0.69 | 0.49 | 1.00 | 0.53 | 0.76 |
| wc | 0.54 | 0.08 | 0.99 | 0.08 | 0.61 |
| maps | 1.44 | - | 1.02 | - | 3.33 |
| sorting | 1.24 | - | 0.93 | - | 3.20 |
| blur | 0.09 | - | 0.57 | 0.19 | 1.02 |
| saxpy | 0.16 | - | 0.27 | - | 1.08 |
| geometric mean | 0.52 | 0.35 | 0.82 | 0.39 | 1.26 |

With the plain ports Vow is ahead of clang's module with `-msimd128` in 12 of the 17 programs and level
in `sieve`; clang is ahead in `json`, `queens`, `maps` and `sorting`. With the tuned ports Vow is
ahead in all that have one in Vow but `wc`, where it is 9% behind.

## Straight-line code and registers, 24 December 2026

What is done twice next to each other is now done at once
([`docs/VECTORS.md`](../docs/VECTORS.md#which-straight-line-code)), loops with a few known turns are written out, and a value may
stay in a register that rare calls destroy
([`docs/internals/speed.md`](../docs/internals/speed.md#6-the-optimiser)). The tuned ports of `life` and
`mandelbrot` were changed to use the registers as clang's code for the C ports does. Millions of cycles, the lower
quartile of 25 interleaved runs at a load of about 35; the same executable differs by 3% from one series to the next.

| App | before | now | | clang -O2 | tuned C, native |
|---|---:|---:|---:|---:|---:|
| nbody | 1291 | 1003 | -22% | 1152 | 744 |
| mandelbrot, tuned | 264 | 170 | -36% | - | 148 |
| life, tuned | 29.2 | 21.7 | -26% | - | 22.7 |
| deque | 2171 | 1853 | -15% | - | - |
| wordcount | 302 | 272 | -10% | 273 | - |
| sorting | 442 | 427 | -3% | - | - |

Of the other 24 executables `gzip` and the tuned `nbody` take 5% fewer instructions, `base64` 3% and `bigint` 2%, and the first three
of these 1 to 4% fewer cycles. The rest take as many instructions as before or up to 2% fewer, except `queens` (1.4% more), `path` (0.6%),
`ordmap` (0.5%) and `regex` (0.4%), and as many cycles. As WebAssembly under Node, with what an empty module needs, `nbody` takes 925 million
cycles instead of 1565, and the others what they took.

Of [`std/crypto`](../docs/TLS.md#speed), ChaCha20-Poly1305 takes 14% fewer cycles (5.6 instead of 6.5 per byte, for 16,384 bytes
at a time); the other ciphers, the hashes, the curves and RSA as many as before.

The tuned C for `nbody` takes four numbers at once with `-march=native`, which Vow only does in loops.

## Stored functions, 24 December 2026

`python3 bench/stored/run.py`: per call of a stored function, in a loop that picks one of eight, the least of five
runs. C has a struct with a function pointer and a pointer to what it holds, Rust a `Box<dyn Fn>`.

| | Vow | C (clang -O2) | Rust |
|---|---:|---:|---:|
| made in one place | 5.0 cycles, 17 instructions | 7.3, 17 | 7.5, 18 |
| the same with a call that is known, for comparison | 4.8, 16 | | |
| eight places, called in turn | 8.5, 22 | 13.0, 15 | 8.6, 16 |
| eight places, in random order | 44.9, 26 | 29.2, 17 | 33.9, 18 |

`std/fun.vow` compares the number of the place instead of jumping to an address. With one place nothing is left to compare,
and the body is compiled into the caller. With several, a processor guesses the comparisons well when
the order repeats. When it does not, up to three guesses for eight places can go wrong where a jump
has one: 1.5 times the cycles of C.

## Tuned programs in every language, 24 December 2026

Eight programs whose C and Rust ports were tuned by hand now have a port in Vow with the same ideas (`NAME.tuned.vow`; its header
says which). Every proof in them is checked, with no axiom of their own and no access that is not proved to be in bounds. Where a
test at run time was cheaper than a proof, the source says so (`RUNTIME CHECK`): in `json`, `sieve` and `wordcount`.

Millions of cycles, the lower quartile of 11 interleaved runs at a load of 13 to 38 (`results/tuned.json`). "Native" is
`-march=native`, which Vow does not need to be told.

| App | Vow, plain | Vow, tuned | tuned C, clang -O3 | tuned C, native | tuned Rust |
|---|---:|---:|---:|---:|---:|
| queens | 1045 | 153 | 152 | 143 | 150 |
| wordcount | 265 | 156 | 156 | 150 | 170 |
| path | 711 | 455 | 471 | 505 | 464 |
| json | 750 | 520 | 504 | 490 | 578 |
| sieve | 401 | 56 | 69 | 69 | 79 |
| vm | 480 | 386 | 400 | 419 | 529 |
| trees | 552 | 559 | 995 | 1023 | - |
| blur | 102 | 82 | 132 | 108 | 117 |
| mean, of plain C with clang -O2 | 0.69 | 0.34 | 0.40 | 0.39 | 0.45 |

(For `trees`, which has no tuned port in Rust, the mean counts the plain one. It allocates with `malloc` in C. The C and Rust ports of
`queens` tried each free column; now they take the lowest free bit, too, which more than halved their cycles.)

As WebAssembly under Node, without the start of the engine; C with clang `-O3 -msimd128`:

| App | Vow, plain | Vow, tuned | tuned C |
|---|---:|---:|---:|
| queens | 1149 | 199 | 186 |
| wordcount | 429 | 250 | 350 |
| path | 931 | 712 | 912 |
| json | 1046 | 789 | 706 |
| sieve | 535 | 137 | 233 |
| vm | 989 | 818 | 1436 |
| trees | 970 | 928 | 877 |
| blur | 245 | 183 | 474 |

**Where Vow is behind.**

- `json` is 3% behind clang -O3 (in its best run 2% ahead), with as many instructions (1355 million) and 10% more branches guessed
  wrong. As WebAssembly it is 12% behind, with 8% more instructions.
- `queens` is 7% behind `-march=native`, where clang picks the lowest bit of a number and takes it off with one instruction each (`blsi`,
  `blsr`). Vow makes programs for every x86-64 processor and looks for AVX2 only.
- `wordcount` is level, but executes 17% more instructions than C. The time goes to one load, which waits for the shared cache in both;
  in its best run, when the cache was free, C was up to 10% ahead.
- `trees` as WebAssembly: 6%. A pointer has 4 bytes in C there, so its nodes are smaller; a word of Vow has 8.

**What it took.** The first versions of `wordcount`, `json` and `vm` were 5 to 25% behind clang. The compiler learned to
keep a value in different places in different loops, to keep a product or an address in place of a number that is only multiplied, to
make displacements short, to see a test of bits as a case, and to sum under a condition with vector instructions; the language got
`i64.ctz`. [`docs/internals/speed.md`](../docs/internals/speed.md#6-the-optimiser) says what each of them brought. Of the 24 plain
ports `deque` takes 9% fewer cycles by that, and the others what they took.

Checking all proofs and compiling takes 0.03 to 0.13 CPU seconds, and 1.2 for `json`, which proves of 24 places that they are inside
the text.

## ARM64, 24 December 2026

The same programs on an Apple M4 with the power adapter connected and no other work but that of an idle desktop: millions of cycles, the least of 11
interleaved runs, one at a time (`results/arm64.json`), measured again on 25 December. They include the kernel's share of each process, unlike those from Linux. "-" is
where there is no such port; the mean counts the plain one there.

| App | Vow, plain | Vow, tuned | Vow, named vectors | clang -O2 | clang -O3 | tuned C | Rust | tuned Rust |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| sieve | 124 | 35 | - | 112 | 112 | 36 | 129 | 41 |
| matmul | 313 | 68 | - | 293 | 293 | 58 | 290 | 68 |
| json | 347 | 267 | 368 | 361 | 366 | 294 | 348 | 287 |
| wordcount | 128 | 95 | - | 120 | 120 | 97 | 119 | 96 |
| vm | 290 | 265 | - | 486 | 484 | 239 | 528 | 537 |
| trees | 212 | 205 | - | 806 | 801 | 842 | 920 | - |
| queens | 774 | 116 | - | 773 | 781 | 106 | 758 | 108 |
| life | 37 | 21 | - | 426 | 426 | 22 | 628 | 21 |
| editdist | 509 | 31 | - | 505 | 509 | 30 | 506 | 29 |
| path | 297 | 278 | - | 313 | 315 | 282 | 351 | 285 |
| nbody | 523 | 701 | 530 | 651 | 592 | 465 | 771 | 698 |
| mandelbrot | 530 | 145 | 145 | 497 | 497 | 148 | 528 | 136 |
| wc | 49 | 50 | - | 158 | 158 | 46 | 408 | 56 |
| maps | 406 | - | - | 422 | 421 | - | 326 | - |
| sorting | 123 | - | - | 163 | 163 | - | 90 | - |
| blur | 67 | 52 | - | 66 | 66 | 51 | 56 | 49 |
| saxpy | 162 | - | - | 157 | 157 | - | 158 | - |
| mean, of clang -O3 | 0.71 | 0.40 | 0.66 | 1.00 | 1.00 | 0.42 | 1.06 | 0.44 |

Over the 14 programs that have a tuned port in Vow, the tuned ones take 0.33 of the cycles of plain C in Vow, 0.35 in C and 0.39 in Rust.
Two thirds of the executables stay within 3% from run to run. Those of `sieve` wait for memory, and take up to twice as long in a bad one;
`wc` reads a file of 100 MiB, and its cycles changed by a tenth between two sets of runs, in C as in Vow.
[`arm64.md`](../docs/internals/arm64.md#speed) says where the differences between plain Vow and clang come from.

The programs for one module of the library each, against the crates that people use for it or Rust's own library, measured in the same
way (`results/arm64_library.json`; Vow on 25 December, Rust the day before, when the compiler of that day gave the same numbers for Vow on
both, but for 4% in `ordmap`; `heap` and `ordmap` wait for memory, and their cycles changed by up to 7% between sets of runs on the 25th):

| App | Vow | Rust | Vow / Rust | instructions | memory, MiB |
|---|---:|---:|---:|---:|---:|
| base64 | 947 | 596 | 1.59 | 1.63 | 5 and 5 |
| regex | 2111 | 1137 | 1.86 | 1.83 | 28 and 77 |
| gzip | 3644 | 2837 | 1.28 | 0.96 | 10 and 63 |
| bigint | 1138 | 987 | 1.15 | 1.12 | 2 and 6 |
| heap | 1618 | 1622 | 1.00 | 1.60 | 24 and 27 |
| ordmap | 1909 | 1620 | 1.18 | 1.21 | 27 and 27 |
| deque | 1157 | 779 | 1.49 | 2.10 | 17 and 10 |
| geometric mean | | | 1.34 | | |

**Where Vow is behind most.**

- `deque`, 1.5 times Rust, and 1.7 in the median, as its runs differ by a sixth: `std/deque.vow` is two vectors back to back, so a value that goes in at one end and out at the other is moved
  from one to the other in between, one at a time, with both lengths written back. Rust has a ring.
- `regex`, 1.9 times, and 3.7 for the dates in it: every search first reads the text from its end and notes a state for each byte. In the
  copy of this loop where most of the time goes, the allocator leaves the counter in memory, which is loaded four times for each byte; on
  x86-64, too. For whole lines with a word (`errors`), which is looked for with vectors first, Vow takes 0.36 of Rust's cycles.
  [Since then](#the-library-on-x86-64-25-december-2026) it reads the text once.
- `base64`, 1.6 times: it makes the letters by arithmetic, eight at a time, and asks for room in front of each word. Rust has tables
  and a buffer whose length is known.
- Of the tuned ports, `nbody` takes 1.5 times what tuned C takes, though with named vectors 1.14, and `matmul` 1.17. In `nbody` every step stores
  the positions and loads them again, because the vectors that hold them could overlap for all the compiler knows; with that knowledge
  given to it by hand it gained at most 9%.
- `gzip` takes 3% more cycles than the day before. The threads' allocator is larger, and the budget for inlining is one for the whole program.

None of the first three is special to ARM64: the library and the allocator are the same everywhere.

**What changed on 25 December**, in 41 interleaved runs of the compiler before and after (the least, in millions of cycles). The others moved by
less than 2%, but for `sieve`, whose runs differ by more than that.

| App | before | after | why |
|---|---:|---:|---|
| `wc` | 59.6 | 46.3 | counts of bytes are added in bytes, and widened after some rounds |
| `wc`, tuned | 69.0 | 47.8 | the same |
| `matmul`, tuned | 81.7 | 67.7 | products are added in one instruction, and pairs of words loaded as one register |
| `blur` | 70.6 | 66.8 | shifts that round, in one instruction |
| `blur`, tuned | 59.7 | 51.9 | the same |
| `bigint` | 1,178 | 1,136 | came with the change for `wc`; by which part of it was not examined |
| `gzip` | 3,522 | 3,640 | see above |

`deque` came down later that day, from 1,582 to 1,313 (the median of 12 interleaved runs): two words are loaded one by one if one of them was just
stored. No other program changed by more than 1.5% with that.
`maps` executes 8% fewer instructions with the changes to the optimiser made for x86-64 (next section), 582 and not 629 million, and takes 4 to 5% fewer cycles
(17 interleaved runs). The other programs take what they took. The tables above were measured before.

**Threads** (the programs of `bench/threads/`, with the number of threads written into the source, as macOS cannot take processors away from a process).
The best wall time of 13 interleaved runs, in milliseconds, at a load of 4 on 10 processors, 4 of them fast ones. `blocks` allocates and frees
blocks of 1 to 32 KB, `trees` small ones.

| | | 1 thread | 2 | 4 | 8 |
|---|---|---:|---:|---:|---:|
| `blocks` | Vow, before | 126.9 | 234.9 | 257.4 | 379.0 |
|  | Vow | 20.9 | 12.7 | 8.4 | 8.7 |
|  | C | 70.8 | 90.9 | 90.4 | 62.5 |
|  | C with jemalloc | 50.2 | 27.5 | 16.1 | 13.2 |
|  | Rust | 75.1 | 96.4 | 88.9 | 63.0 |
| `trees` | Vow, before | 249.5 | 133.0 | 72.4 | 61.6 |
|  | Vow | 252.0 | 132.3 | 72.4 | 61.1 |
|  | C | 797.3 | 464.6 | 250.5 | 229.0 |
|  | C with jemalloc | 774.5 | 384.7 | 195.6 | 133.4 |
|  | Rust | 903.8 | 528.8 | 338.8 | 250.6 |

## x86-64, 25 December 2026

The optimiser and the code generator for x86-64 before and after the work in
[`docs/internals/speed.md`](../docs/internals/speed.md#x86-64-25-december-2026) and
[`docs/VECTORS.md`](../docs/VECTORS.md#which-straight-line-code). The sources are the same. Cycles divided by those of plain C with `clang -O3`, the lower
quartile of 17 to 22 interleaved runs (`results/x86.json`). Other work kept the machine at a load of 40 to 70 for its 12 logical
processors, so the numbers compare the columns here, not this table with the first one.

| App | Vow, before | Vow | Rust | Vow tuned, before | Vow, tuned | tuned C | tuned C, native | tuned Rust |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| life | 0.06 | 0.06 | 1.24 | 0.03 | 0.03 | 0.04 | 0.03 | 0.04 |
| blur | 0.26 | 0.26 | 0.35 | 0.20 | 0.20 | 0.34 | 0.27 | 0.28 |
| trees | 0.31 | 0.32 | 0.76 | 0.29 | 0.31 | 0.59 | 0.63 | - |
| sorting | 0.54 | 0.52 | 0.47 | - | - | - | - | - |
| matmul | 0.53 | 0.53 | 1.00 | 0.08 | 0.08 | 0.09 | 0.10 | 0.13 |
| saxpy | 0.60 | 0.62 | 1.04 | - | - | - | - | - |
| wc | 0.66 | 0.65 | 1.11 | 0.04 | 0.04 | 0.06 | 0.06 | 0.04 |
| path | 1.01 | 0.71 | 0.89 | 0.61 | 0.61 | 0.58 | 0.62 | 0.60 |
| nbody | 0.78 | 0.76 | 0.96 | 0.88 | 0.84 | 0.76 | 0.68 | 0.91 |
| json | 0.84 | 0.83 | 0.96 | 0.72 | 0.71 | 0.70 | 0.72 | 0.79 |
| vm | 0.84 | 0.83 | 1.01 | 0.67 | 0.66 | 0.69 | 0.70 | 0.77 |
| mandelbrot | 0.98 | 0.98 | 1.00 | 0.23 | 0.23 | 0.38 | 0.21 | 0.32 |
| sieve | 0.95 | 1.00 | 1.13 | 0.17 | 0.18 | 0.21 | 0.19 | 0.24 |
| wordcount | 1.06 | 1.02 | 1.18 | 0.64 | 0.63 | 0.63 | 0.61 | 0.68 |
| queens | 1.02 | 1.02 | 1.05 | 0.14 | 0.14 | 0.14 | 0.14 | 0.14 |
| editdist | 1.27 | 1.27 | 0.91 | 0.05 | 0.05 | 0.10 | 0.05 | 0.08 |
| maps | 1.55 | 1.33 | 2.28 | - | - | - | - | - |
| **geometric mean** | **0.65** | **0.63** | **0.95** | **0.26** | **0.25** | **0.33** | **0.29** | **0.34** |

- `path` takes 0.70 of the cycles it took and is ahead of Rust; `maps` takes 0.86. The tuned `nbody` takes 0.95 and the plain one 0.97 (with 13% fewer
  instructions, because four numbers go at once). `json` and the tuned `wordcount` take 2 and 7% fewer instructions, and about as many cycles.
- The others take what they took. `trees` waits for memory: the same executable differs by a third from run to run, and the medians of
  36 more runs were 0.99 for the plain and 1.03 for the tuned port, with 1% fewer instructions.
- `editdist` was level with C on the quiet machine of the first table and takes 1.27 times as many here, before and after. Its inner loop is the
  same code as it was. Why a busy machine slows it more than C's is not known.
- **Behind C**: `maps` (1.33), the tuned `nbody` (1.11 of tuned C, and level when it names its vectors:
  0.66 against 0.68 for C compiled for this processor), and `path` (1.05 of tuned C).
- `sums.array` of [`std/sums.vow`](../docs/LIBRARY.md#stdsumsvow) adds 4,096 floats in 0.13 of the cycles of a plain loop.
- Checking and compiling the 41 sources in `bench/apps` takes 0 to 5% more instructions than before, and 10% for the tuned `trees`, the
  most.

## The library on x86-64, 25 December 2026

`std/encoding.vow`, `std/regex.vow`, `std/json.vow`, `std/float.vow`, `std/csv.vow` and `std/deque.vow` before and after, by the same compiler.
User cycles, the least of 2 to 5 interleaved runs, with a load of 8 to 28 from other work: differences below a tenth mean nothing.
All programs of a row print the same.

The programs in `apps/`, in millions of cycles:

| App | before | now | Rust | now / Rust |
|---|---:|---:|---:|---:|
| base64 | 1602 | 663 | 984 (`base64` 0.22) | 0.67 |
| regex | 3101 | 1313 | 2043 (`regex` 1) | 0.64 |
| deque | 1351 | 1403 | 1099 (`VecDeque`) | 1.28 |

`deque` takes 17% fewer instructions and as many cycles. The other two in every mode, in parts of the cycles
that they took before:

| App | AVX2 | x86-64 without AVX2 | `--no-simd` | WebAssembly in Node |
|---|---:|---:|---:|---:|
| base64 | 0.41 | 0.63 | 0.90 | 0.62 |
| regex | 0.42 | 0.55 | 0.60 | 0.59 |

200 times 1 MB, with a sum over the results (about 129) in each number:

| | before | now | crates |
|---|---:|---:|---|
| `encoding.base64` | 789 | 314 | `base64` 447, `base64-simd` 0.8 199 |
| `encoding.unbase64` | 1088 | 383 | `base64` 418, `base64-simd` 187 |
| `encoding.hex` | 708 | 266 | `faster-hex` 0.10 244, `hex` 0.4 3547 |
| `encoding.unhex` | 705 | 328 | `faster-hex` 301, `hex` 7337 |
| UTF-8, characters of 1 to 4 bytes | 1359 | 123 | `simdutf8` 0.1 46, Rust's own 1209 |
| UTF-8, all ASCII | 44 | 16 | `simdutf8` 15 |

Base64 with a table of 16 bytes (`shuffle`) took 183 and 168 with AVX2, but 2.5 times as many as before without it and 7 times with
`--no-simd`. A program cannot see which it runs on, so the library has the one way that is no slower anywhere.

Twenty times one document of 2.2 to 2.6 MB, against `serde_json` 1 with its `Value`:

| | read: before | now | serde_json | write: before | now | serde_json |
|---|---:|---:|---:|---:|---:|---:|
| records, mostly text | 1047 | 905 | 1230 | 429 | 408 | 359 |
| the same, indented | 946 | 939 | 1290 | 348 | 370 | 315 |
| pairs of floats with 15 digits | 995 | 794 | 923 | 956 | 863 | 371 |
| whole numbers | 531 | 329 | 274 | 421 | 245 | 169 |

`simdjson`, `fast_float` and a crate for CSV were not on the machine, so nothing here says how Vow compares with them. Reading 6 MB of
CSV ten times takes 670 (730 before), and 3407 with the module `csv` of Python, which is written in C.
`maps` was level with C before and is as it was. [`docs/VECTORS.md`](../docs/VECTORS.md#what-it-brings) has the regular expressions.

## Regular expressions, 27 December 2026

`std/regex.vow` before and after, by the same compiler, and the crate `regex` 1.13.2 of Rust. All matches in the log of 4.7 MB that
`apps/regex` makes, five times, without making it: millions of instructions, and of cycles as the least of several runs. The machine had a load of
40 to 60 from other work, so cycles that differ by a tenth say nothing. All programs of a row find the same matches.

| Expression | before | now | Rust |
|---|---:|---:|---:|
| `([0-9]{4})-([0-9]{2})-([0-9]{2})` | 435, 131 | 283, 95 | 379, 113 |
| `[0-9A-Za-z_]+` | 1995, 663 | 242, 85 | 3842, 1127 |
| `[a-z0-9.]+@[a-z0-9]+\.(com\|org)` | 129, 36 | 96, 38 | 85, 31 |
| `(?m)^.*ERROR.*$` | 39, 16 | 24, 13 | 191, 155 |
| `[a-z]+ing\b` | 673, 186 | 652, 203 | 622, 285 |
| `timeout\|cache\|request [a-z]+` | 845, 262 | 776, 263 | 777, 313 |

Three times the same text with `regex.fold`, which gives the groups, too:

| Expression | before | now |
|---|---:|---:|
| `([0-9]{4})-([0-9]{2})-([0-9]{2})` | 939, 202 | 349, 112 |
| `[a-z]+ing\b` | 1153, 305 | 438, 144 |
| `\w+@\w+\.com` | 235, 57 | 54, 20 |
| `\w+` | 6052, 1621 | 1236, 363 |

One `regex.is_match`, in instructions; the last four on a line of a log with 55 bytes:

| Expression and text | before | now |
|---|---:|---:|
| `^[a-z]+@[a-z]+\.com$`, `ann@example.com` | 2014 | 241 |
| `^\d{4}-\d{2}-\d{2}$`, `2025-12-25` | 1451 | 185 |
| `^[a-z]+$`, `hello` | 145 | 135 |
| `foo.*bar`, `foo and bar` | 1363 | 181 |
| `^$`, nothing | 52 | 83 |
| `timeout\|cache\|request` | 1024 | 558 |
| `user=(\w+)` | 1304 | 376 |
| `([0-9]{4})-([0-9]{2})` | 1261 | 136 |
| `ERROR` | 872 | 151 |

[`docs/VECTORS.md`](../docs/VECTORS.md#what-it-brings) has 15 expressions on C headers. Compiling an expression takes 1.1 to 1.7 times the
instructions that it took (`(\w+)@(\w+)\.com`: 310,000 for 209,000), because the table for the groups is made then, too. Checking the module without
a cache takes 18.4 G instructions, and took 16.8 G.

## Containers, sorting and numbers, 26 December 2026

The library before and after, by the same compiler, on x86-64 with AVX2 and a load of up to 57 from other work. Millions of instructions and of cycles, the least of 2 to 5
interleaved runs. All programs of a row print the same.

| | before | now | Rust | now / Rust, cycles |
|---|---:|---:|---:|---:|
| `heap` | 3362 / 10880 | 3391 / 6395 | 2064 / 9079 | 0.70 |
| `ordmap` | 2422 / 9806 | 2490 / 7684 | 1717 / 7526 | 1.02 |
| 5,000,000 numbers sorted, `sort.vec`, then `sorted.vec` | 3996 / 1686 | 2093 / 594 | 3399 / 1299 | 0.46 |
| `bigint`, 300,000 bits multiplied | 539 / 165 | 282 / 81 | 393 / 145 | 0.56 |
| 2,000,000 quotients of 128 by 64 bits | 3884 / 1333 | 443 / 270 | | |

Rust has `BinaryHeap`, `BTreeMap`, `sort_unstable` and the crate `num-bigint`. The cycles of `heap` and `ordmap` are waiting for memory and change by up to a fifth
between sets of runs. A heap of 300,000 strings takes 1392 million cycles, 2451 before.

A number with a million decimal digits, in millions of instructions:

| | before | now |
|---|---:|---:|
| as a power | 821 | 243 |
| printed | 4368 | 1487 |
| read | 6934 | 2634 |
| divided | 2528 | 1195 |

`json.parse` of a number with 20 digits takes 2,200 instructions, 43,350 before. `maps`, `deque` and `sorting` are as they were.

## Sums without a test, 27 December 2026

Since version 0.2.0 a sum that is not proved to fit stops the program when it does not. With `overflow wrap` in `vow.pkg` the same sources take
what they took on 25 December, so all of the difference was these tests: most of it because a loop with one is no loop of vectors. The table has
the same sources by the compiler of 26 December and by this one ([how](../docs/internals/speed.md)), in millions of instructions, which hardly depend on
what else the machine does, and in millions of cycles, the least of 3 to 9 alternating runs, which do: at a
load of 50 to 80 for 12 logical processors, differences below a tenth mean nothing there.

| App | 25 December | 26 December | now | | cycles, 26 December | now |
|---|---:|---:|---:|---:|---:|---:|
| wc, tuned | 89 | 2369 | 89 | -96% | 878 | 20 |
| sieve, tuned | 115 | 462 | 116 | -75% | 101 | 40 |
| deque | | 3878 | 3598 | -7.2% | 1348 | 1310 |
| regex | | 4173 | 3886 | -6.9% | 1314 | 1251 |
| gzip | | 4862 | 4535 | -6.7% | 2439 | 2336 |
| ordmap | | 2422 | 2333 | -3.6% | 10862 | 10020 |
| bigint | | 3651 | 3539 | -3.1% | 952 | 893 |
| wordcount | 533 | 548 | 535 | -2.4% | 221 | 210 |
| blur, tuned | | 249 | 243 | -2.1% | 56 | 54 |
| json | 1724 | 1766 | 1737 | -1.7% | 494 | 490 |
| maps | | 563 | 569 | +1.1% | 1254 | 1329 |
| wordcount, tuned | 352 | 371 | 377 | +1.6% | 124 | 130 |
| wc | 2202 | 2726 | 2726 | 0% | 583 | 649 |
| editdist | 1699 | 1998 | 1998 | 0% | 711 | 710 |

The other 24 are within 1.5% of what they were. `wc` and `editdist` keep their tests: they add up numbers that come from an array or from the round before,
and nothing says how large those are.

## Compression, encodings and hashes, 27 December 2026

`std/deflate.vow`, `std/inflate.vow`, `std/encoding.vow`, `std/crypto/sha1.vow`, `std/crypto/sha2.vow` and `std/checksum.vow` before and after, by the
same compiler. User cycles, the least of 5 runs, with a load of 40 to 90 from other work: differences below a tenth mean nothing.

The programs `gzip` and `base64` of `apps/`, in millions of cycles (instructions):

| | before | now | Blood 0.0.23 | Rust |
|---|---:|---:|---:|---:|
| gzip, packing three times and unpacking once | 2109 (4129) | 1076 (2896) | 713 (1944) | 5570 (6796) (`flate2` 1.1) |
| gzip, unpacking ten times and packing once | 974 (2229) | 608 (1722) | 318 (1043) | 2417 (3422) |
| Base64 there and back | 731 (2476) | 605 (2144) | 290 (745) | 971 (3854) (`base64` 0.22) |

How large files become at the levels `usual` and `best`, in bytes:

| | bytes | `usual`: before | now | `best`: before | now |
|---|---:|---:|---:|---:|---:|
| words | 5,216,770 | 1,709,844 | 1,598,218 | 1,622,610 | 1,597,997 |
| source code | 4,000,000 | 1,019,204 | 993,503 | 1,005,303 | 993,470 |
| two kinds of bytes by chance | 5,000,000 | 819,998 | 718,331 | 764,674 | 714,812 |
| 4000 of these again and again | 300,000 | 48,741 | 2,653 | 2,532 | 2,653 |
| JSON | 2,082,375 | 328,462 | 287,829 | 307,541 | 282,093 |
| a program | 4,000,000 | 1,589,144 | 1,559,111 | 1,572,360 | 1,558,272 |
| a PNG of areas of one colour | 2,880,800 | 11,499 | 9,571 | | |

Of these files and 20 others none is more than 0.2% larger than before at any level from 1 to 9, but for the last row: what begins again after 1 to
32,000 bytes takes up to 121 bytes more than at `best` before. Of 100,000 short artificial texts 1.7% are more than 0.5% larger, the worst by 86 bytes.
`fast` packs as before. Packing at `usual` in cycles for each byte: words 136 before and 75 now, source code 86 and 69, but JSON 59 and 70 and the
picture 7 and 15. Texts of 1000 to 10,000 bytes take 1.3 to 2 times the cycles they took, and a file of zeros twice as many.

For each byte of 1 MB, in cycles (instructions):

| | before | now | OpenSSL 3 or another |
|---|---:|---:|---:|
| `encoding.base64` | 1.07 (3.5) | 0.90 (3.2) | |
| `encoding.unbase64` | 1.56 (6.2) | 1.19 (5.0) | |
| `encoding.unhex` | 1.24 (5.3) | 0.53 (2.9) | |
| `sha1.of` | 14.9 (84) | 9.2 (26) | 2.3, with the processor's instructions |
| `sha2.of(512, s)` | 12.4 (41) | 9.4 (28) | 4.4 |
| `checksum.crc64` | 15.6 (17) | 2.2 (7) | |
| `checksum.crc32`, as it was | 0.62 (2.6) | | 0.8, `zlib` |
| `blake3.hash`, as it was | 3.0 (8) | | |
| ChaCha20-Poly1305, as it was | 3.9 (16) | | about 1.9 |
| AES-128-GCM, as it was | 1.1 (3) | | about 1.3 |

With `--no-simd` the encodings lose: Base64 takes 2.0 (encoding) and 2.4 (decoding) times the instructions it took, `unhex` 3.8 times. SHA-512 takes about
a tenth more cycles there than before.

What did not help: one entry for a length and its distance in the tables of `inflate` (more wrong guesses of branches), BLAKE3 with its seven rounds written
out (the compiler then calls the steps instead of putting them in place, 5 times slower), and vectors for `encoding.hex` (6% fewer instructions).

## Machine

AMD EPYC (virtual, 12 logical CPUs, 8 MiB L3), Linux 6.8. clang 18.1.3, gcc 13.3.0, rustc
1.100.1, .NET 10.0.405, Node 22.24.0, Bun 1.4.5, Deno 2.9.9, Python 3.12.3. The Vow
compiler is the one whose SHA-256 is in the result files.

For ARM64: Apple M4 (10 cores), macOS 27.2, Apple clang 21.0.0, rustc 1.100.1.
