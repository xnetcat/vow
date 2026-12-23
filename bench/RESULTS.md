# Results, 22 December 2026

Ten programs, each printing the same bytes in every language. The numbers are CPU cycles
in user mode divided by those of plain C built with `clang -O2`: below 1 is faster than C.
How they are measured, and the rules for the sources, are in [`README.md`](README.md).

- Vow takes **0.87** of the cycles of clang -O2 in the geometric mean; safe Rust takes 1.06.
  Version 1 of the compiler took 2.52.
- Vow is ahead of clang in 6 of the 10 programs and ahead of Rust in 7. Ratios within about
  5% of each other (`sieve`, `editdist`, `queens`, `path` against clang; `json` and
  `wordcount` against Rust) are ties at the precision of this machine.
- Against the better of clang and Rust in each program, the mean is 0.90.
- **C and Rust tuned by an expert are about three times as fast as Vow** (0.28 and 0.32).
- Every Vow program was built with all its proofs checked and has no run-time bounds
  checks. Building one took 0.04 to 0.19 CPU seconds.

## Vow, C and Rust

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

## The other languages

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

## Maps and sorting

Two programs that spend their time in the standard library (`results/library.json`, the
minimum of 5 runs, relative to clang -O2). They are not part of the means above, because every
language runs an algorithm of its own.

| App | Vow | gcc -O2 | Rust | C# | Bun | Deno | Node | Vow as Wasm | Python |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| maps | 1.60 | 0.88 | 1.83 | 1.75 | 2.94 | 5.35 | 5.56 | 4.73 | 10.48 |
| sorting | 1.29 | 0.96 | 0.53 | 1.49 | 5.12 | 3.99 | 3.81 | 2.27 | 10.00 |

- `maps` updates, looks up and removes numbers in a map of up to 250,000 keys. Vow's map keeps
  the keys and the values in two vectors in the order in which they came, next to the index, so
  it touches more memory for each operation than the C port, whose table holds the entries
  themselves. Rust's `HashMap` hashes with SipHash, which resists keys chosen by an attacker;
  Vow's fixed hash and the one of the C port do not.
- `sorting` sorts 300,000 records by a number and then by a string. Vow's sort is a heapsort:
  `n log n` in the worst case, in place, proved to give the same elements in order, but not as fast
  as Rust's `sort_unstable_by`, which takes less than half of its cycles, or glibc's merge sort.
- The Vow programs are 17 and 10 KiB and need the least memory of all, 12 and 18 MiB. Building one,
  with the library's proofs checked again, takes 0.2 and 0.6 CPU seconds.

## Compile time, size and memory

| | Vow | clang | Rust | C# | Node |
|---|---:|---:|---:|---:|---:|
| Compile, CPU seconds (Vow: with every proof checked) | 0.04 to 0.19 | 0.20 to 0.60 | 0.29 to 0.93 | 8.10 to 19.48 | - |
| File, KiB (without symbols) | 6 to 28 | 14 to 18 | 330 to 342 | 4 to 10 | - |
| Peak memory, MiB | 0.2 to 25.8 | 1.4 to 20.6 | 1.8 to 21.1 | 28.4 to 60.9 | 49.3 to 97.2 |

The range is over the ten programs. A C# assembly needs the .NET runtime, which is not
counted. Peak memory of `sieve` fell from 152 MiB to 19 MiB since version 1 and that of
`path` from 240 to 19, because flags and small numbers can now be stored in bytes.

## Reading the numbers

**Where Vow wins.** `trees` is allocation: Vow's allocator is compiled into the program,
while C and Rust call glibc's `malloc`. A faster `malloc` would narrow that gap. Without
`trees`, Vow's mean is 0.95. In `life` and `vm` Vow executes 5 to 10% more instructions
than clang's code from the plain C, but in 40% and 22% fewer cycles. The tuned C shows what
is still possible in `life` (0.06) when the loop is written so that it can be vectorised.

**Where Vow loses.** clang vectorises the inner loop of `matmul`; Vow has no vector
instructions. `wordcount` depends on the shared cache and varies most between runs (Vow's
slowest was 80% above its fastest, against 5 to 36% in the other programs); Vow and Rust are
both about 1.2 there. Rust is ahead in `path` (0.89 against 1.04). In `queens` Bun
(0.88) and Deno (0.97) are ahead of Vow, C and Rust.

**Wasm.** The Wasm backend does not use the new optimiser, and runs under Node including
Node's start. It is slower than the JavaScript port under Node in seven of the ten programs.

**What is not equal.**

- The machine was busy: a load of 50 to 70 on 12 logical CPUs, from other work. That is why
  the minimum is reported. The ratio of medians has a mean of 0.84 for Vow and 1.01 for Rust.
- The Vow sources of `life`, `path` and `wordcount` changed since version 1, because the
  language gained byte arrays and records in arrays. Their improvement is partly the
  source, not only the compiler.
- The Vow sources are plain, like the C and Rust ones; there is no expert-tuned Vow.
- These are ten small programs without input, threads or floating point, which Vow does
  not have.
- The proofs in these programs are about memory: every access is in bounds, everything is
  freed exactly once. That the answers are right is checked by comparing the outputs.

## Safety

[`safety/`](safety/README.md) builds one small program for each of 14 common mistakes in
Vow, C, C with sanitizers, Rust, C# and JavaScript. In Vow, 10 do not compile and one (the
data race) cannot be written, since there are no threads. Three are not caught:

- an overflow that only makes a number wrong, unless the program states a bound for it;
- endless recursion that the optimiser turns into a loop (recursion that is only too deep
  stops with `stack overflow`);
- an endless loop in a `proc`. A `fn` must be total, so there it is an error.

## Machine

AMD EPYC (virtual, 12 logical CPUs, 8 MiB L3), Linux 6.8. clang 18.1.3, gcc 13.3.0, rustc
1.100.1, .NET 10.0.405, Node 22.24.0, Bun 1.4.5, Deno 2.9.9, Python 3.12.3. The Vow
compiler is the one whose SHA-256 is in the result files.
