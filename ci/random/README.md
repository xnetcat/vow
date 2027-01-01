# Random programs in source text

Each `gen*.py` writes programs, works out the right output in Python, builds each program in several ways (with and without the optimiser, with and
without vectors, for AVX2, for WebAssembly) and compares.

    CAP="ci/capped.sh 3" python3 ci/random/genvec.py SEED SECONDS [native,noopt,wasm]

`VOW` names the compiler; without it that is `target/release/vow` of this checkout. The WebAssembly modes need Node.

It works in `./work` of the directory where it is started, so two that run at the same time need two directories. A program with a wrong answer stays in `work/`, with
`.want` for the right output. `CAP` stands in front of each command and limits its memory; leave it empty on macOS.

| | |
|---|---|
| `genvec`, `genunroll` | loops over arrays of 8, 16, 32 and 64 bits |
| `genscalar`, `genargs`, `genrec`, `genpat` | expressions with many live values, calls with many arguments, records, patterns |
| `genfloat` | loops and expressions of `f64` and of 32-bit floats in arrays |
| `genover` | sums that end the program where they do not fit |
| `gendiv` | loops that divide by numbers that are not constants and by constants, and shift by numbers that are not, over all of `i64` |
| `gensingle` | `f32` of `std/f32.vow` in and outside of loops, four computed alike side by side |
| `gensums` | sums and products of floats in the order of the loop |
| `gennarrow` | fields of one, two and four bytes in arrays, vectors, records and lists |
| `genappend` | loops that append, `min(a, min(b, old) + 1)`, numbers to text and back, `u64.div_wide`, `i128.mul_div` |
| `genbytes` | hashes and encodings against Python's, every length up to 300 and around 4096; named vectors and byte shuffles |

The loop is in `drive.py`. `MEAN=1` gives the harder programs of the last six (more live values). A program that `vow check` refuses is counted
and left out; one at which it crashes or does not end is a fault like a wrong answer, and stays in `work/` as well. With any fault the status is 1.

`edge.py` computes sums, differences and products beside the limits of `i64` in one program, each with a constant: 438 expressions, about 2 minutes.
