# Random programs in source text

Each `gen*.py` writes programs, works out the right output in Python, builds each program in several ways (with and without the optimiser, with and
without vectors, for AVX2, for WebAssembly) and compares.

    VOW=$PWD/target/release/vow CAP="ci/capped.sh 3" python3 ci/random/genvec.py SEED SECONDS [native,noopt,wasm]

It works in `./work` of the directory where it is started, so two that run at the same time need two directories. A program with a wrong answer stays in `work/`, with
`.want` for the right output. `CAP` stands in front of each command and limits its memory; leave it empty on macOS.

| | |
|---|---|
| `genvec`, `genunroll` | loops over arrays of 8, 16, 32 and 64 bits |
| `genscalar`, `genargs`, `genrec`, `genpat` | expressions with many live values, calls with many arguments, records, patterns |
| `genfloat` | loops and expressions of `f64` and of 32-bit floats in arrays |
| `genover` | sums that end the program where they do not fit |
