# What is trusted

A program that `vow check` accepts is right as far as these parts are right. Lines are of Rust, without blank lines, comments and tests.

| Part | Size | What a mistake in it can do |
|---|---:|---|
| `crates/kernel`, the type checker | 10,019 lines | accept a false proof, if the second checker does too |
| the search for proofs, in `crates/kernel` too (not trusted) | 2,325 lines | miss a proof; the kernel and the second checker check each proof that it finds |
| what writes out `x with { .. }`, `match ref x` and a last arm `other => ..`, in `crates/kernel` too | 444 lines | change what a program means, such as copy the wrong field: neither checker notices. No false proof gets through, because both check what it writes |
| `crates/recheck`, the second checker | 7,967 lines | written separately; it checks every declaration that the first one accepts |
| `crates/arith`, the solver behind `auto` | 3,380 lines | accept a false fact; both checkers use it |
| `crates/linear`, ownership | 1,364 lines | use after free, double free, a leak, if the second ownership checker does too |
| the second ownership checker, in `crates/recheck` too | 1,116 lines | nothing alone; both have to accept a program |
| the code between a program and C: calls, libraries, the tables of the loader (`TO_C` in `ci/trusted.py`) | 3,563 lines | read or write anywhere, in a program that calls C or in a library |
| `axiom`s in `std/` | 38 | 6 on what memory does, 7 on strings, 9 on `vec.Vec`, 3 on `i64.ctz`; 13 on vector instructions, in a file that only programs with proofs about them import |
| trusted `builtin`s in `std/` | 444 functions, 26 types; 295 and 12 of them are vectors, about which only the 13 axioms of `std/laws/simd.vow` say something | a signature that promises more than the code does |

The other short forms are part of the first row. For types like `i64 where 0 <= self`, named arguments and `==`, the first checker builds finished terms and compares the types itself. If it left out
a comparison, only the second checker would find it.

Also trusted:

- The parser and what it rewrites, for the bodies of functions. Both checkers see its output, so a mistake there is a mistake for both. The
  statement of each declaration is read again by a second parser and compared with what was checked ([Language](LANGUAGE.md#96-checking-and-trust)).
  In a body, a direct call of a member of an interface, `Rank.le(a, b)`, is the call of a function like any other: that it is the one of the right type
  rests on the first checker, as far as the types do not say it. What a function gets for `where T: Rank` is checked by both.
- What a statement says about a member of an interface for a type that has to be computed, `Rank.le` for `Op(true)`. It is not compared with its file, and
  `vow check` lists it as such.
- The compiler after the checkers: lowering, optimiser and code generators. They are tested against an interpreter with random programs. Optimised code has no bounds
  checks, so a mistake there can corrupt memory.
- In a program that calls C ([FFI](FFI.md)): each `extern "C"` declaration, which `vow check` lists, and the C library itself. A program with `--window` calls C, too: the declarations are those of
  the library, and `vow check --window` lists them. (That the program calls C as the
  declaration says is compared a second time, too.) A mistake in one of them can read or write
  anywhere.
- In a library for C (`vow build --emit`): whoever calls it. A function tests its conditions where a program can test them; the header lists the others.
- Whoever can write to the directory `.vow-cache`, which says what was checked already. `vow check --no-cache` checks everything again.

`vow check FILE` lists the `axiom`s that your own files declare and the laws of the library that the program uses.

## What a check does not say

- **Numbers wrap around.** An overflow that only makes a number wrong is accepted, unless the program states a bound for it.
- **A `proc` may not end.** It can loop for ever, wait for a channel for ever, or run out of stack. A `fn` always ends. `vow test --schedules` runs a test in many
  orders of its threads and finds deadlocks.
- **Only what is stated is proved.** If a type says that the result is not less than either argument, a function that returns one more than both is accepted.
- **The outside world.** What a file holds or a server answers is never a fact. Test it.
- **The cryptography** is tested against OpenSSL and has not been audited. [TLS](TLS.md) says what it rests on.

[Safety](../bench/safety/README.md) shows 14 common mistakes in Vow, C, Rust, C# and JavaScript and what happens to each.
[Roadmap](ROADMAP.md) lists what is missing.
