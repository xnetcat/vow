# What is trusted

A program that `vow check` accepts is right as far as these parts are right. Lines are of Rust, without blank lines, comments and tests.

| Part | Size | What a mistake in it can do |
|---|---:|---|
| `crates/kernel`, the type checker | 8,572 lines | accept a false proof, if the second checker does too |
| the search for proofs, in `crates/kernel` too (not trusted) | 2,323 lines | miss a proof; the kernel and the second checker check each proof that it finds |
| `crates/recheck`, the second checker | 3,221 lines | written separately; it checks every declaration that the first one accepts |
| `crates/arith`, the solver behind `auto` | 3,380 lines | accept a false fact; both checkers use it |
| `crates/linear`, ownership | 1,322 lines | use after free, double free, a leak; there is no second check |
| `crates/validate`, the check of the machine code | 3,198 lines | miss a mistake in the allocation of registers; it only ever refuses programs |
| `axiom`s in `std/` | 69 | 46 on arrays, byte buffers and strings, 21 on vectors, 2 on `i64.ctz` |
| trusted `builtin`s in `std/` | 444 functions, 26 types; 295 and 12 of them are vectors, about which nothing is stated | a signature that promises more than the code does |

Also trusted:

- The parser and what it rewrites. Both checkers see its output, so a mistake there is a mistake for both.
- The compiler after the checkers: lowering, optimiser and code generators. They are tested against an interpreter with random programs. Optimised code has no bounds
  checks, so a mistake there can corrupt memory.
- Not the allocation of registers for x86-64 and ARM64: in every build [a separate check](internals/validate.md) follows the finished machine code and refuses it if a
  value is not where it is needed, a call destroys a register that is still in use, or a jump goes elsewhere. It does not check what an instruction computes, nor the
  passes before.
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
