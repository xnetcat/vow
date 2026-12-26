# What is trusted

A program that `vow check` accepts is right as far as these parts are right. Lines are of Rust, without blank lines, comments and tests.

| Part | Size | What a mistake in it can do |
|---|---:|---|
| `crates/kernel`, the type checker | 8,767 lines | accept a false proof, if the second checker does too |
| the search for proofs, in `crates/kernel` too (not trusted) | 2,327 lines | miss a proof; the kernel and the second checker check each proof that it finds |
| what writes out `x with { .. }`, `match ref x` and a last arm `other => ..`, in `crates/kernel` too | 434 lines | change what a program means, such as copy the wrong field: neither checker notices. No false proof gets through, because both check what it writes |
| `crates/recheck`, the second checker | 6,806 lines | written separately; it checks every declaration that the first one accepts |
| `crates/arith`, the solver behind `auto` | 3,380 lines | accept a false fact; both checkers use it |
| `crates/linear`, ownership | 1,364 lines | use after free, double free, a leak, if the second ownership checker does too |
| the second ownership checker, in `crates/recheck` too | 1,116 lines | nothing alone; both have to accept a program |
| the code between a program and C: calls, libraries, the tables of the loader (`TO_C` in `ci/trusted.py`) | 3,561 lines | read or write anywhere, in a program that calls C or in a library |
| `axiom`s in `std/` | 38 | 6 on what memory does, 7 on strings, 9 on `vec.Vec`, 3 on `i64.ctz`; 13 on vector instructions, in a file that only programs with proofs about them import |
| trusted `builtin`s in `std/` | 444 functions, 26 types; 295 and 12 of them are vectors, about which only the 13 axioms of `std/laws/simd.vow` say something | a signature that promises more than the code does |

The other short forms are part of the first row. For types like `i64 where 0 <= self`, named arguments and `==`, the first checker builds finished terms and compares the types itself. If it left out
a comparison, only the second checker would find it.

Also trusted:

- The parser and what it rewrites, for the bodies of functions. Both checkers see its output, so a mistake there is a mistake for both. The
  statement of each declaration is read again by a second parser and compared with what was checked ([Language](LANGUAGE.md#96-checking-and-trust)).
- The compiler after the checkers: lowering, optimiser and code generators. They are tested against an interpreter with random programs. Optimised code has no bounds
  checks, so a mistake there can corrupt memory.
- In a program that calls C ([FFI](FFI.md)): each `extern "C"` declaration, which `vow check` lists, and the C library itself. A program with `--window` calls C, too: the declarations are those of
  the library, and `vow check --window` lists them. (That the program calls C as the
  declaration says is compared a second time, too.) A mistake in one of them can read or write
  anywhere.
- In a library for C (`vow build --emit`): whoever calls it. A function tests its conditions where a program can test them; the header lists the others.
- What `vow` remembers of earlier runs, in the directory `.vow-cache`: see below. `--no-cache` uses none of it.

`vow check FILE` lists the `axiom`s that your own files declare and the laws of the library that the program uses.

## What is remembered

`vow check`, `vow build` and `vow run` keep six kinds of entries in `.vow-cache` (or `$VOW_CACHE_DIR`), so that a second run is short.

| Entry | What it is believed to say | When it counts |
|---|---|---|
| a declaration | both checkers accepted it, and this is its elaborated form | the same declaration, and everything it mentions means the same |
| a file | the same of all its declarations | the same text and names from the files that it imports, and everything it mentions means the same |
| what a `derive` of the program made | the function gave this text for the type, in so many steps | the same type, and the same text of the file with the function and of all that it imports |
| a comparison | the second parser read the same in the file as was checked | the same file, and all that it asked about other files is answered the same |
| code | this is what the code generator makes of the program | the same lowered program, target and options |
| a run | what the command said and built | the same command and options in the same directory, and the same files at the same paths |

- **Every entry belongs to one compiler.** The key has a hash of the sources of both checkers, and that of all others a hash of the whole compiler with its library.
- **With and without the second checker are two worlds.** What was checked with `--no-recheck` is found by runs with `--no-recheck` only. A run with the second checker
  checks it again. Code does not say that anything was checked, so both use the same.
- **What a `proc` does is not part of its meaning.** A proc never computes in a type, so a declaration that calls one depends on its type only. Both checkers keep to that; if
  one did not, a change in the body of a proc could go unnoticed by its callers.
- **Files are compared by their SHA-256**, not by their times. The hash is of the text that was checked, also when the file changes during the run.
- **Damage is noticed, forgery is not.** Each entry has a checksum. One that is cut, changed or under another name counts as none. But whoever can write to the
  directory can make a program "check", and can choose what `vow run` runs.
- **Delete a `.vow-cache` that you did not make** before the first `vow` command: one that came with a cloned repository or an archive. Its files belong to you
  then, so `vow` cannot tell them from its own.
- **On a computer with other users**, `vow` uses the cache and each directory in it only if it belongs to you, is no link, and nobody else can write to it. Otherwise
  it says so and does that part of the work again. It does not look at the directories above. Who can write to one of those can put another cache there while `vow` runs,
  and other sources, too.
- **The entries stay below 512 MiB.** Those that were not used for the longest time go first. Files that `vow` did not write stay, also if `$VOW_CACHE_DIR` has other things in it.

An entry of a file or a run is a shorter way to what the entries of the declarations said before. Neither makes something count that would not have counted declaration by
declaration, but for a mistake in `crates/cache` or in `units.rs`, `compared.rs`, `code.rs` or `again.rs` of `crates/cli/src`. A release should be built with `--no-cache`.

## What a check does not say

- **Numbers wrap around.** An overflow that only makes a number wrong is accepted, unless the program states a bound for it.
- **A `proc` may not end.** It can loop for ever, wait for a channel for ever, or run out of stack. A `fn` always ends. `vow test --schedules` runs a test in many
  orders of its threads and finds deadlocks.
- **Only what is stated is proved.** If a type says that the result is not less than either argument, a function that returns one more than both is accepted.
- **The outside world.** What a file holds or a server answers is never a fact. Test it.
- **The cryptography** is tested against OpenSSL and has not been audited. [TLS](TLS.md) says what it rests on.

[Safety](../bench/safety/README.md) shows 14 common mistakes in Vow, C, Rust, C# and JavaScript and what happens to each.
[Roadmap](ROADMAP.md) lists what is missing.
