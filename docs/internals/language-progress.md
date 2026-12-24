# Progress of the branch `feat/language` (deleted at the end)

Parts: A stored functions (`std/fun.vow`) and types that contain themselves through a channel or a
stored function; B `derive`; C procs that call each other; D `std/shared.vow`, servers with state.

## Done

- **A.** `crates/lower/src/stored.rs`, `std/fun.vow`, positivity in both checkers (`HANDLES`), `vec.drain`, LANGUAGE.md 5.7
  (argument) and 5.3, THREADS.md rule 6, `examples/{handlers,machine}.vow`, `bench/stored`. Attacks: `crates/recheck/tests/types.rs`,
  `crates/lower/tests/stored.rs`, `crates/syntax/tests/laws.rs`. One maker costs a direct call; eight in random order 1.5 times C.

## Next

- B `derive`, then C, then D. At the end: CHANGELOG, whole suite, delete this file.

## Ruled out

- A: telling sets of makers apart by the text of the types (`Below(3)` and `Below(n)` must meet).
