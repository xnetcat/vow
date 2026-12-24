# Progress of the branch `feat/language` (deleted at the end)

Parts: A stored functions (`std/fun.vow`) and types that contain themselves through a channel or a
stored function; B `derive`; C procs that call each other; D `std/shared.vow`, servers with state.

## Done

- **A.** `crates/lower/src/stored.rs`, `std/fun.vow`, positivity in both checkers (`HANDLES`), `vec.drain`, LANGUAGE.md 5.7
  (argument) and 5.3, THREADS.md rule 6, `examples/{handlers,machine}.vow`, `bench/stored`. Attacks: `crates/recheck/tests/types.rs`,
  `crates/lower/tests/stored.rs`, `crates/syntax/tests/laws.rs`. One maker costs a direct call; eight in random order 1.5 times C.
- **B.** `type T { .. } derive (free, clone, eq, cmp, hash, show, json)`: `crates/syntax/src/derive.rs` writes text that is parsed
  after the type, `vow expand FILE` prints it (`crates/cli/src/commands/expand.rs`). Nothing trusted. Library functions with
  regular names in `std/{std,vec,list,option,table,map,intmap,json,hash}.vow`. LANGUAGE.md 5.8, codes E1040-E1043. Tests:
  `crates/lower/tests/derive.rs`, `crates/cli/tests/derive.rs`. Known limit: a list or tree inside another field recurses.

- **C.** `rec { proc a(..) .. proc b(..) .. }` is `Decl::Rec` (`crates/core/src/decl.rs`) through both checkers, ownership, cache and
  lowering; `Env::decl` gives each member as a `Decl::Fn`. A data type may be an argument of another one that *carries* the parameter
  (`structural.rs` in the kernel, `termination.rs` in the second checker). LANGUAGE.md 5.3 and 5.9 have the arguments. Codes E1044,
  E2540, E2660. Attacks: `crates/kernel/tests/{groups,nested}.rs`, `crates/recheck/tests/{groups,types}.rs`,
  `crates/lower/tests/groups.rs`. Example: `examples/script.vow`.

- **D.** `std/shared.vow` (nothing trusted; `shared.use`, because `with` is a keyword), `http.serve_with` and
  `http.serve_secure_with` with a state for each thread. THREADS.md section 4. Tests: `crates/lower/tests/shared.rs`,
  `crates/cli/tests/http.rs` with `outside/states.vow`. `examples/webapp/main.vow` has 358 lines instead of 534.

## Next

- The whole suite, clippy, examples; then delete this file.

## Ruled out

- A: telling sets of makers apart by the text of the types (`Below(3)` and `Below(n)` must meet).
- B: helper functions for each constructor in `from_json` (the type inside itself would call forward).
- C: signatures read ahead in a file (declarations would need another order than the one written).
- C: parameters of types with proofs about their containers, such as `table.Table`, as carried ones (needs an argument about each
  function in the proof).
- D: `derive (clone)` for the jobs of the webapp (a proof about a string says nothing about its copy).
