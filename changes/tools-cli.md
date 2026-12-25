### The compiler and the tools

- `vow new NAME` takes `--cli`, `--lib`, `--server` and `--page`. Every kind checks, passes its tests and runs at once, has a
  `.gitignore`, and an `AGENTS.md` of ten rules.
- `vow check --watch` and `vow test --watch` run again after each change of a file.
- `vow test` says why a test ran again: which declarations changed, that it failed the last time, or what makes it always run.
  With `--json` each test has `why` and `because`.
- The tests of a file share one executable; each still has a process of its own. The 26 tests of the site take 7 s from an empty cache and not 48 s.
- `bench "name" { .. }` blocks and `vow bench`: median, spread and instructions, over several processes. `--save` and `--against`
  compare with an earlier version, run in turns with the new one; `vow bench -- CMD -- CMD` compares whole programs. `std/bench.vow` has
  `each` and `fresh`.
- `vow lint` finds unused names, imports and declarations, failures that nobody looks at, conditions that are always true, facts that nothing needs,
  copies that a borrow would save, values that each round of a loop makes anew, and procs that could be a `fn`. Each was tried by both checkers. `--fix` changes the files.
