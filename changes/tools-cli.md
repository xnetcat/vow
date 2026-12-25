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
- `vow profile` says in which functions a program spends its time, or with `--heap` which of them allocate: a table, a flame graph as one HTML file, and JSON.
  It needs no other tool. Linux on x86-64.
- `vow build --symbols` writes executables for Linux with the names of their functions and the lines of the declarations, for `perf`, `gdb` and `addr2line`.
- `vow doc` writes the documentation of a package or of the library as pages with a search, or as Markdown: signatures with links, comments, the laws that are proved about
  each function, its assumptions, and what it reaches of the system. Examples in comments are run; one that does not hold is `E5101`.
