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
  copies that a borrow would save, values that each round of a loop makes anew, and procs that could be a `fn`. Each was tried by both checkers. `--fix` changes the files, when
  the kernel's terms say that the program does the same after it.
- `vow profile` says in which functions a program spends its time, or with `--heap` which of them allocate: a table, a flame graph as one HTML file, and JSON.
  It needs no other tool. Linux on x86-64.
- `vow build --symbols` writes executables for Linux with the names of their functions and the lines of the declarations, for `perf`, `gdb` and `addr2line`.
- `vow doc` writes the documentation of a package or of the library as pages with a search, or as Markdown: signatures with links, comments, the laws that are proved about
  each function, its assumptions, and what it reaches of the system. Examples in comments are run; one that does not hold is `E5101`.
- `vow lsp` shows what `vow lint` finds, with the fixes as actions, after a file is opened or saved; the types that nobody wrote as inlay hints; and buttons that run a test, a
  benchmark or `main`, for which the extension for VS Code has the commands.
- `vow test` and `vow bench` take `--exact`: `--filter` is then the whole name.
- `vow run` and `vow check` take the address of a program of one file at `https://`, with `#sha256=` for the digest it must have. What it can reach is said before it starts.
  It imports `std/` only (`E5102`).
- `vow update` puts the newest release in the place of the `vow` that runs, and `vow update --check` only says whether there is one.
- `vow completions bash`, `zsh` and `fish`.
- `vow expand` gives a number to a variable that a later one of the same name hides. The later one keeps its name, so more of what it prints checks as it stands.

### The standard library

- `fake.survives` (`std/fake.vow`) tests that a save survives a disk that fails: with an error, a full disk or a crash at each of its operations in turn. A crash keeps what was
  synced, or half, or all. It prints which fault at which operation leaves wrong files.
- `fs.sync_path` is `fs.sync` by path, also for directories, and `fs.Files` has the operation `sync`. A `provide fs.Files { .. }` that lists the operations needs `sync` as well.
