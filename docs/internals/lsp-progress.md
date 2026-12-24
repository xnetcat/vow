# `vow lsp` and `vow query`: progress

Working notes, deleted when the work is done. The contract is the brief of the branch.

## Design

- `crates/lsp` holds the server and the queries. It cannot depend on `vow-cli` (cargo forbids
  cycles), so the CLI implements the trait `Host` (library files, loading, formatting) for it.
- Diagnostics: every open file is a root, checked as `vow check FILE` would, from the open texts.
  The state after each imported file (names, both checkers) is kept, and a declaration's result is
  kept in memory by the key that `vow-cache` uses, failures too. So a keystroke costs parsing one
  file, taking its other declarations over, and checking what changed.
- A kept failure also needs the same texts of everything it depends on (diagnostics show binder
  names, which the semantic hash leaves out) and the same laws (`auto` finds them by name).
- A declaration that depends on a failed one cannot be assumed by the kernel: its kept result is
  shown, and it is registered (checked again) only when something that has to be checked needs it.
- With front-end errors `vow check` stops before the checkers. The server reports the same
  front-end errors, and also what the checkers say about declarations that do not depend on a
  broken one.
- File numbers are the session's, one for each canonical path, so that states are shared by roots.
- One thread checks, one declaration at a time, and looks for messages in between; a second one
  reads messages and notes cancellations.
- Names (definition, references, rename, completion, tokens): an own tolerant analysis of the
  scopes from the tokens, tested against the core terms of the compiler on `std/` and `examples/`.
- Types and goals: a read-only probe of the kernel that checks one declaration again and records
  what it knows at a position. Off in `vow check`.

## Facts

- std/tls.vow (171 declarations, 30 files): loading 12 ms, parsing it 15 ms, all files 139 ms,
  copying both checkers' states 0.7 ms, taking over its declarations 11 ms.
- `rsa.secret` alone takes 0.5 s, `tls.read_offer` 0.1 s; most take less than 30 ms.

## Ruled out

- A virtual file for each declaration: `auto` looks for laws in the file of the goal (`is_law`).
- Interrupting the kernel inside a declaration: it would have to give up in the trusted part.

## Done

- The changes in vow-kernel (`look.rs`), vow-cache (`memory.rs`), vow-syntax (`parse_file_partly`),
  vow-cli (open files in the loader and the formatter).
- `crates/lsp`: `json`, `text` (positions), `host` (what the CLI gives), `outline` (declarations
  by their first tokens), `engine` (checking, `look`), tested in `tests/engine.rs`.
- Measured (engine only, tls.vow, load 22 on 12 threads): open 1.6 s, keystroke median 45 ms.
- `names`, `program`, `session`, `complete`, `edits`, `paint`, `query`, `rpc`, `server`; `vow lsp`
  and `vow query` in `crates/cli/src/commands/lsp.rs`.
- `crates/cli/tests/lsp.rs` drives the real process: all requests on all files, random edits in
  three encodings, broken input at every byte, odd clients, cancellation, panics, memory.

## Next

1. Tests of `vow query`; names that are declared twice, names never panic on random text.
2. Editors (VS Code extension, `docs/EDITORS.md`), AGENT_GUIDE, LANGUAGE section 10, CONTRIBUTING,
   CHANGELOG, `ci/test-times.tsv`.
3. Latency table with the real process, attacks, full suites. Delete this file.
