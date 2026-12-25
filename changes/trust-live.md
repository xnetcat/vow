### Added

- `vow check --stack` says how much stack `main` and the other threads of a program need, with the deepest way there, and names
  the recursion that has no bound. `--most 64K` makes more than that an error (`E2700`, `E2701`).

### Changed

- A native program whose recursion has a bound, by its `decreases` measures, does not overflow its stack: every thread gets
  as much as its calls can need. The threads of most programs get far less than before, which was as much as `main`.
  What calls C has no bound, and a program that calls C keeps the usual stack for `main`. For a library for C, `vow check --stack` says how much
  each function needs of its caller's stack.
- An `export` of a WebAssembly module whose recursion is too deep throws a `VowAbort` with the code 139 and the words `stack overflow: the
  recursion is too deep`, and no longer the engine's own error.
