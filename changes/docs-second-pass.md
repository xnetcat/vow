### Fixed

- The samples of the documents are what the compiler prints today. The `vow bench` example of `docs/TOOLS.md` ended with "the sum does not fit
  into an `i64`".
- The hint "`X` is in the standard library; add `import ..`" stood at names that no module has, such as `text.List.free`.
- `vawk` and `vsed` no longer say that a program in Vow cannot start another one, when they refuse to.
