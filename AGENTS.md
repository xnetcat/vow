# For agents that work on this repository

This is the compiler of Vow. To write programs *in* Vow, read
[`docs/AGENT_GUIDE.md`](docs/AGENT_GUIDE.md) instead.

Read first: [`CONTRIBUTING.md`](CONTRIBUTING.md) (commands, the crates, the rules, how to add a
builtin or a diagnostic code), then the parts of [`docs/LANGUAGE.md`](docs/LANGUAGE.md) and of
[`docs/internals/`](docs/internals) that the task touches, and their source.

- Soundness first. This is a verified language: a way to prove something false, or to break
  memory safety in a checked program, is the worst possible outcome. Attack every new rule and
  keep the attacks as tests.
- A regression test for every bug. No placeholder, no silent fallback, no feature that is half
  there without saying so.
- No external dependencies.
- A rule of the kernel is also a rule of `crates/recheck`, written on its own.
- Before you say it is done: `cargo clippy --workspace --all-targets -- -D warnings`, the tests
  of the crates you changed and of those that depend on them, and real programs built and run
  on every target your change affects. `python3 ci/test.py` runs everything and takes long.
- New diagnostic codes go into the table of `docs/LANGUAGE.md`; new keywords and operators into
  `editors/`. Tests check both.
- Add a test target that takes more than a few seconds to `ci/test-times.tsv`, so that the CI
  jobs stay balanced.
- Temporary files go in `target/tmp/`.
