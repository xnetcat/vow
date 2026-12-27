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
  For a crate that `cargo tree -p vow-play` names, also `cargo clippy -p vow-play --target
  wasm32-unknown-unknown -- -D warnings`: the compiler in the browser is neither `unix` nor `windows`.
- New diagnostic codes go into the table of `docs/LANGUAGE.md`; new keywords and operators into
  `editors/`. Tests check both.
- Add a test target that takes more than a few seconds to `ci/test-times.tsv`, so that the CI
  jobs stay balanced.
- Temporary files go in `target/tmp/`.

## Several agents at once

Many branches are open at the same time, and one maintainer merges them.

- Start from a fresh `origin/main`. Keep changes to shared files small: new cases, rows and match arms at the end
  of their list, new code in new files where that is natural, nothing renamed or laid out anew without need.
- Do not edit `CHANGELOG.md`; write [`changes/BRANCH.md`](changes/README.md). In `docs/ROADMAP.md` delete or correct
  only the points you changed. `docs/AGENT_GUIDE.md` is full (a test holds it to 865 lines): put what it should say
  into the pull request under "For the guide", at most ten lines.
- Use only the diagnostic codes that your task gives you.
- Heavy commands run as `ci/capped.sh GIB COMMAND ..` (8 for builds and test suites, 2 to 4 for one
  program), with `cargo -j 4` and a time limit on whatever could run for ever. Mutants, fuzzers and generated
  programs too: one of them has taken 35 GB before.
- Try things on your own machine until they work, then push. A push starts 20 jobs on GitHub, and everyone waits in the
  same queue: open the pull request when the branch is done, not to see what CI says. Exceptions are targets that only
  CI has.
- Before you open it, rebase on `origin/main`, and run the suites of what you touched again. No force push to `main`, no merge.
- A pull request says what was wrong or missing, what it does now, what you ran and what it said, what you tried
  to break, and what is still missing.
- No names, e-mail addresses, home directories or other private matters in files, messages or pull requests.

## How we write

This is for documents, messages of the compiler, the site and pull requests.

- Say what a thing does and show it. A program and its output are better than a paragraph about them.
- Short, ordinary sentences. The fact comes first; the reason only if somebody would do it wrong without it.
- Headings name the thing ("Slices", "`vow bench`"). They are not slogans, questions or riddles.
- No mottos and no contrasts for effect ("not X but Y", "it is not just ..", "no X, no Y, no Z"), no groups of three for the
  sound, no praise ("powerful", "seamless", "simple"), no sentence that announces the next one.
- Numbers with what was measured, on what, against what. A limit stands where the reader meets it.
- Delete a sentence if nobody would miss it.
