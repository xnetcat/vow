### Tools

- **`apps/`** has command line tools written in Vow, each with tests against the program that it is like: `vgrep`, `vjq` and `vwc`, which counts lines, words,
  characters and bytes and prints what GNU `wc` prints. `vgrep` and `vjq` were in `examples/tools`.
- **`vgrep`** reads `.gitignore`, `.ignore` and `.rgignore` as ripgrep does, and has types and globs, context, colours, `--json`, `-r`, `-o`, `-w`, `-x`,
  `-m`, `--vimgrep`, `--stats` and some 40 options more. A file of 8 MB or more is searched on several processors.
- **A release** has an archive with all tools for each system that Vow makes native programs for, and `install.sh --tools` installs them with `vow`.

### Library

- **`regex`**: `\b{start}`, `\b{end}`, `\b{start-half}`, `\b{end-half}`, and classes such as `[[:alpha:]]`. `regex.each_after` goes through the matches from a
  place on, `regex.each_groups` through those with their groups.
