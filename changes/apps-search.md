### Tools

- **`apps/`** has command line tools written in Vow, each with tests against the program that it is like: `vgrep`, `vjq` and `vwc`, which counts lines, words,
  characters and bytes and prints what GNU `wc` prints. `vgrep` and `vjq` were in `examples/tools`.
- **`vgrep`** reads `.gitignore`, `.ignore` and `.rgignore` as ripgrep does, and has types and globs, context, colours, `--json`, `-r`, `-o`, `-w`, `-x`,
  `-m`, `--vimgrep`, `--stats` and some 40 options more. A file of 8 MB or more is searched on several processors.
- **`vjq`** knows the language of jq: `def`, `reduce`, `foreach`, `label`, `try`, `?//`, paths and updates, regular expressions, dates, formats, and
  the options of jq except `--stream` and `--seq`. On 30 MB of records it takes between 3 and 23 percent of the time of jq 1.7.1.
- **`vfd`** finds files by their names as fd does, with its options but `-x`, `-X`, `-l`, `--owner` and `--threads`. In a directory with 100,000 files it
  takes between 40 and 87 percent of the time of fd 9.0.
- **`vsort`** sorts the lines of files with the options of GNU `sort`, on all processors and, with `-S`, in as little memory as it is given.
- **A release** has an archive with all tools for each system that Vow makes native programs for, and `install.sh --tools` installs them with `vow`.

### Library

- **`regex`**: `\b{start}`, `\b{end}`, `\b{start-half}`, `\b{end-half}`, and classes such as `[[:alpha:]]`. `regex.each_after` goes through the matches from a
  place on, `regex.each_groups` through those with their groups.
