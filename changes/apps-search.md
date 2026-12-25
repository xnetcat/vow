### Tools

- **`apps/`** has command line tools written in Vow, each with tests against the program that it is like: `vgrep`, `vjq` and `vwc`, which counts lines, words,
  characters and bytes and prints what GNU `wc` prints. `vgrep` and `vjq` were in `examples/tools`.
- **A release** has an archive with all tools for each system that Vow makes native programs for, and `install.sh --tools` installs them with `vow`.
