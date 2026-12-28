### The compiler and the tools

- `vow update` renews the tools (`vgrep`, `vjq` and the others) that `install.sh --tools` or `install.ps1` put beside `vow`. Before, they stayed at the version
  they were installed with. One that was changed since stays as it is. After the update that brings this version, run `vow update` once more.
- `vgrep`, `vfd`, `vsort`, `vwc` and `vjq` know `--version`, as the other tools do.

### The standard library

- `std/args.vow`: `args.version(p, "1.2.0")` gives a program `--version`.
- `std/yaml.vow`: a number that is too large for every `f64`, such as `1e999`, stays the text it is written as. It was read as an infinity, which is `null` in JSON.
