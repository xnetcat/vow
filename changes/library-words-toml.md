### What has to be changed in a program from 0.2.2

- `regex`: `\b` and its relatives under `(?u)` are for the letters of all languages. They were an error, which `(?-u:\b)` avoided and still does.
- `regex.Regex` has a field more, and `looks` is a number: only a program that builds or takes apart one itself notices.
- `std/toml.vow` reads TOML 1.1: what it refused before and 1.1 allows is taken now, `{` over several lines and `12:30` among it.

### The standard library

- `regex`: `(?u)\b`, `\B`, `\b{start}`, `\b{end}`, `\b{start-half}` and `\b{end-half}` go by the letters of `(?u)\w`. A text is still read once.
  Expressions without them took up to 2.4% more instructions in the cases measured.
- `std/toml.vow`: TOML 1.1 (line ends, remarks and a last comma in `{ }`, `\e`, `\xHH`, times without seconds). 1.0 files mean what they did.

### The compiler and the tools

- `vgrep`: `-w` is for the letters of all languages, as in ripgrep: `-w caf` no longer finds `café`. In text that is not all ASCII it
  takes more instructions than before, up to twice as many in the cases measured.
- `vtoml` reads TOML 1.1, and `vtoml fmt` keeps the lines of a table in braces.
