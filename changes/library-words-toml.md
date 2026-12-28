### What has to be changed in a program from 0.2.2

- `regex`: `\b` and its relatives under `(?u)` are for the letters of all languages. They were an error, which `(?-u:\b)` avoided and still does.
- `regex.Regex` has a field more, and `looks` is a number: only a program that builds or takes apart one itself notices.

### The standard library

- `regex`: `(?u)\b`, `\B`, `\b{start}`, `\b{end}`, `\b{start-half}` and `\b{end-half}` go by the letters of `(?u)\w`. A text is still read once,
  and expressions without them take the instructions they took.

### The compiler and the tools

- `vgrep`: `-w` is for the letters of all languages, as in ripgrep: `-w caf` no longer finds `café`. In text that is not all ASCII it
  takes more instructions than before, up to twice as many in the cases measured.
