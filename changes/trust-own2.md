### The language and its checkers

- The second checker checks ownership, too, written separately from the first. A program is accepted when both agree
  that every owned value is used once on each path and no borrow outlives what it borrows; `E4100` to `E4108` is
  what the second one refuses.
- The statement of each declaration is read again from its file by a second parser and compared with what was checked
  (`E4109`, `E4110`). It knows refinement types, `with`, ranges, `==` by type, `match ref`, a name for the last arm, and
  strings without escapes or over several lines.
- A function made by a call could keep a value or a borrow that was passed to it, or lose it: `joiner(1)(s)` where `joiner`
  returns a function of two parameters. The checkers accepted such programs, and `vow build` refused them (`E3003`). It is `E2509` now.
  The same through a type variable is `E2509`, too: a function type given for the `U` of `f: (a: Str) -> U`.

### The compiler and the tools

- A loop whose result goes into a refinement type or out of it, as in `let p: Month = loop ..`, was refused with `E2627`. It is accepted now.
- `vow check` prints the statement of each `export`ed function; with `--json` they are in `exports`.
