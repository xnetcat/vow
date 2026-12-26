### The library

- `std/regex.vow` reads a text once, forwards, and notes where a match begins while it reads. All matches of `\w+` in a log of 4.7 MB take
  0.12 of the cycles that they took, dates 0.66, and `(?m)^.*ERROR.*$` half. The longest runs of a class (`\w+`, `[a-z]{3,}`) are found 64 bytes
  at a time. A match that has to end at the end of the text or of a line, as those of `\s+$`, is read back from there.
- Groups are noted in one pass where only one way leads through a match: `([0-9]{4})-([0-9]{2})-([0-9]{2})` with `regex.fold` takes 0.5 of the cycles.
- `regex.is_match` of a short text takes 133 to 560 instructions, where it took up to 2014. Only `^$` on an empty text takes more, 83 for 52.
- `(?u)` in an expression makes `\d`, `\w`, `\s` and `(?i)` those of all languages. `\b` is an error there, which says how to write that of ASCII.
  What an expression without `(?u)` means has not changed.
- `regex.compile_folded(p, lines)` compiles for a search without regard to case in all languages.

### The compiler and the tools

- `vgrep -i élan` finds `Élan`, and `-S` knows the capital letters of all languages.
