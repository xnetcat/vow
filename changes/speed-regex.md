### The library

- `std/regex.vow` reads a text once, forwards, and notes where a match begins while it reads. All matches of `\w+` in a log of 4.7 MB take
  0.13 of the cycles that they took, and dates 0.7. The longest runs of a class (`\w+`, `[a-z]{3,}`) are found 64 bytes
  at a time. A match that has to end at the end of the text or of a line, as those of `\s+$`, is read back from there. A plain word that is in
  every other line takes an eighth of the cycles.
- Groups are noted in one pass where only one way leads through a match: `([0-9]{4})-([0-9]{2})-([0-9]{2})` with `regex.fold` takes 0.55 of the cycles.
- `regex.is_match` of a short text takes 133 to 560 instructions, where it took up to 2014. Only `^$` on an empty text takes more, 83 for 52.
- `(?u)` in an expression makes `\d`, `\w`, `\s` and `(?i)` those of all languages. `\b` is an error there, which says how to write that of ASCII.
  What an expression without `(?u)` means has not changed.
- With `lines`, as in `regex.compile_with(p, fold, true)`, `\A` and `\z` are the ends of the line. They were those of the text.
- `regex.compile_some` refuses an expression whose program is too large with its second copy: `a{0,6000}` made 24,000 instructions, and the most is 20,000.
- `std/unicode.vow` took U+40000 to U+40FFF for the characters from U+E0000 on: U+40100 was a mark and part of a word.
- `unicode.lower` writes `ς` behind the letters in squares and circles from U+1F130 to U+1F189, too: `🅰Σ` is `🅰ς`.
- `regex.compile_folded(p, fold, lines)` compiles for a search in which `fold` and `(?i)` are for the letters of all languages.

### The compiler and the tools

- `\A` and `\z` are the ends of a line for `vgrep`: `vgrep -c '\z'` printed nothing.
- `vgrep -i élan` finds `Élan`, and `-S` knows the capital letters of all languages.
