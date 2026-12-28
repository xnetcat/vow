### The language and its checkers

- A `derive` cannot make a `compile fn` (`E1090`). Until now the `derive` of a package could replace a function of the program that used it by another one that was proved equal,
  and nothing said so.
- A control character in a source file, other than a tab and the end of a line, is `E0001`, also in a comment or a string. Some editors show a form feed or U+0085 as the end of a
  line, and a terminal obeys an escape. A string writes them as `\x0c`, `\u{85}` or `\x1b`.
