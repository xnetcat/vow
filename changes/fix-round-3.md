### The language and its checkers

- A `derive` cannot make a `compile fn` (`E1090`). Until now the `derive` of a package could replace a function of the program that used it by another one that was proved equal,
  and nothing said so.

### The compiler and the tools

- `vow.js` writes what a program prints to the standard output of Node, Bun and Deno byte for byte. Until now it went through a text: bytes that are no UTF-8 became U+FFFD, a byte order
  mark at the start was lost, and so was a character without its end. A function given as `stdout` gets the byte order mark and what is unfinished, too.
- When a function of the page ends the program while a call of it is under way, with another call or with `app.stop()`, that call ends with the same error, also if the page has caught it.
  It went on, called the page again and gave a result. Node does not end when nobody awaits a call that `app.stop()` has ended.
- `fs.resize` works in a module for WASI, where it was the error 38. In Node on Windows it changes a file that was opened to append, which was the error 1, and a file that is only read is the error 22, as on
  the other systems.
- `fs.seek` to a place above 2^53 is the error 22 in Node, and the place in the file stays.

### What has to be changed in a program from 0.2.0, 0.2.1 or 0.2.2

- A control character in a source file, other than a tab and the end of a line, is `E0001`, also in a comment or a string. Some editors show a form feed or U+0085 as the end of a
  line, and a terminal obeys an escape. A string writes them as `\x0c`, `\u{85}` or `\x1b`. They are errors in a comment of `vow.pkg`, too.
