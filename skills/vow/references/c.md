# C

A package with the line `ffi` in its `vow.pkg` calls C, and a dependency that does needs `ffi` at the end of its `dep` line ([Calling C, and being called](https://xnetcat.github.io/vow/docs/ffi.md)):
`extern "C" proc p.abs(n: c.int) -> c.int = "c" "abs";`

- The caller proves that a number fits: `c.int` takes -2147483648 to 2147483647. Nothing proves what C does, so test what it gives with `if`.
- `extern "C" type p.Db;` is a handle of C: it has one owner and is freed once.
- `vow build FILE --emit obj|lib|shared` makes a library of the `export`s, with a header. The names in C start with that of the source file. The `where` of an `export` is
  tested when the host calls it.
