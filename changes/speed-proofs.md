### The language and its checkers

- `compile fn` before a lemma `Eq(T, f(x), g(x))` makes programs call `g` wherever `f` is written. So a function can be written to be easy to prove
  something about, and a fast one that is proved equal runs. Proofs keep seeing `f`. `E2720` is a statement of another form or about functions of different types, and `E3070`
  a second such lemma for one `f`, or a `g` that needs `f` while it runs. Only the package that declares `f` can replace it (`E3071`), and by a `g` that
  ends the program because of a sum only if `f` can, too (`E3072`). `examples/faster.vow` shows it.

### The compiler and the tools

- Loops that count or add up run without a test for each sum where one test in front of the loop shows that all of them fit, and become loops of vectors
  again. Sums of the lengths of vectors and strings have no test. The tuned `wc` takes 4% of the
  instructions that it took with version 0.2.0, the tuned `sieve` 25%, and `deque`, `gzip` and `regex` 93%.
