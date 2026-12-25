### The language and its checkers

- `fn`s may call each other: `rec { fn even(n: i64) -> Bool decreases n { .. odd(n - 1) .. } fn odd(n: i64) -> Bool decreases n { .. } }`. Each has a
  measure of its own, and at a call the measure of the one that is called has to be smaller than that of the caller. Proofs use them as other
  functions with `decreases` (`docs/LANGUAGE.md` 5.9).
