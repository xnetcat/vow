### The language and its checkers

- `fn`s may call each other: `rec { fn even(n: i64) -> Bool decreases n { .. odd(n - 1) .. } fn odd(n: i64) -> Bool decreases n { .. } }`. Each has a
  measure of its own, and at a call that can come back the measure of the one that is called has to be smaller than that of the caller. Proofs use
  them as other functions with `decreases` (`docs/LANGUAGE.md` 5.9).
- Procs of a group that call each other in a circle and say what they end by (`ends by n`) have a stack bound in `vow check --stack` if their
  measures have one (`docs/LANGUAGE.md` 9.1). Before, only calls that come last had one.
