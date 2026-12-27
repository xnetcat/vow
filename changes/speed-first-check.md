### Speed

- **The first check of a program**, with nothing in the cache, takes about half the time that it took before. An `auto` that fails on a goal with a function takes about a third of it or
  less. `auto` no longer looks for a proof of a goal that is false for small values, so an axiom that contradicts a computation, such as one that says `s(n) == 5`, does not prove it any more. Its proof can
  still be written out.

### Fixed

- The message of an `auto` that fails on a goal with a function no longer calls it false for values that cannot exist: it overlooked a fact `h: F(n)`
  where `F` computes a type, and values of a type like `type Never { more(x: Never) }`, which has none.
- That message names the same function in every run where it says which one stands in the way. It could be another one each time.
