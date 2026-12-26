### Fixed

- A field may have the name of a constructor of its type: `type Way { left, right }` and `type Box { box(n: i64, left: Way) }`. Reading any
  field of a `Box`, `b with { left = .. }` for a value with an owner, `let left = e?` and `auto` for constructors with such a field were `E2083`
  or failed without a reason. An unused `left` in a pattern of the program is still `E2083`.
- `vow expand`, the arms that messages propose, and the arms that an editor adds have no names that the checker refuses in a pattern.
