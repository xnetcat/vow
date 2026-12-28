### The compiler and the tools

- Fields of small numbers take one, two or four bytes in arrays, vectors and recursive types: `u8`, `i8`, `u16`, `i16`, `u32`, `i32` and every other refinement of `i64` whose
  condition has constants for both ends, `Bool`, and the number that says which constructor a value has. An `Array(Rgb, n)` with `type Rgb { rgb(r: u8, g: u8, b: u8) }` takes 3 bytes
  for each element, 24 before, and a token `{ kind: u8, start: u32, len: u32 }` takes 12. Programs are written as before.
