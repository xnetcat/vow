### The language and the library

- `std/f32.vow`: `f32`, an IEEE 754 number of 32 bits. It takes 4 bytes in arrays, vectors and recursive types, has the operators and literals of `f64`, prints the shortest digits that read back as the same
  `f32`, and `derive` knows it. `f32.of` and `f32.to_f64` convert. A program that declares a type `f32` of its own has to rename it.
- `std/arc.vow`: one value with several owners, also in different threads. The last handle that is given back gives the value to be freed.
- `std/box.vow`: a value in a block of its own, for a constructor that is much larger than the others of its type.
- A program that declares names which begin with `f32.`, `arc.` or `box.` has to rename them, also when it does not import these modules.

### The compiler and the tools

- A field takes one, two or four bytes also where the ends of its numbers follow from a calculation in the condition of its type, as in `type Digit = i64 where self - 48 in 0..10`.
