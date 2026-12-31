### The compiler and the tools

- A loop that adds or multiplies floats one after the other, such as `sum +. f(a[i])`, computes `f` for several elements at once. The result is the same to the last bit. With a polynomial of degree 6 it takes half of the
  time, with a square root 0.3 of it. A plain sum or a sum of products is as fast as before.
- `/` and `%` by a number that is no constant run in vector loops: 0.11 to 0.3 of the time on x86-64 with AVX2. So do divisions by a constant for all `i64` up to 2^50 (0.36 of the time), and
  shifts by a number that is no constant (0.25 to 0.45).
- Four `f32` that are computed alike and written next to each other are computed at once on x86-64 and ARM64: a sum of two vectors takes a quarter of the time, a matrix by a vector 0.43 and a product of two matrices a third.
- On ARM64 `simd32.u8x32.bits` takes 6 instructions behind a comparison (13 before), and `simd.u8x16.bits` 5 (6 before).
