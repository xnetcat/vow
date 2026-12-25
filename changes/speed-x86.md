### Speed

- **x86-64, straight-line code**: where a processor has AVX2, four numbers that go the same way are computed at a time.
- **x86-64, branches**: two sides that do the same with different values become conditional moves, and a loop with many early ends takes
  one jump for each turn. `path` takes 0.70 of the cycles, `queens` 0.92.
- **Divisions** by constants know that a number is not negative also when it came through a call: `maps` takes 0.88 of the cycles.
- `vow build --cpu native|avx2` and `vow run --cpu native|avx2` leave out the code for x86-64 processors without AVX2.
- `std/sums.vow`: `sums.array`, `sums.dot`, `sums.vec` and `sums.vec_dot` add floats eight at a time, in an order that is the same on every
  target. The sum of 4,096 numbers takes 0.13 of the cycles of a plain loop with AVX2.
- **Loops that write and then test** whether they go on, such as a copy up to a byte, become vector loops on every target.
- **x86-64, loops** take one jump for each turn also with a `continue` or a way out in the middle, and a division by a variable is
  the short instruction alone where both numbers are known to fit in 32 bits.
