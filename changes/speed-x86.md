### Speed

- **x86-64, straight-line code**: where a processor has AVX2, four numbers that go the same way are computed at a time.
- **x86-64, branches**: two sides that do the same with different values become conditional moves, and a loop with many early ends takes
  one jump for each turn. `path` takes 0.70 of the cycles, `queens` 0.92.
- **Divisions** by constants know that a number is not negative also when it came through a call: `maps` takes 0.88 of the cycles.
- `vow build --cpu native|avx2` and `vow run --cpu native|avx2` leave out the code for x86-64 processors without AVX2.
