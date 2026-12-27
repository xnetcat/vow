### The standard library

- `std/sorted.vow`: `sorted.vec(v)` sorts by the `std.Ord` of the type. Whole numbers are placed by their digits, which takes about half the time of `sort.vec` from 1,000
  numbers on when they differ. With few different values `sort.vec` is faster. `sorted.sort(v)` also gives the proof that the result is in order and has the same elements.
- `heap.pop` and `heap.replace` take 0.6 of the time for large heaps, and `ordmap` 0.8 for a million keys. A node of an `ordmap` has up to 63 keys, 31 before.
- `bigint`: products of more than about 220,000 bits, and some from 80,000 bits on, go through an exact transform, and so do division, powers, reading and printing of numbers that long. A million decimal
  digits are read and printed in about 0.35 of the instructions. `std/ntt.vow` has the transform.
- `i128.div_rem` and `i128.mul_div` take a fifth of the time.
- `float.parse` and `json.parse` read numbers of 20 and more digits with a twentieth of the instructions, where the first 18 digits do not decide the result.
