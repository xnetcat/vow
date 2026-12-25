### Speed

- **Large numbers** (`std/bigint.vow`): products, quotients and the reduction of `bigint.pow_mod` take four rows of digits in one loop, squares
  half as many products, and text comes from a table of powers that is carried once. Cycles against before: 3,000 bits multiplied 0.8,
  300,000 bits 0.55, 6,000 by 3,000 bits divided 0.5, a power modulo 2,000 bits 0.55, 9,500 digits printed 0.5 and read 0.6.
- **Sorting** (`std/sort.vow`): `sort.vec` takes 0.85 of the time for five million random numbers and 0.73 to 0.93 for lists of 3 to 1,000. The new `sort.by_key(v, key)` sorts by
  a number that each element has and takes 0.67. Both are proved as before.
- **Sorted maps** (`std/ordmap.vow`): a look-up in a map of a million keys takes 0.86 of the time, and small maps no more than before.
- **`vjq`** (`examples/tools/vjq`): a file with one large value was read twice, once only to see whether there is a value on each line. It
  is read once now, names that are surely different are not compared, and long numbers are not written anew. On 30 MB,
  `map(select(.public)) | length` takes 0.45 of the cycles, `.` 0.65, and JSON on lines 0.7 to 0.85.
