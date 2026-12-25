### Speed

- **Large numbers** (`std/bigint.vow`): products, quotients and the reduction of `bigint.pow_mod` take four rows of digits in one loop, squares
  half as many products, and text comes from a table of powers that is carried once. Cycles against before: 3,000 bits multiplied 0.8,
  300,000 bits 0.55, 6,000 by 3,000 bits divided 0.5, a power modulo 2,000 bits 0.55, 9,500 digits printed 0.5 and read 0.6.
- **Sorting** (`std/sort.vow`): `sort.vec` takes 0.85 of the time for five million random numbers. The new `sort.by_key(v, key)` sorts by
  a number that each element has and takes 0.67. Both are proved as before.
- **Sorted maps** (`std/ordmap.vow`): a look-up in a map of a million keys takes 0.86 of the time, and small maps no more than before.
