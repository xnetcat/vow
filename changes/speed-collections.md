### Speed

- **Large numbers** (`std/bigint.vow`): products, quotients and the reduction of `bigint.pow_mod` take four rows of digits in one loop, squares
  half as many products, and text comes from a table of powers that is carried once. Cycles against before: 3,000 bits multiplied 0.8,
  300,000 bits 0.55, 6,000 by 3,000 bits divided 0.5, a power modulo 2,000 bits 0.55, 9,500 digits printed 0.5 and read 0.6.
