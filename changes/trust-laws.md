### The language and its checkers

- The library rests on 25 axioms where it had 69: what a load and a store do, seven on strings, nine on `vec.Vec` and three on `i64.ctz`. The
  laws of arrays, byte buffers, strings and vectors are proved from them. Thirteen more say what the vector instructions do, about which
  nothing was known before; only a program that imports `std/laws/simd.vow` rests on them.

### The standard library

- `std/laws/map.vow` and `std/laws/intmap.vow`: a key that is put into a map is found with its value until it is taken out, and no
  change of one key changes another. Programs use it to prove what their maps hold.
- `std/laws/sort.vow`: what `sort.vec` and `sort.stable` do to a vector, and that `sort.stable` keeps the order of equal elements.
- `std/laws/bigint.vow`: `of`, `add`, `sub`, `neg` and `compare` of `bigint` are right.
- `std/laws/simd.vow`: what each vector instruction does to each number.
- What comes out of a `heap` comes in order, and the entry that an `ordmap` finds has the key that was looked for.
- `sort.stable` takes 5 % more instructions, `sort.vec` as many as before.
