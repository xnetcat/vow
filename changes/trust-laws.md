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
- A program that uses the laws of vectors, `heap`, `ordmap` or `sort` may have to change:
  - `vec.swap_is` and `vec.pop_is` say what each element is afterwards, and not that the whole vector is `vec.put(..)` or `vec.prefix(..)`.
    Use `vec.len_put`, `vec.at_put_same`, `vec.at_put_other` and `vec.swap_value` for a swap, and `vec.len_rest`, `vec.at_rest` and
    `vec.pop_value` for a pop.
  - `vec.put` and `vec.prefix` are functions that run now, for elements that may be copied (`T: Type`). For others write
    `vec.swap(T, v, i, x, lo, hi).rest` for `vec.put(T, v, i, x, lo, hi)`; the laws with `put` in their names are about that, for every `T`.
    Instead of `vec.prefix` compare the elements with `vec.ext`.
  - `vec.set_is` and `vec.exchange_is` have `vec.swap(..).rest` where they had `vec.put(..)`. For elements that may be copied both are the same.
  - `heap.Popped` has the heap that the value came from as a parameter, `heap.Popped(T, le, h, n)`, and more proofs in it; `heap.replace` gives
    a `heap.Replaced`. `let popped(rest, x) = ..` stays as it was. `heap.pop_first` and `heap.First` stay, too.
  - `ordmap.Index` says where in which keys a place is: `ordmap.Index(K, left, keys, key)` instead of `ordmap.Index(n)`.
  - `sort.first`, `sort.longer` and `sort.check_from`, parts of `sort.vec`, are gone.
  - Names that a program can no longer declare itself (`E1003`): `Str.at`, `Str.at_in`, `Str.at_push`, `Str.at_concat`, `Str.at_to_str`, `Str.Answer`,
    `Str.counted`, `Str.ext`, `Str.clone_is`, `Str.eq_is`, `Str.eq_same`, `Str.eq_true`, `Bytes.at`, `Bytes.at_in`, `Bytes.at_to_bytes`, `i64.ctz_is`
    and all that begin with `std.mem.`. Give your own function another name, such as `text.at`.
