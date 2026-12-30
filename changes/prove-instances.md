### The language

- **A call can leave an argument to the instance.** `le: (ref a: T, ref b: T) -> Bool by std.Ord.le` in the parameters of a `fn`, `proc` or `type` is an argument
  like any other, and a call without it takes the function that the type has: `sort.vec(v)`, `ordmap.new(Str, i64)` (LANGUAGE.md 5.14). `order: sort.Preorder(T, le) by sort.type_order`
  does the same for the laws of an instance. `vow expand` writes what a call takes.
- A call can leave out a function that the other arguments show: `ordmap.get(m, k, 0)` for a map in any order. `E2070` said before that it would compute `sort.str_le` again, and
  every call had to give all arguments.
- `E1128` says that `by derive` makes the instance.

### The standard library

- Without a comparison these take the `std.Ord` of the type: `sort.vec`, `sort.stable`, `sort.array`, `sort.sorted`, `sort.stable_sorted`, `sort.sorted_array`, `par.sort`, `ordmap.new`, `heap.new`,
  `heap.of_vec`, and the types `ordmap.Map(K, V)`, `heap.Heap(T)`, `sort.Sorted(T, v)`, `sort.SortedArray`, `sort.Preorder(T)`, `heap.Order(T)` and those of the results of `ordmap` and `heap`. `vec.eq`, `list.eq`, `map.eq`,
  `intmap.eq`, `box.eq` and `arc.eq` take the `std.Equal` of what is inside. With a comparison each means what it did.
- `interface table.Key` says how keys of a type are compared, hashed and copied. `table.set`, `update`, `change`, `insert`, `remove`, `take`, `find` and `eq`, `hash.of_vec`, `hash.of_list` and `hash.of_owned` take that, and calls that leave them out agree on
  how keys are compared. A call that is given another equality or hash still takes that, so whoever gives one has to give it in every call of the table. `instance table.Key(D) by derive` is enough for a type with `derive (eq, hash, clone)`.
- The laws of `std/laws/ordmap.vow`, `std/laws/ordcut.vow` and `std/laws/sort.vow` take the laws of the order from the instance: `ordmap.get_set(m, key, value, 0, right)` and `sort.vec_ordered(v, i, j)` are whole proofs.
- `table.Key` has instances for `i64`, `u8`, `u16`, `u32`, `u64`, `i8`, `i16`, `i32`, `i128`, `Bool` and `Str`. `f64` and `f32` have none, as a NaN is not equal to itself.
- With `std/operators.vow` in the program, `a <= b` of two `Str` and `std.Ord.le` stop at the first byte that differs without working out which of three results there is. What they mean is as before.
- **To change in programs:** a call with all arguments but the comparison was a function that waited for it. Now it is the call with the instance. That was allowed where no argument is linear or `ref`: `ordmap.new(Str, i64)` and
  `heap.new(i64)`, the types `ordmap.Map(Str, i64)` and `heap.Heap(i64)` as functions of the order, and any of these functions in a statement or a proof, such as `sort.vec(Str, v)`. A running `sort.vec(Str, v)` was `E2509`. Write
  `fn(le) => ordmap.new(Str, i64, le)` for the function. New names that a program cannot declare: `table.Key`, `sort.type_order`, `sort.type_total`,
  `std.le_str_from`, `std.le_step`, `std.le_differ`, `std.le_ends`, `std.le_str_from_is`, `std.le_str_short`, `std.le_str_is`.
