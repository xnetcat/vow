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
- `interface table.Key` says how keys of a type are compared, hashed and copied. `table.set`, `update`, `change`, `insert`, `remove`, `take`, `find` and `eq`, `hash.of_vec`, `hash.of_list` and `hash.of_owned` take that, so a table is not
  filled with one equality and read with another. `instance table.Key(D) by derive` is enough for a type with `derive (eq, hash, clone)`.
- The laws of `std/laws/ordmap.vow`, `std/laws/ordcut.vow` and `std/laws/sort.vow` take the laws of the order from the instance: `ordmap.get_set(m, key, value, 0, right)` and `sort.vec_ordered(v, i, j)` are whole proofs.
- **To change in programs:** a call of these functions with all arguments but the comparison was a function that waited for it, such as `sort.vec(Str, v)`. Now it is the call with the instance. Write
  `fn(le) => sort.vec(Str, v, le)` for the function. New names that a program cannot declare: `table.Key`, `sort.type_order`, `sort.type_total`.
