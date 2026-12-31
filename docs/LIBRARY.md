# The library

Containers and sorting (sections 1 to 3), text (section 4), numbers (section 5), programs (section 6) and tests (section 7). `vow check` proves everything
in these modules except nine axioms about vectors; none of them adds an `axiom`. The examples are checked by
`crates/cli/tests/guide.rs`, and what each module leaves to tests stands in its first lines.
How the functions on text are made fast is in [`internals/speed.md`](internals/speed.md). Times on this page were measured on 26 December 2026 unless it says otherwise.

The tables name every argument, types and sizes first. A call leaves those out when the others say them, and the proofs `..`
always ([`LANGUAGE.md`](LANGUAGE.md) 3.6 and 3.7): `vec.push(T, v, x)` is called as `vec.push(v, x)`, `vec.at(T, v, i, ..)` as `v[i]`.

## 1. Vectors

`import "std/vec.vow";` gives `vec.Vec(T: Own) : Own`, a growable array of values of any type,
linear or not.

| Function | What it does |
|---|---|
| `vec.new(T)`, `vec.with_capacity(T, n)` | An empty vector. `new` allocates nothing. |
| `vec.len(T, v)` | The number of elements. |
| `vec.at(T, v, i, ..)` | Element `i`, where it is: a view, a part of `v` ([`LANGUAGE.md`](LANGUAGE.md) 7.5). |
| `vec.push(T, v, x)` | Appends. The memory doubles when it is full. |
| `vec.pop(T, v, some)` | The vector without its last element, and that element. |
| `vec.swap(T, v, i, x, ..)` | Puts `x` at `i` and gives back what was there. |
| `vec.exchange(T, v, i, j, ..)` | Exchanges two elements. |
| `vec.set(T, v, i, x, ..)` | Replaces an element of a type that may be copied. |
| `vec.free(T, v, empty)` | Frees a vector whose length is proved to be 0. |
| `vec.drop(T, v)` | Frees a vector of elements that need no freeing. |

```vow
import "std/vec.vow";

type Person : Own { person(name: Str, age: i64) }

fn older(ref p: Person, years: i64) -> i64 { p.age + years }

// prints: Ada
proc main() -> i64 {
  let v = vec.push(vec.new(Person), Person.person("Ada", 36));
  let n = if 0 < vec.len(v) {
    print_line(v[0].name);
    older(v[0], 4)
  } else { 0 };
  loop (v: vec.Vec(Person) = v) -> Unit {
    if 0 < vec.len(v) {
      let taken(rest, p) = vec.pop(v);
      let person(name, age) = p;
      Str.drop(name);
      continue(rest)
    } else {
      break(vec.free(v))
    }
  };
  n - 40
}
```

A vector of linear values can only be freed when it is empty, so no element is ever lost: the
loop above is one way to free one. The functions [below](#stdvecvow-the-part-written-in-vow) that shorten or free a vector
take a function that frees one element.

**The model.** `vec.Vec(T)` is the set of finite sequences over `T` of length at most
9223372036854775807. A push onto a sequence of the greatest length gives the same sequence
back; no program gets there, because an element takes at least one byte. Nine `axiom`s in
`std/vec.vow` say what the functions do in this model, one for each function; every other law of
that file is proved from them. `crates/syntax/tests/laws.rs` evaluates the nine on small sequences and
on lengths at the edges, and the functions are implemented in the runtime library that lowering adds
to a program (`crates/lower/src/rt/vec.rs`). `vow check` counts the axioms that a program uses as library
laws, like those of `Array`.

A data type may hold vectors of itself (`type Tree : Own { node(value: i64, kids: vec.Vec(Tree)) }`,
[`LANGUAGE.md`](LANGUAGE.md) 5.3). Recursion into the elements is not structural: `vec.at(Tree, kids, i)`
is no smaller term for the termination checker, so a `fn` over trees needs `decreases`, and a `proc`
may simply loop.

**Memory.** A vector is one word, a pointer to a block `[length][capacity][elements]`; the empty
vector is a pointer to a constant. An element takes the bytes of its fields ([`LANGUAGE.md`](LANGUAGE.md#93-representation) 9.3), at least one. Functions
that make a vector longer check the size and stop the program when memory runs out.

## 2. The other modules

### `std/vec.vow`, the part written in Vow

| Function | What it does |
|---|---|
| `vec.take_last(T, v, some)`, `vec.remove(T, v, i, lo, hi)` | The vector without an element, and that element, with the new length proved (`vec.Removed`). `remove` puts the last element in the gap, so it takes constant time. |
| `vec.Table(T, n)` | A vector whose type says that it has `n` elements: `const PRIMES: vec.Table(i64, _) = [2, 3, 5];` ([`LANGUAGE.md`](LANGUAGE.md) 3.7). `vec.table_none`, `vec.table_one` and `vec.table_join` are what such a list is made of. |
| `vec.append(T, v, w)` | The elements of `v` and then those of `w`, with the length proved (`vec.Sized`). It moves the elements of `w` one by one. |
| `vec.update(T, v, i, f, lo, hi)` | Replaces element `i` by what `f` makes of it. The length is proved to stay (`vec.Sized`). |
| `vec.truncate(T, v, n, drop)`, `vec.free_all(T, v, drop)` | Give elements to `drop`, from the end: those from `n` on, or all of them; `free_all` also frees the vector. |
| `vec.each(T, v, run)` | A proc that calls `run(i, x)` for every element, in order. |
| `vec.drain(T, v, run)` | A proc that gives every element to `run`, from the end, and frees the memory: `vec.free_all` for elements that a proc has to give back, such as files and stored functions. |
| `vec.fold(T, A, v, start, f)` | `f(.. f(f(start, x0), x1) .., xn)`. |

`std/eq.vow` has the lemmas `eq.sym`, `eq.trans`, `eq.cong` and `eq.subst` for equations between values of
any type; those of `std.*` ask for a type whose values may be copied.

`std/option.vow` has `option.Owned(T: Own) : Own`, with `none` and `some(value)`, for values that
may be linear; `option.has` looks at one and `option.free` frees one.
`option.try_add(a, b)`, `option.try_sub` and `option.try_mul` give an `option.Option(i64)`: `none` if the result is no
`i64`. `std.sat_add`, `std.sat_sub` and `std.sat_mul`, for which nothing is imported, give the nearest number that is one.

### `std/list.vow`

`list.List(T: Own) : Own` is a linked list, `nil` or `cons(head, tail)`, with every cell in its own
block: `push`, `pop`, `is_empty`, `len`, `reverse`, `append`, `map`, `fold`, `each`, `free_all`,
`to_vec` and `of_vec`. All of them use constant stack space. A vector is smaller and faster for nearly every use; a list can be taken apart by
`match`, so a `fn` over it ends without a measure, and lemmas about it are proved by induction.

### `std/map.vow` and `std/intmap.vow`

`map.Map(V: Own) : Own` is a hash map with keys of type `Str`, which it owns; `intmap.Map(V: Own) : Own`,
in a module of its own, is one with keys of type `i64`. They have the same functions, and share the
table in `std/table.vow`:

| Function | What it does |
|---|---|
| `map.new(V)`, `map.len(V, m)` | An empty map, which has no memory yet; the number of keys. |
| `map.has(V, m, k)`, `map.get(V, m, k, other)` | Whether `k` is there; its value, for a `V` that may be copied. |
| `map.at(V, m, k)` | `none`, or `some(value)` with the value where it is: a view, a part of `m` ([`LANGUAGE.md`](LANGUAGE.md) 7.5). |
| `map.look(V, A, m, k, other, f)` | `f` of the value, which is lent to it, or `other`. |
| `map.find(V, m, k)` | `absent`, or `at(i, lo, khi, vhi, same)`: the position of the key. `vec.at(V, m.values, i, lo, vhi)` is then the value, as a place ([`LANGUAGE.md`](LANGUAGE.md) 7.3), and `same` proves that key number `i` equals `k`. |
| `map.set(V, m, k, v)`, `map.update(V, m, k, start, f)` | For a `V` that may be copied: sets the value; replaces it by `f` of it, or by `f(start)`. The key is copied when it is new. |
| `map.change(V, m, k, f)` | For any `V`: `f` gets the old value, if there is one, and gives the new one. |
| `map.insert(V, m, k, v)` | Takes the key and the value: `fresh(m)`, or `replaced(m, old)`. |
| `map.remove(V, m, k)` | `missing(m)`, or `removed(m, key, value)`. |
| `map.fold(V, A, m, start, f)`, `map.each(V, m, run)` | Goes through keys and values, in the order in which they came until a key is removed; then the last one takes its place. |
| `map.free(V, m, drop)` | Frees the map and gives every value to `drop`. |

```vow
import "std/map.vow";

// prints: be 2
// prints: to 2
// prints: or 1
proc main() -> i64 {
  let to = "to";
  let be = "be";
  let or = "or";
  let m = map.new(i64);
  let m = map.update(m, be, 0, fn(n) => n + 1);
  let m = map.update(m, to, 0, fn(n) => n + 1);
  let m = map.update(m, or, 0, fn(n) => n + 1);
  let m = map.update(m, to, 0, fn(n) => n + 1);
  let m = map.update(m, be, 0, fn(n) => n + 1);
  map.each(m, proc(ref word, n) => print_line($"{word} {n}"));
  let r = match map.find(m, or) {
    absent => 0,
    at(i, lo, khi, vhi, same) => vec.at(i64, m.values, i, lo, vhi),
  };
  map.free(m, fn(n) => Unit.unit);
  Str.drop(to);
  Str.drop(be);
  Str.drop(or);
  r - 1
}
```

*How it is made.* Keys and values stand in two vectors in the order in which they came. An index with
open addressing and linear probing holds, for each key, its number and the upper half of its hash
in one word, at most three quarters full; removing a key moves later entries of the index back, so
there are no marks for removed keys.

*The hash* takes a secret: five numbers that the process draws once, before `main` and before any other
thread starts (`table.secret0` to `table.secret4` in `std/table/key.vow`). Strings are hashed with
SipHash-1-3 keyed by words 3 and 4; a number `x` with `a = x + s0; b = (a ^ a >>> 32) * (s1 | 1);
h = (b ^ b >>> 32) * (s2 | 1)`, which is a bijection, so different numbers have different hashes. The
search for a key starts at the slot that the high half of the hash gives. Someone who chooses keys and
does not know the secret cannot tell which ones share a slot; [speed.md](internals/speed.md#keys-that-an-attacker-chooses)
says how far that goes, what it costs and how it is tested.

The secret comes from `getrandom` natively (a program ends with status 134 and "the system gives no random
numbers" when that fails, rather than go on with numbers that others know), from the host in WebAssembly
(the immutable globals `vow.secret0` .. `vow.secret4`, which `web/vow.js` fills from
`crypto.getRandomValues`; a module imports only the words it reads, so a module without maps imports nothing
new), and it is fixed in the interpreter (digits of pi), so that the reference gives the same output in every
run. It is the same everywhere in one process, also in other threads.

Why this is sound: each word is a `builtin fn` without a body and without a law. Neither checker unfolds it,
so a proof can say that two calls are equal (`refl`) but never what a call is, and every theorem holds for
any numbers, so for the ones the process draws. The compiler never computes it either: `Secret(k)` in the
intermediate language is an operation, not a constant, which the optimiser may share or move like any pure
operation but cannot fold. The proof cache stores proofs, in which no word appears as a number. Nothing in
the library compares two maps at run time, and what a map does (find, change, fold in the order of
insertion) does not depend on the hash; only a program that prints a hash, the index of a map or a word
of the secret gives output that differs from run to run, and that gives the secret away.

*What is proved* is that no access is out of bounds, that everything is freed exactly once, that every
function ends, and that a key that is found is the one that was looked for. A map holds at most 3221225472
keys; one more ends the program like running out of memory.

`std/laws/map.vow` and `std/laws/intmap.vow` prove that a key that is put in is found with its value until it is
taken out, and that no change of one key changes another, for programs that prove something about their own maps:

| Law | What it says |
|---|---|
| `intmap.new_right(V)`, `intmap.set_right(right, k, v)` | `intmap.Right(V, m)`: `m` was made by the library. A loop that builds a map takes it along as a ghost. |
| `intmap.get_set(right, k, v, other)` | `get(set(m, k, v), k, other)` is `v`. |
| `intmap.get_set_other(right, k, v, k2, other)` | For another key `k2`, `get` gives what it gave before. |
| `intmap.set_put`, `update_put`, `insert_fresh`, `insert_replaced` | `intmap.Put(V, m, k, v, u)`: `u` is `m` with `v` at `k`. |
| `intmap.look_change(right, k, f)`, `get_change`, and with `_other` | `change(m, k, f)` has at `k` what `f` makes of what was there, or of `none`, and every other key keeps its value. `change_put` says it with an `intmap.Put`. |
| `intmap.remove_missing`, `remove_removed` | `intmap.Cut(V, m, k, u)`: `u` is `m` without `k`. |
| `intmap.get_put(put, other)`, `get_put_other(put, k2, other)`, and with `cut` | What `get` finds in `u`. `look_..` and `has_..` say it of `look` and `has`, `len_..` how many keys there are, and `put_right` and `cut_right` that `u` is right again. |

They are proofs only and cost nothing at run time.

```vow
import "std/intmap.vow";
import "std/laws/intmap.vow";

fn both(ghost m: intmap.Map(i64), ghost a: i64, ghost b: i64, ghost right: intmap.Right(i64, m))
  -> intmap.get(intmap.set(intmap.set(m, a, 1), b, 2), a, 0) == 1
  where intmap.len(m) < 1000, a != b {
  ghost let len = intmap.len_put(intmap.set_put(right, a, 1));
  ghost let old = intmap.get_set(right, a, 1, 0);
  ghost let same = intmap.get_set_other(intmap.set_right(right, a, 1), b, 2, a, 0);
  auto
}
```

`crates/cli/tests/std/map.vow` proves with them that a loop counts how often each number is in a vector. Not proved:
that `fold` goes through every key once.

### What `derive` uses

`derive` ([`LANGUAGE.md`](LANGUAGE.md) 5.8) writes functions such as `Job.clone` that call one for each field. Those for containers are
there for any program:

| Function | What it does |
|---|---|
| `vec.clone(T, v, f)`, `list.clone`, `map.clone`, `intmap.clone` | A copy, with what `f: (ref x: T) -> T` makes of each element or value. |
| `vec.eq(T, a, b, f)`, `list.eq`, `map.eq`, `intmap.eq` | Whether both have equal elements by `f: (ref a: T, ref b: T) -> Bool`; two maps are equal when they have the same keys with equal values, in any order. |
| `vec.cmp(T, a, b, f)`, `list.cmp` | -1, 0 or 1 by the first elements that differ; what is shorter comes first. |
| `vec.show(T, v, f)`, `list.show`, `map.show`, `intmap.show` | `[1, 2]` or `{"a": 1}`, with the text that `f` makes of each. |
| `list.drain(T, l, run)`, `map.drain`, `intmap.drain` | Like `vec.drain`. |

Each has another one that ends in `_with` and takes a proc. `option.Option` and `option.Owned` have `option.Option.eq`,
`option.Owned.clone` and so on, which `derive` wrote.

`std/hash.vow` has the hashes: `hash.add(h, x)` is the hash of what gave `h` and then the number `x`, and `hash.of_bool`, `of_float`,
`of_vec`, `of_list`, `of_option` and `of_owned` those of values; a string has `table.hash_str`. They depend on the secret of the process, so they are no use in
a file. There is none for a map.

`table.Table(K, V)` of `std/table.vow` is the hash map for keys of any type. `instance table.Key(K) by derive` says once how two keys are compared, hashed and copied, with the
functions of `derive (eq, hash, clone)`, and `table.set`, `update`, `change`, `insert`, `remove`, `find` and `eq` take them from it. `i64`, `Bool` and `Str` have an instance.

```vow
import "std/hash.vow";
import "std/table.vow";

type Seat { of(row: i64, number: i64) } derive (eq, hash, clone)
instance table.Key(Seat) by derive

// prints: 2 12
proc main() {
  let t = table.set(table.new(Seat, i64), Seat.of(3, 4), 7);
  let t = table.update(table.set(t, Seat.of(3, 5), 9), Seat.of(3, 4), 0, fn(n) => n + 5);
  let found = match table.find(t, Seat.of(3, 4), table.Key.hash(Seat.of(3, 4))) { absent => 0, at(i) => t.values[i] };
  print_line($"{table.len(t)} {found}");
  table.free(t, fn(k) => Unit.unit, fn(n) => Unit.unit);
}
```

### `std/sort.vow`

`sort.vec(v)` sorts a vector and `sort.array(a)` an `Array(T, n)` in the order of the type, its `std.Ord` (`instance std.Ord(D) by derive`), and
`sort.vec(v, le)` by the comparison `le`. So do the other functions here that have an `le`. They sort in place, with a
quicksort that turns into a heapsort when it makes no progress: O(n log n) comparisons whatever
the input is, no memory but the stack, O(log n) of it. `le(x, y)` says whether `x` may stand before
`y`, and borrows both. The order of elements that may stand before each other is not specified (the
sort is not *stable*). `sort.stable(v)` keeps their order. It allocates nothing either and takes
several times as long, because it merges in place: O(n log n) comparisons, O(n log n log n) exchanges. (To
have both, sort with `sort.vec` by a number of the place last, with `sort.both`.) `sort.stable_sorted`
gives the same proofs as `sort.sorted`.

`sort.by_key(v, key)` sorts by the number that `key` gives for each element, `sort.by_key(players, fn(ref p) => p.score)`, the
smallest first; for the largest first give `-1 - p.score`. From a thousand elements on it looks at the digits of the numbers
instead of comparing them, which takes about four fifths of the time of `sort.vec` for five million random numbers. It works in
place, with memory for a few lists of 256 numbers, and is not stable. `sort.sorted_by_key` gives the proofs of `sort.sorted`.

`sort.sorted(T, v, le)` does the same and also gives the proofs, as ghost fields of
`sort.Sorted(T, le, v)`: `value` is the result; `len`, its length is that of `v`; `swaps` and `same`, it
is `v` after a list of exchanges of two elements, so it holds the same elements; `ordered`, for a
total preorder `le` and positions `i <= j`, `le(value[i], value[j])` is `true`. `sort.sorted_array` is
the one for arrays.

`std/laws/sort.vow` says the same of `sort.vec` and `sort.stable` themselves, for proofs about a program that
sorts: `sort.vec_ordered(T, v, le, order, i, j)`, that `le(w[i], w[j])` for `w = sort.vec(v, le)` and `i <= j`;
`sort.vec_moves(T, v, le)`, that `w` has the length of `v` and its element at `i` is the one that `v` has at
`place(i)`, no two from the same place; `sort.stable_ordered` and `sort.stable_moves`; and
`sort.stable_keeps(T, v, le, order, i, j)`, that of two elements which may both stand before the other the one in
front was in front, for up to 2^40 elements. For the order of the type they leave out `le` and `order`, which is `sort.type_order(T)`:

```vow
import "std/laws/sort.vow";
import "std/sort.vow";
import "std/vec.vow";

// The elements are in order,
fn in_order(ghost v: vec.Vec(Str), ghost i: i64, ghost j: i64) -> std.Ord.le(sort.vec(v)[i], sort.vec(v)[j])
  where 0 <= i, i <= j, j < vec.len(sort.vec(v)) {
  sort.vec_ordered(v, i, j)
}
// and each comes from a place of its own in `v`.
fn same_ones(ref v: vec.Vec(Str)) -> sort.Moves(Str, v, sort.vec(v), fn(i) => sort.place(vec.len(v), sort.sorted(v).swaps, i)) {
  sort.vec_moves(v)
}
```

`sort.by_key_ordered(T, v, key, i, j)` and `sort.by_key_moves(T, v, key)` are those of `sort.by_key`.
`sort.vec_len(v, le)`, `sort.stable_len(v, le)`, `sort.by_key_len(v, key)`, and `sorted.vec_len(v)` and `sorted.u64_len(v)` of `std/laws/sorted.vow`
are the length alone. `auto` does not find them by itself; with one line a program need not test an index again:

```vow
import "std/laws/sorted.vow";
import "std/sorted.vow";
import "std/vec.vow";

fn least(v: vec.Vec(i64)) -> i64 where 0 < vec.len(v) {
  let w = sorted.vec(v);
  ghost let len: Eq(i64, vec.len(w), vec.len(v)) = sorted.vec_len(v);
  let x = w[0];
  let _ = vec.drop(w);
  x
}
```

```vow
import "std/sort.vow";

type Player : Own { player(name: Str, score: i64) }

// Higher scores first, and by name where the scores are the same.
fn score_order(ref a: Player, ref b: Player) -> Bool { b.score <= a.score }
fn name_order(ref a: Player, ref b: Player) -> Bool { sort.str_le(a.name, b.name) }
fn ranking(ref a: Player, ref b: Player) -> Bool { sort.both(score_order, name_order, a, b) }

// prints: Cy 9
// prints: Al 7
// prints: Bo 7
proc main() {
  let v = vec.push(vec.new(Player), Player.player("Bo", 7));
  let v = vec.push(v, Player.player("Cy", 9));
  let v = sort.vec(vec.push(v, Player.player("Al", 7)), ranking);
  vec.each(v, proc(i, ref p) => print_line($"{p.name} {p.score}"));
  vec.free_all(v, fn(p) => match p { player(name, score) => Str.drop(name) });
}
```

A comparison that is no total preorder is no danger: the result still holds the same elements, but in
no particular order. That `le` is one is a value of type `sort.Preorder(T, le)`, which only `ordered`
asks for: `sort.i64_order()`, `sort.str_order()`, `sort.key_order(T, key)` for the order of a number
that `key` gives, and `sort.both_order(T, first, second, a, b)` for two keys. `examples/records.vow`
uses one.

### `std/sorted.vow`

`sorted.vec(v)` sorts by the `std.Ord` of the type, without a comparison as an argument, and `sorted.sort(v)` also gives the proofs of
`sort.sorted`, a `sort.Sorted`. `i64`, `u64`, `i128`, `u8` to `u32`, `i8` to `i32`, `usize`, `Bool` and `Str` are ready for it; another type needs
`instance sorted.Order(D) {}` beside its `std.Ord`. `sorted.u64(v)` sorts a `vec.Vec(u64)`. `sorted.order(T)` is the `sort.Preorder` that
`ordered` asks for.

Whole numbers are placed by their digits, and fewer than 80 go through a network of pairs. Per number that takes, in cycles (random numbers, an AMD EPYC server):

| numbers | `sort.vec` | `sorted.vec` | `sort_unstable` of Rust |
|---:|---:|---:|---:|
| 10 | 34 | 16 | 37 |
| 20 | 31 | 12 | 47 |
| 48 | 38 | 20 | 23 |
| 256 | 58 | 27 | 32 |
| 1,000 | 62 | 22 | 40 |
| 10,000 | 66 | 21 | 41 |
| 1,000,000 | 90 | 34 | 65 |

It takes up to 512 KiB of memory for the time of the call. Numbers of which there are few different ones, 1,000,000 of them, in ms on
the same machine:

| 1,000,000 of | `sort.vec` | `sorted.vec` |
|---|---:|---:|
| one value | 0.2 | 0.2 |
| 2 values | 1.9 | 3.0 |
| 10 values side by side | 2.6 | 2.4 |
| 100 values side by side | 5.2 | 2.5 |
| 7 values far apart, `1 << 9 * k` | 2.8 | 14 |
| `1 << r` for 63 different `r` | 5 | 16 |

The last two are the worst case of `sorted.vec`: each round looks at the eight highest bits in which the numbers differ, and there
only the largest value is told from the others. Take `sort.vec` for such numbers. For equal values that can be told apart it does not keep the order; `sort.stable` does.

```vow
import "std/sorted.vow";

type Player : Own { player(score: i64, name: Str) }
instance std.Ord(Player) by derive
instance sorted.Order(Player) {}

// prints: 1 3 9
// prints: Al
proc main() {
  let v = sorted.vec(vec.push(vec.push(vec.push(vec.new(i64), 9), 1), 3));
  if vec.len(v) == 3 { print_line($"{v[0]} {v[1]} {v[2]}") }
  vec.drop(v);
  let w = vec.push(vec.push(vec.new(Player), Player.player(7, "Bo")), Player.player(5, "Al"));
  let w = sorted.vec(w);
  if 0 < vec.len(w) { print_line(w[0].name) }
  vec.free_all(w, fn(p) => match p { player(score, name) => Str.drop(name) });
}
```

## 3. More containers

| Module | What it is | A step takes |
|---|---|---|
| `std/deque.vow` | `deque.Deque(T)`: a sequence with two open ends. | constant time, on average over many |
| `std/heap.vow` | `heap.Heap(T)`, `heap.Heap(T, le)`: a queue that gives out the first one by the order of `T`, or by `le`. | O(log n) |
| `std/set.vow`, `std/intset.vow` | `set.Set` of strings, `intset.Set` of numbers, on the table of the maps. | constant time, expected |
| `std/ordmap.vow` | `ordmap.Map(K, V)`, `ordmap.Map(K, V, le)`: a map in the order of its keys, a B-tree. | O(log n) |

**`std/deque.vow`.** `push_back`, `push_front`, `pop_back` and `pop_front` (a `Popped` with the rest, the
value and the new length, proved), `len`, `get`, `look`, `swap`, `fold`, `each`, `of_vec`, `to_vec`, `free`.
`deque.find(T, d, i, ..)` says in which of the two vectors element `i` lies, as a place.
`std/laws/deque.vow` proves that the values come out in their order: `deque.items(d)` is a `lawseq.Seq` (`std/laws/lawseq.vow`) with the values
of `d`, and `items_push_back`, `items_pop_front`, `items_swap`, `items_to_vec` and so on say what each function makes of it, `get_at` that
`get` gives value number `i`, `fold_is` that a fold goes over all of them. `each` is a `proc`, and no law speaks about it.

**`std/heap.vow`.** `push`, `pop`, `replace` (the first one out and another in), `of_vec` in linear time,
`to_vec`, `free`. The first value is the place `vec.at(T, h.items, 0, ..)`, and `heap.pop` proves that this is
the one it gives. When `le` is an order (`heap.Order`), it is proved that `of_vec` and `push` give a heap in order
(`heap.of_vec_ordered`, `heap.push_ordered`), that `pop` and `replace` leave it in order (the field `ordered` of
their result), and that the value taken out may come before every value that stays (the field `least`). That no
value is lost is tested.

**`std/set.vow`, `std/intset.vow`.** `add`, `has`, `len`, `insert` and `remove` (with whether they changed
something), `union`, `intersection`, `difference`, `subset`, `same`, `fold`, `each`, `of_vec`, `to_vec`, `free`.

**`std/ordmap.vow`.** What `std/map.vow` has, for keys of any type with an order, and `first`, `last`,
`floor` (the last key not after `k`), `ceiling`, `below` and `above`, all as an `ordmap.Place`;
`ordmap.read` gives what a function makes of the key and the value there. It is proved, for every `le`, that
the key at the place that `find` gives is the one looked for (`ordmap.find_is`) and that the other four give one on their side of `k`
(`ordmap.floor_is` and so on). For an `le` that is an order (`sort.i64_order`, `sort.str_order`) `std/laws/ordmap.vow` proves that no key is overlooked:
`ordmap.items(m)` is a `lawseq.Seq` with the entries, and `ordmap.Right(m)` says that `m` was made by these functions. A law takes a `Right`; `right_new`, `set_right` and
`update_right` give the one for the next map, as does the field `right` of `insert_is` and `ordcut.Without`. For a map in the order of the type of its keys the laws take
what they need to know of the order from the instance, so `ordmap.get_set(m, key, value, start, right)` is a whole proof.

| Function | Laws |
|---|---|
| all of them | `ordmap.items_sorted`: the keys of `items(m)` rise, so none is there twice |
| `len`, `first`, `last` | `ordmap.len_is`: the number of `items(m)`; `first_is`, `last_is`: the place of its first and its last entry (`ordmap.there` is the entry at a place), `absent` when there is none |
| `get`, `has`, `find` | `ordmap.get_is`, `has_is`, `find_at`: the entry of `items(m)` with the key |
| `set`, `update`, for keys and values that can be copied, like `i64` | `ordmap.get_set`, `get_set_other`, `has_set`, `has_set_other`; `get_update`, `get_update_other` |
| `insert`, for all keys, `Str` too | `ordmap.get_insert`, `get_insert_other`, `has_insert`, about the map `ordmap.done(ordmap.insert(m, k, v)).m` |
| `remove` | `std/laws/ordcut.vow`: `ordcut.get_without`, `get_without_other`, `has_without`, `has_without_other` |
| `pop_first`, `pop_last` | `ordcut.pop_first_removed`, `pop_last_removed`: which entry comes out, and that the others stay |

The laws of `set`, `update` and `insert` ask for `ordmap.room(m)`: fewer than 100 levels and 10^18 nodes, which a program can test and no map in a memory has.
`crates/cli/tests/std/ordmap.vow` has programs that use them, one with `Str` as the key. That `floor` and the other three give the nearest key, and
that a fold goes through all keys, is tested. `fold_range` and `each_from` go through
a part of the keys, `pop_first` and `pop_last` take out one at an end. For `u64` keys `le` is `u64.le`, `i128.le` for `i128`; in a hash map a `u64` is the key `k.bits` of an `intmap.Map`.

```vow
import "std/deque.vow";
import "std/heap.vow";
import "std/intset.vow";
import "std/ordmap.vow";

// prints: 9
// prints: 3
// prints: 2
// prints: 1500
proc main() {
  // Both ends of a sequence.
  let d = deque.push_front(deque.push_back(i64, deque.new(), 1), 9);
  if 0 < deque.len(d) { print_line(deque.get(d, 0)) } else { Unit.unit };
  deque.free(d, fn(x) => Unit.unit);

  // The smallest first.
  let h = heap.push(heap.push(heap.new(i64), 7), 3);
  if 0 < vec.len(h.items) { print_line(h.items[0]) } else { Unit.unit };
  heap.free(h, fn(x) => Unit.unit);

  let s = intset.add(intset.add(intset.add(intset.new(), 5), 6), 5);
  print_line(intset.len(s));
  intset.free(s);

  // From which amount on which price: the last step that is not above 70.
  let m = ordmap.set(ordmap.new(i64, i64), 1, 2000);
  let m = ordmap.set(ordmap.set(m, 50, 1500), 100, 1200);
  let amount = 70;
  let price = ordmap.read(ordmap.floor(m, amount), fn(from, price) => price);
  match price { none => Unit.unit, some(p) => print_line(p) };
  ordmap.free(m, fn(k) => Unit.unit, fn(v) => Unit.unit);
}
```

### `std/box.vow`

A `box.Box(T)` is a value of any type `T: Own` in a block of its own. It takes 8 bytes wherever it is.

| | |
|---|---|
| `box.new(value)` | The value in a block |
| `box.at(ref b)` | The value where it is, lent |
| `box.take(b)` | The value; the block is freed |
| `box.update(b, f)` | The box with `f(value)` in it |

`derive` takes a field of this type for `free`, `clone`, `eq`, `cmp`, `hash` and `show`. A type that contains itself needs no box, since the compiler puts such a field into a block
([Language](LANGUAGE.md#93-representation)). A box is for a constructor that is much larger than the others of its type, because each value takes the memory of the largest one:
[the cookbook](COOKBOOK.md#keep-a-large-value-out-of-the-others) has an example. It is a data type like others, and nothing is trusted for it.
A value with several owners is an `arc.Arc` ([`THREADS.md`](THREADS.md#stdarcvow)).

### `std/ptr.vow`

`ptr.To(T)`, with the constructor `ptr.To.to(value)`, is a number or a struct that an `export` of a library for C gets as a pointer: `ref p: ptr.To(T)` is `const T *p`, and `p: ptr.To(T)`,
which the function gives back, is `T *p`. [`FFI.md`](FFI.md#what-a-function-looks-like) has the forms. In a program it is a record with one field.

`ptr.Parts(R)`, with the constructor `ptr.Parts.parts(value)`, is the result of an `export` whose fields C gets [one by one](FFI.md#results-in-parts).

### `std/soa.vow`

`derive (soa)` makes a second container for the records of a type, with one array for each field. A loop that reads one field of many records then reads only that, and the compiler
does several at a time.

```vow
import "std/soa.vow";

type Star { star(x: f64, y: f64, seen: i64) } derive (soa)

proc total(ref v: Star.Soa) -> i64 { for n in v.seen with s: i64 = 0 { s + n } }

// prints: 7 2 4
proc main() {
  let v = Star.Soa.push(Star.Soa.push(Star.Soa.new(), Star.star(0.5, 1.0, 3)), Star.star(1.5, 2.0, 4));
  if 1 < Star.Soa.len(v) {
    let last = Star.Soa.get(v, 1);
    std.print_line($"{total(v)} {Star.Soa.len(v)} {last.seen}");
  }
  Star.Soa.free(v)
}
```

`Star.Soa` has a `vec.Vec` for each field, `v.x`, `v.y` and `v.seen`. That all have the same length is a part of the type. The functions are `new`, `with_capacity(n)`, `len`, `get(v, i)`,
`set(v, i, x)`, `push(v, x)`, `clone`, `free`, `of_vec(records)` and `to_vec(v)`; an index that is not proved to be inside does not compile. The laws `len_new`, `len_push`, `len_set`,
`get_push_last`, `get_push_other`, `get_set_same` and `get_set_other` say that it behaves like a `vec.Vec(Star)`, and are proved for each type.

Measured with 2 million records of 8 fields of 8 bytes, the best of 15, on one machine:

| | `vec.Vec(T)` | `T.Soa` |
|---|---:|---:|
| the sum of one field | 3.1 ms | 0.14 ms |
| comparing two fields | 4.6 ms | 0.7 ms |
| four fields of each record, with `get` | 3.8 ms | 1.7 ms |

A program that reads whole records in no order is better off with `vec.Vec(T)`: there a record is in one place.

The type has one constructor with 1 to 16 fields that are copied, no parameters and no condition. The proofs take time once, when the type changes: about 0.4 s for 3 fields, 1.3 s for 8 and 5.4 s for 16. After that they are in the cache.

## 4. Text

### `std/encoding.vow`

| Function | What it does |
|---|---|
| `encoding.hex(s)`, `encoding.unhex(s)` | Bytes as hexadecimal digits, and back. |
| `encoding.base64(s)`, `encoding.unbase64(s)` | Base64 with `+`, `/` and `=` (RFC 4648, section 4). |
| `encoding.base64url(s, pad)`, `encoding.unbase64url(s, pad)` | With `-` and `_`, with `=` at the end or without (RFC 4648, section 5). |
| `encoding.percent(s)`, `encoding.percent_but(s, keep)`, `encoding.unpercent(s)` | `%` and two digits for all but letters, digits, `-._~` and the characters of `keep` (RFC 3986). |
| `encoding.form(s)`, `encoding.unform(s)` | The same for the fields of a form: a space is `+`. |
| `encoding.char_at(s, i)` | The character at byte `i`: `char(code, size)`, `bad(size)` or `done`, with bounds proved. |
| `encoding.chars(s)`, `encoding.of_chars(v)`, `encoding.count(s)`, `encoding.fold(A, s, start, f)` | Text as a vector of characters, and back; how many; one after the other. |
| `encoding.is_utf8(s)`, `encoding.utf8_end(s)`, `encoding.repaired(s)` | Whether all of it is UTF-8, up to where it is, and with U+FFFD for what is not. |

A decoder gives `ok(bytes)` or `bad(at)`, the position of the first character that is wrong. It takes
nothing but what the encoder writes, and capital hexadecimal digits: no line ends in base64, no needless bits.
`encoding.hex_sized` and `encoding.base64_sized` also give the length of the result as a fact.

`std/laws/encoding.vow` proves for UTF-8 that what was written is read: `chars_back` says that `encoding.chars(encoding.of_chars(v))` is `v` when
all of `v` are characters, `fold_back` the same for `encoding.fold`, and `char_back` that `char_at` reads what `text.push_char` appended, whatever
follows. For hexadecimal digits and base64 it is proved for one digit (`encoding.nibble_back`, `encoding.sextet_back`) and tested for whole texts.

```vow
import "std/encoding.vow";

proc show(d: encoding.Decoded) {
  match d { ok(s) => std.print_line(s), bad(at) => print_line($"wrong at {at}") }
}

// prints: SGVsbG8h
// prints: Hello!
// prints: wrong at 5
// prints: caf%C3%A9%20%26%20bar
// prints: 4
proc main() {
  let b = encoding.base64("Hello!");
  print_line(Str.clone(b));
  show(encoding.unbase64(b));
  Str.drop(b);
  show(encoding.unbase64("SGVsb*8h"));
  print_line(encoding.percent("café & bar"));
  print_line(encoding.count("café"));
}
```

### `std/url.vow`

Addresses by RFC 3986, and query strings. It is strict, and does not repair what a browser would.

| Function | What it does |
|---|---|
| `url.parse(s)` | `ok(u)`, or `bad(at)`. The fields of a `url.Url` are `scheme`, `user`, `host`, `port`, `path`, `query` and `fragment`, still with their `%`. |
| `url.text(u)`, `url.free(u)` | The address as text; frees it. |
| `url.resolve(base, r)` | What the reference `r` means in a document at `base`. |
| `url.normal(u)` | The form in which two addresses are compared: small letters, no `..`, no usual port. |
| `url.segments(path)`, `url.decoded(s)` | The segments of a path, decoded; one part, decoded. |
| `url.fields(query)`, `url.field(v, name)`, `url.free_fields(v)` | The fields `name=value`, decoded; the first with a name. |
| `url.is_split_wrong(s)` | Whether an `@` stands where the user and the password cannot have it: then the parts of the address may show a piece of the password, and a message must not have them. |
| `url.add_field(q, name, value)`, `url.query_of(v)` | Writes a query. |

```vow
import "std/url.vow";

proc show(d: url.Parsed) {
  match d {
    ok(u) => { print_line(url.text(u)); url.free(u) },
    bad(at) => print_line($"wrong at {at}"),
  }
}

// prints: https://example.org/docs/b?q=caf%C3%A9+au+lait
// prints: wrong at 20
proc main() {
  let q = url.add_field("", "q", "café au lait");
  let link = $"../b?{q}";
  Str.drop(q);
  match url.parse("https://example.org/docs/new/a#top") {
    bad(_) => Unit.unit,
    ok(base) => {
      match url.parse(link) { ok(r) => show(url.Parsed.ok(url.resolve(base, r))), bad(_) => Unit.unit };
      url.free(base)
    },
  };
  Str.drop(link);
  show(url.parse("https://example.org:x/"));
}
```

### `std/regex.vow`

Regular expressions, with the syntax of other languages, in time that is linear in the text whatever the expression
is. So there is nothing that looks ahead or back, and no `\1`. The first lines of the module list the syntax.

| Function | What it does |
|---|---|
| `regex.compile(p)` | `ok(r)`, or `bad(at, why)`. For few states the whole automaton is made here, so compile once and search often. |
| `regex.is_match(r, s)` | Whether there is a match in `s`. |
| `regex.find(r, s)`, `regex.find_after(r, s, from)` | The first match: `some(from, to)`, proved to be in the text, or `none`. |
| `regex.find_all(r, s)` | All matches, a vector of `regex.Span`. |
| `regex.captures(r, s, from)` | The groups of a match, two positions for each; -1 for a group without a part in it. |
| `regex.group(s, g, k)`, `regex.group_number(r, name)` | The text of group `k`; the number of the group with a name. |
| `regex.fold(A, r, s, start, f)` | Goes through all matches with their groups. |
| `regex.each(A, r, s, start, f)` | Goes through the matches without their groups, which is faster: `f(acc, s, from, to)` gives `regex.On.on(A, acc, next)`, and `next` is where the search goes on; -1 ends it. |
| `regex.each_after(A, r, s, from, start, f)` | The same from the first match on that starts at byte `from` or later. |
| `regex.each_groups(A, r, s, from, start, f)` | The same with the groups: `f(acc, s, groups)`. |
| `regex.compile_with(p, fold, lines)` | As `compile`; with `fold` small and capital letters are the same, with `lines` a match is within one line, whose ends are `^` and `$`, and also `\A` and `\z`. |
| `regex.compile_folded(p, fold, lines)` | The same, where `fold` and `(?i)` are for the letters of all languages: `é` finds `É`. A letter of ASCII finds only ASCII. |
| `regex.compile_some(p, fold, lines)` | The same without empty matches: where `p` would match nothing, its next way that takes something counts. `x*\|b` finds the `b` in `ab`. |
| `regex.replace(r, s, by)`, `regex.replace_by(r, s, f)` | Replaces all matches: `by` can have `$1`, `${name}`, `$0` and `$$`; `f` appends what it wants. |
| `regex.split(r, s)`, `regex.escape(s)` | What stands between the matches; an expression for `s` itself. |

```vow
import "std/regex.vow";

// prints: 24.12.2026 and 6.1.2027
// prints: 2
// prints: wrong at 1: this ( is not closed
proc main() {
  match regex.compile("(?<year>\\d+)-0?(?<month>\\d+)-0?(?<day>\\d+)") {
    bad(_, why) => Str.drop(why),
    ok(r) => {
      let s = "2026-12-24 and 2027-01-06";
      print_line(regex.replace(r, s, "${day}.${month}.${year}"));
      let all = regex.find_all(r, s);
      print_line(vec.len(all));
      vec.drop(all);
      Str.drop(s);
      regex.free(r)
    },
  };
  match regex.compile("a(b") {
    ok(r) => regex.free(r),
    bad(at, why) => {
      print_line($"wrong at {at}: {why}");
      Str.drop(why)
    },
  };
}
```

`examples/links.vow` finds the links in a text and writes others.

`\d`, `\w`, `\s`, `\b` and `(?i)` are for ASCII. After `(?u)` they are for all languages:

```vow
import "std/regex.vow";

proc main() {
  match regex.compile("(?iu)élan \\w+") {
    ok(r) => {
      print_line(regex.replace(r, "ÉLAN VITAL, Élan été", "<$0>"));
      regex.free(r)
    },
    bad(at, why) => {
      print_line(why);
      Str.drop(why)
    },
  };
}
// prints: <ÉLAN VITAL>, <Élan été>
```

Under `(?u)`, `\b`, `\B`, `\b{start}`, `\b{end}`, `\b{start-half}` and `\b{end-half}` go by the letters that `\w` has there, and
`(?-u:\b)` stays that of ASCII. None of them holds between the bytes of one character. `\B` does not hold next to a byte that is not
UTF-8, nor does `\b{start-half}` right behind one or `\b{end-half}` right in front of one. They do what Rust's crate `regex` 1.13 does,
but for two things: the crate looks back over up to three bytes that continue no character, so that in `é\x80x` it finds no `\b` in
front of the `x`, which is found here; and its Unicode is 16, here 17.

```vow
import "std/regex.vow";

proc main() {
  match regex.compile("(?u)\\bмир\\b") {
    ok(r) => {
      print_line(regex.replace(r, "мир, мирный и Мир: мир!", "<$0>"));
      regex.free(r)
    },
    bad(at, why) => {
      print_line(why);
      Str.drop(why)
    },
  };
}
// prints: <мир>, мирный и Мир: <мир>!
```

For an expression with one of these no table is made in advance: its states are made as a text needs them, for each search. A word or
a place that every match has, or a beginning with few different bytes, is looked for with vectors as before. On 10 MB of Russian, French
and English words (one machine, x86-64) `(?u)\b\w+\b` took 2.1 thousand million instructions and `(?u)\w+` 0.7.

A program has at most 20,000 instructions, and `{n}` writes what it repeats `n` times; `compile` says `bad` for more. `\w` of all languages takes
more than 2,200 of them: `(?u)\w{8}` fits and `(?u)\w{9}` does not. For `(?u)\d` the most is 113, for `(?u)\s` 1249, for `\w` of ASCII 9998.
`compile_some` writes an expression that can match nothing twice, so half as much fits.

A text is read once, forwards. Some expressions are faster than that, because vectors find where to read
([numbers](VECTORS.md#what-it-brings)): those with a word that every match has, also in the middle and with `(?i)`; with a few
places that few bytes fit, as `0x[0-9a-f]{8}`; with one class, as `\w+`; and those whose matches all end at the end of the text or
of a line, as `\s+$`. The next best is a beginning with few different bytes, such as a quote.

### `std/search.vow`

Words and bytes in a text, 32 places at once, with [vectors](VECTORS.md). `text.find` needs no preparation and is
right for a few searches in short texts.

| Function | What it does |
|---|---|
| `search.word(w, fold)` | A search for one word. With `fold` the letters `A` to `Z` are the same as `a` to `z`. |
| `search.words(v, fold)` | One search for all words of a `vec.Vec(Str)`, up to a few dozen. |
| `search.find(x, s, from)` | The first place from `from` on where one of the words stands, or `none`. Which one it is, it does not say. |
| `search.free(x)` | Frees the search. |
| `search.byte(s, a, from)`, `search.any_byte(s, a, b, c, from)` | The first place with the byte `a`; with one of three. |
| `search.count(s, a, from, to)` | How often the byte `a` is there. |

```vow
import "std/search.vow";

// prints: 13
// prints: 5
proc main() {
  let s = "a plain hay, needles in hay";
  let words = vec.push(vec.push(Str, vec.new(), "needle"), "pin");
  let x = search.words(words, true);
  match search.find(x, s, 0) {
    some(at) => io.print_i64(at),
    none => std.print_line("nothing"),
  }
  io.print_i64(search.count(s, ' ', 0, Str.len(s)));
  search.free(x);
  Str.drop(s);
}
```

A word of `m` bytes can take `m` steps at each place of a text that is made for it, so for words that come from outside use
`regex.escape` and a regular expression, whose time is linear for every text.

### `std/sums.vow`

The sum of many floats, and of the products of two rows of them, eight at a time.

| Function | What it does |
|---|---|
| `sums.array(a)`, `sums.vec(v)` | The sum of all elements of an `Array(f64, n)` or a `vec.Vec(f64)`. |
| `sums.dot(a, b)` | The sum of `a[i] *. b[i]` for two arrays of the same length. |
| `sums.vec_dot(v, w)` | The same for two vectors, up to the end of the shorter one. |

```vow
import "std/sums.vow";

// prints: 819
// prints: 409
proc main() {
  let a = Array.new(4096, 0.1);
  let b = Array.new(4096, 2.0);
  io.print_i64(f64.to_i64(sums.dot(a, b)));
  io.print_i64(f64.to_i64(sums.array(a)));
  Array.drop(a);
  Array.drop(b);
}
```

Each addition of floats is rounded, so the order changes the result, and the compiler never changes the order that a program has. It does compute
[what is added](VECTORS.md#floats-in-their-order) several at a time, but in a plain sum or a sum of products there is nothing else to compute, and each addition waits for the one before.
These functions add element `i` to sum `i mod 8`, then the eight sums together, and then what is left when the length is no
multiple of 8. That order is part of what they promise: the result is the same on every target, and not that of a loop that adds one
element after the other. On x86-64 with AVX2 the sum of 4,096 numbers takes 0.13 of the cycles of such a loop.

### `std/csv.vow`

Comma-separated values by RFC 4180, one record at a time from a file or a pipe, or a whole text at once.

| Function | What it does |
|---|---|
| `csv.reader(h, separator, most)`, `csv.close(r)` | Records from a handle of `std/io.vow`, each of `most` bytes at most. The separator is a byte, such as `','` or `'\t'`. |
| `csv.next(r)` | `row(r)`, with the record in `r.row`; `end(r)`; `bad(r, line, why)`; or `error(r, code)`. |
| `csv.parse(s, separator)`, `csv.free_rows(rows)` | All records of a text: `ok(rows)`, or `bad(line, why)`. |
| `csv.count(row)`, `csv.field(row, i)`, `csv.is(row, i, s)`, `csv.fields(row)` | How many fields; one as a new text; whether one is `s`, without a copy; all of them. |
| `csv.place(row, name)` | Which field is `name`, for the record with the names of the columns; or -1. |
| `csv.push(out, fields, separator)`, `csv.push_field(out, s, separator)` | Appends a record, or one field, with quotes where they are needed. |

```vow
import "std/csv.vow";

// prints: Ann 30
// prints: O"Neill, Bob 7
proc main() {
  match csv.parse("name,hours\nAnn,30\n\"O\"\"Neill, Bob\",7\n", ',') {
    bad(line, why) => Str.drop(why),
    ok(rows) => {
      loop (i: i64 = 1) -> Unit where 0 <= i {
        if i < vec.len(rows) {
          let hours = csv.field(rows[i], 1);
          print_line(Str.concat(Str.push(csv.field(rows[i], 0), ' '), hours));
          Str.drop(hours);
          continue(i + 1)
        } else { break(Unit.unit) }
      };
      csv.free_rows(rows)
    },
  };
}
```

### `std/toml.vow`

TOML 1.1 to a tree and back; each file of TOML 1.0 is one of 1.1 and means the same. Looking into the tree goes as with
`std/json.vow`. What is written is what a reader of 1.0 can read, too.

| Function | What it does |
|---|---|
| `toml.parse(s)`, `toml.free(v)` | `ok(v)`, a `toml.Value`; or `error(e)`. |
| `toml.message(s, e)` | The error in words: `line 2, column 7: a value is expected here`. The column counts bytes. |
| `toml.int(v, name, other)`, `toml.num`, `toml.bool`, `toml.str` | What the table `v` has as `name`; `other` when it is missing or of another kind. |
| `toml.member(R, v, name, read)`, `toml.items(T, v, name, read)`, `toml.has(v, name)` | What `read` makes of a value, or of each element of a list; whether there is one. |
| `toml.maybe_int(v)`, `maybe_num`, `maybe_bool`, `maybe_str`, `maybe_moment`, `maybe_date`; `toml.as_int(v, other)`, `as_num`, `as_bool`, `as_str`, `as_items(T, v, read)` | The same for a value itself: an option, or with `other`. |
| `toml.table()`, `toml.put(v, name, value)`, `toml.put_int`, `put_num`, `put_bool`, `put_str`, `toml.list_of(T, v, write)` | Build one. `put` replaces the value that has the name. |
| `toml.to_str(v)`, `toml.push_value(out, v)` | The table as a text with headers; one value on one line. |

A date and time with an offset is a `calendar.Moment`: `moment(m)`. One without is no moment, so it is `local(date, time)`, `date(d)` or
`time(t)`, with a `calendar.Date` and a `toml.Time.time(hour, minute, second, nanosecond)`.

What the specification calls invalid is an error. So are whole numbers beyond an `i64`, decimal ones beyond an `f64`, and more than 256 tables and
lists inside each other. Comments and the form of the text are not kept. `ci/toml_test.py` runs the test suite of TOML.

```vow
import "std/toml.vow";

// prints: 0.0.0.0 has 2 ports
// prints: line 2, column 8: a value is expected here
// prints: name = "tea"
// prints: 
// prints: [server]
// prints: port = 80
proc main() {
  let s = "ports = [8081, 8082]\n[server]\nhost = '0.0.0.0'\n";
  match toml.parse(s) {
    error(e) => print_line(toml.message(s, e)),
    ok(v) => {
      let ports = toml.items(v, "ports", fn(ref p) => toml.as_int(p, 0));
      let host = toml.member(v, "server", fn(ref x) => toml.str(x, "host", "localhost"));
      let host = match host { some(host) => host, none => "localhost" };
      print_line($"{host} has {vec.len(ports)} ports");
      Str.drop(host);
      vec.drop(ports);
      toml.free(v)
    },
  };
  Str.drop(s);
  let bad = "a = 1\nport = \n";
  match toml.parse(bad) { ok(v) => toml.free(v), error(e) => print_line(toml.message(bad, e)) };
  Str.drop(bad);
  let v = toml.put(toml.table(), "server", toml.put_int(toml.table(), "port", 80));
  let written = toml.to_str(toml.put_str(v, "name", "tea"));
  io.print_str(written);
  Str.drop(written);
}
```

`examples/toml2json.vow` makes JSON of a file.

### `std/md.vow`

Markdown to a tree, and the tree to HTML or plain text: CommonMark 0.31 with what GitHub adds (tables, `~~strikethrough~~`, task
lists, addresses without brackets, headings with an `id`). Every text is a document, so there are no errors.

| Function | What it does |
|---|---|
| `md.parse(s)`, `md.free(d)` | The tree, a `md.Doc` with its `md.Node`s in `d.nodes`. |
| `md.parse_as(s, dialect)` | The same with `md.plain()`, which is CommonMark alone, `md.github()`, or a `md.Dialect.dialect(tables, strike, tasks, addresses, ids)`. |
| `md.to_html(d)`, `md.to_text(d)` | The HTML; the text without marks, for a search or a summary. |
| `md.render(d, allow, take)`, `md.render_with(C, d, allow, c, take)` | The HTML, with nodes that the caller writes. `c` is what `take` needs to know, such as a map of addresses. |
| `md.headings(d)` | A vector of `md.Heading.heading(level, id, text)`, for a table of contents. |
| `md.push_escaped(out, s)`, `md.push_address(out, s)` | Append a text, or an address for an attribute, as HTML. |

`md.to_html` is safe for a text from anybody: HTML in it comes out as text, and an address stays empty when its scheme is not `http`,
`https`, `mailto` or `tel` (or, for a picture, `blob` or `data:image/`). `md.Allow.allow(html, addresses)` lets either through. The
`id` of a heading is what the heading says; a page that finds its elements by `id` turns `ids` off for the texts of others.

`take` gets the HTML so far and a node, and answers with a `md.Took`: `usual(out)` leaves the node to the library; `mine(out)` has
it in `out`; `around(out, after)` has the beginning in `out`, the library writes the nodes inside, and then `after`. A page is made
like that: code with colours, links that go elsewhere.

The time is linear in the text, also for one made to be slow. For that there are limits, and what is beyond them stays text: 100 quotes, lists and items
inside each other, 100 levels of emphasis and links, 100000 bytes (or as many as the text has) that come from definitions `[a]: address`, and 500000 cells
that rows leave out. Footnotes are not read. `ci/md_spec.py` compares it with the examples of the specifications.

```vow
import "std/md.vow";

// Links to `.md` files go to `.html` files; code in Vow gets a class of its own.
proc node(out: Str, ref n: md.Node) -> md.Took {
  match n {
    link(to, _, _) => if text.ends_with(to, ".md") {
      let name = text.slice(to, 0, Str.len(to) - 3);
      let out = md.push_address(Str.concat(out, "<a href=\""), name);
      Str.drop(name);
      md.Took.around(Str.concat(out, ".html\">"), "</a>")
    } else { md.Took.usual(out) },
    code_block(info, code) => if Str.eq(info, "vow") {
      md.Took.mine(Str.concat(md.push_escaped(Str.concat(out, "<pre class=\"vow\">"), code), "</pre>\n"))
    } else { md.Took.usual(out) },
    _ => md.Took.usual(out),
  }
}

// prints: <h1 id="tea">Tea</h1>
// prints: <p>Hot <em>and</em> <a href="cold.html">cold</a> &lt;b&gt;</p>
// prints: <pre class="vow">1 &lt; 2
// prints: </pre>
// prints: 1 Tea #tea
proc main() {
  let d = md.parse("# Tea\n\nHot *and* [cold](cold.md) <b>\n\n```vow\n1 < 2\n```\n");
  let html = md.render(d, md.safe(), node);
  io.print_str(html);
  Str.drop(html);
  let v = md.headings(d);
  vec.each(v, proc(i, ref h) => print_line($"{h.level} {h.text} #{h.id}"));
  vec.free_all(v, md.Heading.free);
  md.free(d);
}
```

`examples/pages.vow` makes a small site.

### `std/diff.vow`

The shortest list of changes from one text or sequence to another, and patches.

| Function | What it does |
|---|---|
| `diff.unified(a, b, old, new, context)` | The changes from `a` to `b` as a patch, as `diff -u` writes it, with the names `old` and `new` and `context` lines around each change. `""` when the texts are the same. |
| `diff.apply(a, patch)` | `ok(text)`, or `error(line, why)` with the line of the patch. It has to fit exactly, where `patch` also looks at other places. |
| `diff.lines(a, b)`, `diff.words(a, b)` | A vector of `diff.Edit.edit(at, old, to, new)`: `old` bytes of `a` from `at` on go, `new` bytes of `b` from `to` on come. |
| `diff.numbers(a, b)` | The same for two vectors of numbers, counted in elements: a `diff.Script(a, b)` with `edits`, the elements `added`, and a proof. |
| `diff.rebuild(a, edits, added)` | The second sequence, from the first one and a script. |

**What is proved.** The proof in a `diff.Script(a, b)` is `Eq(vec.Vec(i64), diff.rebuild(a, edits, added), b)`: whatever `diff.numbers`
returns makes `b` of `a`. That it is the shortest such script is tested, against another method and `diff --minimal`. The functions on texts give each
line or word a number and use this script; what they do with the text is tested, too, also with `patch` (`ci/diff_test.py`).

For `n` lines and `d` changes it takes O(n * d) steps, where lines that are in only one of the texts do not count. In a part with more than 2000 changes
the script may be longer than the shortest one, so that also two texts with the same lines in another order take seconds and not hours.

```vow
import "std/diff.vow";

// prints: --- a/tea
// prints: +++ b/tea
// prints: @@ -1,3 +1,3 @@
// prints:  hot
// prints: -green tea
// prints: +black tea
// prints:  milk
// prints: green -> black
proc main() -> i64 {
  let a = "hot\ngreen tea\nmilk\n";
  let b = "hot\nblack tea\nmilk\n";
  let patch = diff.unified(a, b, "a/tea", "b/tea", 3);
  io.print_str(patch);
  let v = diff.words(a, b);
  loop (i: i64 = 0) -> Unit where 0 <= i {
    if i < vec.len(v) {
      let e = v[i];
      let old = Str.concat(text.slice(a, e.at, e.at + e.old), " -> ");
      print_line(text.append_range(old, b, e.to, e.to + e.new));
      continue(i + 1)
    } else { break(Unit.unit) }
  };
  vec.drop(v);
  let same = match diff.apply(a, patch) {
    ok(t) => { let same = Str.eq(t, b); Str.drop(t); same },
    error(_, why) => { Str.drop(why); false },
  };
  Str.drop(a);
  Str.drop(b);
  Str.drop(patch);
  if same { 0 } else { 1 }
}
```

`examples/udiff.vow` does both with files.

### `std/gzip.vow`

| Function | What it does |
|---|---|
| `gzip.compress(s, level)`, `gzip.decompress(s, most)` | A gzip file. `level` is `gzip.Level.fast`, `usual` or `best`. |
| `gzip.zlib(s, level)`, `gzip.unzlib(s, most)` | The zlib format, as in PNG and in HTTP's `deflate`. |
| `gzip.deflate(s, level)`, `gzip.inflate(s, most)` | The data without a header and a checksum, as in zip files. |
| `gzip.checked(s, level)` | `gzip.compress` with a proof: `ok(packed)` has `gzip.gives(packed, s)`, that it unpacks to `s`. |
| `gzip.packing(format, level)`, `gzip.unpacking(format)` | A stream for data that comes in pieces or does not fit into memory. `format` is `gzip.Format.gzip`, `zlib` or `raw`. It refuses a header (a name, a comment) that has not come to its end after 100,000 bytes, which `gzip.decompress` reads. |
| `gzip.pack_file(from, to, level)`, `gzip.unpack_file(from, to)` | From one open file to another. |
| `gzip.crc32(s)`, `gzip.adler32(s)` | The checksums, from 0 to 4294967295. More are in `std/checksum.vow` (9). |

A kilobyte can unpack to a megabyte, so `most` says how many bytes may come out. The answer is `ok(text)`, with a proof that
`Str.len(text) <= most`, `too_long`, or `bad(why)`.

```vow
import "std/gzip.vow";

proc show(ref packed: Str, most: i64) {
  match gzip.decompress(packed, most) {
    ok(s) => std.print_line(s),
    too_long => std.print_line("too long"),
    bad(why) => std.print_line(why),
  }
}

// prints: so it goes, so it goes, so it goes, so it goes
// prints: too long
// prints: no such format
proc main() {
  let packed = gzip.compress("so it goes, so it goes, so it goes, so it goes", gzip.Level.usual);
  show(packed, 1000);
  show(packed, 10);
  show("so it goes", 1000);
  Str.drop(packed);
}
```

How streams are used is in section 9.

## 5. Numbers

### `std/bigint.vow`

Whole numbers of any size. A `bigint.Int` is owned; the functions lend their arguments and make a new number.

| Function | What it does |
|---|---|
| `bigint.of(n)`, `bigint.to_i64(a)` | From an `i64`, and back if it fits. |
| `bigint.parse(s)`, `bigint.text(a)`, `bigint.parse_hex(s)`, `bigint.hex(a)` | Decimal and hexadecimal text. A text that is no number gives `none`. |
| `bigint.add(a, b)`, `bigint.sub(a, b)`, `bigint.mul(a, b)` | Sum, difference, product. |
| `bigint.div_rem(a, b)`, `bigint.div(a, b)`, `bigint.rem(a, b)` | Quotient and remainder, rounded toward 0 as `i64.div` does. For `b` 0 the quotient is 0 and the remainder `a`. |
| `bigint.mod(a, m)` | The remainder that is not negative. |
| `bigint.pow(a, n)`, `bigint.pow_mod(a, e, m)`, `bigint.gcd(a, b)` | Power, power modulo `m` (`none` for a negative `e` or `m` 0), greatest common divisor. |
| `bigint.compare(a, b)`, `bigint.eq(a, b)`, `bigint.sign(a)`, `bigint.is_zero(a)`, `bigint.bits(a)` | Order, sign and size. |
| `bigint.neg(a)`, `bigint.abs(a)`, `bigint.clone(a)`, `bigint.free(a)` | `neg` and `abs` take their argument. |

```vow
import "std/bigint.vow";

proc show(a: bigint.Int) {
  print_line(bigint.text(a));
  bigint.free(a)
}

// prints: 1267650600228229401496703205376
// prints: 42535295865117307932921825928971026432
// prints: -4
proc main() {
  let two = bigint.of(2);
  let a = bigint.pow(two, 100);
  let b = bigint.pow(two, 25);
  let c = bigint.mul(a, b);
  show(a);
  show(c);
  bigint.free(b);
  bigint.free(two);
  match bigint.parse("-100000000000000000000000000004") {
    none => Unit.unit,
    some(n) => {
      let ten = bigint.of(10);
      show(bigint.rem(n, ten));
      bigint.free(ten);
      bigint.free(n)
    },
  };
}
```

`examples/pi.vow` calculates digits of pi. Products of more than about 220,000 bits go through an exact transform (`std/ntt.vow`), and so do shorter ones, from
80,000 bits on, where their length suits it. So a million digits are multiplied, divided, read and printed in well under a second.

`std/laws/bigint.vow` has proofs that `of`, `add`, `sub`, `neg` and `compare` are right, for programs that prove something about
their own numbers. There a number is worth `bigint.above(a)` less `bigint.below(a)`, two natural numbers of `std/laws/natural.vow`:

| Law | What it says |
|---|---|
| `bigint.of_above(x)`, `bigint.of_below(x, less)` | `bigint.of(x)` is worth `x`. |
| `bigint.add_right(a, b, n, wa, wb, fits)` | `bigint.add(a, b)` is the sum of `a` and `b`. |
| `bigint.sub_right(a, b, n, wa, wb, fits)` | `a` is the sum of `b` and `bigint.sub(a, b)`. |
| `bigint.neg_above(a)`, `bigint.neg_below(a)` | `bigint.neg(a)` is worth as much below 0 as `a` above, and as much above as `a` below. |
| `bigint.compare_right(a, b, n, wa, wb)` | `bigint.compare` gives -1, 0 or 1 as `a` is less than `b`, equal or more. |

`wa: bigint.Within(a, n)` says that `a` comes from these functions and has at most `n` digits of 28 bits; `of_within`, `sum_within` and
`neg_within` give it. The end of `crates/cli/tests/std/bigint.vow` proves with them that `a + b - b` is `a`.

`std/laws/bigmul.vow` and `std/laws/bigdiv.vow` go on from there:

| Law | What it says |
|---|---|
| `bigmul.mul_above(a, b, n, k, wa, wb, short)`, `bigmul.mul_below` | `above(a b)` is `above(a) above(b) + below(a) below(b)`, and `below(a b)` is `above(a) below(b) + below(a) above(b)`. `short`: one of `n` and `k` is at most 200, the other at most 1000. |
| `bigdiv.div_is(a, b, n, wa, wb, some)` | `bigdiv.Divides(a, b, q, r)` for `bigint.div` and `bigint.rem`: `a = q b + r`, with an `r` smaller than `b` and of the sign of `a`. For a `b` of one digit that is not 0, so below 2^28 in size. |
| `bigmul.mul_within`, `bigdiv.div_within`, `bigdiv.rem_within` | How many digits the results have. |
| `bigdiv.of_one(x, ..)`, `bigdiv.of_some(x, ..)` | `bigint.of(x)` has one digit for `x` between -2^28 and 2^28, and is not 0 for an `x` that is not 0. |

`div_is` asks for `some`, that `b` is not 0, also when `b` is a constant like `bigint.of(7)`: `bigdiv.of_some(7, auto, auto)` gives it, and `bigdiv.of_one(7, auto, auto)` its `wb`.

Products of longer numbers, division by more than one digit, `bigint.mod` and text have no proof yet.

### `std/decimal.vow`

Decimal numbers that are exact, for money: 0.1 + 0.2 is 0.3. A number keeps the digits after the point that it was
written with, its *scale*. Where digits are lost, the call says how many are kept and how it is rounded.

| Function | What it does |
|---|---|
| `decimal.parse(s)`, `decimal.text(a)` | `-12.50`, and back with the same digits. A text that is no number gives `none`. |
| `decimal.parse_exp(s)`, `decimal.text_exp(a)` | With an exponent: `1.25e-7`. All numbers of JSON are read. `none` for an exponent beyond 100000. |
| `decimal.of(n, scale)`, `decimal.of_int(n, scale)` | `n` divided by 10 to the `scale`, from an `i64` or a `bigint.Int`. |
| `decimal.add(a, b)`, `decimal.sub(a, b)`, `decimal.mul(a, b)` | Exact. |
| `decimal.div(a, b, scale, how)` | The quotient with `scale` digits after the point; `none` for `b` 0. |
| `decimal.round(a, scale, how)` | `a` with `scale` digits after the point. |
| `decimal.compare(a, b)`, `decimal.eq(a, b)`, `decimal.sign(a)`, `decimal.is_zero(a)` | By value: 1.0 and 1.00 are equal. |
| `decimal.trim(a)`, `decimal.neg(a)`, `decimal.abs(a)`, `decimal.clone(a)`, `decimal.free(a)` | `trim` drops zeros at the end. `neg` and `abs` take their argument. |

`compare` and `eq` are quick for any two scales. A sum or a difference has all of its digits: 1 and a number with a billion
places after the point give a billion digits, and take the time and the memory for them.

`how` is a `decimal.Rounding`: `half_even`, `half_up` (from 0) and `half_down` (to 0) go to the nearest and differ in the
middle; `down` goes to 0, `up` from it, `floor` to the smaller and `ceiling` to the larger number.

```vow
import "std/decimal.vow";

// prints: 59.97
// prints: 11.39
proc main() {
  let price = decimal.of(1999, 2);
  let three = decimal.of(3, 0);
  let sum = decimal.mul(price, three);
  print_line(decimal.text(sum));
  let rate = decimal.of(19, 2);
  let exact = decimal.mul(sum, rate);
  let tax = decimal.round(exact, 2, decimal.Rounding.half_up);
  print_line(decimal.text(tax));
  decimal.free(price);
  decimal.free(three);
  decimal.free(sum);
  decimal.free(rate);
  decimal.free(exact);
  decimal.free(tax);
}
```

### `std/u8.vow`, `std/i32.vow` and the others: numbers of a fixed width

`u8`, `u16`, `u32`, `i8`, `i16`, `i32` and `usize` are refinements of `i64` (LANGUAGE.md 5.11), each in the module with its name. A number goes in as it is
where `auto` proves the bounds, so a literal needs no suffix, and comes out as it is. Every other way in has a name:

| Function | What it does |
|---|---|
| `u8.check(x)` | Tests: `some(x)` or `none`. |
| `u8.wrap(x)` | The lowest 8 bits. For `i8`, `i16` and `i32` the highest of them is the sign. `usize` has none. |
| `u8.sat(x)` | The nearest number of the type. |
| `u16.swap(x)`, `u32.swap(x)` | The bytes in the other order: from that of the network to that of the machine, and back. |
| `u32.turn(x, n)` | Turned left by `n` bits. |

The sum of two `u8` is an `i64`, which it always fits. In an array, a vector and a recursive type a field of the type
`u8` takes one byte if the type around it gets smaller by that ([`LANGUAGE.md`](LANGUAGE.md#93-representation) 9.3).

`f32` is in [`FLOATS.md`](FLOATS.md#f32).

### `std/u64.vow` and `std/i128.vow`

The upper half of the numbers of a `u64` are no `i64`, so it is a type of its own, and nothing but a literal goes from one to the other unseen. An `i128` is for the product of
two `i64`. Both have the operators of `i64`: `a + b`, `a - b` and `a * b` end the program when the result does not fit (LANGUAGE.md 5.13). They stand in `$"{x}"`, in
types with `derive (eq, cmp, hash, show, json, schema, gen, cli, soa, api)`, and where a function asks for `std.Ord`, `std.Equal`, `std.Show`, `std.Add`, `std.Sub` or `std.Mul`.
`derive (row)` refuses them.

| Function | What it does |
|---|---|
| `u64.of(n)`, `u64.of_bits(bits)`, `u64.to_i64(a)` | From a number that is proved not to be negative, from any 64 bits, and back if it is an `i64`. `a.bits` are the bits. |
| `a < b`, `a <= b`, `a == b`, `x == 5` | Order; `u64.lt`, `u64.le` and `u64.cmp` are functions for it. |
| `a + b`, `u64.try_add(a, b)`, `a +% b` | The sum, which ends the program if it does not fit; `none` then; and modulo 2^64, which is also `u64.add_wraps(a, b)`. `sub` and `mul` have the same. |
| `u64.div(a, b)`, `u64.rem(a, b)` | Quotient and rest, for a `b` that is proved not to be 0: `b.bits != 0`. |
| `u64.show(a)`, `u64.push(s, a)`, `u64.parse(s)` | Decimal text. |
| `u64.max()`, `u64.swap(x)` | 2^64 - 1; the bytes in the other order. |
| `i128.mul(a, b)`, `i128.of(x)`, `i128.to_i64(a)` | The exact product of two `i64`; from an `i64`, and back if it fits. |
| `i128.mul_div(a, b, d)` | `a * b / d`, if that is an `i64`. The product alone need not be one. |
| `a + b`, `i128.try_add(a, b)`, `a +% b`, `a < b` | As for `u64`, with `sub` and `mul`. |
| `i128.div_rem(a, d)`, `i128.show(a)`, `i128.parse(s)` | Quotient and rest by an `i64`, toward 0; decimal text, and back. |
| `i128.least()`, `i128.largest()` | -2^127 and 2^127 - 1. |

```vow
import "std/i128.vow";
import "std/i32.vow";
import "std/u64.vow";
import "std/u8.vow";

type Colour { rgb(red: u8, green: u8, blue: u8) }

// Never outside of its type: `auto` knows the bounds of the three.
fn grey(c: Colour) -> u8 { i64.div(c.red * 30 + c.green * 59 + c.blue * 11, 100) }

// prints: 156
// prints: 44
// prints: 300 is no u8
// prints: -2147483648
// prints: 18446744073709551615
// prints: 3074457345618258602
// prints: true 9223372036854775808
proc main() {
  print_line(grey(Colour.rgb(255, 128, 40)));
  print_line(u8.wrap(300));
  match u8.check(300) {
    some(x) => print_line(x),
    none => print_line("300 is no u8"),
  };
  print_line(i32.wrap(2147483648));
  print_line(u64.max());
  print_line(option.or(i128.mul_div(9223372036854775807, 1000000, 3000000), -1));
  let x = u64.of(9223372036854775807);
  print_line($"{x + 1 > x} {x + 1}");
}
```

### `std/calendar.vow`

Days are numbers, counted from 1 January 1970, so that `day + 14` is two weeks later. A `calendar.Moment` is a point in time with
the distance from UTC, in minutes, at which it is told.

| Function | What it does |
|---|---|
| `calendar.day(d)`, `calendar.date_of(day)` | The number of a `calendar.Date.date(year, month, day)`, and back. |
| `calendar.weekday(day)`, `calendar.days_in(year, month)`, `calendar.is_leap(year)`, `calendar.is_date(d)` | 0 is Sunday. |
| `calendar.add_months(d, n)` | The same day in another month, or its last one. |
| `calendar.at(d, hour, minute, second, offset)`, `calendar.of_ns(ns, offset)` | A moment, from a date or from `time.now()`. |
| `calendar.shown(m)`, `calendar.with_offset(m, offset)` | What calendar and clock show, as a `time.Civil`; the same moment elsewhere. |
| `calendar.add_seconds(m, n)`, `calendar.compare(a, b)`, `calendar.ns(m)` | Counting with moments. |
| `calendar.parse(s)`, `calendar.text(m)`, `calendar.parse_date(s)`, `calendar.date_text(d)` | RFC 3339: `2026-01-31T23:59:59.25+01:00`. |
| `calendar.parse_http(s, year)`, `calendar.http(m)` | `Sat, 31 Jan 2026 22:59:59 GMT`; the two old forms are read, too. |

Every number is allowed, here and in `std/dates.vow`: a day or a moment that does not fit into an `i64` is the first or the last
one that does, as `time.after` has it. A zone and a schedule of `std/cron.vow` answer for every second; after the last one `cron.next`
gives `none`, and `cron.is_due` is `false` at an hour or a minute that no clock shows. A walk of `std/rrule.vow` that begins before
the year -9999 begins with it.

[`DATA.md`](DATA.md) has time zones by name and other formats of dates.

```vow
import "std/calendar.vow";

// prints: 2026-02-28
// prints: 27
// prints: Sat, 31 Jan 2026 22:59:59 GMT
proc main() -> i64 {
  let some(m) = calendar.parse("2026-01-31T23:59:59.25+01:00") else { none => 1 };
  let shown = calendar.shown(m);
  let today = calendar.Date.date(shown.year, shown.month, shown.day);
  let later = calendar.add_months(today, 1);
  print_line(calendar.date_text(later));
  print_line(calendar.day(later) - calendar.day(today) - 1);
  print_line(calendar.http(m));
  0
}
```

## 6. Programs

### `std/args.vow`

The arguments of a program, declared once. Each declaration gives a key, and the result is read by that key: a
name that was not declared, or a flag read as a number, is an error of the compiler.

| Function | What it does |
|---|---|
| `args.program(name, about)` | A program without arguments, to which the others add. |
| `args.flag(p, name, short, help)` | `--name` and `-s`. Read by `args.has` and `args.count`. |
| `args.option(p, name, short, what, help)`, `args.positional(p, what, help)` | A text. Read by `args.get`, `args.or` and, if there may be more, `args.texts`. |
| `args.number(p, name, short, what, least, most, help)`, `args.positional_number(p, what, least, most, help)` | A whole number within bounds. Read by `args.int` and `args.ints`. |
| `args.required(p)`, `args.optional(p)`, `args.many(p)`, `args.preset(p, value)` | Change what was declared last. An option may be missing, a positional argument may not, unless they say so. |
| `args.version(p, "1.2.0")` | `--version`, which prints the name of the program and the version. |
| `args.read(p)` | Reads the arguments of the program: `ok(r)`, or `stop(status)` after it has shown the help text, the version or the error. |
| `args.parse(p, list)`, `args.help(p)` | The same for a given list, without printing. |

`examples/times.vow` is a whole program.

```vow
import "std/args.vow";

// prints: 640 a.png
// prints: --width: "0" is not a whole number from 1 to 10000
proc main() {
  let p = args.program("resize", "Makes pictures smaller.");
  let added(p, width) = args.number(p, "width", "w", "PIXELS", 1, 10000, "The new width.");
  let p = args.preset(p, "640");
  let added(p, input) = args.positional(p, "INPUT", "The picture.");
  match args.parse(p, text.List.cons("a.png", text.List.nil)) {
    ok(r) => {
      let name = args.or(r, input, "");
      print_line(Str.concat(Str.push($"{args.int(r, width, 0)}", ' '), name));
      Str.drop(name);
      args.free_result(r)
    },
    help(s) => std.print_line(s),
    error(s) => std.print_line(s),
  };
  match args.parse(p, text.List.cons("--width=0", text.List.nil)) {
    ok(r) => args.free_result(r),
    help(s) => std.print_line(s),
    error(s) => std.print_line(s),
  };
  args.free(p);
}
```

### `std/cli.vow`

A type is the command line of a program: `derive (cli)` writes the functions that read it ([how a `derive` works](DERIVE.md)). `std/args.vow` below it is for arguments that are
only known when the program runs.

```vow
import "std/cli.vow";

type Format { png, jpeg @alias("jpg"), webp } derive (cli, show)

// Makes pictures smaller.
type Resize : Own {
  resize(
    input: Str, // The picture.
    width: i64 @short("w") @value("PIXELS") @default(640), // The new width.
    format: Format @default(Format.png), // What it is written as.
    title: option.Owned(Str), // A text for it.
    tags: vec.Vec(Str) @name("tag"), // A word to write into it.
    verbose: Bool @short("v"), // Says what it does.
  )
    where 1 <= width && width <= 10000,
} @version("1.2") derive (free, show, cli)

// prints: resize("a.png", 80, jpeg, none, ["x", "y"], true)
// prints: this does not hold: 1 <= width
// prints: unknown option "--widht", did you mean `--width`?
// prints: --format: "gif" is none of png, jpeg, webp
proc told(ref line: Str) {
  match Resize.parse(text.split(line, " ")) {
    ok(o) => {
      print_line(o);
      Resize.free(o);
    },
    help(s) => std.print(s),
    error(why) => std.print_line(why),
  }
}

proc main() {
  told("a.png -vw 80 --format=jpg --tag x --tag y");
  told("a.png -w 0");
  told("a.png --widht 80");
  told("a.png --format gif");
}
```

A program begins with `let ok(o) = Resize.read() else { stop(status) => status };`. `Resize.read()` takes the arguments of the program. When there is no value it has said why: `--help` and `--version` on
the standard output with the status 0, and what is wrong on the standard error with the status 2.

| Function | What it does |
|---|---|
| `T.read()` | Reads the arguments of the program: `ok(value)` or `stop(status)`. |
| `T.parse(list)` | The same for a list, without printing: `ok(value)`, `help(text)` or `error(why)`. |
| `T.help()` | The help text. |
| `T.completions(shell)` | A script for `bash`, `zsh` or `fish`. The program prints it for `--completions bash`, and `eval "$(resize --completions bash)"` turns it on. |

**What a field is.** One that has to be there is an argument in its place. One that may be missing is an option `--name`:

| Type of the field | On the command line |
|---|---|
| `Str`, `i64`, `u64`, `i128`, `f64`, `f32`, a type of choices, a refinement type | `INPUT`; with `@default(e)` an option `--name VALUE` |
| `Bool` | `--name`; with `@default(true)` it is `--no-name` |
| `option.Option(T)`, `option.Owned(T)` | `--name VALUE`, `none` when it is missing |
| `vec.Vec(T)` | `--name VALUE`, as often as one likes |
| a type with several constructors that have fields | the rest of the line is one of its commands |

A type whose constructors have no fields is one of choices, and a type `T = i64 where ..` is a number that is tested. Both need `derive (cli)`, too. Another type can be a field when it has a function
`fn T.cli_value(ref s: Str) -> cli.As(T)`, which returns `ok(value)` or `error("is no date")`.

**Commands.** Each constructor of a type with several is a command, and its comment is the help text for it. A last field with such a type makes commands with options before them, and commands can have commands:
`examples/todo.vow` is a whole program. An error names the command, and `todo add --help` shows what it takes.

**Options** for the `derive`:

| Option | Where | What it does |
|---|---|---|
| `@name("x")` | all | another name than that in the program; `dry_run` is `--dry-run` without it |
| `@version("1.2")` | the type | `--version` |
| `@short("w")` | a field | `-w`, and makes it an option |
| `@default(e)` | a field | the value when it is missing, any expression of its type; the help text shows it |
| `@value("PIXELS")` | a field | what stands for the value in the help text |
| `@env("PORT")` | a field | takes the variable of the environment when it is missing |
| `@count` | a field of the type `i64` | how often it is there: `-vvv` is 3 |
| `@arg`, `@option` | a field | an argument in its place, or an option, whatever its type is |
| `@command` | a field | its type is one of commands, where that cannot be seen from the type |
| `@alias("rm", "del")` | a constructor | other names of a command or a choice |
| `@hidden` | a field, a constructor | is not in the help text and the completions |

### `std/row.vow`

`derive (row)` makes what `std/sql.vow` reads and writes a row of a table with ([how a `derive` works](DERIVE.md)).

```vow
import "std/row.vow";

type Level { member, admin @rename("ADMIN") } derive (row, show)

type User : Own {
  user(
    id: i64 @column("primary key"),
    name: Str @rename("full_name"),
    level: Level @default(Level.member),
    score: option.Option(f64),
  ) where 0 < Str.len(name),
} derive (free, row)

proc read(ref names: Str, cells: vec.Vec(sql.Value)) {
  let rows = sql.rows_of(sql.names(names), cells, 1);
  match User.of_row(rows, 0) {
    ok(u) => {
      std.print_line($"{u.id} {u.name} {u.level}");
      User.free(u)
    },
    error(why) => std.print_line(why),
  };
  sql.Rows.free(rows)
}

// prints: "id" integer not null primary key, "full_name" text not null, "level" text, "score" real
// prints: 7 Ann admin
// prints: this does not hold: 0 < Str.len(name)
proc main() {
  let columns = User.columns();
  std.print_line($"{columns}");
  let ann = User.user(7, "Ann", Level.admin, option.Option.none());
  let cells = User.to_row(ann);
  User.free(ann);
  read(columns, cells);
  let nobody = sql.bind(sql.bind(sql.none(), sql.Value.int(8)), sql.Value.text(""));
  read(columns, sql.bind(sql.bind(nobody, sql.Value.null), sql.Value.null));
  Str.drop(columns)
}
```

| Made for `User` | What it is |
|---|---|
| `User.columns()` | the columns with their types, for a `create table` of SQLite, and for `sql.all`, `sql.first` and `sql.insert` of every database |
| `User.to_row(x)` | the fields as `sql.Value`s, for `sql.insert` |
| `User.of_row(rows, i)` | row `i`, or why it is no `User`: the column and what was expected |

`i64` and `Bool` are `integer`, `f64` is `real`, `Str` is `text`, `sql.Blob` is `blob`. An `option.Option` or `option.Owned` may be null, and any other column is `not null`. With `@default(e)` it may
be null, and is then `e`. A type of choices is a text, and a type such as `type Port = i64 where ..` a number that is tested; both have `derive (row)`, too. `u8`, `u16`, `u32`, `usize`, `i8`, `i16` and `i32` are `integer`, `f32` is `real`, and a cell
outside of their bounds is an error when it is read; `u64` and `i128` are refused, because an `integer` has 64 bits with a sign: store the text, or the `bits` of a `u64`. `@rename("x")` is another name for a column or a
choice, and `@column("unique")` stands behind the type of the column. A condition after `where` is tested when a row is read.

A type of your own can be a field when it has `T.to_value(x)`, `T.of_value(v)` and a function whose name says what its column is: `T.column_integer`, `T.column_real`, `T.column_text` or `T.column_blob`, as in
`fn Zip.column_text() -> Str { "text" }`. It has to be the kind of value that `T.to_value` gives: SQLite makes the number 1234 of the text `01234` in a column that is `integer`. The column of a
`sql.Value` has no type, so it keeps every value as it is, and may be null.

**For PostgreSQL**, `User.columns()` is not what a `create table` needs: `real` and `integer` have 4 bytes there, so that an `f64` loses digits without an error. [`DATABASES.md`](DATABASES.md#a-table-for-a-type)
says what to write.

Every column stands in quotes in `User.columns()` and in `sql.insert`, so a word of SQL such as `order` can be a name, and `userId` keeps its capital. In a query of your own you write such a name in quotes:
`select "order" from ..`, and with PostgreSQL also one with capitals. PostgreSQL has columns `ctid`, `xmin`, `xmax`, `cmin`, `cmax` and `tableoid` of its own in every table, and cuts names at 63 bytes.

SQLite has no `NaN`: it keeps null for it, which a column `not null` refuses and an `option.Option(f64)` reads as `none`.

### `std/api.vow`, `std/api/wire.vow` and `std/api/page.vow`

A type is an HTTP API: `derive (api)` writes the router of the server, the client and the OpenAPI description ([how a `derive` works](DERIVE.md)). A constructor is a call.

```vow
import "std/api.vow";
import "std/map.vow";

type Book : Own { book(id: i64, title: Str) } derive (free, json, api.schema)

// The books of a shop.
type Shop : Own {
  // Lists the books.
  list(genre: option.Owned(Str), most: i64 @default(20)) @get("/books", vec.Vec(Book)),
  // Shows one.
  one(id: i64) @get("/books/{id}", Book),
  // Adds one.
  add(title: Str) @post("/books", Book) @status(201) where 0 < Str.len(title),
  // Forgets one.
  remove(id: i64) @delete("/books/{id}"),
} derive (free, api)

proc list(ref shop: Str, genre: option.Owned(Str), most: i64) -> api.Answer(vec.Vec(Book)) {
  option.Owned.free(genre, Str.drop);
  api.Answer.ok(vec.push(vec.new(Book), Book.book(most, Str.clone(shop))))
}

proc one(ref shop: Str, id: i64) -> api.Answer(Book) { api.Answer.failed(404, $"no book {id}") }

proc add(ref shop: Str, title: Str) -> api.Answer(Book) { api.Answer.ok(Book.book(7, title)) }

proc remove(ref shop: Str, id: i64) -> api.Answer(Unit) { api.Answer.ok(Unit.unit) }

proc asked(ref method: Str, ref target: Str, ref body: Str) {
  let name = "Emma";
  match Shop.route(name, method, target, body, list = list, one = one, add = add, remove = remove) {
    none => std.print_line("no such path"),
    some(r) => {
      std.print_line(if r.status == 204 { "204" } else { $"{r.status} {r.allow}{r.body}" });
      api.Reply.free(r)
    },
  };
  Str.drop(name)
}

// prints: 200 [{"id":5,"title":"Emma"}]
// prints: 400 {"error":"most: a whole number is expected"}
// prints: 404 {"error":"no book 3"}
// prints: 201 {"id":7,"title":"Ulysses"}
// prints: 400 {"error":"this does not hold: 0 < Str.len(title)"}
// prints: 204
// prints: 405 GET, DELETE{"error":"this is there for GET, DELETE"}
// prints: no such path
// prints: GET /books?most=3
proc main() {
  asked("GET", "/books?most=5", "");
  asked("GET", "/books?most=x", "");
  asked("GET", "/books/3", "");
  asked("POST", "/books", "{\"title\":\"Ulysses\"}");
  asked("POST", "/books", "{\"title\":\"\"}");
  asked("DELETE", "/books/3", "");
  asked("PUT", "/books/3", "");
  asked("GET", "/bikes", "");
  let x = Shop.list(option.Owned.none(), 3);
  let q = Shop.request(x);
  Shop.free(x);
  std.print_line($"{q.method} {q.url}");
  api.Request.free(q)
}
```

`@get`, `@post`, `@put`, `@patch` and `@delete` say the path and the type of the answer; without a type a call answers nothing (204). A field that the path has in braces is there.
Any other is in the query of a `get` or `delete`, and a member of a JSON object in the body of the rest. `@query` puts one into the query, and with `@body` it is the whole body.
A field may be missing when it is an `option.Option`, an `option.Owned`, a `vec.Vec` in a query, where it is an empty list, or has a `@default(value)`. `@rename("other")` is its name outside, and `@status(201)`
the status of a call that went well. A `u64` or `i128` is a text in JSON, as with `derive (json)`. A condition after `where` is tested before the call.

| Made for `Shop` | What it is |
|---|---|
| `Shop.route(s, method, target, body, list = .., one = .., ..)` | the reply to a request, `none` when no call has the path. It takes one function for each call, so a call without one does not compile. A wrong value is 400, a wrong method 405 |
| `Shop.call.one(c, send, 7)` | the client: sends the request with `send` and gives an `api.Answer(Book)` |
| `Shop.request(x)`, `Shop.answer.one(status, body)` | the two halves of the client |
| `Shop.of_request(method, target, body)` | a request as a value of `Shop` |
| `Shop.openapi(title, version)` | the description as OpenAPI 3.1, a `json.Value` |

The path that says a word goes before the one with a field: `/books/new` is not the book `new`. `derive (api.schema)` at a type that an API uses describes it in `Shop.openapi`; without it
only its name is there.

`std/api.vow` knows no network. `std/api/wire.vow` has the rest:

| Function | What it does |
|---|---|
| `wire.answer(q, route)` | the `http.Response` to an `http.Request`, or none when no call has the path; for a server that is asked as `localhost`, `127.0.0.1` or `[::1]` |
| `wire.answer_to(hosts, sites, q, route)` | the same for a server with the names `hosts`, `"shop.example, localhost"`, and pages of `sites` may call everything, too: `"https://app.example.com https://admin.example.com"` |
| `wire.server(base)`, `wire.with_header(s, name, value)`, `wire.with_limits(s, l)`, `wire.Server.free(s)` | where a client sends to |
| `wire.send` | sends a request over HTTP or HTTPS: `Shop.call.one(s, wire.send, 7)`. When there is no answer the status is 0 |

`std/api/page.vow` has `page.fetch(step, name, Shop.request(x), ok, failed)`, which sends a request from a page ([`WEB.md`](WEB.md)). `examples/books/` has a server, a client for the
terminal and a page for one such type.

**Pages of other sites.** Any page can make a browser send a request here, with the cookies for this server. `wire.answer` calls nothing for these:

- 403: any request whose `host`, without the port, is not a name of the server. A page can have its own name lead to this machine once it is loaded; the browser then takes the
  server for the site of the page and shows it every answer. **A server that others reach under a name has to give it**, with `wire.answer_to("shop.example", "", q, route)`; behind a
  proxy that is the name which the proxy sends. For an own router there is `http.is_own_as(w, q, hosts)`, which also looks at the origin.
- 415: a body that does not say that it is `application/json`, which a form cannot say.
- 403: any request whose `origin` is not that of the server (`host`), or that a browser marks as `sec-fetch-site: cross-site` or `same-site`, unless somebody follows a link to here
  ([`HTTP.md`](HTTP.md#pages-of-other-sites)). When the browser does not mark it, an origin with `http://` counts only under the names of this machine: a server without TLS that others reach under a name gives itself as one of `sites`, `"http://shop.lan"`. A program such as `curl` sends neither header and is
  answered. For pages of `sites` to read the answers, the program has to add the headers for that and to answer `OPTIONS`. They ask with a script (`fetch`); a picture or a `<script>` in such a
  page does not say which site it is in, and is refused.

A `GET` comes through from a link in any page, so a call that changes something is a `@post`, `@put`, `@patch` or `@delete`, never a `@get`. `Shop.route` itself sees no headers and tests none of this.

**What JSON cannot say.** With an infinity or a `NaN` in a call nothing is sent: `Shop.call.one` gives `failed(0, ..)`, and `Shop.request` gives a request without a method, which `wire.send` does not send. In the
answer of a server it is 500. An object with the same member twice is 400, like a field that is twice in a query.

Who may call what is for the server to decide: before `wire.answer`, or in the functions with what is in `s`.

### `std/log.vow`

Events with a level and named values, one line each: `time=… level=info msg="request done" status=200`, or the same as an
object of JSON.

| Function | What it does |
|---|---|
| `log.start(h, form, least)` | A log that writes the events from level `least` on to `h`, which is mostly `io.stderr()`. `form` is `log.Form.text` or `log.Form.json`. `log.close(l)` closes it. |
| `log.debug(l, message)`, `log.info`, `log.warn`, `log.error` | An event of now. |
| `log.str(e, name, value)`, `log.int`, `log.num`, `log.bool` | Add a value to an event. |
| `log.send(l, e)` | Writes the line, by one call. |
| `log.always(l, name, value)` | A value that all events of this log have. |
| `log.takes(l, level)`, `log.parse_level(s)` | Whether events of a level are written. The level with a name. |
| `log.event_at(form, ns, level, message)`, `log.line(e)` | The same without a log and without a clock. |

An event below the level costs a comparison. What is logged cannot begin a line of its own or steer a terminal: control
characters come out as `\n` or `\u001b`.

```vow
import "std/log.vow";

// prints: {"time":"1970-01-01T00:00:00.005Z","level":"warn","msg":"slow \"disk\"","ms":310}
proc main() -> i64 {
  let e = log.event_at(log.Form.json, 5000000, log.Level.warn, "slow \"disk\"");
  print_line(log.line(log.int(e, "ms", 310)));
  let ok(h) = io.stderr() else { error(code) => code };
  let l = log.always(log.start(h, log.Form.text, log.Level.info), "task", "copy");
  log.send(l, log.int(log.info(l, "copied"), "files", 3));
  log.send(l, log.debug(l, "this one is not written"));
  log.close(l);
  0
}
```

### `std/path.vow`

Names of files as text; nothing here looks at the disk. `/` stands between the names, on every system: use it for names that mean the same everywhere, as in an archive or on a page. For files that a
program opens, `fs.resolve`, `fs.name` and the others of [`std/fs.vow`](IO.md) read a name as the system does, on Windows with [`std/winpath.vow`](#stdwinpathvow).

| Function | What it does |
|---|---|
| `path.normal(p)` | The shortest path that means the same: `a/c` for `a/./b//../c/`. |
| `path.join(dir, name)`, `path.resolve(dir, p)` | `name` under `dir`. `resolve` leaves an absolute `p` as it is, `join` does not. |
| `path.is_local(p)` | Whether `p`, joined to a directory, stays in it. Ask this for a name that comes from elsewhere. A name with a `\`, or with a letter and `:` in front, is refused on every system: Windows takes `..\a` for a way out and `C:/a` for a place on a disk. Linux allows such names of files. `12:30/log` is local. `!path.is_absolute(p)`, or that `path.resolve(dir, p)` begins with `dir`, is not enough: on Windows `C:/a`, `\a` and `..\a` pass both and lead out. |
| `path.name(p)`, `path.parent(p)` | `c.txt` and `/a/b` of `/a/b/c.txt`. |
| `path.stem(p)`, `path.extension(p)`, `path.with_extension(p, e)` | `a.tar` and `.gz` of `a.tar.gz`. |
| `path.relative(from, to)` | The way from one directory to another, or none. |

```vow
import "std/path.vow";

// prints: /srv/files/a.txt
// prints: refused
proc serve(ref name: Str) {
  if path.is_local(name) { print_line(path.join("/srv/files", name)) } else { std.print_line("refused") }
}

proc main() {
  serve("./x/../a.txt");
  serve("x/../../secret");
}
```

### `std/winpath.vow`

Names of files as Windows reads them: with a disk, a machine, `\` and `/`. It is the same on every system, so a server on Linux can take a name from Windows apart, and what comes out has `/` between the names.

| Function | What it does |
|---|---|
| `winpath.is_absolute(p)` | Whether `p` has a disk or a machine and begins at its root: `C:\a`, `\\server\share\a`. `\a` and `C:a` do not: what they mean depends on where the program is. |
| `winpath.normal(p)` | The shortest path that means the same: `C:/b` for `C:\a\..\b\`. |
| `winpath.join(dir, name)`, `winpath.resolve(dir, p)` | As in `std/path.vow`. In `C:\w`, `\a` is `C:/a`, `C:a` is `C:/w/a`, and `D:\a` is `D:/a`. |
| `winpath.name(p)`, `winpath.parent(p)` | `c.txt` and `C:/a` of `C:\a\c.txt`. |
| `winpath.relative(from, to)` | The way from one directory to another. None between two disks. Letters from A to Z are the same large and small. |
| `winpath.slashes(p)` | `p` with `/` for each `\`, without a `\\?\` in front that says nothing, and with one `/` between a machine and its share. |

Node (`win32` of its module `path`) and `ntpath` of Python read some names in another way:

| | here | Node and Python |
|---|---|---|
| `//server/share/a` | `/server/share/a`, on the disk of the program: only two `\` begin a machine, as for `fs.open` | on the machine `server` |
| `winpath.join(dir, name)` with `C:\x` or `\x` as `name` | under `dir`; `winpath.resolve` leaves `dir` | Python leaves `dir` |
| `winpath.is_absolute("\\a")` | no | Node and Python before 3.13: yes |
| `winpath.normal("\\\\s\\t")` | `\\s/t/`, with the root | Python: `\\s\t` |
| `winpath.normal("\\\\?\\C:\\a")` | `C:/a` | with `\\?\` |
| `winpath.name("a\\b\\")` | `b` | Python: nothing |

```vow
import "std/winpath.vow";

// prints: C:/work/notes/a.txt
// prints: a.txt
// prints: \\server/share/b
proc main() {
  print_line(winpath.resolve("C:\\work\\src", "..\\notes\\a.txt"));
  print_line(winpath.name("C:\\work\\a.txt"));
  print_line(winpath.normal("\\\\server\\share\\a\\..\\b"));
}
```

### `std/uuid.vow`

| Function | What it does |
|---|---|
| `uuid.v4()`, `uuid.v7()` | A random identifier, and one that sorts by the time it was made at: `ok(id)` or `error(code)`. |
| `uuid.of_random(a, b)`, `uuid.of_time(ns, b)` | The same from given bits, for tests. |
| `uuid.text(id)`, `uuid.parse(s)` | The 36 characters. |
| `uuid.eq(a, b)`, `uuid.compare(a, b)`, `uuid.version(id)`, `uuid.milliseconds(id)` | What two of them, and one of them, tell. |

```vow
import "std/uuid.vow";

// prints: 017f22e2-79b0-7000-8000-00000000002a
// prints: 36
proc main() -> i64 {
  print_line(uuid.text(uuid.of_time(1645557742000000000, 42)));
  let ok(id) = uuid.v4() else { error(code) => code };
  let s = uuid.text(id);
  print_line(Str.len(s));
  Str.drop(s);
  0
}
```

### `std/semver.vow`

`semver.parse(s)`, `semver.text(v)`, `semver.compare(a, b)` and `semver.free(v)`: versions such as `1.4.0-beta.2+linux` by the
rules of Semantic Versioning 2.0.0, with the fields `major`, `minor`, `patch`, `pre` and `build`.

`semver.range(s)` reads a range as npm has it: `^1.2`, `~1.2.3`, `>=1.2 <2`, `1.x`, `1.2 - 2.3`, `*`, and `||` for one or the other.
Numbers after an `x` mean nothing, and an `=` too many is read over: `~1.x.3` is `~1.x`, `^=1.2` is `^1.2`.
`semver.cargo_range(s)` reads one as Cargo has it, where `1.2` is `^1.2` and a comma stands between conditions. `semver.within(v, r)`
says whether a version is in it; `semver.free_range(r)` frees it. A pre-release such as `1.3.0-beta` is only in a range that names a
pre-release of 1.3.0, for both.

```vow
import "std/semver.vow";

// prints: -1
// prints: true
proc main() -> i64 {
  let some(a) = semver.parse("1.4.0-beta.2") else { none => 1 };
  let some(b) = semver.parse("1.4.0-beta.11") else {
    none => {
      semver.free(a);
      1
    },
  };
  print_line(semver.compare(a, b));
  match semver.range("^1.4.0-beta.1 || 3.x") {
    none => print_line("no range"),
    some(r) => {
      print_line(semver.within(a, r));
      semver.free_range(r)
    },
  };
  semver.free(a);
  semver.free(b);
  0
}
```

### `std/fake.vow` and `std/fake_http.vow`

What a program asks of the world has a service ([`LANGUAGE.md`](LANGUAGE.md) 5.10) in the module that does it, and each has a fake
for tests, which is given with `provide`:

| Service | Operations | Fake |
|---|---|---|
| `time.Clock` | `now()`, `monotonic()`, `sleep(ns)` | `fake.clock(c)`, `c` from `fake.clock.new(at)`: stands still but for `sleep` and `fake.clock.move(c, ns)` |
| `random.Random` | `seed()`, `fill(n, b)` | `fake.random(r)`, `r` from `fake.random.new(seed)`: the same numbers each time |
| `fs.Files` | `read(path)`, `write(path, s)`, `append(path, s)`, `exists(path)`, `remove(path)`, `rename(from, to)`, `list(path)`, `sync(path)` | `fake.files(f)`, `f` from `fake.files.new()`: files in memory; `fake.files.fail(f, path, code)` makes a path fail, and `fake.survives` every operation in turn (below) |
| `env.Env` | `args()`, `var(name)` | `fake.env(e)`, `e` from `fake.env.new(args)` and `fake.env.set(e, name, value)` |
| `log.Logger` | `event(level, message)`, `send(e)` | `fake.log(l)`, `l` from `fake.log.new()`: `fake.log.text(l)` has the lines, without the time |
| `http.Web` | `request(method, url, headers, body, limits)` | `fake_http.web(w)`, `w` from `fake_http.new()`: answers what `fake_http.answer(w, status, body)` and `fake_http.reply(w, r)` were given, in order; `fake_http.asked(w)` has the lines `METHOD URL`, `fake_http.requests(w)` all of it |

Each fake is a value that the test makes and gives back with `fake.clock.drop(c)` and so on. The operations borrow it, so the test can use it
before, during and after; `fake.files.read(f, path)` is what the program under test would read. A fake may be used by several threads. It
holds a `shared.Cell`, so it works where those do.

```vow
import "std/fake.vow";

proc save(ref name: Str, ref s: Str) -> Bool needs fs.Files, log.Logger {
  match fs.Files.write(name, s) {
    ok => true,
    error(code) => {
      log.Logger.send(log.int(log.Logger.event(log.Level.error, "not saved"), "code", code));
      false
    },
  }
}

proc test.a_full_disk_is_logged() -> Bool {
  let f = fake.files.new();
  let l = fake.log.new();
  fake.files.fail(f, "notes", io.no_space());
  let saved = provide fs.Files = fake.files(f), log.Logger = fake.log(l) { save("notes", "text") };
  let lines = fake.log.text(l);
  let ok = !saved && Str.eq(lines, "level=error msg=\"not saved\" code=28\n");
  Str.drop(lines);
  fake.log.drop(l);
  fake.files.drop(f);
  ok
}

// To the standard error, for `log.Logger` is the real one here.
proc main() -> i64 needs fs.Files, log.Logger { if save("/nowhere/notes", "text") { 1 } else { 0 } }
```

**Disks that fail.** `fake.survives(start, run, sound)` runs a save with a fault at its first operation, at its second, and so on over all of
them, each time on new files that `start` has made:

```vow
import "std/fake.vow";

proc save(ref s: Str) -> io.Done needs fs.Files {
  fs.Files.write("notes.new", s)?;
  fs.Files.sync("notes.new")?;
  fs.Files.rename("notes.new", "notes")?;
  // The new name is on the disk after this.
  fs.Files.sync(".")
}

proc test.a_save_survives() -> Bool {
  fake.survives(
    proc(ref f) => { fake.files.write(f, "notes", "old"); Unit.unit },
    proc(ref f) => provide fs.Files = fake.files(f) {
      match save("new") { ok => true, error(code) => false }
    },
    proc(ref f, saved) => fake.files.has(f, "notes", "new") || !saved && fake.files.has(f, "notes", "old")
  )
}
```

`run` says whether it did what it should, and `sound` whether the files are then as they may be. The faults are an error with nothing done,
no space left with nothing and with one byte written, and a crash before the operation. After an error the program goes on; its files are looked at then, and
once more after a crash at the end. A crash leaves what was synced, or the names and half of what was written, or everything. Without the first `sync` above the test
fails and prints

```text
fake.survives: the files are wrong after a run without a fault and a crash at the end: only what was synced is left; `run` had said true
```

After a crash all operations are errors until `run` ends, so a `run` that tries again for ever does not end. Directories themselves are always there, names reach the disk in the
order of the operations, and reads are never short: `fs.read` gives a whole file or an error. A test sets one fault by itself with
`fake.files.fault(f, n, fault)` (`fake.Fault.error(code)`, `cut(bytes, code)` or `crash(left)`), and looks with
`fake.files.hit(f)`, `fake.files.count(f)`, `fake.files.restart(f)`, `fake.files.crash(f, left)`, `fake.files.settle(f)` and `fake.files.has(f, path, s)`.

`log.Logger` writes text to the standard error and leaves out the level `debug`. A `log.Log` with another handle or form is given with
`provide log.Logger { event(level, m) => log.event(l, level, m), send(e) => log.send(l, e) } { .. }`. The fake for HTTP is in a module of its own
because it needs all of HTTP and TLS.

### `std/ui/`

Interfaces made of controls. [`UI.md`](UI.md) shows how to write one, with all controls, tests and limits. Effects such as requests and timers are those of
`std/ui.vow` ([`WEB.md`](WEB.md)).

| Import | Main names |
|---|---|
| `std/ui/kit.vow` | `kit.button`, `kit.field`, `kit.select`, `kit.dialog`, `kit.table` and some forty others. A choice is a `kit.One(n)`: `0 <= i < n` is proved. |
| `std/ui/valid.vow` | `valid.Within(least, most)`, a number between two others; `valid.check(rule, s)` gives a `valid.Text(rule)`, which has the proof of `rule(s)`. The rules `valid.is_filled`, `valid.is_mail`, `valid.is_count`; any `fn(ref Str) -> Bool` is one. |
| `std/ui/chart.vow` | `chart.bars`, `chart.lines`. |
| `std/ui/look.vow` | `look.row`, `look.col`, `look.pad`, `look.fill` and others make a `look.Look`, a value of 14 numbers; `look.Theme` says what colours and sizes stand for. |
| `std/ui/motion.vow` | `motion.at(run, now)`: where a spring is at a time. `motion.go` sends it elsewhere with the speed that it has. |
| `std/ui/draw.vow` | `draw.open`, `draw.within`, `draw.part`, `draw.each`, `draw.local`: the tree of boxes. A box that is not closed does not check: the picture is linear. |
| `std/ui/dom.vow` | `dom.start`, `dom.step`, `dom.stop`: the tree as a page. `dom.first`: its first picture on a server ([`UI.md`](UI.md#the-first-picture-from-the-server)). |
| `std/ui/stage.vow` | `stage.begin`, `stage.act`, `stage.end`: the tree in a test. |
| `std/ui/picture.vow` | `picture.of(state, show, width, height, scale, dark, letters)`, `picture.png`: the tree as a picture. |
| `std/ui/fonts.vow` | `fonts.system(directories, text, code)`: the typefaces that are installed, for `picture.of`. |
| `std/ui/layout.vow` | `layout.run`: where each box is. It knows no screen: the caller says how large a text is. |
| `std/ui/paint.vow` | `paint.canvas`, `paint.box`, `paint.shadow`, `paint.filled`: a picture in memory. |
| `std/ui/shell.vow` | `shell.step`, `shell.event`: a window without a system. It takes events and gives the pixels that are new. `vow run --window` puts it into a real one. |
| `std/ui/files.vow` | `files.field`, `files.choose`, `files.read`, `files.send`: files that the user of a page chooses ([`UI.md`](UI.md#files-and-formatted-text)). |
| `std/ui/prose.vow` | `prose.field`, `prose.mark`: a field for Markdown with a bar. `prose.show`: a parsed text as boxes ([`UI.md`](UI.md#files-and-formatted-text)). |
| `std/ui/parts.vow` | `parts.start`, `parts.step`, `parts.whole`: for pages of `std/html.vow`, parts that are drawn again only when their value changes ([`WEB.md`](WEB.md#parts-that-are-drawn-again-only-when-they-change)). |
| `std/ui/reader.vow` | `reader.parts`: what a screen reader hears of the tree, with roles, names, values and places. |

### Threads

`std/chan.vow` (channels), `std/shared.vow` (a value that several threads use in turn), `std/arc.vow` (one that several own and read), `std/order.vow` (pools, pipelines, servers, locks and channels whose threads cannot wait for each other in a circle), `std/par.vow` (folds, maps and sorting in pieces) and `std/task.vow` are in
[`THREADS.md`](THREADS.md). `std/task.vow` has tokens that end waiting, with deadlines, and groups of calls that run at once: `task.all`, `task.all_ok`, `task.first_ok`, `task.race`,
`task.each`, `task.jobs`, `task.within`, `task.retry` and `task.every` (section 7 there).

## 7. Tests

`vow test FILE --schedules N` runs a test with threads in every order of them, or in `N` ([`THREADS.md`](THREADS.md), section 8); fakes from section 6 may be used by its threads.

### `std/gen.vow`

Makes values for tests with parameters ([`LANGUAGE.md`](LANGUAGE.md) 10, `vow test`). A generator is a proc
`T.gen(ref t: gen.Tape) -> gen.Of(T)`, which gives `gen.Of.made(T, x)`, or `gen.Of.refused(T)` when there is no value for these choices.
`derive (gen)` writes one; write it by hand when it should make other values, or when most values fail a condition:

```vow
import "std/gen.vow";
import "std/vec.vow";

// Text as it stands in a file of settings, and two numbers of which the second is larger.
type Entry : Own { entry(name: Str, text: Str) } derive (free, show)

type Span { span(from: i64, to: i64) where from <= to } derive (show)

proc Entry.gen(ref t: gen.Tape) -> gen.Of(Entry) {
  gen.Of.made(Entry.entry(gen.str_of(t, "abcxyz_"), gen.utf8(t)))
}

proc Span.gen(ref t: gen.Tape) -> gen.Of(Span) {
  let a = gen.between(t, 0, 1000);
  let b = gen.between(t, a, 1000);
  if a <= b { gen.Of.made(Span.span(a, b)) } else { gen.Of.refused() }
}

proc test.nothing_is_negative(ref entries: vec.Vec(Entry), s: Span) -> Bool {
  match s { span(from, to) => 0 <= to - from && 0 <= vec.len(entries) }
}

proc main() {}
```

| Generator | What it makes, and what is simplest |
|---|---|
| `gen.int(t)` | Any `i64`: mostly small ones, and often the extremes, powers of two and their neighbours. 0, 1, -1, 2, -2, .. |
| `gen.between(t, lo, hi)`, `gen.below(t, n)` | One of `lo .. hi`, with both, or of `0 .. n - 1`. What is nearest to 0 comes first. |
| `gen.bool(t)`, `gen.float(t)`, `gen.float_as(f32, t, f32.of)` | `false` first. Whole floats first, then fractions, then `-0.0`, the infinities, a NaN and the like, then any bits. |
| `gen.bits(T, t, make)`, `gen.words(T, t, make)` | What `make` makes of any 64 bits, 0 first, and of two times 64, a number that fits into an `i64` first. `derive (gen)` and `vow test` take them for `u64` and `i128`. |
| `gen.ascii(t)`, `gen.str_of(t, alphabet)` | Letters first; the bytes of `alphabet` in its order. |
| `gen.utf8(t)`, `gen.str(t)` | Characters of all planes, `é` first after ASCII. `gen.str` makes any bytes, which is what a `Str` is, and is what is taken for a `Str`. |
| `gen.vec(T, t, make, free)`, `gen.list`, `gen.map`, `gen.intmap` | Containers of what `make` makes. The keys of a map are any strings or numbers. |
| `gen.option(T, t, make)`, `gen.owned(T, t, make, free)` | `none` first. |
| `gen.one_of(T, t, choices, clone)` | A copy of an element of a vector, the first one first. |
| `gen.either(T, t, first, second)` | What one of two generators makes. |
| `gen.such_that(T, t, make, test, free)` | What `make` makes and `test` accepts. It tries up to 1000 times for a case, so `test` should accept a good part. |
| `gen.again(T, t, once)` | The same for a generator that finds out in the middle that it must refuse. |
| `gen.check(T, seed, cases, make, run)` | Runs `run` for so many values in a program of your own, also in a browser, and gives the number of the first case that fails, or -1. It does not look for smaller values. |

A generator of your own decides by these, or by `gen.choose(t, n, wish)`, one of `0 .. n - 1`: `wish` is what a random tape takes, from
`gen.random(t)` and `gen.size(t)`, and a tape with given choices ignores it. So the value may depend only on what is chosen.
`gen.open(t, what)` and `gen.close(t)` go round a part that contains others of its kind, such as a tree with its subtrees; `vow test`
then tries the part inside in place of the whole. `what` is any number but 0.

### `std/model.vow`

Goes through every state that a system can reach: a protocol, a lock, a game. A state is a value of a type of yours, with `derive (eq, hash, show, free)`,
and a proc or `fn` gives the steps that are possible from a state, each with its name and the state after it. When something does not hold in a state, a shortest way
to it is printed:

```vow
import "std/hash.vow";
import "std/model.vow";

// Two threads that add 1 to a number: each reads it and then writes what it read, plus 1.
type Thread {
  start,
  has(n: i64),
  done,
} derive (eq, hash, show)

type State { state(number: i64, a: Thread, b: Thread) } derive (eq, hash, show, free)

fn next(s: State, out: model.Steps(State)) -> model.Steps(State) {
  let state(x, a, b) = s;
  let out = match a {
    start => model.step(out, "a reads", State.state(x, Thread.has(x), b)),
    has(n) => model.step(out, "a writes", State.state(n + 1, Thread.done, b)),
    done => out,
  };
  match b {
    start => model.step(out, "b reads", State.state(x, a, Thread.has(x))),
    has(n) => model.step(out, "b writes", State.state(n + 1, a, Thread.done)),
    done => out,
  }
}

fn right(s: State) -> Bool {
  match s {
    state(x, done(), done()) => x == 2,
    _ => true,
  }
}

// prints: does not hold after 4 steps:
// prints:   start: state(0, start, start)
// prints:   1. b reads: state(0, start, has(0))
// prints:   2. a reads: state(0, has(0), has(0))
// prints:   3. b writes: state(1, has(0), done)
// prints:   4. a writes: state(1, done, done)
proc main() -> i64 {
  let l = model.may_end(model.at_most(1000));
  let ok = model.check(
    State.eq, State.hash, State.show, State.free, State.state(0, Thread.start, Thread.start), next,
    right, l
  );
  if ok { 1 } else { 0 }
}
```

| Name | |
|---|---|
| `model.check(S, eq, hash, show, free, start, next, holds, l)` | Whether `holds` holds in every state and each has a next one. Prints how many states there are, or the way to the one that is wrong. |
| `model.reaches(S, eq, hash, show, free, start, next, wanted, l)` | Whether there is a state for which `wanted` holds. Prints the way. |
| `model.search(S, eq, hash, free, start, next, wanted, l)` | What both use: a `model.Result(S)` with how it ended (`all`, `found`, `stuck`, `more`), the number of states, the largest distance and the way. Prints nothing. |
| `model.step(S, out, name, state)`, `model.step_by(S, out, who, name, state)` | One more step, for `next`. Texts for names are only made for the way that is printed, so give parts to `step_by` rather than a text that is built each time. |
| `model.at_most(n)`, `model.to_depth(l, n)` | How many states there may be, and how many steps from the start. When there are more, that is said, and `check` and `reaches` are `false`: it is not known. |
| `model.may_end(l)` | A state without a next one (a deadlock) is not an error. When only some may be the last, leave it out and give those a step to themselves. |

A test is `proc test.lock() -> Bool { model.check(..) }`, and `vow test` runs it again only when the model changes. With several states to start from, begin with one whose steps lead
to them. All that `next` uses is in the state, since a function value cannot hold a borrowed variable; numbers and other values that may be copied can also come from outside,
as `repaired` in `examples/lock.vow`.

States may own memory, such as a vector of messages; then `next` borrows the state (`ref s: S`) and builds new ones. Small states are fast: on one core of a busy server about three
million states of three numbers in a second, and 600,000 of eight fields with seven steps from each. A state takes the words of its fields (LANGUAGE.md 9.3) and 20 to 40 bytes. That the search misses nothing is tested against
another algorithm on random graphs, but not proved.

### `std/bench.vow`

What `bench "name" { .. }` blocks call ([`TOOLS.md`](TOOLS.md), Measurements). One of these is called once in a block:

| Function | What it does |
|---|---|
| `bench.each(T, run)` | Measures `run(i)`, a `proc(i: i64) -> T`, where `i` is the number of the round. |
| `bench.fresh(A, T, make, run)` | Measures `run(a)` for an `a` of its own, `make(i)`, in each round. The time for `make` does not count. |

`T` is a type that may be copied. The last value is kept, so what it takes to compute it is not left out. What is the same in every round and only computes, such as
`f(3)` for a small `fn`, may still be done once for all of them: compute with `i`.

## 8. Limits

- A key in a map, and an element that `sort` compares, is compared by the function that is
  given: the library asks for no instances of `std.Ord` or `std.Equal` yet ([`LANGUAGE.md`](LANGUAGE.md) 5.14).
- `match` on a variable does not rewrite the facts already in scope about it: use
  `match x as y with h` and a lemma such as `eq.cong`.
- A `ref` argument is a variable, a part of one or a string literal. The result of a call is bound
  by a `let` first, so that somebody frees it.

## 9. Packing, archives and checksums

### Streams: `std/stream.vow`

A module with a format has a linear type `Stream` and four functions for it, which are the same for packing and for unpacking:

| Function | What it does |
|---|---|
| `gzip.feed(u, s)` | Gives the stream the next bytes of the input. |
| `gzip.end(u)` | Says that no more will come. |
| `gzip.next(u)` | Asks for output: `some(u, piece)`, `wants(u)` if it needs input, `done`, or `bad(why)`. |
| `gzip.free(u)` | Gives the stream back before its end. `done` and `bad` have done that. |

`stream.through(u, from, to, gzip.feed, gzip.end, gzip.next, gzip.free)` runs a stream between two open files, and `stream.each` gives each piece to
a proc, which may stop. An unpacking stream of `gzip` needs 170 kB, a packing one 600 kB, however long the data is, and a piece has at
most 132 kB, so a small file that unpacks to a huge one can be noticed on the way.

```vow
import "std/gzip.vow";

// The output of a stream that gets its input in pieces of `size` bytes, or what is wrong with it.
proc run(u: gzip.Stream, ref input: Str, size: i64) -> Str {
  loop (u: gzip.Stream = u, at: i64 = 0, out: Str = "") -> Str {
    match gzip.next(u) {
      some(u, piece) => { let more = Str.concat(out, piece); Str.drop(piece); continue(u, at, more) },
      wants(u) => if at < Str.len(input) {
        continue(gzip.feed(u, text.slice(input, at, at + size)), at + size, out)
      } else {
        continue(gzip.end(u), at, out)
      },
      done => break(out),
      bad(why) => { Str.drop(out); break(why) },
    }
  }
}

// prints: a piece at a time, a piece at a time
// prints: the data ends too early
proc main() {
  let packed = run(gzip.packing(gzip.Format.gzip, gzip.Level.best), "a piece at a time, a piece at a time", 5);
  print_line(run(gzip.unpacking(gzip.Format.gzip), packed, 7));
  let cut = text.slice(packed, 0, 20);
  print_line(run(gzip.unpacking(gzip.Format.gzip), cut, 7));
  Str.drop(cut);
  Str.drop(packed);
}
```

### `std/checksum.vow`

Sums that find damage. None of them helps against somebody who changes the data on purpose; `std/blake3.vow` and
`std/crypto/hmac.vow` do.

| Function | What it does |
|---|---|
| `checksum.crc32(s)` | CRC-32 of gzip, zip and PNG. |
| `checksum.crc32c(s)` | CRC-32C (Castagnoli) of iSCSI, ext4 and snappy. |
| `checksum.crc64(s)` | CRC-64 of xz files, all 64 bits as an `i64`. |
| `checksum.adler32(s)` | Adler-32 of zlib. |
| `checksum.xxh64(s, seed)`, `checksum.xxh32(s, seed)` | xxHash, for hash tables and for zstd and lz4 frames. `xxh64` gives all 64 bits as an `i64`. |

In parts: `checksum.crc32_more(sum, s, from, to)` goes on from `sum`, which is 0 at first, and so do `crc32c_more`, `crc64_more` and `adler32_more`, which begins with 1.
`checksum.xxh64_start(seed)`, `xxh64_add(x, s, from, to)` and `xxh64_end(x)` do it for xxHash, with a value that is owned.

```vow
import "std/checksum.vow";

// prints: 3421780262 3808858755 152961502 true
proc main() {
  let s = "123456789";
  let parts = checksum.crc32_more(checksum.crc32_more(0, s, 0, 4), s, 4, 9);
  print_line($"{checksum.crc32(s)} {checksum.crc32c(s)} {checksum.adler32(s)} {parts == checksum.crc32(s)}");
  Str.drop(s);
}
```

### `std/blake3.vow`

BLAKE3, a cryptographic hash.

| Function | What it does |
|---|---|
| `blake3.hash(s)` | 32 bytes. |
| `blake3.keyed(key, s)` | The same with a key of 32 bytes, which the types ask for. Compare two of them with `ct.same_text`. |
| `blake3.derive(context, secret, n)` | A key of `n` bytes from a secret, for the purpose that `context` names. |
| `blake3.start()`, `blake3.start_keyed(key)` | A hasher for text that comes in pieces. |
| `blake3.add(h, s)`, `blake3.add_range(h, s, from, to)`, `blake3.finish(h, n)`, `blake3.drop(h)` | Adds, and gives the hash with `n` bytes. |

A length that there is no room for ends the program with `out of memory`, as with `sha3.shake`.

```vow
import "std/blake3.vow";
import "std/encoding.vow";

// prints: 6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85
// prints: 6437b3ac38465133ffb63b75273a8db548c558465d79db03
proc main() {
  let h = blake3.hash("abc");
  print_line(encoding.hex(h));
  Str.drop(h);
  let h = blake3.finish(blake3.add(blake3.add(blake3.start(), "a"), "bc"), 24);
  print_line(encoding.hex(h));
  Str.drop(h);
}
```

### `std/lz4.vow` and `std/snappy.vow`

Two formats that pack little and are unpacked fast.

| Function | What it does |
|---|---|
| `lz4.compress(s)` | A frame as the program `lz4` writes them, with a checksum. |
| `lz4.decompress(s, most)` | The text of all frames in `s`: `ok(text)`, `too_long` above `most` bytes, or `bad(why)`. |
| `lz4.packing()`, `lz4.unpacking()` | Streams, with `lz4.feed`, `end`, `next` and `free`. |
| `lz4.pack_file(from, to)`, `lz4.unpack_file(from, to)` | A stream between two open files. |
| `lz4.pack_block(s)`, `lz4.unpack_block(s, most)` | A bare block, which other formats have inside and which does not say how long it or its text is. |

`std/snappy.vow` has the same functions: `snappy.compress` and the streams are for the framed format (`.sz`), `snappy.pack_block` for the bare one,
which Parquet and many databases use. Frames that need a dictionary and those of `lz4 -l` are refused.

```vow
import "std/lz4.vow";
import "std/snappy.vow";

fn shown(ghost most: i64, r: stream.Unpacked(most)) -> Str {
  match r { ok(s) => s, too_long => "too long", bad(why) => why }
}

// prints: ten times ten times ten times ten times.
// prints: too long
// prints: a copy from before the beginning
proc main() {
  let s = "ten times ten times ten times ten times.";
  let packed = lz4.compress(s);
  print_line(shown(lz4.decompress(packed, 100)));
  print_line(shown(lz4.decompress(packed, 20)));
  print_line(shown(snappy.unpack_block("\x05\x00a\x0e\x02\x00", 100)));
  Str.drop(packed);
  Str.drop(s);
}
```

### `std/zstd.vow`

Zstandard, which packs better than gzip and is unpacked faster.

| Function | What it does |
|---|---|
| `zstd.compress(s, level)` | A frame with a checksum. `level` is `zstd.Level.fast`, about what `zstd -1` does, or `usual`, about `zstd -3`. |
| `zstd.decompress(s, most)` | The text of all frames in `s`: `ok(text)`, `too_long` above `most` bytes, or `bad(why)`. |
| `zstd.packing(level)`, `zstd.unpacking()` | Streams, with `zstd.feed`, `end`, `next` and `free`. |
| `zstd.unpacking_within(window)` | A stream that refuses frames whose copies reach back more than `window` bytes, which is the memory it may take. `unpacking` allows 128 MB. |
| `zstd.pack_file(level, from, to)`, `zstd.unpack_file(from, to)` | A stream between two open files. |

Frames of every level of the program `zstd` are read. Those that need a dictionary are refused. There are no levels for packing that are slower than `usual`.

```vow
import "std/zstd.vow";

fn shown(ghost most: i64, r: stream.Unpacked(most)) -> Str {
  match r { ok(s) => s, too_long => "too long", bad(why) => why }
}

// prints: ten times ten times ten times ten times.
// prints: too long
// prints: the data ends too early
proc main() {
  let packed = zstd.compress("ten times ten times ten times ten times.", zstd.Level.usual);
  print_line(shown(zstd.decompress(packed, 100)));
  print_line(shown(zstd.decompress(packed, 20)));
  let cut = text.slice(packed, 0, 20);
  print_line(shown(zstd.decompress(cut, 100)));
  Str.drop(cut);
  Str.drop(packed);
}
```

### `std/brotli.vow`

Unpacks brotli data, which web servers send (`content-encoding: br`). It does not pack.

| Function | What it does |
|---|---|
| `brotli.decompress(s, most)` | The text: `ok(text)`, `too_long` above `most` bytes, or `bad(why)`. |
| `brotli.unpacking()` | A stream, with `brotli.feed`, `end`, `next` and `free`. It needs up to 25 MB when the data is long and copies reach back the 16 MB that the format allows. |
| `brotli.unpack_file(from, to)` | A stream between two open files. |

Data for windows of more than 16 MB (`brotli --large_window`) is refused. The words that brotli knows beforehand add 125 kB to a program. They come from
the brotli library and are under the MIT licence: who passes the program on has to add the text of [`std/LICENSE-brotli`](../std/LICENSE-brotli).

```vow
import "std/brotli.vow";

fn shown(ghost most: i64, r: stream.Unpacked(most)) -> Str {
  match r { ok(s) => s, too_long => "too long", bad(why) => why }
}

// prints: hello
// prints: too long
// prints: the data ends too early
proc main() {
  print_line(shown(brotli.decompress("\x03\x02\x80hello\x03", 100)));
  print_line(shown(brotli.decompress("\x03\x02\x80hello\x03", 4)));
  print_line(shown(brotli.decompress("\x03\x02\x80hell", 100)));
}
```

### `std/xz.vow`

Unpacks xz files, which are smaller than those of the other formats here and slower to unpack. It does not pack.

| Function | What it does |
|---|---|
| `xz.decompress(s, most)` | The text of all streams in `s`: `ok(text)`, `too_long` above `most` bytes, or `bad(why)`. |
| `xz.unpacking()` | A stream, with `xz.feed`, `end`, `next` and `free`. It refuses files whose copies reach back more than 128 MB; `xz -9` makes files that need 64 MB. |
| `xz.unpacking_within(window)` | The same with another limit, which is about the memory it may take. |
| `xz.unpack_file(from, to)` | A stream between two open files. |

The checksums and the list of the blocks at the end have to be right. Files with SHA-256 as their check (`xz --check=sha256`), or with a filter
in front of LZMA2 (`--delta`, `--x86` ..), are refused.

```vow
import "std/xz.vow";

fn shown(ghost most: i64, r: stream.Unpacked(most)) -> Str {
  match r { ok(s) => s, too_long => "too long", bad(why) => why }
}

// prints: hello
// prints: too long
// prints: the data ends too early
proc main() {
  let packed = "\xfd7zXZ\x00\x00\x01i\"\xde6\x02\x00!\x01\x00\x00\x00\x007'\x97\xd6\x01\x00\x04hello\x00\x00\x00\x00\x86\xa6\x106\x00\x01\x19\x05\xbc\xe8\xec\xcb\x90B\x99\x0d\x01\x00\x00\x00\x00\x01YZ";
  print_line(shown(xz.decompress(packed, 100)));
  print_line(shown(xz.decompress(packed, 4)));
  let cut = text.slice(packed, 0, 30);
  print_line(shown(xz.decompress(cut, 100)));
  Str.drop(cut);
  Str.drop(packed);
}
```

### Archives: `std/archive.vow`, `std/tar.vow`, `std/zip.vow`

The name of an entry is a text that somebody else wrote, such as `../../.ssh/authorized_keys`. Whatever writes, on the disk or into an archive, takes an
`archive.Name` instead, whose type has the proof that the path stays in the directory it is joined to. So no name in an archive leads out, also not through a link that
was in the directory before or that another process puts there in the meantime ([`std/dir.vow`](IO.md#below-an-open-directory)).

| Function | What it does |
|---|---|
| `archive.name(s)` | `some(name)` with the path in its shortest form, or `none` if it leads out, is absolute or empty, or has a byte 0, a `\` or a disk such as `C:` in front (`path.is_local`). |
| `archive.create(root, name, mode)` | Begins a file under `root` and makes the directories above it: `ok(d)`, whose `d.h` is open for writing, or `error(code)`. A link in the place of a directory is an error, and so are the name `.` and those of unfinished files, such as `.vow-0.part`. |
| `archive.keep(d)`, `archive.discard(d)` | The file is complete and replaces what has its name, in one step; or it is removed. It has the permissions of `mode` less the mask of the user, also if the file that it replaces had others. Until then it is called `.vow-N.part` with a random number, and what was there stays. |
| `archive.draft(path, mode)` | The same for any path. |
| `archive.make_dir(root, name)` | Makes a directory under `root` and those above it. |
| `archive.free(e)`, `archive.free_name(n)` | |

An `archive.Entry` has the fields `name` (a `Str`, as it stands in the archive), `kind` (`file`, `directory`, `link`, `hard_link`, `other`), `size`, `mode`, `modified`
(seconds since 1970) and `target`. The library cannot make links or set times on the disk.

**tar**, read and written a piece at a time:

| Function | What it does |
|---|---|
| `tar.reader()`, `tar.feed(r, s)`, `tar.end(r)`, `tar.free(r)` | As for the streams above. |
| `tar.next(r)` | `entry(r, e)`, then `data(r, piece)` for its bytes and `finished(r)`; `wants(r)`, `done` or `bad(why)`. |
| `tar.writer()` | A `tar.Writer(0)`. The number is how many bytes the last file still lacks. |
| `tar.file(w, name, size, mode, modified)` | A `tar.Writer(size)`. |
| `tar.data(w, s, n)` | The first `n` bytes of `s`. More than the file lacks are not accepted. |
| `tar.directory(w, name, mode, modified)`, `tar.link(w, name, target, modified)`, `tar.finish(w)` | Like `file` they need a writer that lacks nothing. `finish` gives the last bytes. |
| `tar.take(w)` | What was made so far, as `taken(w, piece)`. |

Links, directories, devices and pipes have no data, whatever length their header has. `bad(why)` answers where Python's tarfile, GNU tar and others read different things: a pax
header that gives one of these a length, a file with data whose name ends with `/`, and two headers in front of one entry that give it two names.

ustar, pax and the headers of GNU for long names are read. Files with holes in GNU's format are refused.

```vow
import "std/tar.vow";

fn small(ref name: archive.Name) -> Str {
  let w = tar.file(tar.writer(), name, 5, 420, 0);
  // Without the next line `tar.finish` does not check: 5 bytes are missing.
  let w = tar.data(w, "hello", 5);
  tar.finish(w)
}

// prints: ../a leads out
// prints: notes/a: 5 bytes
// prints: hello
proc main() {
  let bad = archive.name("../a");
  if !option.has(bad) { print_line("../a leads out") }
  option.free(bad, archive.free_name);
  let some(name) = archive.name("notes//b/../a") else { none => Unit.unit };
  let s = small(name);
  archive.free_name(name);
  loop (r: tar.Reader = tar.end(tar.feed(tar.reader(), s))) -> Unit {
    match tar.next(r) {
      entry(r, e) => {
        print_line($"{e.name}: {e.size} bytes");
        archive.free(e);
        continue(r)
      },
      data(r, piece) => {
        std.print_line(piece);
        continue(r)
      },
      finished(r) => continue(r),
      wants(r) => break(tar.free(r)),
      done => break(Unit.unit),
      bad(why) => break(std.print_line(why)),
    }
  }
}
```

**zip**, read from an open file or a text, because its directory stands at the end; written a piece at a time:

| Function | What it does |
|---|---|
| `zip.open(h)`, `zip.open_text(s)`, `zip.close(a)` | `ok(a)`, `bad(why)` or `error(code)`. `a.entries[i].e` is an `archive.Entry`. |
| `zip.find(a, name)` | `some(i)` with the number of the entry, or `none`. |
| `zip.read(a, i, most)` | All its bytes: `ok(s)`, `too_long`, `bad(why)` or `error(code)`. |
| `zip.each(a, i, s, take)` | Gives them to a proc one piece after the other, with a state, as `stream.each` does. |
| `zip.writer()`, `zip.add(w, name, s, level, mode, modified)` | A file whose text is at hand. `level` is a `gzip.Level`. |
| `zip.directory(w, name, mode, modified)`, `zip.link(w, name, target, modified)` | A name may have 65535 bytes, that of a directory 65534. The types ask for that. |
| `zip.begin_file(w, name, level, mode, modified)`, `zip.data(f, s)`, `zip.end_file(f)` | A file whose bytes come in pieces. `end_file` gives the writer back. |
| `zip.take(w)`, `zip.take_file(f)`, `zip.finish(w)` | What was made so far, and the last bytes. |

`zip.open` answers with every entry of the directory, or with `bad(why)`: an archive is refused if its end says another number of entries, if it has two ends or two
directories, or if its records for large numbers say something else than the others. An archive from before these records may have more than 65535 entries, and its end
the last 16 bits of their number. `zip.read` and `zip.each` refuse an entry about which the bytes in front of its data say something else than the directory.

Entries are stored or packed with deflate, and may have more than 4 GB. Encrypted entries, other methods, and archives in which entries lie on top of each other are
refused. More bytes than the directory says never come out of an entry.

```vow
import "std/zip.vow";

// prints: a.txt: so it goes, so it goes
proc main() {
  let some(name) = archive.name("a.txt") else { none => Unit.unit };
  let w = zip.writer();
  let w = if Str.len(name.s) <= 65535 { zip.add(w, name, "so it goes, so it goes", gzip.Level.usual, 420, 0) } else { w };
  archive.free_name(name);
  let ok(a) = zip.open_text(zip.finish(w)) else { bad(why) => std.print_line(why), error(code) => print_line(code) };
  if 0 < vec.len(a.entries) {
    match zip.read(a, 0, 1000) {
      ok(s) => {
        print_line($"{a.entries[0].e.name}: {s}");
        Str.drop(s)
      },
      too_long => print_line("too long"),
      bad(why) => std.print_line(why),
      error(code) => print_line(code),
    }
  }
  zip.close(a);
}
```

[`examples/tools/varc`](../examples/tools/varc/varc.vow) packs and unpacks directories in both formats. It calls `archive.keep` when the last byte of a file came. For a
zip file its checksum was right then (`zip.each` compares it). A tar file has none for the contents of files, and the one of the gzip, xz, zstd or lz4 data around it
is known only after many files or all of them, or is not there at all: `.tar.zst` and `.tar.lz4` can be without. So a file from a damaged tar file can replace an old one before the error comes.

### Pictures: `std/image.vow`, `std/png.vow`, `std/jpeg.vow`, `std/gif.vow`

An `image.Image` has the fields `width`, `height` and `pixels`: red, green, blue and alpha of eight bits each, row by row from the top. A colour is a number
`0xRRGGBBAA`; `image.rgb(r, g, b)` and `image.rgba(r, g, b, a)` make one, `image.red(c)` to `image.alpha(c)` take it apart. Sides go up to 1048576, which the
functions ask for as a proof: literals have it, other numbers need an `if`.

| Function | What it does |
|---|---|
| `image.new(w, h, c)`, `image.draw(w, h, f)` | A picture of one colour, or with the colour `f(x, y)` at each place. |
| `image.of_bytes(w, h, s)`, `image.bytes(p)` | From and to a text of four bytes a pixel. `none` if the length does not fit. |
| `image.get(p, x, y)`, `image.set(p, x, y, c)`, `image.map(p, f)` | A pixel (0 outside of the picture), and `f` of every pixel. |
| `image.crop(p, x, y, w, h)` | A part, transparent where it reaches over the edge. |
| `image.turn_right(p)`, `turn_left`, `turn_over`, `mirror`, `upside_down` | Turned and mirrored copies. |
| `image.resize(p, w, h, filter)` | Another size, with `box`, `triangle`, `cubic` or `lanczos`. What is transparent does not colour its neighbours. |
| `image.resize_light(p, w, h, filter)` | The same with the mean of the light and not of the stored values. |
| `image.blend(p, over, x, y, opacity)` | `over` laid upon `p`. `opacity` goes from 0 to 255. |
| `image.grey(p)`, `image.is_opaque(p)`, `image.equal(p, q)`, `image.free(p)` | |
| `image.linear(c)`, `image.hsl(c)`, `image.ycc(c)`, `image.oklab(c)` | A colour in other spaces, as three `f64`; `image.of_linear(x, alpha)` and so on go back. |

| Function | What it does |
|---|---|
| `png.read(s, most)` | `ok(p)`, `too_large` if it has more than `most` pixels, or `bad(why)`. All colour types and depths, interlaced or not. |
| `png.size(s)` | Width and height from the first 33 bytes of a file. |
| `png.write(p, level)` | A file, with a `gzip.Level`: with a palette for up to 256 colours, else in grey or colour, with alpha if there is any. |
| `jpeg.read(s, most)`, `jpeg.size(s)` | The same for JPEG, baseline and progressive, with 1, 3 or 4 components. |
| `jpeg.write(p, quality, half)` | A baseline file; `quality` from 1 to 100, and `half` for colours at half the width and height. Sides up to 65535. |
| `gif.read(s, most)`, `gif.size(s)` | The first picture of a GIF file. |
| `gif.open(s, most)`, `gif.next(s, m)`, `gif.free(m)` | An animation. `next` gives `frame(m)`: `m.canvas` is to be shown for `m.wait` milliseconds; `m.loops` says how often all of it, 0 for ever. |

Samples of 16 bits become the nearest of 8. Gamma, colour profiles, animation and texts in a file are passed over. A file of a few bytes can claim to be a
picture of any size: `most` is compared with the claim, and memory is only taken once all rows are there, or for JPEG once the file is long enough for its blocks.
A GIF file may lay a small picture on a large canvas, so `gif.open` takes four bytes for each pixel of the canvas at once: `most` is the only limit there.

A picture of 2000 by 1500 pixels takes 24 ms as a baseline file and 55 ms as a progressive one of ten scans, on an AMD EPYC server; libjpeg-turbo takes 20 and 38 ms without its vector code
and 9 and 29 ms with it. Two thirds of the time of a progressive file go into its Huffman codes.
A progressive JPEG file brings each bit of a number once, which are at most 882 scans for each component, and each scan goes over the whole picture: 12 kB took
2.5 s for 1000 by 1000 pixels. A JPEG file that is cut or damaged is an error, where other programs show half a picture: also one whose restarts are out of order, or that has data behind the last
block of a scan. Up to seven bytes may be left there, and any number of zeros. Arithmetic coding, 12 bits and lossless JPEG are not read, and how the camera was held (Exif) is not looked at. JPEG has no alpha: `jpeg.write` lays a
picture with some upon white.
GIF files are not written, and WebP is neither read nor written.

```vow
import "std/gif.vow";

// prints: at 0,0: 255 0 0, for 50 ms
// prints: at 0,0: 0 255 0, for 70 ms
// prints: the end, 0
proc main() {
  // Two pictures of one pixel, for ever.
  let s = "GIF89a\x01\0\x01\0\x80\0\0\xff\0\0\0\xff\0!\xff\x0bNETSCAPE2.0\x03\x01\0\0\0!\xf9\x04\0\x05\0\0\0,\0\0\0\0\x01\0\x01\0\0\x02\x02D\x01\0!\xf9\x04\0\x07\0\0\0,\0\0\0\0\x01\0\x01\0\0\x02\x02L\x01\0;";
  match gif.open(s, 1000000) {
    ok(m) => loop (m: gif.Movie = m) -> Unit {
      match gif.next(s, m) {
        frame(m) => {
          let c = image.get(m.canvas, 0, 0);
          print_line($"at 0,0: {image.red(c)} {image.green(c)} {image.blue(c)}, for {m.wait} ms");
          continue(m)
        },
        done(m) => {
          print_line($"the end, {m.loops}");
          gif.free(m);
          break(Unit.unit)
        },
        too_large => break(print_line("too large")),
        bad(why) => {
          print_line(why);
          Str.drop(why);
          break(Unit.unit)
        },
      }
    },
    too_large => print_line("too large"),
    bad(why) => {
      print_line(why);
      Str.drop(why)
    },
  };
  Str.drop(s);
}
```

```vow
import "std/png.vow";

// prints: 400 x 200 pixels as PNG: less than 4000 bytes: true
// prints: 200 x 100, one of them: 0 128 122
proc main() {
  let p = image.draw(400, 200, fn(x: i64, y: i64) => image.rgb(0, 128, i64.rem(x, 247)));
  let s = png.write(p, gzip.Level.usual);
  print_line($"{image.width(p)} x {image.height(p)} pixels as PNG: less than 4000 bytes: {Str.len(s) < 4000}");
  image.free(p);
  match png.read(s, 1000000) {
    ok(p) => {
      let q = image.resize(p, 200, 100, image.Filter.lanczos);
      let c = image.get(q, 61, 50);
      print_line($"{q.width} x {q.height}, one of them: {image.red(c)} {image.green(c)} {image.blue(c)}");
      image.free(p);
      image.free(q);
    },
    too_large => print_line("too large"),
    bad(why) => std.print_line(why),
  }
  Str.drop(s);
}
```

```vow
import "std/jpeg.vow";

// prints: 320 x 200, less than 4000 bytes: true
// prints: no more than 100 pixels: too large
proc main() {
  let p = image.draw(320, 200, fn(x: i64, y: i64) => image.rgb(i64.div(x, 2), y, 90));
  if p.width <= 65535 && p.height <= 65535 {
    let s = jpeg.write(p, 85, true);
    match jpeg.size(s) {
      some(z) => print_line($"{z.width} x {z.height}, less than 4000 bytes: {Str.len(s) < 4000}"),
      none => print_line("no JPEG"),
    }
    match jpeg.read(s, 100) {
      ok(q) => image.free(q),
      too_large => print_line("no more than 100 pixels: too large"),
      bad(why) => std.print_line(why),
    }
    Str.drop(s);
  }
  image.free(p);
}
```
