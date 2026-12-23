# The library of containers

Vectors, lists, maps and sorting. `vow check` proves everything in these modules except the laws
of vectors; none of them adds an `axiom`. The examples are checked by `crates/cli/tests/guide.rs`.
How the functions on text are made fast is in [`internals/speed.md`](internals/speed.md).

## 1. Vectors

`import "std/vec.vow";` gives `vec.Vec(T: Own) : Own`, a growable array of values of any type,
linear or not.

| Function | What it does |
|---|---|
| `vec.new(T)`, `vec.with_capacity(T, n)` | An empty vector. `new` allocates nothing. |
| `vec.len(T, v)` | The number of elements. |
| `vec.at(T, v, i, ..)` | Element `i`, as a place ([`LANGUAGE.md`](LANGUAGE.md) 7.3). |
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
  let v = vec.push(Person, vec.new(Person), Person.person("Ada\n", 36));
  let n = if 0 < vec.len(Person, v) with h {
    io.print_str(vec.at(Person, v, 0, auto, h).name);
    older(vec.at(Person, v, 0, auto, h), 4)
  } else { 0 };
  loop (v: vec.Vec(Person) = v) -> Unit {
    if 0 < vec.len(Person, v) with h {
      match vec.pop(Person, v, h) {
        taken(rest, p) => match p { person(name, age) => {
          Str.drop(name);
          continue(rest)
        } }
      }
    } else {
      ghost let nonneg = vec.len_nonneg(Person, v);
      break(vec.free(Person, v, auto))
    }
  };
  n - 40
}
```

A vector of linear values can only be freed when it is empty, so no element is ever lost: the
loop above is one way to free one. The functions of section 2 that shorten or free a vector
take a function that frees one element.

**The model.** `vec.Vec(T)` is the set of finite sequences over `T` of length at most
9223372036854775807. A push onto a sequence of the greatest length gives the same sequence
back; no program gets there, because an element takes at least 8 bytes. The laws in
`std/vec.vow` are true in this model, `crates/syntax/tests/laws.rs` evaluates every one of them
on small sequences and on lengths at the edges, and the functions are implemented in the
runtime library that lowering adds to a program (`crates/lower/src/rt/vec.rs`). They are used
through `axiom`s that `vow check` counts as library laws, like those of `Array`.

A data type may hold vectors of itself (`type Tree : Own { node(value: i64, kids: vec.Vec(Tree)) }`,
[`LANGUAGE.md`](LANGUAGE.md) 5.3). Recursion into the elements is not structural: `vec.at(Tree, kids, i)`
is no smaller term for the termination checker, so a `fn` over trees needs `decreases`, and a `proc`
may simply loop.

**Memory.** A vector is one word, a pointer to a block `[length][capacity][elements]`; the empty
vector is a pointer to a constant. An element is stored in its words, at least one. Functions
that make a vector longer check the size and stop the program when memory runs out.

## 2. The other modules

### `std/vec.vow`, the part written in Vow

| Function | What it does |
|---|---|
| `vec.take_last(T, v, some)`, `vec.remove(T, v, i, lo, hi)` | The vector without an element, and that element, with the new length proved (`vec.Removed`). `remove` puts the last element in the gap, so it takes constant time. |
| `vec.update(T, v, i, f, lo, hi)` | Replaces element `i` by what `f` makes of it. The length is proved to stay (`vec.Sized`). |
| `vec.truncate(T, v, n, drop)`, `vec.free_all(T, v, drop)` | Give elements to `drop`, from the end: those from `n` on, or all of them; `free_all` also frees the vector. |
| `vec.each(T, v, run)` | A proc that calls `run(i, x)` for every element, in order. |
| `vec.fold(T, A, v, start, f)` | `f(.. f(f(start, x0), x1) .., xn)`. |

`std/eq.vow` has the lemmas `eq.sym`, `eq.trans`, `eq.cong` and `eq.subst` for equations between values of
any type; those of `std.*` ask for a type whose values may be copied.

`std/option.vow` has `option.Owned(T: Own) : Own`, with `none` and `some(value)`, for values that
may be linear; `option.has` looks at one and `option.free` frees one.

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
  let m = map.update(i64, m, be, 0, fn(n: i64) => n + 1);
  let m = map.update(i64, m, to, 0, fn(n: i64) => n + 1);
  let m = map.update(i64, m, or, 0, fn(n: i64) => n + 1);
  let m = map.update(i64, m, to, 0, fn(n: i64) => n + 1);
  let m = map.update(i64, m, be, 0, fn(n: i64) => n + 1);
  map.each(i64, m, proc(ref word: Str, n: i64) => {
    let s = std.push_newline(std.push_i64(Str.push(Str.clone(word), 32, auto, auto), n));
    io.print_str(s);
    Str.drop(s)
  });
  let r = match map.find(i64, m, or) {
    absent => 0,
    at(i, lo, khi, vhi, same) => vec.at(i64, m.values, i, lo, vhi),
  };
  map.free(i64, m, fn(n: i64) => Unit.unit);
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

*The hash* is fixed: FNV-1a for strings, then a bijective mix, which is also the hash of an `i64`.
Different numbers have different hashes, but they can be chosen to start at the same slot, and
strings can be chosen to have the same hash. Then every operation takes time proportional to
the number of keys. There is no random seed, because a program has the same meaning in
every run. Where an attacker chooses the keys and time matters, sort instead.

*What is proved* is that no access is out of bounds, that everything is freed exactly once, that every
function ends, and that a key that is found is the one that was looked for. That a key
that is in the map is found is tested (against a model, with keys that collide and that wrap
around the end of the index), not proved. A map holds at most 3221225472 keys; one more ends the
program like running out of memory.

### `std/sort.vow`

`sort.vec(T, v, le)` sorts a vector and `sort.array(T, n, a, le)` an `Array(T, n)`, in place, with a
quicksort that turns into a heapsort when it makes no progress: O(n log n) comparisons whatever
the input is, no memory but the stack, O(log n) of it. `le(x, y)` says whether `x` may stand before
`y`, and borrows both. The order of elements that may stand before each other is not specified (the
sort is not *stable*). `sort.stable(T, v, le)` keeps their order. It allocates nothing either and takes
several times as long, because it merges in place: O(n log n) comparisons, O(n log n log n) exchanges. (To
have both, sort with `sort.vec` by a number of the place last, with `sort.both`.) `sort.stable_sorted`
gives the same proofs as `sort.sorted`; that equal elements keep their order is tested, not proved.

`sort.sorted(T, v, le)` does the same and also gives the proofs, as ghost fields of
`sort.Sorted(T, le, v)`: `value` is the result; `len`, its length is that of `v`; `swaps` and `same`, it
is `v` after a list of exchanges of two elements, so it holds the same elements; `ordered`, for a
total preorder `le` and positions `i <= j`, `le(value[i], value[j])` is `true`. `sort.sorted_array` is
the one for arrays.

```vow
import "std/sort.vow";

type Player : Own { player(name: Str, score: i64) }

// Higher scores first, and by name where the scores are the same.
fn score_order(ref a: Player, ref b: Player) -> Bool { b.score <= a.score }
fn name_order(ref a: Player, ref b: Player) -> Bool { sort.str_le(a.name, b.name) }
fn ranking(ref a: Player, ref b: Player) -> Bool { sort.both(Player, score_order, name_order, a, b) }

// prints: Cy 9
// prints: Al 7
// prints: Bo 7
proc main() -> i64 {
  let v = vec.push(Player, vec.new(Player), Player.player("Bo", 7));
  let v = vec.push(Player, v, Player.player("Cy", 9));
  let v = sort.vec(Player, vec.push(Player, v, Player.player("Al", 7)), ranking);
  vec.each(Player, v, proc(i: i64, ref p: Player) => {
    let s = std.push_newline(std.push_i64(Str.push(Str.clone(p.name), 32, auto, auto), p.score));
    io.print_str(s);
    Str.drop(s)
  });
  vec.free_all(Player, v, fn(p: Player) => match p { player(name, score) => Str.drop(name) });
  0
}
```

A comparison that is no total preorder is no danger: the result still holds the same elements, but in
no particular order. That `le` is one is a value of type `sort.Preorder(T, le)`, which only `ordered`
asks for: `sort.i64_order()`, `sort.str_order()`, `sort.key_order(T, key)` for the order of a number
that `key` gives, and `sort.both_order(T, first, second, a, b)` for two keys. `examples/records.vow`
uses one.

## 3. Limits

- A key in a map, and an element that `sort` compares, is compared by the function that is
  given; there is no equality or order for every type.
- A lambda cannot hold a borrowed variable (E2509), so a function passed to `map.fold` cannot
  look into another container. A loop over the positions can.
- `match` on a variable does not rewrite the facts already in scope about it: use
  `match x as y with h` and a lemma such as `eq.cong`.
- A `ref` argument is a variable, a part of one or a string literal. The result of a call is bound
  by a `let` first, so that somebody frees it.
