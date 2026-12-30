# Containers

| Type | For | Module |
|---|---|---|
| `Array(T, n)` | a size that is known; numbers and other copyable `T` | built in: `Array.new(n, x)`, `Array.set(a, i, x)`, `a[i]`, `Array.drop(a)` |
| `vec.Vec(T)` | anything that grows | `std/vec.vow` |
| `map.Map(V)`, `intmap.Map(V)` | values by a `Str` or an `i64` | `std/map.vow`, `std/intmap.vow` |
| `set.Set`, `intset.Set` | what was seen | `std/set.vow`, `std/intset.vow` |
| `ordmap.Map(K, V)`, `heap.Heap(T)` | any key in order; the next one of many. `ordmap.new()`, `ordmap.set(m, k, x)`, `ordmap.get(m, k, 0)`. The order is that of the type of the keys (`std.Ord`); `ordmap.Map(K, V, le)` and `ordmap.new(le)` have another one | `std/ordmap.vow`, `std/heap.vow` |
| `deque.Deque(T)`, `list.List(T)` | queues; lists for proofs | `std/deque.vow`, `std/list.vow` |
| `Bytes(n)`, `I32s`, `I16s`, `F32s`, `simd.u8x16` | bytes, narrow numbers, many at once | built in, `std/simd.vow` ([Vector instructions](https://xnetcat.github.io/vow/docs/simd.md)) |

```vow
import "std/map.vow";
import "std/sort.vow";
import "std/text.vow";

type Word : Own { word(text: Str, n: i64) } derive (free)

// The most frequent first, and equal ones by name.
fn before(ref a: Word, ref b: Word) -> Bool {
  if a.n == b.n { sort.str_le(a.text, b.text) } else { b.n < a.n }
}

proc main() {
  let words = text.to_vec(text.words("pear fig pear plum fig pear"));
  let m = vec.fold(words, map.new(i64), fn(m, ref w) => map.update(m, w, 0, fn(n) => n + 1));
  print_line(map.get(m, "pear", 0));                     // 0 when it is not there
  let v = map.fold(m, vec.new(Word), fn(v, ref k, n) => vec.push(v, Word.word(Str.clone(k), n)));
  let v = sort.vec(v, before);                           // `sort.vec(v)` takes the order of the type; `sort.stable` keeps equal ones in place
  vec.each(v, proc(i, ref w) => print_line($"{i + 1}. {w.text} {w.n}"));
  vec.free_all(v, Word.free);
  map.free(m, fn(n) => Unit.unit);
  vec.free_all(words, Str.drop);
}
// prints: 3
// prints: 1. pear 3
// prints: 2. fig 2
// prints: 3. plum 1
```

**Owned values in a map.** `map.look(m, key, other, fn(ref v) => ..)` reads one without taking it out, when the result may be copied. `map.insert` and `map.remove` give back what was there:

```vow
import "std/map.vow";

// The value at `key`, copied.
fn copy_of(ref m: map.Map(Str), ref key: Str) -> option.Owned(Str) {
  match map.find(m, key) { absent => option.Owned.none(), at(i) => option.Owned.some(Str.clone(m.values[i])) }
}

fn put(m: map.Map(Str), ref key: Str, value: Str) -> map.Map(Str) {
  match map.insert(m, Str.clone(key), value) { fresh(m) => m, replaced(m, old) => { Str.drop(old); m } }
}
```

**Functions as arguments** are a `fn`, a `proc` or a lambda. The parameter is written `f: (x: i64) -> i64`, or `run: proc(x: i64) -> Unit`. To store, return or choose them there is
`std/fun.vow`: a `fun.Proc(A, R)` owns one value, its environment, and takes one argument.

```vow
import "std/vec.vow";
import "std/fun.vow";

// What is owned goes into the environment; what is copied, such as a number, the body may use from outside.
proc prefix(s: Str) -> fun.Proc(Str, Str) {
  fun.new(s, proc(ref s: Str, a: Str) => { let r = $"{s}{a}"; Str.drop(a); r }, Str.drop)
}

proc main() {
  let v = vec.push(vec.push(vec.new(fun.Proc(Str, Str)), prefix("hello ")), prefix("bye "));
  vec.each(v, proc(i, ref f) => std.print_line(fun.call(f, "you")));
  vec.drain(v, proc(f) => fun.drop(f));
}
// prints: hello you
// prints: bye you
```

A `fun.Once(A, R)` (`fun.once`, `fun.run`, `fun.drop_once`) is called at most once and may use its environment up.
