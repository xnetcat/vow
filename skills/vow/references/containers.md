# Containers

| Type | When | Notes |
|---|---|---|
| `Array(T, n)` | size known | `n` is in the type; `T` copyable; `Array.new(T, n, fill)`, `get`, `set` (consumes, returns) |
| `Bytes(n)` | byte buffers | like `Array`, one byte each; `I32s`, `I16s`, `F32s` are narrower number arrays |
| `simd.u8x16`, `simd32.f64x4`, .. | many numbers at once | `std/simd.vow`: `simd.u8x16.load(n, a, i)` needs `i <= n - 16`; `eq`, `bits`, .. ([Vector instructions](https://xnetcat.github.io/vow/docs/simd.md)) |
| `vec.Vec(T)` | growable, any `T` | `std/vec.vow`; `push`, `pop`, `at`, `swap`, `set` (copyable `T`) |
| `map.Map(V)` | keys `Str` | `std/map.vow`; `intmap.Map(V)` (`std/intmap.vow`) for `i64` keys |
| `ordmap.Map(K, V, le)` | any keys, in order | `std/ordmap.vow`; the comparison `le` is part of the type, as in `heap.Heap(T, le)` |
| `set.Set`, `deque.Deque(T)` | words seen; queues | `std/set.vow`, `std/intset.vow`, `std/deque.vow` |
| `list.List(T)` | induction, proofs | linked list; a vector is better otherwise |

```vow
import "std/map.vow";
import "std/sort.vow";

fn bigger(a: i64, b: i64) -> Bool { b <= a }             // descending
fn gone(x: i64) -> Unit { Unit.unit }

proc main() {
  let m = map.new(i64);
  let k = "apple";
  let m = map.set(m, k, 5);
  let m = map.update(m, k, 0, fn(n) => n + 1);   // start value 0 when absent
  print_line(map.get(m, k, -1));                      // -1 when absent
  Str.drop(k);
  map.free(m, gone);
  let v = vec.push(vec.push(vec.new(i64), 3), 9);
  let v = sort.vec(v, bigger);                        // le(x, y): x may come first
  let v = if 0 < vec.len(v) { vec.set(v, 0, 100) } else { v };
  vec.each(v, proc(i, ref x) => print_line(x));
  vec.drop(v);                                        // `drop`: elements need no freeing
}
// prints: 6
// prints: 100
// prints: 3
```

`sort.vec(T, v, le)` sorts; `sort.stable` keeps equal elements in order; `sort.sorted` also
proves that the result is ordered; `sort.str_le(a, b)` compares strings. A map with `Own` values:
`map.insert`, `map.remove`, `map.change`, and for a value in place
`match map.find(V, m, k) { absent => .., at(i, lo, khi, vhi, same) => vec.at(V, m.values, i, lo, vhi) }`.

**Functions as arguments** (`fn`, `proc` or lambda `fn(x: i64) => e`, `proc(ref x: Str) => e`).
A parameter is written `f: (x: i64) -> i64`, or `run: proc(x: i64) -> Unit` for one with effects.
They cannot be stored, returned or chosen at run time, and a lambda only borrows linear values.

**Functions that are kept** (`std/fun.vow`): `fun.Proc(A, R)` is a linear value, for tables of handlers, callbacks, middleware.
It owns one value, its environment, and takes one argument (use a data type for several).

```vow
import "std/vec.vow";
import "std/fun.vow";

fn nothing(e: Unit) -> Unit { e }

// fun.new(Env, A, R, env, call, free): linear things go into `env`, copyable ones may be captured.
proc times(k: i64) -> fun.Proc(i64, i64) { fun.new(Unit.unit, proc(ref e: Unit, a: i64) => a * k, nothing) }
proc prefix(s: Str) -> fun.Proc(Str, Str) {
  fun.new(s, proc(ref s: Str, a: Str) => { let r = $"{s}{a}"; Str.drop(a); r }, Str.drop)
}

proc main() {
  let v = vec.push(vec.push(vec.new(fun.Proc(i64, i64)), times(2)), times(10));
  vec.each(v, proc(i, ref f) => print_line(fun.call(f, 7)));
  vec.drain(v, proc(f) => fun.drop(f));   // a proc frees them
  let p = prefix("hello ");
  print_line(fun.call(p, "you"));
  fun.drop(p);
}
// prints: 14
// prints: 70
// prints: hello you
```

`fun.Once(A, R)` (`fun.once`, `fun.run`, `fun.drop_once`) is called at most once, and its body owns the environment. A
type may contain itself through these and through `chan.Sender`: `type State : Own { state(next: fun.Once(i64, State)), done }`.
