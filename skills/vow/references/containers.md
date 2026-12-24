# Containers

| Type | When | Notes |
|---|---|---|
| `Array(T, n)` | size known | `n` is in the type; `T` copyable; `Array.new(T, n, fill)`, `get`, `set` (consumes, returns) |
| `Bytes(n)` | byte buffers | like `Array`, one byte each; `I32s`, `I16s`, `F32s` are narrower number arrays |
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

proc main() -> i64 {
  let m = map.new(i64);
  let k = "apple";
  let m = map.set(i64, m, k, 5);
  let m = map.update(i64, m, k, 0, fn(n: i64) => n + 1);   // start value 0 when absent
  io.print_i64(map.get(i64, m, k, -1));                    // -1 when absent
  Str.drop(k);
  map.free(i64, m, gone);
  let v = vec.push(i64, vec.push(i64, vec.new(i64), 3), 9);
  let v = sort.vec(i64, v, bigger);                        // le(x, y): x may come first
  let v = if 0 < vec.len(i64, v) { vec.set(i64, v, 0, 100) } else { v };
  vec.each(i64, v, proc(i: i64, ref x: i64) => io.print_i64(x));
  vec.drop(i64, v);                                        // `drop`: elements need no freeing
  0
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
They cannot be stored, returned or chosen at run time, and a lambda captures only copyable values.

**Functions that are kept** (`std/fun.vow`): `fun.Proc(A, R)` is a linear value, for tables of handlers, callbacks, middleware.
It owns one value, its environment, and takes one argument (use a data type for several).

```vow
import "std/vec.vow";
import "std/fun.vow";

fn nothing(e: Unit) -> Unit { e }

// fun.new(Env, A, R, env, call, free): linear things go into `env`, copyable ones may be captured.
proc times(k: i64) -> fun.Proc(i64, i64) { fun.new(Unit, i64, i64, Unit.unit, proc(ref e: Unit, a: i64) => a * k, nothing) }
proc prefix(s: Str) -> fun.Proc(Str, Str) {
  fun.new(Str, Str, Str, s, proc(ref s: Str, a: Str) => { let r = Str.concat(Str.clone(s), a); Str.drop(a); r }, Str.drop)
}

proc main() -> i64 {
  let v = vec.push(fun.Proc(i64, i64), vec.push(fun.Proc(i64, i64), vec.new(fun.Proc(i64, i64)), times(2)), times(10));
  vec.each(fun.Proc(i64, i64), v, proc(i: i64, ref f: fun.Proc(i64, i64)) => io.print_i64(fun.call(i64, i64, f, 7)));
  vec.drain(fun.Proc(i64, i64), v, proc(f: fun.Proc(i64, i64)) => fun.drop(i64, i64, f));   // a proc frees them
  let p = prefix("hello ");
  let s = fun.call(Str, Str, p, "you\n");
  io.print_str(s);
  Str.drop(s);
  fun.drop(Str, Str, p);
  0
}
// prints: 14
// prints: 70
// prints: hello you
```

`fun.Once(A, R)` (`fun.once`, `fun.run`, `fun.drop_once`) is called at most once, and its body owns the environment. A
type may contain itself through these and through `chan.Sender`: `type State : Own { state(next: fun.Once(i64, State)), done }`.
