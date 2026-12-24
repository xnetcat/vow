# Loops and invariants

```text
loop (x: A = init, .., ghost h: Eq(..), ..) -> R { body }
```

Each way through the body ends in `continue(new values)` or `break(result)`. Loops are only in `proc`s and do not grow
the stack. A loop keeps **no facts between rounds except the ghost variables you state**; write them last with no
initial value (then `= auto`), and `continue` leaves them out. Each is proved at entry and at every `continue`. After
the loop nothing is known but the type `R`: put a conclusion in a result type.

**Recursion and the stack.** Two kinds of recursion are loops as well: a call of the function itself in tail position, and
one directly under a constructor, `cons(x, f(rest))` (or `let r = f(rest); cons(x, r)`). Name what other calls give before
it: `let y = g(x); cons(y, f(rest))`. Any other recursion takes stack for its depth: a few hundred thousand calls natively,
about ten thousand in WebAssembly. That is plenty for a tree, but not for one as deep as the input is long. There, pass along
what is built: `f(rest, vec.push(T, out, x))` for `vec.push(T, f(rest), x)`, `f(rest, sum + x)` for `x + f(rest)`; or write a `loop`.

The usual invariants: `0 <= i` for an index going up; `i <= n` to know the end; `0 <= lo`, `lo <= hi`, `hi <= n` for
two ends; `Eq(i64, vec.len(T, v), n)` when a vector is rebuilt.

```vow
type Found(n: i64) { at(i: i64, ghost ok: Eq(Bool, 0 <= i && i < n, true)), missing }

// Binary search. From 0 <= lo < hi <= n, `auto` proves the midpoint is in range.
proc search(n: i64, ref a: Array(i64, n), key: i64, ghost ok: Eq(Bool, 0 <= n, true)) -> Found(n) {
  loop (lo: i64 = 0, hi: i64 = n,
        ghost l: Eq(Bool, 0 <= lo, true), ghost m: Eq(Bool, lo <= hi, true),
        ghost h: Eq(Bool, hi <= n, true)) -> Found(n) {
    if lo < hi {
      let mid = lo + i64.div(hi - lo, 2);    // not (lo + hi) / 2, which can wrap
      let x = Array.get(i64, n, a, mid);
      if x == key { break(Found.at(n, mid)) }
      else if x < key { continue(mid + 1, hi) }
      else { continue(lo, mid) }
    } else {
      break(Found.missing(n))
    }
  }
}

proc main() -> i64 {
  let a = Array.set(i64, 4, Array.new(i64, 4, 3), 3, 8);
  io.print_i64(match search(4, a, 8) { at(i) => i, missing => -1 });
  Array.drop(i64, 4, a);
  0
}
// prints: 3
```

Ghost fields left out of a pattern (`at(i)` above) are fine when they are proofs and last.
