# Loops and invariants

```text
loop (x: A = init, ..) -> R where fact, .. { body }
```

Each way through the body ends in `continue(new values)` or `break(result)`. Loops are only in `proc`s and do not grow
the stack. A loop keeps **no facts between rounds except those after `where`** (they are ghost variables, `ghost h: 0 <= i`).
Each is proved at entry and at every `continue`, which does not mention them. After
the loop nothing is known but the type `R`: put a conclusion in a result type.

**Recursion and the stack.** Two kinds of recursion are loops as well: a call of the function itself in tail position, and
one directly under a constructor, `cons(x, f(rest))` (or `let r = f(rest); cons(x, r)`). Name what other calls give before
it: `let y = g(x); cons(y, f(rest))`. Any other recursion takes stack for its depth: a few hundred thousand calls natively,
about ten thousand in WebAssembly. That is plenty for a tree, but not for one as deep as the input is long. There, pass along
what is built: `f(rest, vec.push(out, x))` for `vec.push(f(rest), x)`, `f(rest, sum + x)` for `x + f(rest)`; or write a `loop`.

The usual invariants: `0 <= i` for an index going up; `i <= n` to know the end; `0 <= lo`, `lo <= hi`, `hi <= n` for
two ends; `Eq(i64, vec.len(v), n)` when a vector is rebuilt.

```vow
type Found(n: i64) { at(i: i64) where ok: 0 <= i && i < n, missing }

// Binary search. From 0 <= lo < hi <= n, `auto` proves the midpoint is in range.
proc search(n: i64, ref a: Array(i64, n), key: i64) -> Found(n) where 0 <= n {
  loop (lo: i64 = 0, hi: i64 = n) -> Found(n) where 0 <= lo, lo <= hi, hi <= n {
    if lo < hi {
      let mid = lo + i64.div(hi - lo, 2);    // not (lo + hi) / 2, which can wrap
      let x = a[mid];
      if x == key { break(Found.at(mid)) }
      else if x < key { continue(mid + 1, hi) }
      else { continue(lo, mid) }
    } else {
      break(Found.missing())
    }
  }
}

proc main() {
  let a = Array.set(Array.new(4, 3), 3, 8);
  print_line(match search(a, 8) { at(i) => i, missing => -1 });
  Array.drop(a);
}
// prints: 3
```
