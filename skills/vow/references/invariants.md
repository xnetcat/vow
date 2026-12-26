# Loops and invariants

**Write a `for`** to go through numbers or elements. It stands in a `proc`; in a `fn` use `vec.fold` or recursion.

```vow
import "std/vec.vow";

proc index_of(ref v: vec.Vec(i64), x: i64) -> i64 {
  for i in 0..vec.len(v) with at: i64 = -1 { if v[i] == x { break(i) } else { at } }   // `v[i]` needs no test
}

proc double(v: vec.Vec(i64)) -> vec.Vec(i64) {
  let n = vec.len(v);
  for i in 0..n with w: vec.Vec(i64) = v where vec.len(w) == n { vec.set(w, i, 2 * w[i]) }
}
```

`0..n` ends before `n`, `0..=n` with it; both ends are computed once. The body gives the value after `with` for the next round, or `continue(w)` does, and `break(w)`
ends the loop with it. Without `with` they are `continue()` and `break()`. An owned element `x` of `for x in v` is lent.

**Write a `loop`** for the rest: another step than 1, an end that moves, several values that change, or going on until something happens.

```text
loop (x: A = init, ..) -> R where fact, .. { body }
```

Each way through the body ends with `continue(new values)` or `break(result)`. **A loop forgets every fact about its variables but those after `where`**, and in a `for` the bounds.
They are proved at the start and at every `continue`. After the loop only the type `R` is known: test the result, or put the fact into a result type.

The usual ones are `0 <= i` for an index that goes up, `i <= n` to know the end, `0 <= lo, lo <= hi, hi <= n` for two ends, and `1 <= k, k <= n - i` for the length of a piece at `i`.

```vow
type Found(n: i64) { at(i: i64) where ok: 0 <= i && i < n, missing }

proc search(n: i64, ref a: Array(i64, n), key: i64) -> Found(n) where 0 <= n {
  loop (lo: i64 = 0, hi: i64 = n) -> Found(n) where 0 <= lo, lo <= hi, hi <= n {
    if lo < hi {
      let mid = lo + i64.div(hi - lo, 2);    // not (lo + hi) / 2: that sum may not fit
      let x = a[mid];
      if x == key { break(Found.at(mid)) }
      else if x < key { continue(mid + 1, hi) }
      else { continue(lo, mid) }
    } else { break(Found.missing()) }
  }
}
```

A piece of a text, with a loop in a loop. The inner result is tested, since only its type is known:

```vow
import "std/text.vow";

// "aaabb" is "3a2b".
proc runs(ref s: Str) -> Str {
  loop (i: i64 = 0, out: Str = "") -> Str where 0 <= i {
    if i < Str.len(s) {
      let c = s[i];
      let k = for k in 1..Str.len(s) - i with n: i64 = 1 { if s[i + k] == c { k + 1 } else { break(n) } };
      let out = text.push_byte(std.push_i64(out, k), c);
      if 1 <= k && k <= Str.len(s) - i { continue(i + k, out) } else { break(out) }
    } else { break(out) }
  }
}
proc main() { std.print_line(runs("aaabb")); }
// prints: 3a2b
```

**The stack.** A loop, a call in tail position and one directly under a constructor, `cons(x, f(rest))`, take none. Any other recursion takes stack for its depth: a few hundred
thousand calls natively, about ten thousand in WebAssembly. For something as deep as the input is long write a loop, or pass along what is built.
