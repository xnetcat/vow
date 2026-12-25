# Loops and invariants

```text
loop (x: A = init, ..) -> R where fact, .. { body }
```

Each way through the body ends with `continue(new values)` or `break(result)`. **A loop forgets every fact but those after `where`.** They are proved at the start and at every
`continue`. After the loop only the type `R` is known: test the result, or put the fact into a result type.

The usual ones are `0 <= i` for an index that goes up, `i <= n` to know the end, `0 <= lo, lo <= hi, hi <= n` for two ends, and `1 <= k, k <= n - i` for the length of a piece at `i`.

```vow
type Found(n: i64) { at(i: i64) where ok: 0 <= i && i < n, missing }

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

A piece of a text, with a loop in a loop. The inner result is tested, since only its type is known:

```vow
import "std/text.vow";

// "aaabb" is "3a2b".
proc runs(ref s: Str) -> Str {
  loop (i: i64 = 0, out: Str = "") -> Str where 0 <= i {
    if i < Str.len(s) {
      let c = s[i];
      let k = loop (k: i64 = 1) -> i64 where 1 <= k, k <= Str.len(s) - i {
        if k < Str.len(s) - i { if s[i + k] == c { continue(k + 1) } else { break(k) } } else { break(k) }
      };
      let out = text.push_byte(std.push_i64(out, k), c);
      if 1 <= k && k <= Str.len(s) - i { continue(i + k, out) } else { break(out) }
    } else {
      break(out)
    }
  }
}

proc main() { std.print_line(runs("aaabb")); }
// prints: 3a2b
```

**The stack.** A loop, a call in tail position and one directly under a constructor, `cons(x, f(rest))`, take none. Any other recursion takes stack for its depth: a few hundred
thousand calls natively, about ten thousand in WebAssembly. For something as deep as the input is long write a `loop`, or pass along what is built.
