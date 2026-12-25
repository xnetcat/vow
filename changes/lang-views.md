### The language and its checkers

- A function may return a part of what it borrows, without a copy: `fn longer(ref a: Str, ref b: Str) -> ref Str`, or `-> ref(a) Str` when it is a
  part of `a` only. The caller reads from the arrow what has to stay. `let x = v[i]` and `let x = p.name` name a part in the same way.
  Six rules say what is allowed (`docs/LANGUAGE.md` 7.5), and both ownership checkers have them.
- A constructor of parts is a view as well: `vec.Part(T)` and `text.Part` in the library are slices, with bounds that are proved once.
- A loop variable may be a view: `loop (ref rest: List = l, n: i64 = 0) -> i64 { .. continue(tail, n + 1) .. }` walks along a list, and with
  `text.part_before` and `text.part_after` through the lines of a text, without a copy. `p[i]` and `for x in p` work for `vec.Part` and `text.Part`.
- `map.at`, `intmap.at` and `ordmap.at` give the value at a key, or `none`, without a copy and without a function to lend it to.

### Repaired

- `vow check` accepted a generic call that gives back a function which borrows (`same(fn(x: i64) => x + Str.len(s))`), and only
  `vow build` refused it. It is `E2509` now.
