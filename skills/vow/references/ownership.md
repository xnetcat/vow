# Ownership in one page

`Str`, `Array`, `Bytes`, vectors, maps, files, channels and every type `: Own` have one owner and are **used up exactly once on every path**. Nothing is freed by itself.

| To | Do |
|---|---|
| use up | pass to a parameter without `ref`, return, store in a constructor, take apart with `match` or `let p(x, y) = v;`, make it a loop variable or a `continue`/`break` argument |
| free | `Str.drop(s)`, `Array.drop(a)`, `T.free(x)`, `vec.free_all(v, T.free)`, `vec.drop(v)` for numbers, `map.free(m, T.free)` |
| only look | pass to a `ref` parameter, `a[i]`, `x.field`, `$"{s}"`, `print_line(s)` |
| copy | `Str.clone(s)`, `T.clone(x)` |
| change | give it to the function and take the result: `let v = vec.push(v, x);` |

- Look first, use up last (E2501, E2502). `Str.concat(s, s)` lends and uses up at once: E2507.
- All arms of an `if` or `match` use up the same outer variables (E2504).
- A loop body cannot use up an outer variable (E2508), except in the value of a `break(..)`, after which it does not run again. Make it a variable of the loop.
- What a call reads of a value that it also uses up is read first: `vec.set(v, i, 2 * v[i])`.
- What a function got as `ref` it can read, lend and match, not store or free (E2505). `-> ref Str` returns a part of it, `Str.clone(x)` a copy.
- A `ref` argument is a variable, a field, an element or a literal (E2506): a new `Str` needs a name first.
- `let x = v[i];` names an owned element, for as long as `v` is not used up (E2510); `vec.remove` takes it out.
- A lambda may lend an outer variable, not use it up (E2509).

```vow-error
// expect: E2503
proc main() { let s = $"{6 * 7}"; print_line(s); }
```
