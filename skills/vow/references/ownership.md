# Ownership in one page

`Str`, `Array`, `Bytes`, `vec.Vec`, maps, `io.Handle`, channel ends and every `: Own` type are **linear**: one owner,
**used up exactly once on every path**. There is no garbage collector and no implicit drop.

| To | Do |
|---|---|
| use up | pass to a parameter without `ref`, return it, store it in a constructor, `match` it, make it a loop variable's initial value or a `continue`/`break` argument |
| free | `Str.drop(s)`, `Array.drop(T, n, a)`, `Bytes.drop(n, b)`, `vec.free_all(T, v, drop)`, `map.free(V, m, drop)`; a data value: `match` it and free the parts |
| only look | pass to a `ref` parameter: `Str.len(s)`, `io.print_str(s)`, `Array.get`, your own `ref` params |
| copy | `Str.clone(s)` |
| update | the function takes it and gives it back: `let v = vec.push(T, v, x);` |

- After a value is used up, its name is dead (E2501, E2502). Read first, consume last.
- A `ref` argument is a variable, a field of one (`x.name`), an element `vec.at(..)` of one, or a string literal. Another
  expression may stand there if its value needs no freeing (`i64`); a new `Str` must be bound with `let` first.
- A `ref` parameter can only be read or matched (the arms' bindings are then borrowed too):
  never returned, stored or bound (E2505). Return `Str.clone(x)`.
- `vec.at(T, v, i)` of a linear `T` is lent or matched in place, not `let`-bound (E2050); `vec.remove` takes it out.
- All arms of an `if`/`match` consume the same outer variables (E2504).
- A loop body may read an outer linear variable, not consume it (E2508): carry it as a loop variable, `break` with it.
- A lambda may borrow a linear variable from around it, as an argument of a call or in `let f = ..`, never consume it (E2509, E2520).
- One call cannot borrow and consume the same variable: `Str.concat(s, s)` is E2507.

```vow-error
// expect: E2503
proc main() -> i64 {
  let s = Str.from_i64(42);
  io.print_str(s);
  0
}
```
