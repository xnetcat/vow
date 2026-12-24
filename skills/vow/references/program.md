# A program

```vow
import "std/vec.vow";                       // imports come first; `std.*` needs none

type Item : Own { item(name: Str, qty: i64) }  // `: Own`, because a field is linear

fn qty_of(ref x: Item) -> i64 { x.qty }     // `fn`: total and pure; `ref`: borrowed

fn drop_item(x: Item) -> Unit { match x { item(name, qty) => Str.drop(name) } }

proc total(ref v: vec.Vec(Item)) -> i64 {   // `proc`: may loop, recurse freely, do IO
  loop (i: i64 = 0, sum: i64 = 0) -> i64 where 0 <= i {
    if i < vec.len(v) {
      continue(i + 1, sum + qty_of(v[i]))   // index proved, not checked
    } else {
      break(sum)
    }
  }
}

proc main() {                               // exit status 0; `proc main() -> i64 { .. }` gives another
  let v = vec.push(vec.new(Item), Item.item("pear", 3));   // shadowing is normal
  let v = vec.push(v, Item.item("fig", 4));
  print_line(total(v));
  vec.free_all(v, drop_item);               // every owned value is used up once
}
// prints: 7
```

- Declarations are checked **in order**: define before use. A `fn` or `proc` may call itself; procs that call each
  other go in one `rec { .. }` (below); two `fn`s cannot.
- `fn` cannot call a `proc` or contain a `loop` (E1010, E2014). `proc` calls may be nested in expressions.
- No overloading, no methods, no traits. A `proc` without `-> T` gives `Unit`; a `fn` always has a result type.
- A block is `{ stmt* expr }`. Statements: `let x = e;`, `let x: T = e;`, `e;`. A block ending in a statement has value
  `Unit.unit`. `if`, `match`, `loop` as statements need no `;`.
- There is **no mutation** (no assignment) and no `return`, `while`, `for`: state goes in loop variables.
