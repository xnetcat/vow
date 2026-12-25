# A program

```vow
import "std/vec.vow";                       // imports come first; `Str`, `Array`, `i64`, `std.*` need none

type Item : Own { item(name: Str, qty: i64) } derive (free)   // `: Own`, because a field is owned

fn double(ref x: Item) -> i64 { x.qty * 2 } // `fn`: pure, always ends; `ref`: lent, not given away

proc total(ref v: vec.Vec(Item)) -> i64 {   // `proc`: may loop and do input and output
  loop (i: i64 = 0, sum: i64 = 0) -> i64 where 0 <= i {
    if i < vec.len(v) {
      continue(i + 1, sum + double(v[i]))   // the index is proved, not checked
    } else {
      break(sum)
    }
  }
}

proc main() {                               // or `proc main() -> i64`, for another exit status than 0
  let v = vec.push(vec.new(Item), Item.item("pear", 3));
  let v = vec.push(v, Item.item("fig", 4)); // `v` is a new variable; the old one is used up
  print_line($"total: {total(v)}");
  vec.free_all(v, Item.free);               // what is owned is used up exactly once
}
// prints: total: 14
```

- Declare before use. Procs that call each other go in one `rec { .. }`; two `fn`s cannot call each other. A `fn` contains no `loop` and calls no `proc`.
- A block is statements and then its value: `{ let x = 1; x + 1 }`. One that ends with `;` gives `Unit.unit`.
- `if`, `match` and `loop` as statements need no `;`. A `proc` without `-> T` gives `Unit`.
- An import adds no name in front: `import "lib.vow";` makes its `f` callable as `f`. In a package `app` every name of an imported file starts with
  `app.`, as in `fn app.parse(..)`.
