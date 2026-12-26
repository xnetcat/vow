### The language and its checkers

- A program without `std/order.vow` can have its own `order.run` and `order.inside`, also a recursive one: `vow build` refused it with `E2708`
  while `vow check` accepted it. A name counts as the library's when its declaration is in a file of the library. `vow check --waits` no longer says of
  what such an `order.inside` waits for that its thread may have a lock.
- `vow check` and the editor look for turns in turns from `main` also when the program has a proc named `window.start`. They began at that
  proc instead, which is right only with `--window`, so `vow check` accepted what `vow build` refused.
