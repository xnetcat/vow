### What has to be changed in a program from 0.4

- `vow check` refuses a call that gives a function which borrows to a declaration that keeps it (`E2521`): in a `fun.Proc` or `fun.Once`, for a thread, in a channel, behind a lock, or through others that do. Before, only
  `vow build` and `vow run` did, so nothing that could be built has to change, but for two forms that no program of ours has:
  `h(keep, fn(n) => n + Str.len(s))` with a parameter `h` that gets both a function that keeps and one that borrows, and a function that lends to one parameter of a function that keeps another one. Write `h` as a
  declaration, or call the two apart.
  In all other cases give what is kept its own copy, or let it take what it needs as its environment (`docs/LANGUAGE.md` 5.7).
- A function in a data value, a vector or the variable of a loop may not be one that borrows or keeps, also where the program puts it there by way of another function. Such programs could not be built either (`E3003`).
- `compile fn g = f` is `E2720` if `g` keeps a function that `f` only calls.

### The language and its checkers

- `vow check` finds a function that is kept longer than what it borrows. Nothing has to be written for it: both checkers find for each declaration which functions it may not be given, each on its own, and the second one believes nothing of
  what the first one found. Before, a program could pass `vow check` and be refused by `vow build`. `docs/internals/hidden.md` has the rule, why it is enough, and which right programs it refuses.
- `k((n: i64) -> i64, fn(n) => n, 1)` with a `k: (ghost R: Type, a: R) -> R` is right, and no internal error `E2549` any more. The same for a `T` that is a function which takes an owned text, and for a type that is computed.
