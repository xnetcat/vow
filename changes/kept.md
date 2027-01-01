### What has to be changed in a program from 0.4

- `vow check` refuses a call that gives a function which borrows to a declaration that keeps it (`E2521`): in a `fun.Proc` or `fun.Once`, for a thread, in a channel, behind a lock, or through others that do. Before, only
  `vow build` and `vow run` did. Three things that could be built are refused now. No program of ours has one:
  - Inside a lambda, a call of a parameter of that lambda with both a function that borrows and one that keeps: `fn(h) => h(fn(n) => n + Str.len(s), keep)`. Call the two apart, or offer both with a `service` and `provide`.
    A parameter of a declaration can be called so, but then the declaration can't be given on as a value.
  - A declaration that is wrong in this way and that nothing calls. `vow build` left it out.
  - A declaration with a parameter that gets two others, `proc h(x: .., body: .., k: ..) -> i64 { body(x, k) }`, called with an `x` that borrows and a `k` that keeps, also if this `body` does not give the one to the other.

  In all other cases give what is kept its own copy, or let it take what it needs as its environment (`docs/LANGUAGE.md` 5.7).
- A function in a data value, a vector or the variable of a loop may not be one that borrows or keeps, also where the program puts it there by way of another function. Such programs could not be built either (`E3003`).
- `compile fn g = f` is `E2720` if `g` keeps a function that `f` only calls.

### The language and its checkers

- `vow check` finds a function that is kept longer than what it borrows. Nothing has to be written for it: both checkers find for each declaration which functions it may not be given, each on its own, and the second one believes nothing of
  what the first one found. Before, a program could pass `vow check` and be refused by `vow build`. `docs/internals/hidden.md` has the rule, why it is enough, and which right programs it refuses.
- `k((n: i64) -> i64, fn(n) => n, 1)` with a `k: (ghost R: Type, a: R) -> R` is right, and no internal error `E2549` any more. The same for a `T` that is a function which takes an owned text, and for a type that is computed.
