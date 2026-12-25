### The language and its checkers

- `auto` proves equations of any type, and facts about recursive functions: it unfolds calls, replaces equals by equals, looks at the cases of
  `if` and `match`, uses the lemmas `f_..` about the functions in the goal, and uses a lemma in its own body for smaller arguments, which is
  induction: `fn sum_is(n: i64) -> Eq(i64, 2 * sum(n), n * (n + 1)) where 0 <= n { auto }`. What it finds is a proof term that both checkers check.
- `match f(x) { .. }` and `match v[i] { .. }` tell `auto` in each arm what the value is, as `match x` does. `with h` is only for proofs that name it.
- The solver multiplies equations: from `2 * s == (n - 1) * n` it proves `2 * (s + n) == n * (n + 1)`.
- When `auto` fails, the message has the case that is left, small values for which a goal about a function is false, or a lemma to paste, with
  whether `auto` proves it.
- **Gone from `std/`**, because `auto` finds what they proved: `par.empty`, `par.middle_is`, `par.within`, `heap.last_is_first`, `heap.swapped_first`, `sort.str_in`,
  `sort.when_false`, `sort.when_true`, `text.no_keys`, `diff.edit_is`, `diff.given`, `diff.otherwise` and `diff.then`. Write `auto` where a program named one.
