# Proofs: what `auto` does for you

An index demands `0 <= i` and `i < n`, a divisor `b != 0`. `auto` proves such facts from

- the conditions of the `if`s around: every part of an `&&`, and in an `else` the negations of an `||`,
- the bounds of a `for`, `where` of the function and of the loop, and conditions in the types of values whose fields you read,
- `let` definitions, the arm of a `match`, and laws like `0 <= Str.len(s)`.

It decides what follows about `+ - *` (modulo 2^64), division by literals and positive numbers, `min`, `max`, masks and shifts. It also
proves equations of any type, opens recursive functions, looks at the cases of `if` and `match`, and does induction. Of the result of a `proc` or a loop it knows only its type.

### When it fails

```vow-error
// expect: E2035
fn next(ref s: Str, i: i64) -> i64 {
  if 0 <= i && i + 1 < Str.len(s) { s[i] } else { 0 }
}
```

```text
prog.vow:3:39: error[E2035]: the arithmetic solver could not prove `hi`, argument 4 of `Str.byte`
  = goal: i < Str.len(s)
  = fact: 0 <= i && i + 1 < Str.len(s)
  = fact: Str.len_nonneg: 0 <= Str.len(s)
  = the goal is false, and the facts hold, when i = 9223372036854775807, Str.len(s) = 0
```

The last line is the case that was forgotten. Then, in this order:

1. **A huge number in it: a sum wraps.** Compare a difference, `i < Str.len(s) - 1`, or bound the number first, `i <= 1000000 && ..`. For two indexes `i + j < n` write
   `0 <= j && j < n - i`.
2. **Test the missing fact**: `if 0 <= i && i < n { a[i] } else { .. }`. This is right for everything that comes from outside, and for the result of a loop.
3. **Demand it from the caller**, who writes nothing for it: `fn get(n: i64, ref a: Array(i64, n), i: i64) -> i64 where 0 <= i, i < n { a[i] }`.
4. **In a loop, state it** after `where`. A `for` knows its bounds without it, a `loop` knows nothing else.
5. **Bind a lemma** about a function: `ghost let _ = vec.len_set(v, i, x);`.

An impossible case means that `auto` lacks a fact, not that the code is wrong.

### Facts in types

What a function promises goes into its result type, and whoever has the value has the fact. A number with a fact is used like any number:

```vow
import "std/option.vow";

type Below(n: i64) = i64 where self in 0..n
type Month = i64 where self in 1..=12

fn clamp(n: i64, x: i64) -> Below(n) where 0 < n { if x < 0 { 0 } else if x < n { x } else { n - 1 } }   // each proved to be below `n`
fn nearest(n: i64, ref a: Array(i64, n), x: i64) -> i64 where 0 < n { a[clamp(n, x)] }
fn month_or_1(n: i64) -> Month { match Month.check(n) { some(m) => m, none => 1 } }   // `check` tests what comes from outside
```

With several constructors or fields the facts stand after the fields: `type Found(n: i64) { at(i: i64) where ok: 0 <= i && i < n, missing }`.

### Recursion

A `fn` that calls itself on a part of a data value needs nothing. Otherwise it needs a measure that falls and stays at least 0, `decreases n` (E2011, E2037). A `proc` needs
none.

A lemma is a `fn` whose result is a fact. **Write it with `{ auto }` first**: that opens the function and proves by induction.

```vow
fn half(n: i64) -> i64 decreases n { if n <= 1 { 0 } else { half(n - 2) + 1 } }

fn half_lo(n: i64) -> 0 <= half(n) && half(n) <= n where 0 <= n { auto }

fn pick(n: i64, ref a: Array(i64, n), x: i64) -> i64 where 0 <= x {
  let k = half(x);
  if k < n { a[k] } else { -1 }              // `0 <= k` from `half_lo`
}
```

- `auto` finds a lemma about `f` that is named `f_..` and declared before its use. Any other needs `ghost let _ = lemma(x);`.
- State both bounds, as here. With `0 <= half(n)` alone the sum `half(n - 2) + 1` may not fit.
- With an accumulator, state the lemma for every value of it and not for the first one.
- When it fails, read the end of the message. "Is false when" is a counterexample; "cannot exclude" may be a missing fact. Paste a lemma that "`auto` proves".
- In a proof write `match f(x) { .. }`: each arm knows what `f(x)` is.

Never write an `axiom` to get through: a false one proves everything. The report of `vow check` names those that are used.
