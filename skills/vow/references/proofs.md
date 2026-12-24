# Proofs: what `auto` does for you

A *fact* is a `Bool` test equated with `true` or `false`, or an equation: `Eq(Bool, i < n, true)`, `Eq(i64, a, b)`.
Operations that could fail demand facts: an index `0 <= i` and `i < n`, a divisor `b != 0`. **Do not write them**: facts that are
the last parameters of a function may be left out of the call, and `auto` proves each. So `Array.get(i64, n, a, i)`.

`auto` knows: the conditions of the `if`s around it (every part of an `&&`; in an `else` the negations of an `||`),
`ghost` fact parameters, loop invariants, lemmas bound by `ghost let`, ghost fields of values whose fields you read,
`let` definitions, what `x` is in the arms of `match x`, and laws like `0 <= Str.len(s)` or `f_nonneg` lemmas of
`f`. It decides all that follows about `+ - *` (modulo 2^64), division by literals and positive divisors, `min` and
`max` written as `if`, bit masks and shifts.

It does **not** use induction, open recursive functions, or know of the result of a `proc` or loop more than its type.

### When it fails, four patterns

```vow-error
// expect: E2035
fn next(ref s: Str, i: i64) -> i64 {
  if 0 <= i && i + 1 < Str.len(s) { Str.byte(s, i) } else { 0 }
}
```

```text
prog.vow:3:50: error[E2035]: the arithmetic solver could not prove `hi`, argument 4 of `Str.byte`, which was left out
  = goal: Eq(Bool, i < Str.len(s), true)
  = fact: Eq(Bool, 0 <= i && i + 1 < Str.len(s), true)
  = fact: Str.len_nonneg: Eq(Bool, 0 <= Str.len(s), true)
  = the goal is false, and the facts hold, when i = 9223372036854775807, Str.len(s) = 0
```

Read the goal, the facts and the counterexample. Then:

1. **Arithmetic wraps.** `i + 1 < len` does not give `i < len` (above). Test the difference (`i < Str.len(s) - 1`), or
   bound the variable first (`i <= 1000000 && ..`). The same for `x < x + 1`, sums of sizes, `h * w`.
2. **A fact is missing: test it.** `if 0 <= i && i < n { a[i] } else { .. }`. The test stays in the
   program; this is the normal way to treat outside input.
3. **Or demand it from the caller** as ghost parameters, **last**, so callers omit them:
   `fn get(n: i64, ref a: Array(i64, n), i: i64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < n, true))`.
   For a value: a ghost field in its type (below).
4. **A fact about a function's result: bind the lemma.** `ghost let _ = lemma(..);` puts it in
   scope. E.g. `vec.set` in a loop: `ghost let kept = vec.len_set(i64, v, i, x);`.

A counterexample that looks impossible means `auto` lacks a fact, not that the code is wrong.

### Specifications in types

What a function guarantees goes into its result type as ghost fields. The caller learns it by
reading the value's fields; no test is repeated.

```vow
type Clamped(n: i64) { c(i: i64, ghost ok: Eq(Bool, 0 <= i && i < n, true)) }

// The result type is the theorem: 0 <= i < n.
fn clamp(n: i64, x: i64, ghost pos: Eq(Bool, 0 < n, true)) -> Clamped(n) {
  if x < 0 { Clamped.c(n, 0) } else { Clamped.c(n, if x < n { x } else { n - 1 }) }
}

proc main() -> i64 {
  let a = Array.new(i64, 4, 9);
  let k = clamp(4, 100);
  io.print_i64(Array.get(i64, 4, a, k.i));    // proved by the field, no test
  Array.drop(i64, 4, a);
  0
}
// prints: 9
```

A type parameter like `n` is passed to the constructor (`Clamped.c(n, 0)`). A lemma is a `fn` whose result is a fact.

### Total recursion

A `fn` that calls itself on a smaller part of a data value needs nothing. Otherwise it needs
`decreases <i64 measure>`: at each recursive call `auto` must prove the measure falls and stays
`>= 0` (E2037). A `proc` needs none; only a proc can walk a tree with a `vec.Vec` of nodes. A `decreases` function does not unfold in proofs; the kernel
gives the lemma `f.unfold(args) : Eq(R, f(args), body)`. A recursive proof is induction. A lemma
named `f_nonneg`, `f_lo`, `f_hi` or `f_is` with `f`'s parameters is used by `auto` without being asked, and for `f(m.g(..))`
one named `f_g` with `g`'s parameters: `vec.len_push`, `Str.len_push`. `Str.len("abc")` is the number 3.

```vow
fn half(n: i64) -> i64 decreases n { if n <= 1 { 0 } else { half(n - 2) + 1 } }

// `0 <= half(n)` alone is not inductive (`half(n - 2) + 1` could wrap): state both bounds.
fn half_lo(n: i64) -> Eq(Bool, 0 <= half(n) && (n < 0 || half(n) <= n), true) decreases n {
  ghost let _ = half.unfold(n);              // `half(n)` is its body
  if n <= 1 { auto } else {
    ghost let _ = half_lo(n - 2);            // the induction hypothesis
    auto
  }
}

// `auto` finds `half_lo` by its name; the caller says nothing.
fn pick(n: i64, ref a: Array(i64, n), x: i64) -> i64 {
  let k = half(x);
  if k < n { Array.get(i64, n, a, k) } else { -1 }
}
```
