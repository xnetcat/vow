# Version 2, part I: writing it with less text

Guide text for `AGENT_GUIDE.md` and reference text for `LANGUAGE.md`, to be folded in.

Everything here is elaborated into the core terms of version 1. The second checker and the
compiler see nothing new, and a program that was valid keeps its meaning (one exception: the
error `E2083`, below).

## Guide

### Operators

From the loosest to the tightest. Sums and products group to the left; `a && b && c` is
`a && (b && c)`, and `||` is the same.

| Operators | |
|---|---|
| `a \|\| b` | `if a { true } else { b }`: `b` runs only when `a` is false |
| `a && b` | `if a { b } else { false }`: `b` runs only when `a` is true |
| `==` `!=` `<` `<=` `>` `>=`, and `==.` `<.` `<=.` `>.` `>=.` for `f64` | one between two sums: `a < b < c` is `E0102` |
| `+` `-`, `+.` `-.` | |
| `*`, `*.` `/.` | |
| `!a`, `-a` | |

Division is `i64.div(a, b)` and the remainder `i64.rem(a, b)`. Equality of strings is
`Str.eq(a, b)`. `'a'` is the number of a byte: `'0'` is 48, `'\n'` is 10.

### Facts are found, not passed

A parameter that is a proof can be left out of a call when it comes last: the compiler proves
it. `auto` knows the conditions of the `if`s around it (all parts of an `&&`, and in an `else` the
negations of all parts of an `||`), the ghost variables in scope, the ghost fields of the
values whose fields are read, and laws such as `0 <= Str.len(s)`.

```vow
type Slice(n: i64) { slice(from: i64, len: i64, ghost ok: Eq(Bool, 0 <= from && 0 <= len && len <= n - from, true)) }

fn at(n: i64, ref a: Array(i64, n), i: i64) -> i64 {
  if 0 <= i && i < n { Array.get(i64, n, a, i) } else { -1 }
}

// `s.ok` is known, because `s.from` and `s.len` are read.
fn last(n: i64, ref a: Array(i64, n), s: Slice(n)) -> i64 {
  if s.len == 0 { -1 } else { Array.get(i64, n, a, s.from + s.len - 1) }
}

// prints: 7
// prints: -1
proc main() -> i64 {
  let a = Array.set(i64, 4, Array.new(i64, 4, 0), 2, 7);
  io.print_i64(last(4, a, Slice.slice(4, 1, 2)));
  io.print_i64(at(4, a, 4));
  Array.drop(i64, 4, a);
  0
}
```

A loop keeps no facts from one round to the next but those that it states. Put them last: they
need no initial value, and `continue` leaves them out.

```vow
proc sum(n: i64, ref a: Array(i64, n)) -> i64 {
  loop (i: i64 = 0, total: i64 = 0, ghost lo: Eq(Bool, 0 <= i, true)) -> i64 {
    if i < n { continue(i + 1, total + Array.get(i64, n, a, i)) } else { break(total) }
  }
}
```

Nothing is known of the *result* of a loop or a `proc` but its type. To say more, give it a type
with a ghost field (`Run` in `examples/run_length.vow`), or test the value.

### When a proof fails

```vow-error
// expect: E2035
fn next(ref s: Str, i: i64) -> i64 {
  if 0 <= i && i + 1 < Str.len(s) { Str.byte(s, i) } else { 0 }
}
```

```text
error[E2035]: the arithmetic solver could not prove `hi`, argument 4 of `Str.byte`, which was left out
  = goal: Eq(Bool, i < Str.len(s), true)
  = fact: Eq(Bool, 0 <= i && i + 1 < Str.len(s), true)
  = fact: Str.len_nonneg: Eq(Bool, 0 <= Str.len(s), true)
  = the goal is false, and the facts hold, when i = 9223372036854775807, Str.len(s) = 0
  = `i + 1` does not fit into an `i64` then: it wraps around to -9223372036854775808
  = it would follow from `i < Str.len(s) - 1`
  = hint: `auto` knows the conditions of the `if`s around it, ..; or write a proof as argument 4
```

Read it from the bottom: the fact that is missing, then why. Arithmetic wraps, so a test of a sum
says little about large numbers: test the difference, `i < n - 1`, or bound the variable.

### Taking values apart

```vow
import "std/text.vow";

type Point { point(x: i64, y: i64, ghost ok: Eq(Bool, x < y, true)) }
type Shape { dot, line(a: Point, b: Point), circle(at: Point, r: i64) }

fn width(p: Point) -> i64 {
  let point(x, y) = p; // the fact `ok` may be left out, and is known
  ghost let _: Eq(Bool, x < y, true) = auto;
  y - x
}

fn size(s: Shape) -> i64 {
  match s {
    line(point(0, y), b) => y + width(b),
    circle(_, r) => r,
    _ => 0,
  }
}

fn number(ref word: Str) -> i64 {
  match word { "one" => 1, "two" => 2, _ => 0 }
}

// The value of `key=number`; every other line gives -1.
proc value(line: Str) -> i64 {
  let some(at) = text.find_byte(line, '=', 0) else {
    none => {
      Str.drop(line);
      -1
    }
  };
  let digits = text.slice(line, at + 1, Str.len(line));
  Str.drop(line);
  let n = text.parse_i64(digits);
  Str.drop(digits);
  match n { some(n) => n, none => -1 }
}

// prints: 12
// prints: -1
// prints: 7
// prints: 2
proc main() -> i64 {
  io.print_i64(value("a=12"));
  io.print_i64(value("a:12"));
  io.print_i64(size(Shape.line(Point.point(0, 4), Point.point(1, 4))));
  io.print_i64(number("two"));
  0
}
```

- `let C(x, y) = e;` is for a type with one constructor. With more, `let C(x, y) = e else { .. };`
  has an arm for each other constructor; one without fields is written `let ok() = e else ..`. Such an arm is the value of the whole block, like a
  `return` out of it: it consumes what the rest of the block would have consumed.
- `_` as the last arm stands for all constructors without an arm. It is an error when it would
  lose a field that must be used (`E2081`).
- A match on numbers or strings ends with `_`. In the arm `0`, the value is known to be 0, and in
  the arms after it, not to be 0.
- In a pattern `x` is a variable; a constructor without fields is written `nil()` inside another one.

### Blocks

An `if`, `match`, `loop` or block that is a statement needs no `;` after it, and an arm that ends with
`}` no `,`. A block that ends with a statement has the value `Unit.unit`, and an `if` that does
nothing otherwise needs no `else`:

```vow
proc report(n: i64) -> Unit {
  if n < 0 { io.print_str("negative\n"); }
  match n {
    0 => io.print_str("zero\n"),
    _ => {}
  }
}

// prints: negative
// prints: zero
proc main() -> i64 { report(-1); report(0); report(1); 0 }
```

### Strings that are only read

A literal can be passed to a `ref` parameter as it is, and so can an `if` or `match` of which every
branch is a literal: `io.print_str(if n == 1 { "one\n" } else { "many\n" })`. It is data of the program:
nothing is allocated or freed. Where a parameter takes ownership, a literal is still a new
string.

### What `vow fmt` leaves out

`vow fmt` drops what need not be written: a final argument `auto`, `= auto` of a ghost loop variable, a
final `Unit.unit`, an `else {}`, and the `;` after a statement that is a block. It changes nothing
else in the program and checks that the result is the same program.

## Reference

### Operators

`a && b` is `match a { true => b, false => false }` and `a || b` is `match a { true => true, false =>
b }`, where each arm binds the equation of the match, so that `auto` in `b` knows that `a` is true, or
false. `!a` is a match with the constants `false` and `true`. `if c with h` for a `c` with these operators is one
`if`, and `h` a proof of `Eq(Bool, c, true)`, or of `Eq(Bool, c, false)`: `auto` takes it apart, in both
checkers. A `proc` may be called in an operand.

Mixing operators of `i64` and `f64` in one chain is an error of types. `E0101` is left for two
operators that have no order.

### Final arguments left out

The *facts* of a declaration are its last parameters that are ghost and whose types are written
`Eq(Bool, ..)` or `Eq(i64, ..)`, where these names mean the builtins. A call of a `fn`, `proc`, `extern`,
`axiom` or constructor with `n` parameters, `k` of them facts, whose only argument list has at least
`n - k` arguments, is the call with all `n`; each missing one is `auto`. The same holds for `continue`
and the variables of its loop, and a ghost loop variable without `= e` starts as `auto`.

This is decided from the declaration and the number of arguments, before types: so such a call is
never a function that waits for its proofs. That is written `fn(ghost p: ..) => f(a, p)`. A call with fewer than
`n - k` arguments, one with a second argument list, and a call of a local variable are what they
were.

### Laws and fields

When the facts in scope do not prove a goal, `auto` looks at its unknowns and those of the facts:

- For `f(a, ..)` it uses `f_nonneg`, `f_lo`, `f_hi` and `f_is`, when `f_nonneg(a, ..)` has a type that is a
  fact; for a variable of type `D(n, ..)`, `D.len_nonneg(n, .., x)`. A law must be declared before the goal,
  in the file of the goal or in that of `f` or `D`: what is accepted in a file depends on nothing
  else in a program.
- For a field `x.f`, or a function that returns one, it uses every field of `x` that is a fact.

Each is checked like a term of the program and added to it: `auto` becomes `{ ghost let _ =
Str.len_nonneg(s); auto }`. So nobody has to trust this. At most 16 are used for one goal. A law
that needs a proof itself (`Str.byte_lo` needs that the index is in bounds) may use laws for it.

```vow
fn clamp(x: i64, n: i64) -> i64 { if x < 0 || n <= 0 { 0 } else if x < n { x } else { n - 1 } }
fn half(n: i64) -> i64 decreases n { if n <= 1 { 0 } else { half(n - 2) + 1 } }

fn half_nonneg(n: i64) -> Eq(Bool, 0 <= half(n), true) decreases n {
  ghost let _ = half.unfold(n);
  if n <= 1 { auto } else {
    ghost let _ = half_nonneg(n - 2);
    auto
  }
}

// `clamp` computes, so nothing has to be said about it; `half` is recursive and has a law.
fn pick(n: i64, ref a: Array(i64, n), x: i64) -> i64 {
  if n == 0 { 0 } else { Array.get(i64, n, a, clamp(half(x), n)) }
}
```

### What `auto` proves

Goals and facts are equations and comparisons of `i64` terms, `&&`, `||` and `!` of them, and equations
of `Bool`s. Over these it decides:

| | |
|---|---|
| Sums and products | every rearrangement, modulo 2^64: `g * (a + b) == g * a + g * b` |
| Bounds of a product | from proved bounds of its factors. It never assumes that a product does not wrap |
| `i64.div`, `i64.rem` | by a literal, and by a divisor that is shown to be positive |
| `if` between numbers | `min`, `max`, `abs`, saturation, tables of values: the cases that matter, also of several `if`s at once |
| `and`, `or`, `xor` | masks, bounds, and `or` of numbers without common bits as a sum |
| Shifts by a literal | as multiplication and division by a power of two |
| Anything else | is an unknown, the same one where the same is written after computing. Which proof a call is given does not matter: `Array.get(i64, n, a, i)` and `Array.get(i64, n, a, i, lo, hi)` are one unknown |

```vow
// A cell of a table is in the table. The bound on the size excludes that `h * w` wraps.
fn cell(h: i64, w: i64, r: i64, c: i64, ghost size: Eq(Bool, 0 <= h && h <= 1000000 && 0 <= w && w <= 1000000, true),
  ghost row: Eq(Bool, 0 <= r && r < h, true), ghost col: Eq(Bool, 0 <= c && c < w, true),
) -> Eq(Bool, 0 <= r * w + c && r * w + c < h * w, true) { auto }

fn slot(hash: i64, size: i64, ghost some: Eq(Bool, 0 < size, true)) -> Eq(Bool, 0 <= i64.rem(i64.and(hash, 9223372036854775807), size), true) { auto }

fn nibbles(b: i64, ghost byte: Eq(Bool, 0 <= b && b < 256, true)) -> Eq(i64, i64.or(i64.shl(i64.shr_u(b, 4), 4), i64.and(b, 15)), b) { auto }
```

Facts that do not matter may be in scope, in any order: what is split into cases is what the
search for a counterexample asks for, not what is there. They only cost steps.

It does not: use induction, open a recursive function, know anything about division by a
number that may be negative, or find a case split for products of three unknowns. Its work is counted in
steps, so it always ends, within a fraction of a second. When it stops for that reason
the diagnostic says so; a `ghost let` with a step in between helps.

That the proof does not matter is sound because `Eq(Bool, a, b)` has at most one value: the
language proves it (`sort.same_proof` in `std/sort.vow` for `b = true`), as it does for every type
whose equality can be decided.

The rules and their arguments are at the top of `crates/arith/src/lib.rs`. The tests compare it
with an exhaustive check on narrow widths and with random values on 64 bits.

### Patterns

```text
pattern  := "_" | NAME | CTOR "(" (pattern ("," pattern)* ","?)? ")" | "true" | "false" | "-"? INT | BYTE | STRING
arm      := pattern "=>" expr            // a name alone is a constructor here
let      := "let" CTOR "(" .. ")" "=" expr ("else" "{" arm,* "}")? ";"
```

The first arm that matches is taken. A nested pattern is translated into matches, one in the
other; text that would be needed twice is checked twice, up to a limit (`E0115`, `E2082`). An arm that
nothing reaches is `E0112`. A pattern may leave out the last fields of a constructor when they are facts.

An arm for a number binds nothing, but `auto` knows in it that the value is that number,
and in the later arms that it is not; for strings the test is `Str.eq`. `as`, `with` and `returns` are for a match without
nested patterns, numbers and strings (`E0114`).

A variable of a pattern that is not used and has the name of a constructor without fields of that type is an
error, `E2083`: `cons(x, nil)` would match every list. This was accepted before.

### Literals that are lent

An argument for a `ref` parameter of type `Str` may be a literal, or an `if`, `match` or block that ends
in literals only. It has no owner: it cannot be consumed, and `E2505` keeps a function from
returning what it borrowed. Each literal used in this way is a block of memory in the data of the
program, marked as in use, so every function on strings works on it. A program without such literals
has the same machine code as before.

### Diagnostics

| Code | |
|---|---|
| `E0110` | a constructor in a pattern written with its type |
| `E0111` | patterns of one match that do not fit together |
| `E0112` | an arm that nothing reaches |
| `E0113` | a match on numbers or strings without `_` |
| `E0114` | `as`, `with` or `returns` with nested patterns, numbers or strings |
| `E0115`, `E2082` | patterns, or arms `_`, that stand for too much text |
| `E0116` | a byte literal that is not one byte |
| `E2080` | an arm `_` that nothing reaches |
| `E2081` | an arm `_` that would lose a field that must be used |
| `E2083` | a variable in a pattern with the name of a constructor |
