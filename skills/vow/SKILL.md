---
name: vow
description: Write, check, test and repair programs in the language Vow (files ending in .vow, packages with a vow.pkg). Use it whenever a task creates, edits, reviews or debugs Vow code, runs the `vow` command, or shows a Vow error code such as E2035 or E2503.
---

# Vow

A small language in which the compiler proves every index and division and that each owned value is freed exactly once. It looks like Rust and is not Rust.

**Everything is in the compiler.** `vow guide` has this text for its own version, and `vow guide vec` the functions of a library module with their types. The library
has no files on the disk, so do not search for them. If `vow --version` fails: https://xnetcat.github.io/vow/docs/install.md

## How to work

1. Read [library](references/library.md), which has the signatures that most programs need, and the references that fit the task, all in one command.
2. Write one function, then `vow check FILE`. Correct the first error only, and check again.
3. Need another function? `vow guide MODULE`, as in `vow guide sort`, or `vow guide vec.push`. An error is not clear? `vow guide E2035`.
4. A term you do not know is `?`: the error E2001 says the type that is wanted and what is in scope.
5. Run it with your own examples: `vow run FILE -- ARG..`, or tests, `vow test FILE`. At the end `vow fmt FILE`.

Never get rid of an error by proving less: no `axiom`, no dropped condition that a caller needs, no removed test.

## A program

```vow
import "std/vec.vow";
import "std/text.vow";

type Item : Own { item(name: Str, qty: i64) } derive (free)

proc total(ref v: vec.Vec(Item)) -> i64 {
  for x in v with sum: i64 = 0 { sum + x.qty }
}

fn quantity(ref s: Str) -> i64 {
  let some(n) = text.parse_i64(s) else { none => 0 };
  n
}

proc main() {
  let v = vec.push(vec.new(Item), Item.item("pear", quantity("3")));
  let v = vec.push(v, Item.item("fig", 4));
  print_line($"total {total(v)}");
  vec.free_all(v, Item.free);
}
// prints: total 7
```

A `fn` is pure and always ends: **it has no `for`, no `loop` and calls no `proc`**. What loops, prints, reads or calls a `proc` is a `proc`. Declare before use. An import adds no name in front of what a file declares.

## Write this, not that

| Write | Not | |
|---|---|---|
| `proc f(n: i64) -> i64 { loop (i: i64 = 0) -> i64 { break(i + n) } }` | `fn f(n: i64) -> i64 { loop (i: i64 = 0) -> i64 { break(i + n) } }` | a `fn` has no `for` and no `loop` and calls no `proc`; whatever does is a `proc`, and so are its callers |
| `let n = n + 1;` | `n = n + 1;` | no assignment: a new `n` hides the old one |
| `loop (i: i64 = 0) -> i64 { if i < n { continue(i + 1) } else { break(i) } }` | `while i < n { }` | there is no `while`. Prefer `for i in 0..n { .. }` to count and `for x in v { .. }` for elements |
| `if n < 0 { 0 } else { n }` | `if n < 0 { return 0; } n` | the last expression is the value; there is no `return` |
| `i64.div(n, 2) + i64.rem(n, 2)` | `n / 2 + n % 2` | both cut toward zero: -19 by 10 is -1, the rest -9. The divisor is proved not to be 0 |
| `s == "a"` | `s == 'a'` | `==` is for two values of one type: `i64`, `Bool`, `Str`, or yours with `derive (eq)` or `std.Equal`; `'a'` is a number |
| `if b { 1 } else { 0 }` | `if b == 1 { 1 } else { 0 }` | a truth value is no number; `!b` is "not" |
| `x *. 2.0 <. 1.0` | `x * 2.0 < 1.0` | operators on `f64` end with a dot |
| `Str.len(s)` | `s.len()` | no methods |
| `let t = $"{n}"; let k = Str.len(t); Str.drop(t);` | `let k = Str.len($"{n}");` | what is lent has a name, and is freed afterwards |
| `$"{s}: {n}"` | `s + ": " + n` | `print_line(x)` prints any number, text or type with `derive (show)` |
| `Colour.red` | `red` | in an expression with the type in front, |
| `match c { red => 1, green => 2 }` | `match c { Colour.red => 1, Colour.green => 2 }` | in a pattern without it |
| `option.Option.none()` | `option.Option.none` | `()` where the type has parameters, |
| `vec.new(i64)` | `vec.new()` | a type is written where no argument and no annotation says it |
| `let first = v[0]; first.qty` | `let item(name, qty) = v[0]; Str.drop(name); qty` | an owned element is looked at in place, or cloned |
| `vec.drain(v, close_item)` | `vec.free_all(v, close_item)` | `free_all` takes a `fn`, `drain` a `proc` |
| `i < Str.len(s) - 1` | `i + 1 < Str.len(s)` | `i + 1` can wrap: it does not give `i < Str.len(s)` |
| `let j = end_of(s, i); if i < j { continue(j) } else { break(i) }` | `let k = length_of(s, i); continue(i + k)` | a helper returns the new place, not how far it is: one test, and no sum that can wrap |

## Owned values

`Str`, vectors, maps, files and types `: Own` are used up exactly once on every path: by a parameter without `ref`, by returning, storing or matching, or by `Str.drop(s)`, `T.free(x)`,
`vec.free_all(v, T.free)`. Look first, use up last. What a loop uses up is a variable of the loop, except in the value of a `break(..)`. `derive (free, clone, eq, cmp, hash, show, json)` after a type writes these
functions; do not write them by hand.

## When `auto` cannot prove something (E2035)

The last lines of the message have numbers: the case that was forgotten. In this order:

1. A huge number in it: a sum wraps. Write `i < n - 1` for `i + 1 < n`, and `0 <= j && j < n - i` for `i + j < n`.
2. Test it: `if 0 <= i && i < n { .. } else { .. }`. Do this for everything from outside, and for the result of a loop, of which only the type is known.
3. Demand it from the caller: `fn at(..) -> i64 where 0 <= i, i < n { .. }`.
4. In a loop, state it after `where`. `for i in 0..n` knows `0 <= i` and `i < n`; `loop (i: i64 = 0) -> R where 0 <= i { .. }` knows only what stands there.
5. Put it into a type: `type Place(n: i64) { place(at: i64) where ok: 0 <= at && at < n }`.

## References

| File | Read it when |
|---|---|
| [library](references/library.md) | always: the signatures of strings, vectors, maps, files, JSON, and the list of modules |
| [program](references/program.md), [instead](references/instead.md) | the rules, and the whole of the table above |
| [data](references/data.md) | you declare types, match, pass errors on with `?`, or use `derive` and JSON |
| [strings](references/strings.md) | you take text apart or build it |
| [containers](references/containers.md) | vectors, maps, sets, sorting, stored functions |
| [files](references/files.md) | files, arguments, standard input |
| [ownership](references/ownership.md) | an E25xx |
| [proofs](references/proofs.md), [invariants](references/invariants.md) | an E2035 or E2037, a precondition, a loop in a loop |
| [http](references/http.md), [page](references/page.md) | a server, a page |
| [threads](references/threads.md) | work on several threads |
| [c](references/c.md) | calls of C, libraries for other languages |
| [tests](references/tests.md) | tests, a fake clock or disk, packages |
| [types](references/types.md), [short](references/short.md) | numbers and operators; what a call may leave out |
| [loop](references/loop.md), [diagnostics](references/diagnostics.md), [limits](references/limits.md) | the commands, error codes, what there is not |
