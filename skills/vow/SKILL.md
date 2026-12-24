---
name: vow
description: Write, check, test and repair programs in the language Vow (files ending in .vow, packages with a vow.pkg). Use it whenever a task creates, edits, reviews or debugs Vow code, runs the `vow` command, or shows a Vow error code such as E2035 or E2503.
---

# Vow

A small language in which programs carry proofs. Every value that needs freeing has one owner and is used up exactly once; an
index, a division and the state of a loop are proved before anything is compiled. It looks like Rust and is not Rust: do not
guess, look it up here.

## Before you write

- Is `vow` there? `vow --version`. If not: https://xnetcat.github.io/vow/docs/install.md
- The same texts are in the compiler, for its own version: `vow guide`, `vow guide proofs`, `vow guide E2035`. If they differ from
  the files here, the compiler is right.

## The loop

1. Write one function, then `vow check FILE`. Do not write a whole file blind.
2. Correct the first error, check again. Its notes have the goal, the facts and mostly the numbers for which it fails.
3. A term you do not know is `?`: E2001 answers with the type that is wanted and what is in scope.
4. `vow query FILE --at LINE:COL` gives the type at a place, `vow query std/vec.vow --symbols` what a module has.
5. At the end `vow test` and `vow fmt FILE`.

Never make an error go away by proving less: no `axiom`, no dropped invariant that a caller needs, no removed test.

## A program

```vow
import "std/vec.vow";
import "std/text.vow";

type Item : Own { item(name: Str, qty: i64) } derive (free)

proc total(ref v: vec.Vec(Item)) -> i64 {
  loop (i: i64 = 0, sum: i64 = 0) -> i64 where 0 <= i {
    if i < vec.len(v) { continue(i + 1, sum + v[i].qty) } else { break(sum) }
  }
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

## What is different from what you know

- No assignment, no `return`, `while`, `for`. State is in the variables of a `loop`; each way through its body ends in
  `continue(..)` or `break(..)`.
- `fn` is pure and ends, without loops and without calls of a `proc`. What loops, prints or reads is a `proc`.
- Declarations are in order: declare before use. Imports come first.
- There are no methods, traits, overloads or exceptions. An error is a constructor of the result; `let x = f(y)?;` passes it on.
- Types and sizes that the other arguments say are left out, all or none: `vec.push(v, x)`, but `vec.new(Item)`. So are the proofs
  at the end of a call, for which `auto` looks.
- A text of values is `$"{name}: {n + 1}"`. `print_line(x)` prints a number, a text or a type with `derive (show)`, and frees nothing.
- `Str`, vectors, maps and types `: Own` are used up exactly once on every way: by a call without `ref`, by returning, storing
  or matching. Free with `Str.drop(s)`, `vec.free_all(v, drop)`.
- A `ref` argument is a variable, a field, an element or a literal, never a call that makes a new value: name it first.
- `i64.div(a, b)` and `i64.rem(a, b)`, not `/` and `%`. `Str.eq(a, b)`, not `==`. Floats have `+.`, `<.`, `==.`.
- Whole numbers wrap silently, and the solver knows it: `i + 1 < n` does not give `i < n`. Write `i < n - 1` with `0 <= n`.
- A constructor has its type in an expression, `Shape.dot`, and none in a pattern, `dot => ..`.
- `derive (free, clone, eq, cmp, hash, show, json)` after a type writes these functions.

## When `auto` cannot prove something (E2035)

Read the numbers in the last lines: they are the case you forgot. Then, in this order:

1. Test it: `if 0 <= i && i < n { .. } else { .. }`. This is right for everything that comes from outside.
2. Demand it from the caller: `fn at(..) -> i64 where 0 <= i, i < n { .. }`. Callers write nothing for it.
3. In a loop, state it: `loop (i: i64 = 0) -> R where 0 <= i { .. }`. A loop forgets everything that is not after its `where`.
4. Put it into a type, `type Place(n: i64) { place(at: i64) where ok: 0 <= at && at < n }`: whoever has the value has the fact.

A condition is short for a ghost parameter, a ghost variable or a ghost field `ghost ok: Eq(Bool, 0 <= i, true)`. `vow expand FILE`
shows the long form of everything that is left out.

## References

Read the one that fits, not all of them.

| File | When |
|---|---|
| [loop](references/loop.md) | the commands, and how to ask the compiler instead of reading |
| [program](references/program.md) | a whole program, and the rules that differ from other languages |
| [short](references/short.md) | you want the usual, short way to write something, or a message shows a call in full |
| [types](references/types.md) | numbers, strings, comparisons, and what is linear |
| [data](references/data.md) | you declare a type, match on it, or return an error |
| [ownership](references/ownership.md) | an E25xx, or a value that is used twice or not at all |
| [proofs](references/proofs.md) | `auto` cannot prove something (E2035), or you write a precondition |
| [invariants](references/invariants.md) | a loop needs a fact about its variables |
| [strings](references/strings.md) | you take text apart or build it |
| [containers](references/containers.md) | vectors, maps, sets, sorting |
| [files](references/files.md) | files, arguments, standard input |
| [http](references/http.md) | you write a server |
| [page](references/page.md) | the program is a page |
| [threads](references/threads.md) | work on several threads |
| [tests](references/tests.md) | you write tests, or a package with dependencies |
| [library](references/library.md) | what there already is, so that you do not write it again |
| [diagnostics](references/diagnostics.md) | an error code and the usual repair |
| [limits](references/limits.md) | before you promise a feature |
