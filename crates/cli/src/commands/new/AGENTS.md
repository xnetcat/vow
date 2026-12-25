# Working in this project

It is written in Vow, a small language in which the compiler proves every index and that each owned value is freed exactly once. It looks like
Rust and is not Rust. Before you write any of it, run `vow guide instead library`: what to write for what you know from other languages, and the signatures
of the library. Both come out of the compiler you have here. The library has no files on the disk, so do not search for them.

## Commands

```sh
vow check main.vow          # is it right? add --json for diagnostics as data
vow run main.vow -- ARG     # check, build and run it
vow test                    # every `proc test.WHAT() -> Bool`; one with parameters gets many values, with `import "std/gen.vow";`
vow fmt main.vow            # the one layout; write files in it
vow guide vec               # the functions of a library module; `vow guide vec.push` for one of them
vow guide E2035             # an error, with a program that has it and its repair
vow guide --list            # the parts of the guide, such as `strings`, `files`, `http`, `tests`
vow query main.vow --at 7:3 # type, goal and scope at a place
vow add NAME --path DIR     # a dependency; vow.pkg and vow.lock are written for you
```

## How to work

1. Write one function, then run `vow check`.
2. Correct the first error and check again. Later errors often follow from it.
3. Where you do not know a term, write `?`: the error E2001 gives the type that is wanted and what is in scope.
4. Before you are done: `vow test`, and `vow fmt` on what you changed.

Do not get rid of an error by weakening what is proved: no `axiom`, no test removed, no condition dropped that a caller needs.

## Ten rules that save the most turns

1. There is no assignment and no `return` or `while`. `for i in 0..n { .. }` and `for x in v { .. }` count, and
   `with s: T = e` after them carries a value from round to round. For anything else there is `loop`, which ends by `break`.
2. Declare before use. An `import` comes first in the file and adds no name in front. In a file that others import every name starts with that of the
   package: `fn NAME.parse(..)`, not `fn parse(..)`.
3. `fn` is pure and ends; it has no loop and calls no `proc`. Whatever loops, prints or reads is a `proc`.
4. A call leaves out the types that its other arguments say, all or none: `vec.push(v, 1)`, but `vec.new(i64)`.
5. A `Str`, a vector and every type `: Own` is used up exactly once on every way through the code. Nothing is freed by itself:
   `Str.drop(s)`, `vec.free_all(v, drop)`.
6. A `ref` argument is a variable, a field or an element, not a call. Lend first, use up last.
7. There is no `/` and no `%`: `i64.div(a, b)` and `i64.rem(a, b)`. `==` compares numbers, strings and types with `derive (eq)`, floats have `<.` and `==.`.
   A sum that is no `i64` ends the program; `a +% b` wraps around, for hashes, and `option.try_add(a, b)` gives an `Option`.
8. Do not write proofs of bounds. When `auto` fails, test the condition with an `if`, or demand it from the
   caller: `fn at(..) -> i64 where 0 <= i, i < n { .. }`.
9. `for i in 0..n` knows `0 <= i` and `i < n`. A `loop` forgets every fact but those after its `where`: `loop (i: i64 = 0) -> R where 0 <= i { .. }`.
10. Do not write `free`, `clone`, `eq`, `show` or JSON by hand: `derive (free, clone, eq, show, json)` after the type.

Reference and library, as Markdown: https://xnetcat.github.io/vow/llms.txt
