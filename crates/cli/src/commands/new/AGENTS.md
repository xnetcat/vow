# Working in this project

It is written in Vow: a small language in which programs carry proofs, with owned values and no garbage collector. Vow looks
like Rust and is not Rust. Read `vow guide` once before you write any of it: the whole language for an agent, out of the
compiler you have here, so it fits this version.

## Commands

```sh
vow check main.vow          # is it right? add --json for diagnostics as data
vow run main.vow -- ARG     # check, build and run it
vow test                    # every `proc test.WHAT() -> Bool`; one with parameters gets many values, with `import "std/gen.vow";`
vow fmt main.vow            # the one layout; write files in it
vow query main.vow --at 7:3 # type, goal and scope at a place
vow expand main.vow         # everything that was left out, written in full
vow query std/vec.vow --symbols   # what a file declares, also one of the library
vow add NAME --path DIR     # a dependency; vow.pkg and vow.lock are written for you
```

## How to work

1. Write one function, then run `vow check`. Do not write a whole file blind.
2. Correct the first error and check again. Later errors often follow from it.
3. Where you do not know a term, write `?`: the error E2001 gives the type that is wanted and what is in scope.
4. `vow guide E2035` explains an error code with a program that has it and its repair.
5. Before you are done: `vow test`, and `vow fmt` on what you changed.

Do not get rid of an error by weakening what is proved: no `axiom`, no test removed, no invariant dropped that a caller needs.

## Ten rules that save the most turns

1. There is no assignment and no `return`, `while` or `for`. State goes in the variables of a `loop`, which ends by `break`.
2. Declare before use. An `import` comes first in the file; names keep their prefix: `vec.push`, `text.trim`.
   In a file that others import every name starts with that of the package: `fn NAME.parse(..)`, not `fn parse(..)`.
3. `fn` is pure and ends; it has no loop and calls no `proc`. Whatever loops, prints or reads is a `proc`.
4. A call leaves out the types that its other arguments say, all or none: `vec.push(v, 1)`, but `vec.new(i64)`.
5. A `Str`, a vector and every type `: Own` is used up exactly once on every way through the code. Nothing is freed by itself:
   `Str.drop(s)`, `vec.free_all(v, drop)`.
6. A `ref` argument is a variable, a field or an element, not a call. Lend first, use up last.
7. There is no `/` and no `%`: `i64.div(a, b)` and `i64.rem(a, b)`. Strings are compared by `Str.eq(a, b)`, floats by `<.` and `==.`.
8. Do not write proofs of bounds. When `auto` fails, test the condition with an `if`, or demand it from the
   caller: `fn at(..) -> i64 where 0 <= i, i < n { .. }`.
9. A loop forgets every fact but those after its `where`: `loop (i: i64 = 0) -> R where 0 <= i { .. }` for an index.
10. Do not write `free`, `clone`, `eq`, `show` or JSON by hand: `derive (free, clone, eq, show, json)` after the type.

## Where to read more

- `vow guide --list` names the parts of the guide; `vow guide proofs invariants` prints two of them.
- `vow help build` has the options of one command.
- Reference and library, as Markdown: https://xnetcat.github.io/vow/llms.txt
