# Progress of the rough edges (temporary: deleted at the end)

Order: A1, B2-B6, C7-C9 of the task.

## Done

- A1a: `app.main()` of `web/vow.js` already gives the native message and status 139 in Node, Bun, Deno and Chromium;
  test `a_stack_overflow_ends_a_program_as_natively` in `crates/cli/tests/ui.rs`. No change of `web/`.
- A1b: `crates/lower/src/holes.rs`, tests `crates/lower/tests/holes.rs`; used in `std/list.vow` and in `derive`'s `clone`.
  Instructions against the base: `trees` -15 %, tree insert -25 %, list map/append/clone -29 %.
- A1c: a paragraph in the guide. A note in `vow check` would have false alarms (a tree looks like a list).

- B2: the kernel's elaborator binds a copyable temporary with an ordinary `let` before the call
  (`bind_lent` in `crates/kernel/src/place.rs`); no rule of either checker changed. Tests `crates/lower/tests/lent.rs`.

- B3: `\u{..}` in the lexer, the VS Code grammar and the documents; `'\u{e9}'` is `E0116` like `'é'`. `std/` writes U+FFFD so.
- B4: patterns leave out any trailing proof (`is_proposition` in `crates/kernel/src/rest.rs`): elaboration, no rule.

- B5: no difference between a ghost and a run-time value was found (30 forms, `match` with and without `with`). What was missing
  for both: `auto` made nothing of `Eq(D, x, C(..))`. Now `rewrites` in `crates/kernel/src/laws.rs` writes the congruence as an
  ordinary proof, and a match on a variable binds its equation without a name (`crates/syntax/src/resolve.rs`). `std/table.vow`,
  `deque`, `heap` and `par` lost their proofs by hand. `vow check` of `std/`: +0.09 % instructions.
- B6: not done. A size function for nested data has to recurse into the elements of a vector itself, which only a new kernel rule
  could accept, and an `i64` size wraps. `derive (free)` writes a proc. A sentence in LANGUAGE.md 6.5 and in the guide.

- C7: `Str.len` of a literal computes, in both checkers (`measures_strings` in `crates/kernel/src/value.rs`, `Kind::Length` in
  `crates/recheck`). `Str.len_push` and `Str.len_concat` are new laws: nothing that existed relates these functions to anything.
  They are in the model tests with wrong variants. `auto` finds `f_h` for `f(g.h(..))` last of all (`of_calls` in `laws.rs`).
  Laws that are only tried are no longer explained, and are tried once per goal: `vow check` of `std/` -23 % instructions.
  Tests `crates/recheck/tests/lengths.rs`.
- C8: does not reproduce. 28 forms with negative masks and `shr_u` of a negative number pass with the compiler of the base.
- C9: does not reproduce either: 30 forms pass with the compiler of the base, because a function that does not recurse is what
  it computes to in a normal form. Left: a predicate that is a `match` on a data variable needs that `match` around the goal.

## Next

- The whole of the tests, then delete this file.

## Ruled out

- There is no reference-counted or copied recursive data at run time (E3005), so A1b is about linear data only.
- A push onto the result of the call cannot be filled in: the elements would come in the wrong order.

## Tools (in `target/tmp`, not in git)

- `tt.sh PKG TARGET [JOBS] [FILTER]` runs each test of a target in its own process; `vow-base` is the compiler of fc82604.
