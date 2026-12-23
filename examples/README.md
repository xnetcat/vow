# Examples

Each program checks with `vow check` and runs on both targets; `NAME.expected` holds the
output it prints and, last, `main: N` with `main`'s result. The end-to-end tests in
`crates/cli/tests/e2e.rs` compare the WebAssembly output (under Node), the native
executable (both optimised and with `--no-opt`) and the reference interpreter against
these files, and fail if a heap block is still allocated when `main` returns. A
directory `DIR/` is a multi-file program whose root is `DIR/main.vow`.

| File | Shows |
|---|---|
| `div.vow` | checked division: the non-zero proof comes from `if b == 0 with h` |
| `bounded.vow` | a bounded type with ghost proof fields, built with the standard library's order lemmas; `std.subst` at run time |
| `loop.vow` | a tail-recursive loop over 200 million iterations, and Collatz steps |
| `light.vow` | a state machine over an enum, with a proof that three steps return to the start |
| `nat.vow` | natural numbers with proofs by induction, next to runtime code on i64 |
| `generic.vow` | polymorphic data and functions instantiated at closed types; `Unit` results |
| `fib.vow` | procs, loops and proc call hoisting |
| `search.vow` | insertion sort and binary search on an array, every index proved in bounds; loop invariants as ghost loop variables; a search result that carries `a[i] == key`, used to append `a[i]` to a string with no range check |
| `gcd.vow` | a `decreases` function with its specification (`0 < g <= a, b`) in its result type, used at the call site to divide without a zero check |
| `strings.vow` | FizzBuzz and a right-aligned table built with `Str`, every string freed |
| `sha256.vow` | SHA-256 with the bit operations on `i64` and a `Bytes` buffer for the padded message; 32-bit words kept in range with `i64.and`; every index proved in bounds |
| `tree.vow` | a binary search tree as a recursive linear type: built, borrowed, consumed |
| `inventory.vow` | hash maps from strings to records (`std/map.vow`): counts proved not to be negative, a map whose values own strings changed and read in place, removal |
| `records.vow` | records sorted by two keys (`std/sort.vow`), and the proof that the result is ordered used to index it |
| `tokens.vow` | a tokenizer that produces a vector of tokens (`std/vec.vow`), every byte read proved in bounds |
| `ledger/` | three files with imports; an account type whose balance is proved to stay in `0..=limit` |
| `rejected/hole.vow` | deliberately fails: a hole's goal and context, and a missing proof |
| `rejected/*.vow` | one ownership mistake each (use after move, double free, forgotten drop, consumed in one branch, returned borrow, `ref` of a non-variable, borrowed and consumed in one call, loop consuming an outer value), with the exact diagnostic in its `// error:` line |

```sh
vow check examples/bounded.vow          # prints the axioms the program uses (none)
vow run examples/loop.vow; echo $?      # 118, the low 8 bits of main's result
vow check examples/rejected/hole.vow    # exit status 1, with the hole's goal
```

`web/index.html` runs a WebAssembly build in a browser:

```sh
vow build examples/div.vow --target wasm -o examples/web/prog.wasm
python3 -m http.server -d examples/web 8000   # then open http://localhost:8000/
```
