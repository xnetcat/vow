# The loop

```sh
vow run prog.vow -- ARG...     # check, build natively, run; exit status is main's result mod 256
vow check prog.vow [--json]    # check only; --json: diagnostics[i].code .line .col .message .notes
vow build prog.vow -o prog     # for this machine; or --target wasm, or web (a page, below), ...
vow test                       # every `proc test.NAME(..) -> Bool` of the package
vow fmt prog.vow               # the one layout; --light: also the short forms below, where the program stays the same
vow expand prog.vow            # the short forms and `derive`s of the file in full
vow query prog.vow --at 7:3    # type, goal and scope at a place; --symbols: what a file declares
```

Exit status: 0 ok, 1 diagnostics, 2 usage or IO error (`vow run`: 125 does not check, 126 cannot start). Write a little,
check, fix the **first** diagnostic first. For a term you do not know write `?`: E2001 shows its type and what is in scope.
`vow guide E2035` prints a program with that error and its repair, `vow guide proofs` one part of this text.

**Ask instead of reading.** `vow query FILE --at LINE:COL` gives the `type` of the term there, its `goal`, the signature
and comment of a name, where it is `declared`, and the `scope`, also when the rest of the file is broken. `vow query
FILE --symbols` lists all declarations without their bodies, with those that `derive` writes; FILE can be an import,
such as `std/vec.vow`. `--json` makes one object of it ([example](https://xnetcat.github.io/vow/docs/commands.md#vow-lsp-and-vow-query)).
