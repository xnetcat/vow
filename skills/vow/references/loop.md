# The loop

```sh
vow check prog.vow             # proofs and ownership; --json for diagnostics as data
vow run prog.vow -- ARG...     # check, build and run; the exit status is what main returns
vow build prog.vow -o prog     # for this machine; --target wasm, or web for a page
vow test                       # every `proc test.NAME(..) -> Bool` of the package, or of the files given
vow fmt prog.vow               # the one layout
vow guide vec                  # the functions of a library module with their types; vec.push: one of them
vow guide E2035                # what an error means, with a program that has it and its repair
vow query prog.vow --at 7:3    # type, goal and scope at a place
```

Write a function, check, correct the **first** error, check again. Where you do not know a term write `?`: E2001 answers with the type that is wanted and
what is in scope. Exit status: 0 ok, 1 errors in the program, 2 wrong use of the command (`vow run`: 125 does not check, 126 cannot start).

`vow query FILE --symbols` lists all declarations of a file, also of a library module with its laws and helpers. `vow fmt --light FILE` writes the short
forms of this guide wherever they mean the same, and `vow expand FILE` shows what they and `derive` stand for ([example](https://xnetcat.github.io/vow/docs/commands.md#vow-lsp-and-vow-query)).
