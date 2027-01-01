### The compiler and the tools

- `vow build`, `vow run` and `vow test` compare each function in front of the passes of the optimiser with what goes to the register allocator, for all native targets. A function that the check cannot follow is made again with
  fewer passes; one where something is not the same after that ends the build with `E4120` (`docs/internals/validate.md`). A function that is too large for the comparison is built with the fewest passes, and a note of `vow build` and `vow run` on stderr says so
  (`not_compared` in `--json`). `vow build --counts` says how many functions were compared and which have fewer passes, and why; `--no-validate` turns it off.
