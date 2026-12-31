### The compiler and the tools

- `vow build`, `vow run` and `vow test` compare each function in front of the passes of the optimiser with what goes to the register allocator, for all native targets. A function that the check cannot follow is made again with
  fewer passes; if that fails, too, the build ends with `E4120` (`docs/internals/validate.md`). `vow build --counts` says how many functions were compared and how many have fewer passes; `--no-validate`
  turns it off.
