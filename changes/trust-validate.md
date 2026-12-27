### The compiler and the tools

- **The machine code of a build is checked.** For x86-64 and ARM64, on Linux, macOS and Windows, a separate part of the compiler follows the finished bytes and makes sure that
  every value is where the code looks for it, through spills, calls, moves and jumps, that each result is made of all its operands and by the kind of step that the operation is, that loads and stores use the addresses of
  the program before the allocation, that jumps by a table take the right entry, and that comparisons of 64-bit integers ask the same. If not, the build ends with the new error `E4120` and writes nothing.
  `--no-validate` for `vow build`, `vow run`, `vow test` and `vow check --stack` leaves the check out, and `vow build --counts` says how much was compared, or why nothing was: WebAssembly is not, and for x86-64 neither is a program with `--no-opt` or with a function of more than a million instructions. [How it works](https://github.com/xnetcat/vow/blob/main/docs/internals/validate.md).
