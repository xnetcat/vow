### The compiler and the tools

- **The machine code of each build is checked.** For x86-64 and ARM64, on Linux, macOS and Windows, a separate part of the compiler follows the finished bytes and makes sure that
  every value is where the code looks for it, through spills, calls, moves and jumps, that each result is made of all its operands, that loads and stores use the addresses of
  the program before the allocation, and that comparisons of 64-bit integers ask the same. If not, the build ends with the new error `E4120` and writes nothing.
  `--no-validate` for `vow build`, `vow run` and `vow test` leaves the check out, and `vow build --counts` says how much was compared. [How it works](../docs/internals/validate.md).
