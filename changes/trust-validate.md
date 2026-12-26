### The compiler and the tools

- **The machine code of a build is checked.** For x86-64 and ARM64, on Linux, macOS and Windows, a separate part of the compiler follows the finished bytes and makes sure that
  every value is where the code looks for it, through spills, calls, moves and jumps, and that each result is made of all its operands. If not, the build ends with the new error `E4120` and writes nothing.
  `--no-validate` for `vow build`, `vow run` and `vow test` leaves the check out, and `vow build --counts` says how much was compared, or why nothing was: WebAssembly, `--no-opt` for x86-64 and programs with a function of a million instructions are not. [How it works](https://github.com/xnetcat/vow/blob/main/docs/internals/validate.md).
