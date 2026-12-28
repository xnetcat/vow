### The compiler and the tools

- The check of the machine code also finds out what an instruction computes, for x86-64 and ARM64: it runs the code of each one with a few chosen numbers and compares the result with
  what the program says. Operands in the wrong order, another comparison of floats, a wrong shift or order of lanes, a step too many or too few and a missing jump end the build with `E4120`. With cached proofs a build takes up to 3 %
  more instructions than before.
