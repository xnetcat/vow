### The compiler and the tools
- On x86-64, where a function needed all sixteen vector registers, a shift of a vector by a number that is not known before could take the number for the vector. The check of the machine code found it, so `vow build` ended with an error and wrote nothing. Only with `--no-validate` was there a wrong program.
- The compiler could end with an internal error at a product with 0, or of two constants, that was left behind its simplifications. Only a generated program did that; no source text that does is known.
