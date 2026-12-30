### The compiler and the tools

- An `f32` outside of vector loops is computed with instructions for 32 bits on x86-64 and ARM64, without conversions. A sum in which each step waits for the last one takes 29 % of the time it took.
