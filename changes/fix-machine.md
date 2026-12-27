### The compiler and the tools

- Threads share the blocks of 256 KB to 2 MB that they free, without the lock of the heap. Six threads that replace buffers of 320 to 800 KB
  need a third of the processor time.
- A program with threads looks at every free block that its thread can reach before its memory grows, so it no longer ends with "out of memory" while there is
  such a block that would do. While its memory grows it executes a little more, up to 7 % in the programs that were measured.
- A line added above a sum that ends the program when it does not fit is no reason to make the machine code again, also with `--emit obj` and `--emit lib` for macOS.
- The name of a function as a `proc` (`chan.finish(r, vec.drop)`), where calls leave out a parameter of the function: the message says to
  write `proc(v) => vec.drop(v)`, and not that a call lacks arguments.
