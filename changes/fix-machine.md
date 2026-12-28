### The compiler and the tools

- Threads share the blocks of 256 KB to 2 MB that they free, without the lock of the heap. Six threads that replace buffers of 320 to 800 KB
  need less than a third of the processor time. A few MB of such blocks stay after everything was freed; the rest goes back to the system.
- A program with threads that gets no more memory from the system uses every free block that its thread can reach before it ends with "out of memory": the blocks that
  the thread, the store and the lists for all threads have for later, and for small blocks also holes of less than 64 KB. What other threads keep for themselves stays there.
- A line added above a sum that ends the program when it does not fit is no reason to make the machine code again, also with `--emit obj` and `--emit lib` for macOS.
- The name of a function as a `proc` (`chan.finish(r, vec.drop)`), where calls leave out a parameter of the function: the message says to
  write `proc(v) => vec.drop(v)`, and not that a call lacks arguments. The names in it are free ones.
