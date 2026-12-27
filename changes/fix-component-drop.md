### The compiler and the tools

- A component (`vow build --target component`) kept the memory of every value that its host dropped: its resources had no destructor.
  Now each has one, and a value that the host drops is freed as `?` frees it. A value that an export takes is freed once, by the program.
- An export of a component with an owned type that nothing frees is `E3900`. Write `derive (free)` at the type.
- Where a `T.free` does not fit, `E2062` (at a `?`) and `E3900` show how it is declared and how it has to be. Where a type takes a `fn` for what it holds and
  only a proc frees that, they name the proc and say what to write.
