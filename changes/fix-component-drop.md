### The compiler and the tools

- A component (`vow build --target component`) kept the memory of every value that its host dropped: its resources had no destructor.
  Now each has one, and a value that the host drops is freed as `?` frees it. A value that an export takes is freed once, by the program.
- An export of a component with an owned type that nothing frees is `E3900`. Write `derive (free)` at the type.
