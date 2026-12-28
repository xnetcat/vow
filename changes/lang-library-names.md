### What has to be changed in a program from 0.2.0, 0.2.1 or 0.2.2

- A program can no longer declare a name that the library declares, also if it does not import that module: `fn heap.len` is `E1003` in every program. Import the module and use what is
  there, or call yours another name; the error proposes a free one, such as `my_heap.len`. Names that the library does not have, such as `heap.weight`, are as free as before.
  The words of `extern "C"` cannot be declared either: with a `type c.int` of the program, `c.int` was that type in one line and the `int` of C in another.

### The language and its checkers

- The second checker compares every member of a `rec { .. }` with its text. It did so only for the first one.
