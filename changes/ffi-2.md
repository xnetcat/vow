### The language and the library

- A library for C (`vow build --emit obj|lib|shared`) can have structs, arrays, several values of Vow and functions of C in its `export`s. The header declares the structs and tests their sizes and the places
  of their fields. Vow reads and writes an array of C in place. A `proc` parameter is a function pointer with a `void *`. [`FFI.md`](../docs/FFI.md#calling-vow-from-c) has an example.
- `std/ptr.vow`: `ptr.To(T)`, a struct or a number behind a pointer of C, and `ptr.Parts(T)`, a result whose fields C gets one by one, so that a value that the function gives back keeps its pointer. A program that declares names which begin with `ptr.` has to rename them, also when it does not import this module.
- A number with a condition in its type (`m: Month`) can be a parameter of an `export` for C. It is an `int64_t`, and the function tests it.
- In a library for C, a pointer that a function has taken already, one to a value of another type and one that never came from the library end the process with a message. They were used as they were.
- In the header of a library, a parameter whose name has no small letters or is a macro of C (`N`, `errno`) has a `_` behind it. Callers in C do not notice it.
- `vec.Vec(T)` and `Array(T, 8)` that a library gives to C have `.._data`, `.._size` and `.._free` in the header.
