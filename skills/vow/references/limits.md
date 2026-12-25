# What Vow cannot do

- **Not caught:** a sum that wraps and only makes a number wrong, a loop or `proc` that never ends, recursion that is too deep (the program stops with `stack overflow`), deadlock.
- **Not there:** assignment, exceptions, `return`, tuples, traits, overloading, methods, two `fn`s that call each other, unsigned numbers.
- **Strings** are bytes. Keys of hash maps are `Str` or `i64`; `std/ordmap.vow` takes any.
- **Targets:** Linux (x86-64, ARM64), macOS (ARM64), WebAssembly. Sockets only natively, `extern` only in WebAssembly.
- **TLS** is 1.3 only, and nobody outside has audited its cryptography.
