# What Vow cannot do

- **Not caught:** a condition whose sum wraps (`start + nights <= 365` holds for the largest `start`: bound each number first), a loop or `proc` that never ends, recursion that is too deep (the program stops with `stack overflow`), deadlock.
- **Not there:** assignment, exceptions, `return`, tuples, traits, overloading, methods, two `fn`s that call each other, unsigned numbers.
- **Strings** are bytes. Keys of hash maps are `Str` or `i64`; `std/ordmap.vow` takes any.
- **Targets:** Linux and macOS, each on x86-64 and ARM64, and WebAssembly. Sockets and `extern "C"` only natively, `extern` without `"C"` only in WebAssembly.
- **TLS** is 1.3 only, and nobody outside has audited its cryptography.
