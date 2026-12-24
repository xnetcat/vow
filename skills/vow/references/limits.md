# What Vow cannot do

- **Not caught by the checker:** overflow that only makes a number wrong (state a bound and prove it), an endless loop or
  recursion in a `proc`, too deep non-tail recursion (the program stops with `stack overflow`), deadlock (`std/model.vow` finds
  one in a model). Proofs prove what you state, and every index, divisor and free.
- No mutation, exceptions, early `return`, tuples, traits/interfaces, overloading, methods, stored pure functions
  (`fun.Proc` stores procs; `derive` stands in for some traits), `fn`s that call each other (procs can, in `rec { .. }`),
  universe polymorphism.
- Only `i64` and `f64` numbers (none unsigned; `std/bigint.vow` and `std/decimal.vow` are slower); strings are bytes; keys of
  hash maps are `Str` or `i64`, those of `std/ordmap.vow` anything.
- Native code is for Linux (x86-64, ARM64) and macOS (ARM64); `extern` works only in WebAssembly; sockets only natively; TLS
  is 1.3 only, and its cryptography has had no outside audit.
