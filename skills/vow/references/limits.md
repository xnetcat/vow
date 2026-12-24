# What Vow cannot do

- **Not caught by the checker:** overflow that only makes a number wrong (state a bound and prove
  it), an endless loop or recursion in a `proc`, deadlock, too deep non-tail recursion (`stack
  overflow`; memory instead under a constructor). Proofs prove what you state and all indexes.
- No mutation, exceptions, early `return`, tuples, traits/interfaces, overloading, methods, stored
  pure functions (`fun.Proc` stores procs; `derive` stands in for some traits), universe polymorphism,
  `fn`s that call each other (procs can, in `rec { .. }`).
- Only `i64` and `f64` numbers (none unsigned; `std/bigint.vow` and `std/decimal.vow` are slower);
  strings are bytes; keys of hash maps are `Str` or `i64`, those of `std/ordmap.vow` anything.
- Native code is for Linux (x86-64, ARM64) and macOS (ARM64); `extern` works only in WebAssembly;
  sockets only natively; TLS is 1.3 only, and its cryptography has had no outside audit.
