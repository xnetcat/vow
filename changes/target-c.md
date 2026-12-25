### Language and tools

- `extern "C" proc` calls a function of a shared library, on macOS and Linux: numbers, structs, buffers, texts, handles that are freed once, variadic
  functions, and procs that C calls back. `vow check` lists what is assumed of C, and only a package that says `ffi` may call it ([`docs/FFI.md`](docs/FFI.md)).
- On macOS the frameworks of the system can be used, with messages of Objective-C as functions. `examples/cocoa` opens a window.
- `macos-x86_64` is a native target: `vow build`, `vow run` and `vow test` work on Macs with an Intel processor. Memory is limited to 32 GiB there
  ([`docs/internals/macos-x86.md`](docs/internals/macos-x86.md)).
