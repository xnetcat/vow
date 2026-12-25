### Language and tools

- `extern "C" proc` calls a function of a shared library, on macOS and Linux: numbers, structs, buffers, texts, handles that are freed once, variadic
  functions, and procs that C calls back. `vow check` lists what is assumed of C, and only a package that says `ffi` may call it (`docs/FFI.md`).
- The second checker reads each `extern "C"` declaration again and compares it with the terms that were checked and with what C is told.
- C cannot change how Vow computes with floats: a rounding mode or flush-to-zero that C or the host of a library sets is undone before Vow code runs, and the host
  has its own mode again afterwards.
- On macOS the frameworks of the system can be used, with messages of Objective-C as functions. `examples/cocoa` opens a window.
- `macos-x86_64` is a native target: `vow build`, `vow run` and `vow test` work on Macs with an Intel processor. Memory is limited to 32 GiB there
  (`docs/internals/macos-x86.md`).
- `vow build --emit obj|lib|shared` makes an object file, a static or a shared library of the `export`s of a program, with a header for C. It works
  for Linux (x86-64 and ARM64) and for macOS on ARM64. `examples/library` has callers in C, Rust, Python and Swift.
- An `export` can have a `where`. The function tests it when the host calls it, also from JavaScript, and ends the program with status 133 if it is false. What no
  program can test is a promise of the caller in the header of a library, and `E4048` in a WebAssembly module.
- The language server says what words such as `c.int` are in C, completes them, and renames a function of C together with the type of its results.
  A parameter that comes back is renamed together with its uses as a field.
