### The compiler and the tools

- `vow build --target freebsd-x86_64` makes programs for FreeBSD 14.4 and later on x86-64, on every machine: static files with files, sockets, threads, processes and terminals. They cannot call C yet, and
  there are no libraries for C and no windows (`--window`). [`docs/internals/freebsd.md`](../docs/internals/freebsd.md) says what of FreeBSD shows through.
- `vow` can be built on FreeBSD (`cargo build --release -p vow-cli`). The releases have none for it.
- On macOS `process.send` with the signals 16 and 30, which only Linux has (`SIGSTKFLT`, `SIGPWR`), gives the error 22. It sent `SIGTERM`.
