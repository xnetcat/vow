### WebAssembly

- `vow build --small` makes a small module or page: 30 KB for six programs (CSV, JSON, a search, SHA-256, BLAKE3), 14 KB after `gzip`.
- A page whose program never comes back from an event is ended after ten seconds, and its tab goes on. `mount(.., { patience })` sets the limit. `--stoppable` and
  `loadVow(.., { patience })` do the same for a module, and for `app.main()` and `app.call()` of one with threads.
- `app.stop()` ends threads that compute in Bun and Deno, too.
- Sockets in Node, Bun and Deno: `net`, `http` and `tls` work as natively, so `examples/http_server.vow` runs there. `--loader` writes `vow-net.js` for that.
- `vow build --target wasi` makes a module for hosts of WASI preview 1, such as wasmtime, with files, streams, arguments, clocks and random numbers.
- `vow build --target component` makes a component of the exports of a program, and the `.wit` file that others need to call it: numbers, `Bool`, `Str`, and
  linear types as resources.
- `--loader` writes types for TypeScript: `vow.d.ts`, and those of the program's exports. `loadVow` takes a module that is compiled already, as Cloudflare
  Workers need. `examples/hosts` has a server for Node and a worker.
