### WebAssembly

- `vow build --small` makes a small module or page: 28 KB for six programs (CSV, JSON, a search, SHA-256, BLAKE3), 13 KB after `gzip`.
- A page whose program never comes back from an event is ended after ten seconds, and its tab goes on. `mount(.., { patience })` sets the limit. `--stoppable` and
  `loadVow(.., { patience })` do the same for a module.
- `app.stop()` ends threads that compute in Bun and Deno, too.
