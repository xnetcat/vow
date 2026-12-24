# Threads in WebAssembly: progress

This file is deleted at the end of the work.

## Design

- **When a module has threads.** It reaches a `spawn` or a channel; or it has a `par let` worth it and was built with
  `--threads`. The flag is needed for `par let` alone because threads cost something outside of the module: a shared
  memory, workers, and two headers from the web server. A program with `spawn` has paid for that already, so its `par let`s
  are parallel, too.
- **Memory.** Imported and shared (`vow.memory`). The runtime's words, one block for each thread and the records come first;
  the memory of the program starts behind them at `base`, which the emitters add to the offset of every access. So
  the program cannot reach them, and its memory stays contiguous from 0 and grows at the end.
- **Threads.** `wasi.thread-spawn` and `wasi_thread_start`. A thread that is done waits in the module for the next `spawn`.
  `vow.sleeps` (a global) says whether this instance may sleep; the one on the thread that loaded the module may not.
- **Host** (`web/`). The thread that called `loadVow` starts workers, runs the `extern`s, and writes the output, which
  the others put into a ring in shared memory. `main` runs in a worker.
- **Words that are read without a lock.** `LoadWord` and `StoreWord` in the IR: atomic in Wasm, plain on x86-64.
- **Pages.** A new module of `std/` passes what a channel gives on to an effect of the page.

## Done

- `crates/ir`, `crates/backend`: `LoadWord`, `StoreWord`, `src/wasmpar.rs` (the runtime), both emitters, and
  `tests/common/race.rs` (a machine that runs modules in seeded orders and ends at a data race). `tests/par.rs`,
  `tests/wasm_threads.rs`.
- `crates/lower/src/rt.rs`, `rt/shared.rs`, `rt/chan.rs`: the words that are read without a lock. The output of all examples
  is the same as before, byte for byte.

- Lowering (`lower_wasm`, `lower_page`, `E3060`), `--threads`, `web/vow-threads.js`, `web/vow-worker.js`, the bundle,
  `std/work.vow`, the headers in `std/site.vow`. `crates/cli/tests/parallel.rs` runs every program as WebAssembly, too,
  in Node, Bun and Deno.

## Next

- `crates/cli/tests/wasm_threads.rs`: the host itself (`loadVow` with threads), with mutants of the host.
- The example in `examples/web/`, tested in the browser; the headers in a browser.
- Measurements; docs (`THREADS`, `WEB`, `LANGUAGE`, `ROADMAP`, `AGENT_GUIDE`, `internals/threads.md`, `internals/wasm.md`).

## Ruled out

- A second memory for the runtime (not in every engine).
- The whole memory from the start instead of growing it (commit charge).
- Runtime words in the program's memory, kept free by the lowering: the backend's own promise about memory would depend on it.
- `Worker` of Deno itself: it does not end one that sleeps, and the process then waits for ever. `node:worker_threads` does.
- A change of `std/ui.vow` for `std/work.vow`: every page would get another module.
