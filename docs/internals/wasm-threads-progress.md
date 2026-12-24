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

- `crates/cli/tests/wasm_threads.{rs,mjs,vow}`: the host with `loadVow` in Node, Bun and Deno, and mutants of the host. Found by it:
  Deno never ends a worker that sleeps, so the module now tells the host where a thread is about to sleep
  (`vow.sleeping`), and the host wakes it at the end; Bun does not exit after terminating a worker that is in a loop, so there
  workers are asked to leave.
- `examples/web/queens.vow` with its server, `crates/cli/tests/browser/queens.mjs`.
- `docs/internals/threads.md`, `THREADS`, `LANGUAGE`, `ROADMAP`, `AGENT_GUIDE`.

## Next

- `docs/WEB.md` ("Threads", "Work in the background"), `docs/IO.md`, `internals/wasm.md`.
- Measurements. All suites, clippy, the comparison of all examples with the outputs from before.

## Ruled out

- A second memory for the runtime (not in every engine).
- The whole memory from the start instead of growing it (commit charge).
- Runtime words in the program's memory, kept free by the lowering: the backend's own promise about memory would depend on it.
- `Worker` of Deno itself: it does not end one that sleeps, and the process then waits for ever. `node:worker_threads` does.
- Bun 1.4 standing still in `new WebAssembly.Memory` when several programs start and end at once: neither ending workers in
  another way, nor a smaller memory, nor waiting for programs that are ending avoids it, and no JavaScript runs meanwhile.
- A change of `std/ui.vow` for `std/work.vow`: every page would get another module.
