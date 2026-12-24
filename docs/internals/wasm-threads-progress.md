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

## Next

- IR, checks, runtime, both emitters, `crates/backend/tests/par.rs` in Node.

## Ruled out

- A second memory for the runtime (not in every engine).
- The whole memory from the start instead of growing it (commit charge).
- Runtime words in the program's memory, kept free by the lowering: the backend's own promise about memory would depend on it.
