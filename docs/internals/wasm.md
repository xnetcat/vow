# The Wasm optimiser

`vow build --target wasm` optimises as `--target linux-x86_64` does. Nothing changes in how a
module is used: its imports, its exports and what they do are the same with and without
`--no-opt`, and so is every byte of output. Times on this page were measured on 26 December 2026 unless it says otherwise.

## Guide

- A module needs an engine with multi-value functions, saturating conversions and bulk
  memory: every browser since 2021, Node, Bun and Deno. It has no names, no tables and one
  memory.
- `--no-opt` gives the plain translation, a function for each of the program's. It is for
  finding out what the compiler does, not for use.
- Long loops in `main`, or in an `export` that is called once, are as fast as those in
  functions that are called often. There is no need to cut work into pieces for the engine.
- `--small` makes the smallest module. It has no vector loops, copies only what gets smaller by it, and leaves loops as they are
  written. The 17 programs of `bench/apps` took about twice the processor time with it (Node 22, ARM64): most between 1.0 and 2 times as much, those
  whose loops are vector loops otherwise up to 20 times.
- `--stoppable` makes a module that its host can end while it computes ("Programs that never end" below).
- A program that declares axioms of its own gets a test of each address in the module, as it
  does on Linux: with a false axiom an access can lie outside of what 32 bits can address. In
  all others the addresses are proved, and the engine still keeps every access inside the
  module's own memory.

## How it works

The middle end is the one of x86-64 (`crates/backend/src/middle.rs`): each function is a graph
of blocks in SSA form, and the passes are the same with other options (`mopt::Traits`). Wasm
has no high half of a product and no operands in memory, its engine picks registers and
instructions, and its graphs stay reducible. As a web page downloads the module, fewer
functions are copied into their callers; with the limits for x86-64 the modules of
`bench/apps` are half as large again, and no faster.

Four things are only done for Wasm, where all calls to a function are in the module:

- Functions lose parameters and results that nothing needs, that are the same constant in
  every call, or that only pass on an argument (`thin.rs`). An array that a function returns
  as it was given is one.
- Small functions are inlined into others with which they call each other in a circle, once.
- A loop of a function that runs about once can be left and entered again (`resume.rs`). V8
  and SpiderMonkey compile a function to fast code while it runs, but only use that for
  the next call, so a loop in `main` would stay slow to its end. Now the function saves what
  is live after a few turns, returns, and is called again by a function in front of it, which
  goes on in the middle of the loop. That is done less and less often. Inner loops have no
  such exits, and a loop with a counter looks only once in 1024 turns.

- Functions that are the same but for their names are one (`same.rs`).

Then `wasmopt.rs` writes each function:

1. `shape.rs` finds the `block`, `loop` and `if` around the code. Every loop is entered at one
   block, so no code is copied and no variable says where to go.
2. Instructions are picked for each block. The low half of an `i64` is computed with 32-bit
   instructions if no more of it is needed, which is so for every address.
3. `stack.rs` leaves values on the operand stack where the order of the instructions allows it.
   A load does not cross a store or a call, and nothing that is seen crosses anything else that
   is seen.
4. `locals.rs` gives the others locals. Two values share one if they are never live at the same
   time, and the two sides of a move share one where they can, so that the move is no code.

With tests of addresses `address.rs` looks for those that need none: one that follows from
an access before it, or that moves by a little in each turn of a loop, whose first address
is then tested in front of the loop.

A function with over a million instructions, more than 8192 locals or control flow nested more
than 1000 deep makes the whole module fall back on the plain emitter.

## Size

`node bench/wasm/six.mjs` builds six programs into one module: reading CSV, counting its fields, finding 16 words in a text, reading JSON
into records, SHA-256 and BLAKE3. It tests their answers against Node. The table has the bytes of the module, and of it after `gzip -9`.
The numbers of the others are the ones that Blood's repository gives for the same six, not measured here. Its BLAKE3 uses vector instructions; the one of
Vow does not.

| | for speed | gzip | for size | gzip |
|---|---:|---:|---:|---:|
| Vow (`--small` for size) | 74,543 | 22,906 | 29,874 | 13,564 |
| Blood | 228,558 | 70,195 | 154,361 | 56,040 |
| Rust | 255,238 | 95,585 | 200,803 | 74,777 |

## Programs that never end

A page is drawn by the thread that runs its program, and nothing can stop WebAssembly from outside. In a worker it could be ended, but
an event handler has to say at once whether the browser shall go on with an event, and an `extern proc` may use the page. So the module counts
what it does, and calls the import `vow.tick` now and then, which may throw (`wasmopt/turns.rs`). Every page has this, every module with threads, and
one built with `--stoppable`.

A loop counts once in up to 1024 turns, by a few bits of its own counter if it has one. A function counts its
calls if it can call itself, or if a call takes long. In the 17 programs of `bench/apps` this
costs 9 % more processor time (Node 22, ARM64): nothing in the ones with numbers, 15 to 30 % in `json`, `sieve`, `trees` and `sorting`, whose loops and recursion
are short. The modules of 19 programs are 4 % larger after `gzip`. The longest time between two calls of `vow.tick` that the tests found was 25 ms, in three
loops of 1000 turns in each other.

## Another value type

The module documentation of `wasmopt.rs` lists what a new one, such as `v128`, needs: a member of
`Vt`, a class of values in the graph, and its instructions. Locals, calls, results and the saved
variables of loops then work for it.

## Components

A component is the module with a description around it (`crates/cli/src/component.rs`). `--target component` lifts the exports of a program, `--target wasi2`
its `main` as `wasi:cli/run`.

- `crates/cli/src/wasi.wit` has the interfaces of WASI 0.2.0 as they were released, without the comments. `wit.rs` reads the file and writes the types of
  what is imported. A test compares each function of the lowering with it: the numbers of the canonical ABI, in their order.
- `crates/lower/src/wasi.rs` replaces the operations of the system by functions that call the host, and `wasi/two.rs` has what is different with 0.2. It
  first looks for what the program can reach. Only that has code, and what has no code is not imported.
- A handle is a number of a table, whose entry is the address of a block that holds the resource and what came out of it. A program can put any number into the entries of
  `net.watch_once`, so a number is looked up: it has to be inside of the table and its entry in use. The handle that was closed last is the next one that is given, as on Linux.
  Children are dropped before their parents.
- A connection that is closed or whose writing is finished while its other side does not read yet goes into a list. Every wait looks at the list and sends the end when the
  rest has left. So `shutdown` neither waits nor loses anything. The end of a program and of each export of a component waits for the list, for at most 10 seconds,
  and `process.end` puts the connections that are still open into it.
- Each write to a file that was opened to append has a new `append-via-stream`: the stream of wasmtime keeps the place where the file ended when it was made. It ends with
  `blocking-flush`, always: a stream that is dropped before forgets what was not written, and its error.
- While the list has a connection, the standard output is flushed with `flush` and `poll` instead of `blocking-flush`, so that the end of the connection is sent meanwhile.
- A write with a deadline does not call `flush`, and neither does a read after it. `flush` of jco 1.44.0 blocks until the other side has taken everything, so the deadline would not
  hold, and two sides that both read last would wait for each other. Neither wasmtime 52 nor jco keeps bytes back until a `flush`.
- A host may say that a connection can be read when it cannot (wasmtime 52 does for a new one). So `poll` reads a piece before it believes it, and keeps the piece for the next read.
- `cabi_realloc` is `rt.realloc` of the program. The lists that a host puts there are given back when they were read.
- `wasm-component-ld` of the Rust toolchain makes the same bytes from the module and the `.wit` file. The tests compare them.

### WASI 0.3

This is a design. Nothing of it is written.

WASI 0.3 has no `wasi:io`. A function that waits has the type `async func`, and bytes come and go as `stream<u8>` with a `future` for the error:
`wasi:cli/run` is `run: async func() -> result`, and `wasi:cli/stdin` has `read-via-stream: func() -> tuple<stream<u8>, future<result<_, error-code>>>`. A
function without `async` in its type must not wait: it traps.

| Vow | with 0.3 |
|---|---|
| `main` | `run`, lifted without `callback`: it keeps its stack while it waits |
| an `export proc` that can wait | `async func` in the `.wit` file. `vow effects` knows which can: those that wait, or use streams, files or the network |
| an operation that waits | the import lowered with `async`, then `waitable-set.wait` on its subtask, or `waitable-set.poll` with a deadline |
| a deadline | the subtask of `monotonic-clock.wait-until` in the same set, and `subtask.cancel` for what is late |
| a handle of a connection | the two ends of its streams, and a buffer for what arrived behind a deadline |
| `spawn`, `task.threads` | a cooperative thread: `thread.new-indirect`, which hosts have from 0.3.3 on |
| a channel, a lock | `thread.suspend` and `thread.resume-later` instead of `memory.atomic.wait32`. No memory is shared |

What the code generator and the encoder need:

1. A table of functions with an element section, and a function type for its entries. Modules have no tables today. `crates/validate` has nothing for modules, so this rests on tests.
2. A stack for each thread. Values that do not fit into locals are on the heap already, so the only state for each thread is the word `rt.own`, for which
   there is `context.get` and `context.set`.
3. In the encoder: the types `stream`, `future` and `async func`, the options `async` and `callback` of `canon lower` and `canon lift`, and the built-in functions
   for tasks, subtasks, waitable sets, streams and threads. `wit.rs` needs `async`, `stream<..>` and `future<..>`.
4. In the lowering: a third form beside `Wasi` and `Two`. `two.await` and `two.poll` are the only places in which 0.2 waits, and they become `waitable-set.wait`. Files change most,
   because reading at a place is a stream.
5. The reads of a stream write into memory while the program goes on. A buffer that a read has must not be freed or moved until the read is over or cancelled,
   so reads go into a block of the handle and never into a `Bytes` of the program.

Order: `main` with streams and files, sockets, `async` exports, threads. The first three are of use without threads. With threads, `http.serve` runs as it is, on one
processor. An engine has to have 0.3 in the pinned version of CI first; jco 1.44.0 and wasmtime 52 have to be tried for that.

## Tests

`cargo test -p vow-backend` compares modules with the interpreter; with `VOW_ENGINE=bun` or
`VOW_ENGINE=deno` they run there instead of in Node. `tests/graphs.rs` is about this part: random
control flow in loops, in every engine that is installed. Debug builds of the compiler also
check each function they make: the graph after each pass, and on every path through the code
that a local holds the value that is read from it.

```sh
VOW_SEEDS=0..10000 cargo test --release -p vow-backend --test graphs chosen -- --ignored
bench/run.py --langs vow-wasm,c-wasm,node,bun,deno
```

