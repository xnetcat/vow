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

