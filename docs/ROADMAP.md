# Roadmap: what is open

Only what Vow does not do yet. What it does is in [`LANGUAGE.md`](LANGUAGE.md) and the documents it
links. The order within a part is not a schedule.

## Trust

- **The second checker does not check ownership.** Memory safety rests on `crates/linear` and on
  lowering alone, so a mistake there is not caught by a second implementation.
- **The path from source to core terms is the kernel's alone.** Parsing, desugaring and elaboration are
  done once, so an error there makes both checkers check something else than what was written.
- **Lowering and the backends are tested, not proved.** They are tested against a reference interpreter
  with random programs; optimised code has no bounds checks, so a mistake can corrupt memory.
- **The laws of arrays, strings and vectors are axioms.** Tests evaluate them in a model; proving them
  from a definition of memory would take them out of the trusted base.
- **Some properties of the library are only tested.** That a key in a map is found, and that
  `sort.stable` keeps the order of equal elements, are not proved.

## Proving

- **`auto` does no induction and does not look into recursive functions.** Such facts need a lemma
  written by hand, which is where an agent loses the most turns.
- **A `match` does not rewrite facts already in scope.** It takes `match .. with h` and a lemma,
  which is more text than the fact is worth.
- **No equality or order for every type.** `derive` writes them for a type, and containers and sorting take them as arguments; no
  code can ask for "the" equality of a type parameter.

## The language

- **Stored pure functions.** `std/fun.vow` stores functions with effects. One that proofs may call would need a
  type for its environment in the logic, and has not been needed.
- **`http.serve` gives its handler no state.** A server whose requests share data writes its own
  accept loop.
- **`fn`s that call each other.** Procs do so in a group, `rec { .. }`. For `fn`s it needs one measure for all of them; one
  function with a parameter that says which one is meant does the same today.
- **Tail calls between procs** may grow the stack; only a proc's tail calls to itself are loops for certain.
- **Universe polymorphism, indexed families, traits, other integer types.** Each
  makes some programs longer or not expressible; none was needed by the programs so far.
- **`std/box.vow`** (an explicit heap cell) was planned and has not been written; recursive data types
  cover most of its uses.

## Safety

- **Arithmetic wraps.** An overflow that only makes a number wrong is accepted unless the program states
  a bound, so a program is exactly as safe from it as its specification.
- **A `proc` may loop for ever, deadlock or overflow the stack.** A `fn` cannot loop for ever; nothing
  says the same of a server's loop or of channels.

## Targets

- **Only x86-64 Linux natively.** Arm servers and other systems need WebAssembly and a host.
- **TLS has had no outside audit** ([`TLS.md`](TLS.md)). It is TLS 1.3 without resumption, client certificates or
  Ed25519, it does not ask whether a certificate was revoked, and it uses neither the AES nor the SHA instructions
  of the processor.
- **No threads and no sockets in WebAssembly.** `par let` runs in order there and `spawn` is refused.

## Speed

- **Measure the merged compiler.** The last run of the vector work did not contain the last work on the
  library, so `bench/RESULTS.md` has no run with both.
- **Maps lose to C**, because keys and values are kept apart from the index: a lookup is two dependent
  memory accesses.
- **Straight-line code is not vectorised**, and neither are float sums, searches that write, or divisions
  by unknown numbers; `nbody` is the benchmark that pays for the first.
- **The register allocator keeps a value in one place for a whole function**, which costs a few loads in
  map operations and string appends.
- **Threads allocate large blocks under one lock**, and `trees` gains less from four processors than C
  and Rust do.
- **`view` builds the whole page again.** A small change on a large page costs five to ten times what
  hand-written DOM code costs; a way to skip unchanged parts does not exist.
