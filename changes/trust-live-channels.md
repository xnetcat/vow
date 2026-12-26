### The library

- Threads that cannot wait for each other in a circle, without a level: `order.pool` (one thread gives jobs, workers do them, one thread reads the
  results), `order.pipe` (a pipeline) and `order.serve` with `order.call` (a server that answers questions and is told to stop), in `std/order.vow`.
- Channels with levels for other shapes: `order.open`, `order.send`, `order.recv`, `order.ask`, `order.next` and more. A thread may wait only above what it owes for
  the ends that it holds, and anything else does not compile. They cost what `std/chan.vow` does.

### The language and its checkers

- When a level is too low, `E2035` says which end of a channel waits for what, what other threads may wait for meanwhile, and what to change. When ends are given
  back in the wrong order or not at all, `E2002` says which.
- `E2709` is for everything in `std/order.vow` that docs/THREADS.md does not name.
- `E2708`, `E2709` and `E2710` are about these ends and procs, too, and `vow check --waits` lists nothing for a program that waits only in them.
