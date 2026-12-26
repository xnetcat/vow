# Threads

- **`par let a = f(x), b = g(y);`** runs the calls at the same time and waits for all. It means the two `let`s in order. A branch may not use an earlier result.
- **`spawn f(owned, args);`** starts a `proc` that returns `Unit`. Threads talk over channels (`std/chan.vow`) or use one value in turn (`std/shared.vow`).
- **`std/par.vow`** has folds, maps and sorting over many threads.
- **`std/task.vow`** has many calls that wait: `task.all(n, limit, proc(i) => ..)` gives the results in order, and there are `task.race`, `task.retry` and `task.each`. A `task.Stop`
  ends waits: `task.new_for(ns)`, lent to `task.sleep`, `task.recv`, `net.dial_until`, `http.fetch_until`, and freed with `task.drop`.

Deadlock is possible: never use a cell inside of a `shared.use` of the same cell, and take several in one order. `std/order.vow` has pools, pipelines, servers and locks that cannot (`order.pool`, `order.serve`, `order.run`). `vow test FILE --schedules 1000` tries many orders of the threads.

```vow
import "std/shared.vow";
import "std/chan.vow";

proc square(n: i64, sum: shared.Cell(i64), done: chan.Sender(i64)) {
  // The proc gets the value and `n * n`, and returns the new value and a result.
  let before = shared.use(sum, n * n, proc(s, x) => shared.Did.did(s + x, s));
  shared.drop(sum, proc(s) => Unit.unit);
  chan.put(done, n);                  // `chan.put`: values that are copied; else `chan.send`
  chan.close(done)
}

proc main() {
  let sum = shared.new(0);
  let ends(done, all) = chan.new(i64, 4);
  spawn square(3, shared.clone(sum), chan.clone_sender(done));
  spawn square(4, shared.clone(sum), done);
  let n = loop (n: i64 = 0) -> i64 { match chan.recv(all) { got(x) => continue(n + x), closed => break(n) } };
  chan.drop(all);                     // `closed`: every sender is closed
  print_line(shared.read(sum, n, proc(ref s, n) => s * 10 + n));
  shared.drop(sum, proc(s) => Unit.unit);
}
// prints: 257
```

In WebAssembly threads are workers. A page needs two headers, which `std/site.vow` sends. Its own thread may not wait: `chan.recv` in `update` is E3060, and `work.receive` of
`std/work.vow` brings the results instead. `par let` runs in order there unless the program is built with `--threads`. More in [Threads and channels](https://xnetcat.github.io/vow/docs/threads.md).
