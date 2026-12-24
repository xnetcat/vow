# Threads

`par let a = f(x), b = g(y);` runs the calls at the same time and waits; it means the two `let`s in order (proc calls inside the arguments come first). A branch may not use an
earlier result, not even a proof through `auto`, and what one borrows no other consumes. `spawn f(owned, args);` starts a `proc` that returns `Unit` and does not wait. Threads talk
over channels (`std/chan.vow`) or use one value in turn (`std/shared.vow`); `std/par.vow` has folds, maps and sorting. Deadlock is possible: never use a cell inside a `shared.use`
of the same cell, and take several in one order. `vow test FILE --schedules 1000` tries many orders of the threads, or all, and shows a deadlock or a wrong result step by step.

**Many calls that wait, limits of time, stopping** (`std/task.vow`, [Threads](https://xnetcat.github.io/vow/docs/threads.md) 7): `task.all(T, n, limit, proc(i: i64) => ..)` returns when all have, with the results in
order, and may borrow; also `task.all_ok`, `race`, `first_ok`, `each`, `jobs`, `retry`. A `task.Stop` ends waits: `task.new_for(ns)`, passed as `ref s`, to `task.recv`, `task.sleep`,
`net.dial_until`, `http.fetch_until`; ask `task.stopped(s)` in long loops; free it with `task.drop`. `http.serve_until` with `task.on_signals(s)` ends cleanly at Ctrl-C.

In WebAssembly threads are workers. There `par let` alone runs in order unless built with `--threads`; `spawn` and channels need no flag. From JavaScript call
`await app.main()` and `await app.call("name", ..)`: an export that waits for a thread must not run on the page's own. A page needs two headers (`std/site.vow`
sends them); in it `spawn` the work and let `work.receive` (`std/work.vow`) bring the results to `update`: `chan.recv` or `chan.send` there is E3060.

```vow
import "std/shared.vow";

proc square(n: i64, sum: shared.Cell(i64), done: chan.Sender(i64)) {
  // The function gets the value and `n * n`, and returns the new value and a result. It could borrow, but consume nothing from outside.
  let before = shared.use(sum, n * n, proc(s, x) => shared.Did.did(s + x, s));
  shared.drop(sum, proc(s) => Unit.unit);
  chan.put(done, n);                  // `chan.put`: copyable values; else `chan.send`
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
