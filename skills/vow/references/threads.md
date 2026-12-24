# Threads

`par let a = f(x), b = g(y);` runs the calls at the same time and waits; it means the two `let`s in order (proc calls inside the
arguments come first). A branch may not use an earlier result, not even a proof through `auto`, and what one borrows no other
consumes. `spawn f(owned, args);` starts a `proc` that returns `Unit` and does not wait. Threads talk over channels (`std/chan.vow`)
or use one value in turn (`std/shared.vow`); `std/par.vow` has parallel folds, maps and sorting. Deadlock is possible: never use
a cell inside a `shared.use` of the same cell, and take several in one order.

All of it works in WebAssembly, too: threads are workers. There `par let` alone runs in order unless the program is built with
`--threads`; `spawn` and channels need no flag. From JavaScript call `await app.main()` and `await app.call("name", ..)`: an
export that waits for a thread must not run on the page's own. A page must be served with two headers (`std/site.vow` sends them).
In a page, `spawn` the work and let `work.receive` (`std/work.vow`) bring its results to `update`;
`chan.recv` or `chan.send` in `update` itself is E3060.

```vow
import "std/shared.vow";

proc square(n: i64, sum: shared.Cell(i64), done: chan.Sender(i64)) -> Unit {
  // The function gets the value and `n * n`, and returns the new value and a result. It could borrow, but consume nothing from outside.
  let before = shared.use(i64, i64, i64, sum, n * n, proc(s: i64, x: i64) => shared.Did.did(i64, i64, s + x, s));
  shared.drop(i64, sum, proc(s: i64) => Unit.unit);
  chan.put(i64, done, n);                  // `chan.put`: copyable values; else `chan.send`
  chan.close(i64, done)
}

proc main() -> i64 {
  let sum = shared.new(i64, 0);
  let ends(done, all) = chan.new(i64, 4);
  spawn square(3, shared.clone(i64, sum), chan.clone_sender(i64, done));
  spawn square(4, shared.clone(i64, sum), done);
  // `closed`: every sender is closed.
  let n = loop (n: i64 = 0) -> i64 { match chan.recv(i64, all) { got(x) => continue(n + x), closed => break(n) } };
  chan.drop(i64, all);
  io.print_i64(shared.read(i64, i64, i64, sum, n, proc(ref s: i64, n: i64) => s * 10 + n));
  shared.drop(i64, sum, proc(s: i64) => Unit.unit);
  0
}
// prints: 257
```
