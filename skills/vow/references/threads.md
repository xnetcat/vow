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
  // `closed`: every sender is closed.
  let n = loop (n: i64 = 0) -> i64 { match chan.recv(all) { got(x) => continue(n + x), closed => break(n) } };
  chan.drop(all);
  print_line(shared.read(sum, n, proc(ref s, n) => s * 10 + n));
  shared.drop(sum, proc(s) => Unit.unit);
}
// prints: 257
```
