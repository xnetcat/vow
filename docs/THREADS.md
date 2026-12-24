# Threads

Each section gives the rule, why it is sound, and what checks it. The rules of ownership that
they build on are in [`LANGUAGE.md`](LANGUAGE.md) section 7; how the threads of a program share the
runtime, with the table of memory orders, is in [`internals/threads.md`](internals/threads.md).

A program of this language cannot have a data race. That is not a new check: a value that can
change or be freed has one owner, a borrowed one is only read, and the two forms below keep it
so when more than one thread runs.

## 1. `par let`

**Rule.** `par let` runs calls at the same time and waits for all of them:

```text
stmt   ::= ... | "par" "let" branch ("," branch)+ ";"
branch ::= IDENT (":" expr)? "=" expr
```

Every *branch* is a call. `par` is not a reserved word: it has this meaning only in front of `let`.

```vow
proc sum(lo: i64, hi: i64) -> i64 {
  if hi - lo <= 1000 {
    loop (i: i64 = lo, s: i64 = 0) -> i64 {
      if i < hi { continue(i + 1, s + i) } else { break(s) }
    }
  } else {
    let mid = lo + i64.div(hi - lo, 2, auto);
    par let a = sum(lo, mid), b = sum(mid, hi);
    a + b
  }
}

// prints: 499999500000
proc main() -> i64 {
  io.print_i64(sum(0, 1000000));
  0
}
```

1. **Meaning.** `par let x = f(a), y = g(b); e` means what `let x = f(a); let y = g(b); e` means
   when `a` and `b` call no proc; if they do, those calls come first, all of them (rule 3).
   A compiler may produce the code of the second for the first. This one does for ARM64, and for WebAssembly
   unless the program has threads anyway or is built with `--threads` (section 5).
2. **A branch is a call that can run on its own** (`E2530`): of a `fn` or `proc` declared with a body, or
   of a variable of function type, with all arguments. It is not a constructor, a `builtin` or an
   `extern proc`: write a `fn` that calls it.
3. **All arguments of all branches are evaluated first**, from left to right, before any
   branch starts. A proc call in an argument is hoisted to before the whole statement (LANGUAGE.md 6.5).
4. **A branch knows nothing of the results of earlier branches.** It does not mention one, neither in
   its call nor in its type (`E2531`), and `auto` does not see them either: a branch is checked with what
   was known before the statement. A proc need not return, so a proof that another branch returns may
   never exist. The rule does not ask whether the other branch is a `fn`, which always returns: write a
   lemma that two branches need as a `ghost let` before the statement. After the statement every
   result is there.
5. **What one branch borrows no other branch consumes** (`E2532`). A branch borrows the roots
   (LANGUAGE.md 7.3) of what is passed for the `ref` parameters of its call, from the start
   of the statement to its end. A place inside another argument is only read while the arguments
   are evaluated: after `par let a = f(Array.get(i64, n, v, 0, auto, auto)), b = g(v);` nothing is wrong. Two
   branches may borrow the same variable, and a variable that two branches consume is `E2502`, as it
   is for the `let`s.
6. A `par let` may stand wherever a `let` that exists at run time may, in a `proc` and in a `fn`; the
   branches in a `fn` are calls of `fn`s (`E1010`). In ghost code it is a way to write the `let`s.

```vow-error
// expect: E2531
proc one() -> i64 { 1 }
proc twice(n: i64) -> i64 { n + n }
proc main() -> i64 {
  par let a = one(), b = twice(a);
  b - 2
}
```

```vow-error
// expect: E2035
proc below_ten(n: i64) -> Eq(Bool, n < 10, true) { if n < 10 with h { h } else { below_ten(n) } }
proc digit(n: i64, ghost h: Eq(Bool, n < 10, true)) -> i64 { n }
proc main() -> i64 {
  let n = 40;
  par let h = below_ten(n), d = digit(n);
  d
}
```

```vow-error
// expect: E2532
proc count(ref s: Str) -> i64 { Str.len(s) }
proc done(s: Str) -> Unit { Str.drop(s) }
proc main() -> i64 {
  let s = "text";
  par let n = count(s), u = done(s);
  n - 4
}
```

**What is not specified** is one thing: the order of the *effects* of different branches. Two
branches that print may print in any order, with their lines mixed; what one print writes stays in one piece.
The effects of one branch keep their order, all of them come after what was before the
statement and before what follows it. A branch that ends the program (memory runs out) or that
never ends may do so before, during or after the effects of another.

**Results are determined.** The value of a call of a `fn` is given by its arguments: what other
threads do cannot change it, because there is nothing in it that they can reach. The same holds for a
`proc` as far as it does not ask the outside world (a file, the clock, a channel). So a program
whose branches have no effect prints the same in every run, with any number of processors, and
the same as when its branches run one after the other.

**In core terms** the statement is the nested `let`s, each but the last marked `with next`. The
mark has no meaning for reduction or equality: two terms that differ in marks are equal. For typing
it takes something away and adds nothing: the type and the value of a branch are checked in the
context before the statement, without the variables of the branches before it (rule 4). So a derivation
for the term with marks is one for the term without them, and no axiom and no rule about parallel
evaluation is added to the logic.

**Why it is sound.** That the meaning is the same has to be shown for the compiled program. Take two
branches `f(a)` and `g(b)` whose arguments are values.

- *What `g(b)` relies on* is true when it starts. One after the other, `g(b)` runs only if `f(a)` returned,
  and could rely on what that says. At the same time it may be running although `f(a)` never returns, so by
  rule 4 it is a well-typed call in the context before the statement, all of whose variables have
  values.

- *Memory a branch can change or free* is reached from a linear value it owns: every block has one
  owner, and in place updates and `free` consume it (LANGUAGE.md 7). The linear values that `f(a)` owns are
  those among `a`, what it makes, and what those contain. Each was consumed when the arguments were
  evaluated, so by the rules of LANGUAGE.md 7.2 the same value is not an argument of `g(b)`, and rule 5 says
  that `g(b)` does not borrow it or a part of it. Results of earlier branches could only be reached through
  their variables, and by rule 4 there are none.
- *Memory both can reach* is reached through borrowed values. A borrowed value is only read:
  no builtin changes a value it borrows, except the counters inside a channel, which are read and
  written under a lock (section 3). The variable that owns it lives in the frame of the caller, or
  of a caller of that, and it is not consumed before the statement ends: not by a branch, by
  rule 5, and not by the caller, which waits.
- *The runtime library* has state of its own: the free lists of the allocator, the counters and
  the output that is held back. [`internals/threads.md`](internals/threads.md) says how threads share it.

So no memory is written by one branch and read or written by the other, their steps commute, and
the effect on memory of any interleaving is that of one after the other. The waiting at the end
makes everything a branch wrote visible to the caller.

**What checks it.** Rule 4 is part of the rule for `let` in the kernel (`let_beside` in
`crates/kernel/src/check.rs`) and in the second checker (`let_after` in `crates/recheck/src/check.rs`); each
takes the variables out of its context. Rules 2 and 5 are checked by the ownership checker (`crates/linear`),
which sees the elaborated term. The second checker checks rule 2 again, on its own (`E2538`). It does not check rule 5, as it does not check the other rules of ownership (LANGUAGE.md 7.2): that `E2532` is
right rests on the ownership checker alone, and `crates/linear/tests/random.rs` compares it with a
reference that enumerates paths. The parser gives `par let` its meaning, so rule 3 is a
matter of lowering: it binds every argument to a variable before the branches.

## 2. `spawn`

**Rule.** `spawn f(a, b);` evaluates the arguments, starts a thread that calls `f` with them, and goes
on without waiting. `spawn` has this meaning only in front of a name at the start of a statement.

1. `f` is a `proc` declared with a body, or a variable of a proc type (`E2530`); its result is `Unit`.
2. It owns its arguments: a parameter that is `ref` is an error (`E2533`), because
   nothing says how long the thread will need what it borrows.
3. The thread runs until its call returns or until the program ends, whichever comes first. The program
   ends when `main` returns, whatever its threads are doing; nothing waits for them. There is no
   handle for a thread and no way to stop one: use a channel to wait for it or to tell it something.
4. `vow build` rejects a program that can reach a `spawn` (`E3050`) for a target without threads, which ARM64 is for
   now: running the call to its end first would be another program. In WebAssembly a thread is a worker, and the module
   needs a host that starts it (section 5).

```vow-error
// expect: E2533
proc show(ref s: Str) -> Unit { io.print_str(s) }
proc main() -> i64 {
  let s = "text";
  spawn show(s);
  Str.drop(s);
  0
}
```

**Why it is sound.** The statement is `let _: Unit = f(a, b);` with a mark, so the kernel and the
ownership checker treat the arguments as consumed by a call. No name for any part of them is left with the
caller, and none is borrowed, so from here on the thread and the rest of the program can reach the
same block only through a channel. The call is a proc call: what it does is not visible to the
logic.

**A thread is a thread of the operating system.** It may wait (for a connection, a file, a
channel) without holding up others. It costs some tens of microseconds to start and at least 8 KiB of memory; for
pieces of a computation use `par let`, which starts no thread for them. When the system refuses
to start one, the program ends like one that runs out of memory (status 134), with a message.

## 3. Channels: `std/chan.vow`

A channel carries values from one thread to another, linear ones too. It is the only way for a
thread that was spawned to reach the rest of the program; the cells of section 4 are channels.

| Name | |
|---|---|
| `chan.Sender(T)`, `chan.Receiver(T)` | the two kinds of ends, both linear, for any `T: Own` |
| `chan.new(T, room, some) -> chan.Ends(T)` | a channel that holds up to `room` values; `some` proves `0 < room` |
| `chan.send(T, ref s, value) -> chan.Sent(T)` | waits while the channel is full; `sent`, or `refused(value)` when every receiver is gone |
| `chan.recv(T, ref r) -> chan.Got(T)` | waits while it is empty; `got(value)`, or `closed` when every sender is gone and nothing is left |
| `chan.clone_sender(T, ref s)`, `chan.clone_receiver(T, ref r)` | one more end of the same channel |
| `chan.close(T, s)` | gives a sender back |
| `chan.stop(T, r) -> chan.Stopped(T)` | gives a receiver back: `stopped`, or `left(value, r)`, a value nobody received and the receiver, to be stopped again |
| `chan.finish(T, r, free)` | stops a receiver, with `free` for each value that is left |
| `chan.put(T, ref s, value) -> Bool`, `chan.drop(T, r)` | the same as `chan.send` and `chan.finish` for values that may be dropped |

```vow
import "std/chan.vow";

proc free(s: Str) -> Unit { Str.drop(s) }

proc produce(s: chan.Sender(Str), from: i64, to: i64) -> Unit {
  loop (i: i64 = from) -> Unit {
    if i < to {
      match chan.send(Str, s, Str.from_i64(i)) { sent => continue(i + 1), refused(v) => { Str.drop(v); break(Unit.unit) } }
    } else { break(Unit.unit) }
  };
  chan.close(Str, s)
}

// prints: 340
proc main() -> i64 {
  match chan.new(Str, 8, auto) {
    ends(s, r) => {
      spawn produce(chan.clone_sender(Str, s), 0, 50);
      spawn produce(s, 50, 150);
      let n = loop (n: i64 = 0) -> i64 {
        match chan.recv(Str, r) {
          closed => break(n),
          got(x) => { let k = Str.len(x); Str.drop(x); continue(n + k) },
        }
      };
      chan.finish(Str, r, free);
      io.print_i64(n);
      0
    }
  }
}
```

1. **Order.** What one thread sends into a channel comes out in the order in which it was sent. Between
   values of different senders the order is not specified, nor is it which receiver gets a
   value. Every value is received once, or comes back from `chan.send` or `chan.stop` once.
2. **The end.** Each end is linear, so it is given back exactly once, and no program that checks
   forgets one: the other side always learns that nobody is left, even when a thread returns early. The one exception is an
   end that is itself a value in a channel (rule 6).
   After `refused` every later `send` is refused, and after `closed` every later `recv` says `closed`.
3. **Sharing.** `send` and `recv` borrow their end. Two branches of a `par let` may use the same one at the
   same time; a thread that is spawned gets one of its own.
4. **Values do not stay behind.** `chan.stop` returns `stopped` only for a receiver that is not the last one or when
   the channel is empty. From the first `stop` of the last receiver on, sends are refused, so the
   number of values left only falls. The type of `chan.stop` makes the caller say what happens to each. When the
   program ends while threads still run, what they and their channels hold goes with it.
5. `vow build` rejects a program that can reach a channel (`E3050`) for a target without threads, because an end of it is
   of no use without a second thread that could be waited for.
6. The thread that draws a page must not wait. So `vow build --target web` rejects a program whose page functions can reach
   `chan.send` or `chan.recv` otherwise than through a `spawn` (`E3060`); `std/work.vow` brings what a
   channel gives to the page as messages ([`WEB.md`](WEB.md), "Work in the background").

6. **A message may carry an end of a channel for its own type**: `type Msg : Own { ask(n: i64, reply: chan.Sender(Msg)), answer(n: i64) }`.
   LANGUAGE.md 5.7 gives the reason, which is the same for stored functions. What is left in a channel when its last
   receiver is given back comes out of `chan.stop`. But a receiver that is sent into its own channel is received by nobody:
   when no other receiver is left, the channel and all that is in it stay until the program ends, and its senders wait or are never told.
   Send senders, not receivers, and answer through a channel other than the one the question came from.

**Why it is sound.** A channel is state that several threads change, through ends that are borrowed. That makes it the
one exception to "a borrowed value is only read", so it needs a reason of its own.

- *For the logic* the operations are procs. A proc call is no term: nothing is ever proved about what
  `chan.recv` returns except what its type says, and two calls are not equal. The
  types have no other operation, neither a comparison nor a length, so no `fn` can see that a channel has changed.
  The nine declarations with `builtin` are types and procs, and `vow check` counts no axiom for them.
- *For ownership* `send` consumes the value and `recv` gives one out. Between the two the channel owns
  it: a value that is in the ring is in no variable. The ring is changed under a lock, so of two
  receivers one gets it.
- *For memory* the lock orders what the sender did before it unlocked before what the receiver does after it
  locks. So a receiver sees the value complete, with all blocks behind it, whichever thread wrote them.

**What is not prevented is waiting for ever.** A program can deadlock: two threads that each wait for the
other to send, a thread that receives from a channel whose only sender it holds itself, a branch of a `par let`
that waits for a value that another branch of the same `par let` is to send (the branches may run in order, so the
second may not have started). Nothing in the language or the library detects it when a program is checked. A program in which all
threads wait stops there; the interpreter in the compiler's tests reports it. The safe
shapes are a pipeline (every channel points the same way, and no thread waits for one before it) and a
request that carries the sender for its answer.

## 4. The library

### `std/par.vow`

Every function takes a `grain`: a range with at most that many indexes is one piece and is worked on by one
thread. The pieces depend on the range and the grain alone, so the result does not depend on the machine.

| Name | |
|---|---|
| `par.blocks(C, T, ref c, lo, hi, grain, run, join) -> T` | `run(c, a, b)` for each piece, put together with `join`; everything else here is made of it, or could be |
| `par.fold(C, T, ref c, lo, hi, grain, start, at, join) -> T` | `join` over `at(c, i)` for `i` in `lo..hi`, from `start` |
| `par.fold_vec(A, T, ref v, grain, start, at, join) -> T` | the same over `at(i, v[i])` |
| `par.each(C, ref c, lo, hi, grain, run)` | `run(c, i)` for its effects |
| `par.tabulate(B, n, grain, f, some) -> vec.Sized(B, n)` | the vector of `f(0) .. f(n - 1)`; `f` gets the proofs that its index is in range |
| `par.map(A, B, ref v, grain, f) -> vec.Sized(B, vec.len(A, v))` | the vector of `f(i, v[i])` |
| `par.sort(T, v, grain, le) -> vec.Sized(T, vec.len(T, v))` | the elements in order |

```vow
import "std/par.vow";

proc main() -> i64 {
  let n = 100000;
  match par.tabulate(i64, n, 1000, fn(i: i64, ghost l: Eq(Bool, 0 <= i, true), ghost h: Eq(Bool, i < n, true)) => i * i, auto) {
    sized(squares, len) => {
      let sum = par.fold_vec(i64, i64, squares, 1000, 0, fn(i: i64, ref x: i64) => x, fn(a: i64, b: i64) => a + b);
      io.print_i64(sum);
      vec.drop(i64, squares);
      0
    }
  }
}
// prints: 333328333350000
```

- **The law of `join`.** `par.blocks` and the folds give the result that one loop over the range would
  give when `join` is associative, and, for the folds, when `join(start, x)` is `x`. No proof of it
  is asked for, because a function that breaks it does no harm to anything but the result: it is then the one
  that belongs to the grain. (The sum of `f64` is such a case: it is rounded in another order,
  and is the same in every run with the same grain.) `join` need not be commutative: the lower
  piece always comes first.
- **What the pieces share** is `c`, or the vector, borrowed. A function that is passed as an argument cannot
  hold a borrowed or linear value, so what it needs comes in as this argument.
- **The grain.** A piece should take some microseconds. A `par let` whose second branch nobody took costs
  about 10 ns more than the two calls; handing it to another thread costs several cache misses on both sides, and
  a system call when that thread was asleep. `grain` below 1
  is treated as 1.
- **`par.sort`** sorts pieces with `sort.vec` of `std/sort.vow` and merges them, with memory for as many
  elements again. It proves the length of the result and nothing more: use `sort.sorted` when the
  order is needed in a proof. Elements that may stand in either order may change places. On one processor it is
  slower than `sort.vec`, by the merging, so choose a large grain, such as the length divided by the
  number of processors.

### `std/shared.vow`

A `shared.Cell(S)` is a handle to one value of any type `S: Own` that several threads use in turn.

| Name | |
|---|---|
| `shared.new(S, s) -> shared.Cell(S)` | a cell with the value `s` |
| `shared.clone(S, ref c) -> shared.Cell(S)` | one more handle to the same value, for another thread |
| `shared.use(S, A, R, ref c, a, f) -> R` | `f(s, a)` with the value itself; it returns `shared.Did.did(S, R, s, r)`: the value for the cell and the result |
| `shared.read(S, A, R, ref c, a, f) -> R` | `f(s, a)` with the value borrowed |
| `shared.drop(S, c, free)` | gives a handle back; the last one gives the value to `free` |

```vow
import "std/shared.vow";
import "std/vec.vow";

type Log : Own { log(lines: vec.Vec(Str), bytes: i64) } derive (free)

proc write(c: shared.Cell(Log), name: Str, done: chan.Sender(Unit)) -> Unit {
  let bytes = shared.use(Log, Str, i64, c, name, proc(l: Log, line: Str) => {
    let log(lines, bytes) = l;
    let bytes = bytes + Str.len(line);
    shared.Did.did(Log, i64, Log.log(vec.push(Str, lines, line), bytes), bytes)
  });
  shared.drop(Log, c, Log.free);
  chan.close(Unit, done)
}

proc main() -> i64 {
  let c = shared.new(Log, Log.log(vec.new(Str), 0));
  let ends(done, all) = chan.new(Unit, 1);
  spawn write(shared.clone(Log, c), "one", chan.clone_sender(Unit, done));
  spawn write(shared.clone(Log, c), "three", done);
  match chan.recv(Unit, all) { closed => Unit.unit, got(u) => u }      // when both are done
  chan.drop(Unit, all);
  io.print_i64(shared.read(Log, i64, i64, c, 100, proc(ref l: Log, k: i64) => vec.len(Str, l.lines) * k + l.bytes));
  shared.drop(Log, c, Log.free);
  0
}
// prints: 208
```

- **What it is.** A channel with room for one value, written in this language: `use` takes the value out, and who comes
  meanwhile finds the channel empty and waits. So all that `f` does happens at once for everybody else. The value
  cannot stay out: `f` has to return one.
- **What `f` can reach** is the value and `a`. It is a function that is passed as an argument, so it captures only what may be copied. What
  else it needs, a request or a line of text, is `a`; several things are one value of a data type.
- **Deadlock.** While `f` runs, the cell is empty. *A use of a cell inside of a use of the same cell waits for itself, for ever.* The
  types make that hard to write by accident, because a cell cannot be captured: it takes a handle for the cell in `a` or in the value.
  Do not put one there. With two cells, one use inside of the other, every thread must take them in the same order.
- **Where it works**: where channels do. A page's own thread must not wait, so it may not use a cell (`E3060`); a thread
  that it spawned may.
- **Keep it short.** Everybody else waits as long as `f` takes. Read from the network before, write to it after.
- **`read` waits, too**: two readers do not read at the same time. For a value that seldom changes, give each thread a copy.
- A cell whose value has a handle to the same cell is never freed, as a receiver in its own channel is not (section 3, rule 6).
- A `use` costs what a send and a receive do: about 20 ns when nobody else wants the cell, some hundred when several threads do, and a
  system call when a thread that sleeps has to be woken.

### Servers: `http.serve`

`http.serve(l, threads, limits, answer)` takes connections from the listener `l` on `threads` threads and answers the
requests of each with `answer`, which returns `http.Step.go(c)` or, to end the server, `http.Step.stop(c)`.
`http.serve_with` gives each thread something of its own as well:

```vow
import "std/http.vow";
import "std/shared.vow";

// What each thread has: a handle to the number of requests.
fn Count() -> Own { shared.Cell(i64) }

proc answer(count: Count(), w: http.Waiting, q: http.Request) -> http.Turn(Count()) {
  http.drop_request(q);
  let n = shared.use(i64, Unit, i64, count, Unit.unit, proc(n: i64, u: Unit) => shared.Did.did(i64, i64, n + 1, n + 1));
  http.Turn.go(Count(), count, http.respond(w, http.text(200, std.push_i64("request ", n))))
}

proc leave(count: Count()) -> Unit { shared.drop(i64, count, proc(n: i64) => Unit.unit) }

proc run(l: net.Listener) -> i64 {
  let count = shared.new(i64, 0);
  let r = http.serve_with(Count(), Count(), l, 16, http.limits(), count,
    proc(ref c: Count()) => shared.clone(i64, c), answer, leave);
  leave(count);
  match r { ok => 0, error(code) => code }
}
```

- **`http.serve_with(C, S, l, threads, limits, c, make, answer, free)`** calls `make(c)` once for each thread, in the calling thread and
  before the new one starts. `answer(s, w, q)` gets what the thread has and gives it back in `http.Turn.go(S, s, c)` or
  `http.Turn.stop(S, s, c)`, as it was or changed. At the end `free(s)` is called in each thread, before `http.serve_with` returns,
  so that what the caller still holds is then the last handle.
- **What a thread can have.** A handle to a cell, for what all requests share. A connection to a database, made from its address
  in `c`; when making one can fail, `S` is an `option.Owned` of it, and `answer` tries again. A cache of its own, which nobody has to wait for. Several of
  these are one data type.
- **`http.serve`** is the same for a server that keeps nothing. `http.serve_secure` and `http.serve_secure_with` are both with TLS.
- **A client that is slow holds one thread**, for as long as `limits` lets it, and nobody else waits for it while
  another thread is free. So `threads` is the number of clients that are served at once: choose it
  for them, not for the processors. When all threads are busy, connections wait in the queue
  of the system, and the memory of the server stays within what `threads` requests need.
- **After `stop`** no connection is accepted; those that are open are served until their client is done
  or a limit is reached, and then `http.serve` returns.

## 5. WebAssembly

A program with `spawn` or channels builds with `--target wasm` and `--target web` as it is, and does the same as natively. Each
thread is an instance of the module in a worker, and all share one memory. `web/vow.js` starts the workers, in browsers, Node, Bun and Deno:

```text
import { loadVow } from "./vow.js";
const app = await loadVow(fetch("workers.wasm"), { output: (stream, bytes) => {} });
const status = await app.main();
```

[`WEB.md`](WEB.md), "Threads", has the rest: calling exports that wait, what a page needs, and how to end a program.

- **`par let` alone makes no threads.** A module with threads costs something outside of it: a memory that is shared, workers that take
  up to some tenths of a second to start, and two headers from the web server, without which a browser refuses to load it. A program
  that only has `par let` gives the same results in order, so it gets the module that needs none of this, unless
  it is built with `--threads`. A program that reaches a `spawn` or a channel has paid for that already: then its `par let`s run in threads,
  too, and `--threads` changes nothing.
- **What `main` returns, what is printed and how a program ends** are the same as natively: the output of one print stays whole, a thread that
  runs out of stack or memory ends the program, and so does the end of `main`.
- **An `extern proc` runs where the program was loaded**, not in the worker that calls it, so it may use the page.
  The caller waits for it.
- **Fewer threads.** There is room for 1024 at a time, or 512 in a program with `par let`; one more ends the program with
  `cannot start a thread`. A browser allows fewer workers than that.
- **Smaller stacks.** Node gives a thread as much stack as natively. The other engines give what they give to every worker, so
  a recursion that is thousands of calls deep may be too deep there.
- **Memory** never shrinks, and 4 GiB is the most for all threads together.

## 6. Limits

- Deadlock is possible with channels (section 3) and with cells, which are channels (section 4). It is not with `par let` alone.
- A `par let` helps only when its branches do enough work. The compiler makes plain calls of one in which at most one call can take
  long: of functions without a loop and without calls. It knows nothing else about how long a call takes.
- Blocks above 1008 bytes (large arrays, long strings) are allocated and freed under one lock. A program whose
  threads do little else does not get faster with more of them.
- Measure what threads bring with 1, 2 and 4 processors (`taskset -c 0-3`); `bench/RESULTS.md` has two programs,
  natively and in WebAssembly.
- Up to 1024 calls can be on offer in one thread; a `par let` that finds no room makes its calls in order.
- The number of threads of the pool is that of the processors at the first `par let` (`processors` in the options of
  `loadVow` for WebAssembly). A process that
  is limited to a share of the time of the processors (a container with a quota) still gets one for each it may run on.
- Threads that were spawned have no priority over the pool, nor the reverse; the system shares the processors.
- Nothing is freed for a thread that still runs when `main` returns.
