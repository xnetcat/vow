# Threads

Each section gives the rule, why it is sound, and what checks it. The rules of ownership that
they build on are in [`LANGUAGE.md`](LANGUAGE.md) section 7; how the threads of a program share the
runtime, with the table of memory orders, is in [`internals/threads.md`](internals/threads.md). Times on this page were measured on 23 and 24 December 2026 unless it says otherwise.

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
    let mid = lo + i64.div(hi - lo, 2);
    par let a = sum(lo, mid), b = sum(mid, hi);
    a + b
  }
}

// prints: 499999500000
proc main() {
  print_line(sum(0, 1000000));
}
```

1. **Meaning.** `par let x = f(a), y = g(b); e` means what `let x = f(a); let y = g(b); e` means
   when `a` and `b` call no proc; if they do, those calls come first, all of them (rule 3).
   A compiler may produce the code of the second for the first. This one does for WebAssembly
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
proc below_ten(n: i64) -> n < 10 { if n < 10 { auto } else { below_ten(n) } }
proc digit(n: i64, ghost h: n < 10) -> i64 { n }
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
which sees the elaborated term. The second checker checks both again, on its own: rule 2 (`E2538`) in `crates/recheck/src/par.rs`, and rule 5
with the other rules of ownership (`E4105`; LANGUAGE.md 7.2) in `crates/recheck/src/own.rs`. `crates/linear/tests/random.rs` compares
the ownership checker with a reference that enumerates paths, and `crates/cli/tests/mutants.rs` compares the two checkers. The parser gives `par let` its meaning, so rule 3 is a
matter of lowering: it binds every argument to a variable before the branches.

## 2. `spawn`

**Rule.** `spawn f(a, b);` evaluates the arguments, starts a thread that calls `f` with them, and goes
on without waiting. `spawn` has this meaning only in front of a name at the start of a statement.

1. `f` is a `proc` declared with a body, or a variable of a proc type (`E2530`); its result is `Unit`.
2. It owns its arguments: a parameter that is `ref` is an error (`E2533`), because
   nothing says how long the thread will need what it borrows.
3. The thread runs until its call returns or until the program ends, whichever comes first. The program
   ends when `main` returns, whatever its threads are doing; nothing waits for them. There is no
   handle for a thread and no way to end one from outside: use a channel to wait for it, and give it a token (section 7)
   to tell it to stop. A group (section 7) waits for its threads by itself.
4. In WebAssembly a thread is a worker, and the module needs a host that starts it (section 5).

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
| `chan.new(T, room, some) -> chan.Ends(T)` | a channel that holds up to `room` values, with the memory for all of them taken at once (below); `some` proves `0 < room` |
| `chan.send(T, ref s, value) -> chan.Sent(T)` | waits while the channel is full; `sent`, or `refused(value)` when every receiver is gone |
| `chan.recv(T, ref r) -> chan.Got(T)` | waits while it is empty; `got(value)`, or `closed` when every sender is gone and nothing is left |
| `chan.clone_sender(T, ref s)`, `chan.clone_receiver(T, ref r)` | one more end of the same channel |
| `chan.close(T, s)` | gives a sender back |
| `chan.stop(T, r) -> chan.Stopped(T)` | gives a receiver back: `stopped`, or `left(value, r)`, a value nobody received and the receiver, to be stopped again |
| `chan.finish(T, r, free)` | stops a receiver, with `free` for each value that is left |
| `chan.put(T, ref s, value) -> Bool`, `chan.drop(T, r)` | the same as `chan.send` and `chan.finish` for values that may be dropped |

`chan.new` takes the memory for all `room` places when it is called, as Go and Rust do, and so do `order.open`,
`order.open_requests` and `order.pipe`. A huge `room` is no way to say "no limit": the program stops with `out of memory`.
When senders should seldom wait, give a number that is meant, such as 1024.

```vow
import "std/chan.vow";

proc free(s: Str) { Str.drop(s) }

proc produce(s: chan.Sender(Str), from: i64, to: i64) {
  loop (i: i64 = from) -> Unit {
    if i < to {
      match chan.send(s, $"{i}") { sent => continue(i + 1), refused(v) => { Str.drop(v); break(Unit.unit) } }
    } else { break(Unit.unit) }
  };
  chan.close(s)
}

// prints: 340
proc main() -> i64 {
  match chan.new(Str, 8) {
    ends(s, r) => {
      spawn produce(chan.clone_sender(s), 0, 50);
      spawn produce(s, 50, 150);
      let n = loop (n: i64 = 0) -> i64 {
        match chan.recv(r) {
          closed => break(n),
          got(x) => { let k = Str.len(x); Str.drop(x); continue(n + k) },
        }
      };
      chan.finish(r, free);
      print_line(n);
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
   number of values left only falls. The type of `chan.stop` makes the caller say what happens to each. `chan.finish` and `chan.drop` are known to end, so a `main` with channels
   may say `ends` (LANGUAGE.md 5.12). That a thread which waits is woken is not proved. When the
   program ends while threads still run, what they and their channels hold goes with it.
5. The thread that draws a page must not wait. So `vow build --target web` rejects a program whose page functions can reach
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
second may not have started). `vow check --waits` lists where that is possible. A pool, a pipeline or a server from `std/order.vow` cannot do it, and neither can
its locks and channels with levels (section 4). A program in which all
threads wait stops there. `vow test --schedules` finds such orders in a test and says who waits for whom (section 8). The safe
shapes are a pipeline (every channel points the same way, and no thread waits for one before it) and a
request that carries the sender for its answer: `order.pool`, `order.pipe` and `order.serve` have them ready.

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
  match par.tabulate(n, 1000, fn(i: i64, ghost l: 0 <= i, ghost h: i < n) => i * i) {
    sized(squares, len) => {
      let sum = par.fold_vec(squares, 1000, 0, fn(i, ref x) => x, fn(a, b) => a + b);
      print_line(sum);
      vec.drop(squares);
      0
    },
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

proc write(c: shared.Cell(Log), name: Str, done: chan.Sender(Unit)) {
  let bytes = shared.use(c, name, proc(l, line) => {
    let log(lines, bytes) = l;
    let bytes = bytes + Str.len(line);
    shared.Did.did(Log.log(vec.push(lines, line), bytes), bytes)
  });
  shared.drop(c, Log.free);
  chan.close(done)
}

proc main() {
  let c = shared.new(Log.log(vec.new(), 0));
  let ends(done, all) = chan.new(Unit, 1);
  spawn write(shared.clone(c), "one", chan.clone_sender(done));
  spawn write(shared.clone(c), "three", done);
  match chan.recv(all) { closed => Unit.unit, got(u) => u }      // when both are done
  chan.drop(all);
  print_line(shared.read(c, 100, proc(ref l, k) => vec.len(l.lines) * k + l.bytes));
  shared.drop(c, Log.free);
}
// prints: 208
```

- **What it is.** A channel with room for one value, written in this language: `use` takes the value out, and who comes
  meanwhile finds the channel empty and waits. So all that `f` does happens at once for everybody else. The value
  cannot stay out: `f` has to return one.
- **What `f` can reach** is the value, `a`, and what it borrows from around it. What it is to consume, such as a line of text
  that goes into the value, is `a`; several things are one value of a data type.
- **Deadlock.** While `f` runs, the cell is empty. *A use of a cell inside of a use of the same cell waits for itself, for ever.*
  So `f` does not mention its own cell, nor anything that uses it. With two cells, one use inside of the other, every thread must take them in the same order.
- **Where it works**: where channels do. A page's own thread must not wait, so it may not use a cell (`E3060`); a thread
  that it spawned may.
- **Keep it short.** Everybody else waits as long as `f` takes. Read from the network before, write to it after.
- **`read` waits, too**: two readers do not read at the same time. For a value that seldom changes, give each thread a copy.
- A cell whose value has a handle to the same cell is never freed, as a receiver in its own channel is not (section 3, rule 6).
- A `use` costs what a send and a receive do: about 20 ns when nobody else wants the cell, some hundred when several threads do, and a
  system call when a thread that sleeps has to be woken.

### `std/arc.vow`

An `arc.Arc(T)` is a handle to one value of any type `T: Own` with several owners, which only read it. Nobody waits for another reader.

| Name | |
|---|---|
| `arc.new(value) -> arc.Arc(T)` | the first handle |
| `arc.clone(ref a) -> arc.Arc(T)` | one more handle to the same value |
| `arc.at(ref a) -> ref T` | the value where it is, lent |
| `arc.free(a, free)` | gives a handle back; the last one gives the value to `free`, a proc |
| `arc.drop(a)` | the same for a value that needs no freeing |
| `arc.release(a) -> arc.Released(T)` | gives a handle back: `shared` if there are others, `last(value)` if there were none |

`derive` takes a field of this type for `free`, `clone`, `eq`, `cmp`, `hash` and `show`: `clone` makes a handle, and the others look at the value. The program in
[`COOKBOOK.md`](COOKBOOK.md#give-threads-one-value-to-read) gives two threads one vector.

- **When.** `par let` and `task.all` lend a value to their threads, and need no count. An `arc.Arc` is for `spawn`, whose threads may live longer than
  their maker, and for a value that is in several others at once, such as a part that trees have in common.
- **Freed once.** A handle is owned, so it is given back once, and forgetting it is an error. The count is changed under a lock in the block of the value, by atomic instructions
  in a program with threads and by plain ones in others. Who gives back the last handle took that lock after all others, and so sees what they wrote, into a
  `shared.Cell` for instance.
- **Changing it.** `arc.release` gives the value to the last owner, who may do anything with it. While there are more, only a `shared.Cell` in the value changes.
- **Cycles.** A value is there before its handles, so none is in itself; only through a `shared.Cell` or a channel in the value can a handle get into its own value later, and what such a cycle holds is not freed before the program ends.
- **In proofs** `arc.at(arc.new(x))` is not known to be `x`: there are no laws about it.
- **What is trusted**: the type `arc.Arc` and the builtins `new`, `clone`, `at` and `release`. `crates/lower/src/rt/arc.rs` is what they do. `vow test --schedules` tries the orders in which handles are given back.

### `std/order.vow`: threads without a level

Threads that wait for each other in a circle wait for ever. For the usual shapes of threads there is a proc in which that cannot happen, and the
program has nothing to say about it. Its functions get values and never an end of a channel, so there is nothing that they could do in the wrong order.

| Name | |
|---|---|
| `order.pool(s, workers, make, work, r, read)` | One thread calls `make(s)` again and again: `order.Made.made(s, x)` is a job and the next state, `order.Made.end()` the end. `workers` threads turn each job into `work(x)`. One thread puts the results together, `r = read(r, y)`, and the last `r` is the result. With one worker they come in the order of the jobs, with more in any order |
| `order.pipe(s, room, make, first, second, r, read)` | The same with two steps, one thread for each: `read(r, second(first(x)))`, in the order of the values. At most `room` values wait between two threads |
| `order.serve(s, handle, free, x, clients)` | A server: a thread with the state `s`, which answers one question after the other with `handle(s, q)`. That returns `order.Answer.answer(s, a)`, the next state and the answer. `clients(x, to)` runs on another thread, and its result is that of the call. When it returns, the server is told to stop, and `free(s)` gets its state |
| `order.call(ref to, q)` | the answer to `q`, for the clients of an `order.serve`, on as many threads as they like |

```vow
import "std/order.vow";

proc main() {
  // One thread gives the numbers, four square them, and one adds.
  let sum = order.pool(
    1, 4, proc(n) => if n <= 1000 { order.Made.made(n + 1, n) } else { order.Made.end() },
    proc(n) => n * n, 0, proc(sum, x) => sum + x
  );
  print_line(sum);
  // A server that counts what the workers of a pool did.
  let all = order.serve(
    0, proc(n, u: Unit) => order.Answer.answer(n + 1, n + 1), proc(n) => print_line(n), 100,
    proc(jobs, ref counter) => order.pool(
      0, 4, proc(n) => if n < jobs { order.Made.made(n + 1, n) } else { order.Made.end() },
      proc(n) => {
        order.call(counter, Unit.unit);
        n
      },
      0, proc(sum, n) => sum + n
    )
  );
  print_line(all);
}

// prints: 333833500
// prints: 100
// prints: 4950
```

- **They return when all their threads have ended**, so the functions may borrow from around the call, as those of `task.start` may.
- Each part is a thread of its own: `order.pool` starts `workers + 2`, `order.pipe` four and `order.serve` two. If the system refuses one, the program ends with `cannot start a thread`.
- **One in the other**: the functions may use these procs again, ask the server around them, and take locks with an `order.run` of their own (next part).
- **Not in an `order.run`** (`E2708`), in whatever function it stands: the thread would wait for all the others with a lock in hand.
- **A server may ask one that is around it**, not the other way round: the inner server is in the clients of the outer one, and `handle` has no way to its own server.
- A named proc goes in with its arguments, `proc(s, q: Question) => answer(s, q)`: the types of a question and an answer are found from that.
- The reader of a pool cannot end it early. `task.first_ok` and `task.race` (section 7) end early, and `task.jobs` is for workers that find new jobs.

`examples/workers.vow` is a pool whose workers ask a server, `examples/http_server.vow` a server whose requests are counted by another one. As WebAssembly they do
the same, with a worker for each thread (section 5). `vow check --waits` lists nothing for a program that waits only in these procs.

### `std/order.vow`: locks with levels

Locks with levels, so that no threads wait for each other's locks in a circle. A thread that has a lock may only take one of a higher level;
anything else does not compile. The level is a number in the type of the lock, and it can be computed. Here it is the number of an account:

```vow
import "std/order.vow";
import "std/task.vow";

// An account. Its number is the level of its lock.
type Account : Own {
  open(number: i64, balance: order.Lock(i64, number)) where small: 0 <= number && number < 1000000,
}

proc pay(
  ghost i: i64, ghost j: i64, ref from: order.Lock(i64, i), ref to: order.Lock(i64, j), by: i64
)
  where 0 <= i, i < j, j < 1000000 {
  order.run(
    by, proc(by, turn) => order.use(turn, from, by, proc(x, by, turn) => {
      let back(u, turn) = order.use(
        turn, to, by, proc(y, by, turn) => order.Did.did(y + by, Unit.unit, turn)
      );
      order.Did.did(x - by, u, turn)
    }),
  )
}

// The lock with the lower number is taken first, whoever pays.
proc transfer(ref from: Account, ref to: Account, by: i64) {
  if from.number < to.number {
    pay(from.balance, to.balance, by)
  } else if to.number < from.number {
    pay(to.balance, from.balance, 0 - by)
  }
}

proc main() {
  let a = Account.open(17, order.new(i64, 17, 100));
  let b = Account.open(4, order.new(i64, 4, 100));
  task.start(
    4, proc(k) => for i in 0..1000 { if k < 2 { transfer(a, b, 3) } else { transfer(b, a, 2) } }
  );
  let open(n, x) = a;
  order.drop(x, proc(x) => print_line(x));
  let open(n, y) = b;
  order.drop(y, proc(x) => print_line(x));
}

// prints: -1900
// prints: 2100
```

`transfer` is given two accounts that nobody knows before the program runs. In each branch of its `if` one number is less than the other, and
that is what `pay` asks for. Without the `if`, or with the two exchanged in one branch, it does not compile. Two threads that pay in opposite directions both take the
lock of account 4 first. For one and the same account nothing is to do, and no branch takes its lock twice.

| Name | |
|---|---|
| `order.Lock(S, level)`, `order.new(S, level, s)` | a lock with the value `s` |
| `order.Row(S, first, n)`, `order.row(S, first, n, make)` | `n` locks with the levels `first`, `first + 1` .. and the values `make(0)`, `make(1)` .. |
| `order.run(A, R, a, f) -> R` | `f(a, turn)` with a turn for all levels from 0 on. `f` returns `order.Back.back(r, turn)` |
| `order.use(.., turn, ref l, a, f) -> order.Back(R, k)` | waits for the lock, and calls `f(s, a, turn)` with its value and a turn for the levels above it. `f` returns `order.Did.did(s, r, turn)`: the value for the lock, the result, and the turn |
| `order.use_at(.., turn, ref row, i, a, f)` | the same for lock `i` of a row |
| `order.both(.., turn, a, b, f, g)` | `f(a, turn)` and `g(b, turn)` as a `par let`, each with a turn like the one that is given. Each returns `order.Back.back`, and the result has both in `order.Two.two(p, q)` |
| `order.clone`, `order.clone_row`, `order.drop`, `order.drop_row` | handles for other threads, as those of a cell |

When the levels are constants, there is no more to it than their order:

```vow-error
// expect: E2035
import "std/order.vow";

// `b` is taken first, and then `a`, whose level is lower.
proc both(ref a: order.Lock(i64, 1), ref b: order.Lock(i64, 2)) -> i64 {
  order.run(
    0, proc(u, turn) => order.use(turn, b, 0, proc(y, u, turn) => {
      let back(r, turn) = order.use(turn, a, 0, proc(x, u, turn) => order.Did.did(x, x, turn));
      order.Did.did(y, r, turn)
    }),
  )
}
```

`examples/philosophers.vow` has a row of locks whose numbers are computed.

1. **A turn stays on the thread that got it, and nobody keeps it** (`E2710`). It may be an argument, a result, and a part of these. It may not be given to
   `spawn` or to a function of C, and not be written to memory that outlives a call: a cell, a channel, a `vec.Vec`, a value of a type that holds itself, a stored function (`std/fun.vow`), the
   value of a lock. The same goes for every type with a turn in it.
2. **One turn for a thread.** An `order.run` inside of another one is an error (`E2708`), also through a function that was passed or stored, a `par let` or a
   group of `task.start`, and through C: a call of a function of C counts as one of every proc that the program gives to C.
   A thread that nobody waits for (`spawn`) begins with none and may have its own. One that `order.start` starts has a turn already, and so may have no other.
   The procs without a level (`order.pool` ..) may not be there either.
3. **The turn is linear.** `order.use` consumes it and gives it back at its end, so `f` cannot use the one from outside (`E2509`), only the one that it gets.
4. **Nothing by hand.** A program may use what this page names of `std/order.vow`. The rest is for that file alone (`E2709`), and for no other file and no
   declaration that a `derive` makes: the constructors of a turn, a lock, an end and an open question, and the procs that make threads and ends from a channel.
   A value of a type whose constructor is not named here is not taken apart either, but for a turn, which is gone then, and a lock, whose cell has no level any more. A test goes through all declarations of the file and compares them with this page.

`E2708` and `E2710` are found where a thread begins: at `main`, a test, a `bench`, an `export` and the window of a page. A proc that none of these calls is not looked at.
Every command that checks says them, and so do the editor and the compiler in a page. Of a test with parameters only `vow test` says them, which makes its arguments.

**Why no threads wait in a circle.** By 1, a thread has only turns that began in an `order.run` on it, or on a thread that waits for it at a `par let` or a group. By 2, all that
these have at one time comes from one `order.run`, and by 4 from nowhere else. So the turns of a thread are what is left of one turn, and by 3 one that has a lock of level `l` has only turns for the levels above `l`.
Suppose now that some threads wait for each other for ever, and that all of them wait for locks of this kind or for the
branches of a `par let` or a group. Of the locks that they wait for, take one with the highest level, `l`. A thread that has it is inside of its `f`, with a turn
for the levels above `l`. If it waits for a lock, that has a higher level, which cannot be. If it waits for branches, these have no turn but one from
`order.both`, which is for the levels above `l` too; one of them waits for a lock, again of a higher level.

**What is not in it.** The kernel proves the levels, and rules 1, 2 and 4 are checks of the compiler that nothing checks a second time. A channel of `std/chan.vow`, a `shared.Cell` or a `task.Stop`
that a thread waits for has no level: `vow check --waits` lists each such place, and what is said here holds for a program where it lists none.
It also lists where a thread waits for a connection or for bytes while it may have a lock, and its last line says what it does not look at, such as a loop that asks again and again.
Locks that C takes are not looked at, and neither is a script that calls an `export` of a WebAssembly module while a thread has its turn.
A thread that never gives a lock back, since its `f` goes on for ever, lets the others wait: `ends` (LANGUAGE.md 5.12) is the claim against that.

### `std/order.vow`: channels with levels

For a shape that the procs without a level do not have. A thread that waits at a channel waits for the threads that hold the other end:

| It waits in | until | so it waits for whoever holds |
|---|---|---|
| `order.recv`, `order.next`: the channel is empty | a value comes, or the last sender is closed | a sender |
| `order.send`: the channel is full | a value is taken, or the last receiver is stopped | a receiver |
| `order.ask`: a question that has a sender for its answer in it | it is answered, or the last receiver is stopped | a receiver |

To hold an end is therefore a debt, as to hold a lock is. So a channel has two levels in its type, `value` and `room`:

1. **Who holds a sender owes `value`, who holds a receiver owes `room`.** A turn is for the levels above all that its thread owes, locks included.
2. **`order.recv` waits at the level `value`, `order.send` at `room`**, and the turn must allow it. What the thread owes for *this* end does not count, if it
   is the one taken last: a full channel has nobody who waits for a value, and an empty one nobody who waits for room.
3. **`order.ask` waits at `room`**, for room and for the answer. Nothing is left out there: while a thread waits for an answer, the channel can be empty again.
4. **A question comes out together with the receiver**, which is back when it is answered. So nobody receives again before the answer.
5. **The end taken last is given back first.** Each raises the turn by one at least, and giving it back gives back the turn from before.
   Where an end would bring the turn to 9223372036854775807, the highest number, the program does not compile.
6. **An end stays on the thread that has it.** Another thread gets ends when it starts, and begins with a turn above what it owes for them.

An end has the turn from before it in it. So what holds for a turn holds for an end, without a rule of its own: it cannot go into a cell, a channel, a list or a `spawn`
(`E2710`), and who puts it away can never give the turn back that its proc has to return.

```vow
import "std/order.vow";

proc main() -> i64 {
  order.run(0, proc(u, turn) => {
    // Two channels with their levels, and room for 4 values each. This thread keeps `results`, so that goes to the bottom.
    let opened(done, results, turn) = order.open(order.channel(i64, value = 2, room = 5), turn, 4);
    let swapped(results, done, turn) = order.swap(done, results, turn);
    let opened(jobs, take, turn) = order.open(order.channel(i64, value = 4, room = 1), turn, 4);
    let swapped(take, jobs, turn) = order.swap(jobs, take, turn);
    // A thread that gives the jobs. It gets the end taken last.
    let turn = order.start(jobs, turn, 100, proc(jobs, n, turn) => {
      for i in 0..n {
        match order.send(jobs, turn, i) { sent => Unit.unit, refused(x) => Unit.unit }
      }
      order.close(jobs, turn)
    });
    // A worker with two ends.
    let turn = order.start2(done, take, turn, 10, proc(done, take, by, turn) => {
      loop () -> Unit {
        match order.recv(take, turn) {
          closed => break(Unit.unit),
          got(x) => {
            match order.send(done, turn, x * by) { sent => Unit.unit, refused(x) => Unit.unit }
            continue()
          },
        }
      }
      let turn = order.stop(take, turn, proc(x) => Unit.unit);
      order.close(done, turn)
    });
    let sum = loop (sum: i64 = 0) -> i64 {
      match order.recv(results, turn) {
        got(x) => continue(sum + x),
        closed => break(sum),
      }
    };
    print_line(sum);
    order.Back.back(0, order.stop(results, turn, proc(x) => Unit.unit))
  })
}

// prints: 49500
```

| Name | |
|---|---|
| `order.channel(T, value = v, room = r)`, `order.requests(Q, A, value = v, room = r)` | what a channel carries, and its levels |
| `order.open(c, turn, n)`, `order.open_requests(c, turn, n)` | `order.Opened.opened(sender, receiver, turn)`: both ends of a new channel with room for `n`, the receiver taken last |
| `order.send(ref s, ref turn, x)`, `order.recv(ref r, ref turn)` | as `chan.send` and `chan.recv` |
| `order.put(ref s, x)`, `order.send_for(ref s, ns, x)`, `order.recv_for(ref r, ns)` | without a turn: `put` never waits, and the others for `ns` nanoseconds at most, whatever the thread owes. With a long time, such as 9223372036854775807 (292 years), that is a wait without a level, and `vow check --waits` does not list it. The results are those of `task.send` and `task.recv` |
| `order.ask(ref s, ref turn, q)` | `order.Reply.answer(a)`, `order.Reply.refused(q)` if every receiver is gone, or `order.Reply.lost` if the last one went before it answered |
| `order.next(r, ref turn)`, `order.reply(debt, a)` | the next question with a debt, `order.Next.got(q, debt)`, or `order.Next.closed(r)`; the answer, which gives back `r` |
| `order.more_senders`, `order.more_receivers`, `order.more_askers`, `order.more_answerers` | `order.More.more(end, turn)`: one more end of the same kind |
| `order.close(s, turn)`, `order.stop(r, turn, free)`, `order.close_asker`, `order.stop_answerer` | give back the end taken last; the result is the turn from before |
| `order.swap(x, y, turn)` | `order.Swapped.swapped(y, x, turn)`: the two ends taken last, in the other order |
| `order.start(x, turn, a, f)`, `order.start2(x, y, ..)`, `order.start3(x, y, z, ..)` | a new thread that gets the one, two or three ends taken last: `f(x, a, turn)` returns the turn after it has given them back |
| `order.Sender(T, v, r, back)`, `order.Receiver(T, v, r, back)`, `order.Asker(Q, A, v, r, back)`, `order.Answerer(Q, A, v, r, back)` | the types of the ends. `back` is the level of the turn from before, 0 for the first end of a thread |
| `order.above(k, owes)`, `order.fits(k)` | the level of the turn after an end that owes `owes`, one above the higher of the two; and whether a turn may have that level. A proc for any `k` that takes an end needs a condition such as `where 0 <= k, k < 1000000` |

**Choosing levels.** Put a number on every wait so that what a thread waits for is above all that it holds. In a chain of channels `value` falls from the first to the last,
and `room` rises. Leave gaps: each end raises the turn by one at least, so a thread with three ends can wait only at 3 or above, but for the end taken last.

**What the compiler says** when a wait is too low: which end waits for what, what others may wait for meanwhile, and what to change.

```vow-error
// expect: E2035
import "std/order.vow";

// All jobs are sent before the first result is read.
proc run(
  results: order.Receiver(i64, 1, 0, 0), jobs: order.Sender(i64, 4, 3, 1), turn: order.Turn(5)
) -> order.Turn(0) {
  for i in 0..100 { match order.send(jobs, turn, i) { sent => Unit.unit, refused(x) => Unit.unit } }
  match order.recv(results, turn) { got(x) => print_line(x), closed => Unit.unit }
  order.stop(results, order.close(jobs, turn), proc(x) => Unit.unit)
}
```

```text
`order.recv(results, ..)` waits at level 1, and this thread may only wait at a level from 5 on
  = it waits until there is a value, so until a thread sends one or gives its sender back: level 1 is the `value` of the channel
  = meanwhile other threads may wait for this one: for room in the channel of `results` at level 0 and for a value from `jobs` at level 4
  = hint: `value = 5` or more for the channel of `results` is right if no thread at its other side waits for `jobs`; ..
  = if `results` and `jobs` lead to the same thread, and the two go back and forth, no levels are right for both: let one ask with `order.ask` ..
```

**Right programs that are refused**, and what to write instead. The rule looks at who holds what, and does not count values.

| Refused | Instead |
|---|---|
| One thread sends all jobs and then reads the results. It goes well only as long as jobs and results fit into the channels | `order.pool`, where the two are different threads. By hand: `order.start` for the reader. Or `order.put`, which gives the job back when there is no room |
| Two threads that go back and forth over two channels, or that first both send and then both receive. It goes well if each channel has room for the value | One of them asks and the other one answers: `order.call`, or `order.ask` and `order.next` |
| A server that collects questions and answers them later, in another order | `order.serve` with the open questions in its state: the answer is a number, and the client asks for the result of that number |

Refused are also a worker that gives jobs to its own queue (`task.jobs` counts what is open), a channel as a pool of things that are given back (a row of locks), and
an end that is sent to a thread that already runs.

**Why no threads wait in a circle.** By rule 6 the ends that a thread holds are those it took. By rule 5 each of them raised the turn, so no two of them are from the same turn: only the one taken
last can go back, and "taken last" in rule 2 is said of one end. So by rule 1 its turn is above what it owes for each of them. Suppose that some threads
wait for each other for ever, each at locks, channels and questions of this kind. Take one that waits at the highest level, `l`.
It waits for a lock: who has it owes `l`, so it waits above `l`, and that cannot be.
It waits for a value: the channel is empty, and a thread that waits, too, holds a sender and owes `l`. That one waits above `l`, which cannot be, or by rule 2 for room in this channel, which is empty.
It waits for room: the same with a receiver, and a channel that is full.
It waits for an answer. If a thread has taken the question, it holds the receiver by rule 4, owes `l`, and waits above `l`; it cannot wait for the next question. If the question is still in
the channel, whoever holds a receiver owes `l`, and it does not wait for a value of a channel that has one.
A thread that waits for branches (`par let`, a group) goes on when they end. A branch has no turn, or one from `order.both` that is above all that the waiting thread owes. So one of the branches is the thread to look at.
If somebody waits for the end that the thread took last, a branch does not wait at that end itself, by rule 2: the channel is not both full and empty.

**The shapes have such levels inside**, below 0. They are in the types of what each thread gets, so both sides of a channel have the same ones, and the kernel checks them where `std/order.vow` calls `order.send` and `order.recv`. So an `order.run` in one of their functions
waits above all that the thread owes. `order.serve` and `order.call` have no levels. A client waits for its server, and a server for a question, for servers around it, and for what it starts itself.
In an `order.run` nobody asks a server (`E2708`), so who has a lock or an end does not wait for one. Then go from a server that somebody waits for to the one that it waits for: that is always further out, and
the outermost one waits for none.

**What is checked, and by what**

| | |
|---|---|
| Rules 2 and 3, at each call, and that a turn stays below the highest number | the kernel, and the second checker: they are conditions of the procs |
| Rules 1, 4 and 5 | the kernel, and the second checker: they are in the types of the ends |
| Rule 6, a shape in an `order.run`, and that nobody else makes or opens an end | the compiler alone (`E2710`, `E2708`, `E2709`) |
| That the six rules are enough | the argument above, which no machine has checked, and a model that looks for a program against it |
| That the conditions in the library are the rules of the model | tests: each condition at its border for each proc, and 200 random programs, which the compiler accepts or refuses as the model says and which then run in 20 orders each |

**The model** (`crates/cli/tests/order_model.rs`) makes random programs that keep the rules, runs each in every order of its threads, and looks for a state in which some wait and nobody goes on.
It has found none in 1,200,000 programs, of which 61 were too large to be tried to the end. Each part of the rules left out by itself gives programs that stop so: the level of a value, of room, of an answer or of a lock; that the
exception is only for the end taken last, and not for `order.ask`; that a question holds the receiver; the order in which ends are given back; that a turn stays below the highest number; the turn of a branch of
`order.both`, after `order.swap`, and of a new thread.
The tests run 40,000 programs each time, and the many with `cargo test -p vow-cli --test order_model -- --ignored`.

- **It covers** up to five threads, three channels with room for one or two values and two locks, and all procs for locks and ends in the tables above. Half of the programs or more begin with one thread that has nothing, opens channels and
  starts the others, in up to 12 steps; in the rest two or three threads have one to three ends from the beginning. Levels are from 0 to 7, and in a part of the programs also near both ends of `i64`.
- **It does not cover** more than that, loops and branches of the program, and the shapes. `vow test --schedules` has
  run small examples of the shapes: a server with two questions in all 576 orders of its threads, and a pool, a pipeline and two clients at once in 2,000 orders each, which are not all.
- **It cannot show** that no larger program goes wrong. For that there is only the argument.

**What it costs.** Nothing: turns and levels are gone in the program that runs. Three million values through a channel, from one thread to another, take 154 instructions each with `order.send` and `order.recv`,
and 154 with `chan.send` and `chan.recv` (both threads together, x86-64). The two programs differ in one instruction of `main`; a test compares their sizes.

**What is not in it.** A thread that owes something and neither waits nor ends, such as one in an endless loop, lets the others wait; `ends` (LANGUAGE.md 5.12) is the claim against that. The library has no wait for
several channels at once. Raw channels, cells and tokens have no level: `vow check --waits` lists them.

### Servers: `http.serve`

`http.serve(l, threads, limits, answer)` takes connections from the listener `l` on `threads` threads, at least one and at
most 1024, and answers the requests of each with `answer`, which returns `http.Step.go(c)` or, to end the server,
`http.Step.stop(c)`.
`http.serve_with` gives each thread something of its own as well:

```vow
import "std/http.vow";
import "std/shared.vow";

// What each thread has: a handle to the number of requests.
fn Count() -> Own { shared.Cell(i64) }

proc answer(count: Count(), w: http.Waiting, q: http.Request) -> http.Turn(Count()) {
  http.drop_request(q);
  let n = shared.use(count, Unit.unit, proc(n, u) => shared.Did.did(n + 1, n + 1));
  http.Turn.go(Count(), count, http.respond(w, http.text(200, $"request {n}")))
}

proc leave(count: Count()) { shared.drop(count, proc(n) => Unit.unit) }

proc run(l: net.Listener) -> i64 {
  let count = shared.new(0);
  let r = http.serve_with(Count(), Count(), l, 16, http.limits(), count,
    proc(ref c: Count()) => shared.clone(c), answer, leave);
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
- **A request that has not come holds no thread.** One more thread accepts connections and waits for all that are silent
  (`std/watch.vow`), between two requests or in the middle of one, 10,000 at most; beyond that the one goes whose time is over first. The
  others take a connection when something has come on it, and answer when that completes a request. So `threads` is the number of requests that are
  answered at once: about two for each processor when `answer` computes, more when it waits for a database or another server.
- **What holds a thread** is `answer`, a client that takes a long answer slowly, a body that is read in pieces, a WebSocket and a stream of events.
  When all threads are busy, requests wait.
- **After `stop`** no connection is accepted; those that are open are served until their client is done
  or a limit is reached, and then `http.serve` returns.
- **To end a server from elsewhere**, such as at Ctrl-C, give it a token: `http.serve_until` (section 7).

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

- Deadlock is possible with channels (section 3) and with cells, which are channels (section 4). It is not with `par let` alone or with the locks and channels of `std/order.vow`. Section 8 has the tool that looks for it.
- A `par let` helps only when its branches do enough work. The compiler makes plain calls of one in which at most one call can take
  long: of functions without a loop and without calls. It knows nothing else about how long a call takes.
- Blocks above 2 MB (large arrays, long strings) are allocated and freed under one lock. A program whose
  threads do little else does not get faster with more of them. Those between 256 KB and 2 MB
  go into lists for all threads, with a short lock of their own: a quarter of what the program holds in such blocks, or 4 MB. Smaller ones stay with the thread that frees them, for its next
  requests: those above 1 KB up to 4 MB in all, or its part of a quarter of the heap. When there is no room for such a block, the small ones that threads have
  freed are put together first, all at once: about 30 ms for a million of them, in which the others wait if they need the lock.
- Measure what threads bring with 1, 2 and 4 processors (`taskset -c 0-3` on Linux); `bench/RESULTS.md` has two programs,
  natively and in WebAssembly.
- Up to 1024 calls can be on offer in one thread; a `par let` that finds no room makes its calls in order.
- The number of threads of the pool is that of the processors at the first `par let` (`processors` in the options of
  `loadVow` for WebAssembly). A process that
  is limited to a share of the time of the processors (a container with a quota) still gets one for each it may run on.
- Threads that were spawned have no priority over the pool, nor the reverse; the system shares the processors.
- Nothing is freed for a thread that still runs when `main` returns.

## 7. Stopping, limits of time, groups of tasks: `std/task.vow`

```vow
import "std/task.vow";

// Counts to five, with a wait before each number, unless it is to stop.
proc count(ref s: task.Stop, wait: i64) -> i64 {
  loop (n: i64 = 0) -> i64 {
    if n < 5 { if task.sleep(s, wait) { continue(n + 1) } else { break(n) } } else { break(n) }
  }
}

// prints: 60, 5, 0
proc main() {
  let s = task.new_for(60 * 1000000000);
  // Four calls, at most two at a time. The results are in the order of the numbers.
  let v = task.all(4, 2, proc(i) => 10 * i);
  let sum = vec.fold(v, 0, proc(sum, ref x) => sum + x);
  vec.drop(v);
  // The first one that returns stops the other, which waits for an hour each time.
  let wait = fn(i: i64) => if i == 0 { 1000000 } else { 3600000000000 };
  let first = task.race(2, s, proc(i, ref s) => count(s, wait(i)), proc(n) => Unit.unit);
  // A millisecond for five hours.
  let late = task.within(1000000, s, proc(ref s) => count(s, 3600000000000));
  task.drop(s);
  std.print_line($"{sum}, {first}, {late}");
}
```

**A thread is never ended from outside.** What it owns has to be freed, and only it knows what that is. So it is told: a `task.Stop` is a
token that whoever may have to stop early borrows. That stands in the signature, and a call that does not pass one on cannot be stopped.

| Tokens | |
|---|---|
| `task.new()`, `task.new_for(ns)` | a token, the second one with a deadline |
| `task.child(ref s)`, `task.child_for(ref s, ns)` | a token that is stopped with `s` or before it. Stopping it does not stop `s` |
| `task.share(ref s)`, `task.drop(s)` | one more handle, for a thread of its own; every handle is given back |
| `task.stop(ref s)` | stops the token and its children, for good, and wakes everybody who waits with one of them |
| `task.stopped(ref s)`, `task.left(ref s)` | whether it is stopped; the nanoseconds that are left. One atomic load, and with a deadline the clock is read, too |
| `task.on_signals(ref s)` | from now on the first SIGINT (Ctrl-C) or SIGTERM stops the token, and the second ends the program. Call it before the first `spawn`, `par let` or group: a thread that runs already gets signals as before, and they end the program |

| Waiting that ends when the token stops | |
|---|---|
| `task.recv(T, ref r, ref s)`, `task.send(T, ref c, ref s, x)` | a channel: `task.Got` and `task.Sent` have `stopped` besides what `chan.recv` and `chan.send` say, and the value comes back |
| `task.use(S, A, R, ref c, ref s, a, f)`, `task.read(..)` | a cell: `task.Used.stopped(a)` when `f` was not called |
| `task.sleep(ref s, ns)`, `task.wait(ref s)` | some time (`false` when it was cut short); only the token |
| `task.ready(ref s, ref h, writing, ns)` | a socket or a pipe that can be read or written without waiting |
| `net.accept_until`, `net.connect_until`, `net.dial_until`, `net.lookup_until`, `net.fill_until`, `net.write_until`, `net.receive_until`, `tls.connect_until`, `tls.accept_until`, `http.fetch_until`, `http.request_until`, `http.serve_until` | what the proc without `_until` does ([`IO.md`](IO.md)). The error is `io.stopped()` |

None of them looks again and again: a thread sleeps until what it waits for happens, the token is stopped or its deadline is there. The library has nothing that starts
other programs, so there is no waiting for one either.

| Groups | |
|---|---|
| `task.all(T, n, limit, run)` | `run(0)` to `run(n - 1)`; the results in the order of the numbers |
| `task.each(T, ref v, limit, ref s, run)` | `run(i, v[i])` for its effects, until `s` is stopped; whether it was called for all |
| `task.all_ok(T, E, n, limit, ref s, run, drop)` | all results, or the error that came **first in time** (not the one with the lowest number). It stops the token of the others, and no more are started |
| `task.first_ok(T, E, n, limit, ref s, run, drop)` | the first success, which stops the others, or the first error when there is none |
| `task.race(T, n, ref s, run, drop)` | the result of the one that returns first |
| `task.within(T, ns, ref s, run)` | `run` on this thread, with a token that has a deadline |
| `task.jobs(J, first, limit, ref s, run, drop)` | a queue: `run` gets a job and may add more with `task.add` ([`examples/crawl.vow`](../examples/crawl.vow)) |
| `task.retry(..)`, `task.every(ref s, ns, run)` | again after a failure, with waits that grow and have a random part; again and again at fixed times |

- **A group returns when every call has returned**, also the ones it has stopped. So `run` may borrow whatever is alive around it, such as a cell or a listener,
  and nothing goes on behind the back of the caller. A call that does not ask its token is waited for to its end.
- **What nobody wants goes to `drop`**: the results of those who lost, and jobs that were not started. Nothing is left behind.
- **Threads.** A group has `limit` threads, of which the calling one is the first, not one for each call: 100,000 calls with a limit of 8 start seven. Each takes the next number
  when it is done with one. They are not the threads of `par let`, of which there are as many as processors: a task may wait, and one that waits there would hold up a
  computation. So the two add up: a `par let` in a task offers its branches to the one pool that the program has.
  For a computation that is cut into pieces use `std/par.vow`, for calls that wait use a group.
- **A stop is final**, and a wait with a token that is stopped ends at once, even when there is something to receive. When `s` is stopped before `task.all_ok` has begun all calls, it still makes the
  others, with a token that is stopped, because each number needs a result.
- **What is not used costs next to nothing.** `chan.recv`, `io.read` and the others do not know tokens, and a program that does not reach `std/task.vow` has nothing of it. Two things that are
  shared changed a little: a thread that goes to sleep first looks whether there is a limit, and `http.serve`, which has its loop in common with `http.serve_until`, runs 23 more instructions for a request, of
  18,300. What a token costs is at the end of this section.

**Servers.** `http.serve_until(l, threads, limits, ref s, grace, answer)` is an `http.serve` that ends cleanly when `s` is stopped, and `http.serve_secure_until` the same with TLS.
No connection is accepted any more, those on which nothing is being read or answered are closed, a request that has begun gets its answer with `connection: close`, and
after `grace` nanoseconds reading and writing is over for these, too. An answer that waits for something else, or computes for long, asks the token that `http.token(ref w)` gives.
With `task.on_signals` that is a server that finishes its requests at Ctrl-C:

```vow
import "std/http.vow";

proc answer(w: http.Waiting, q: http.Request) -> http.Step {
  http.drop_request(q);
  http.Step.go(http.respond(w, http.text(200, "hello\n")))
}

proc serve(port: i64) -> io.Done {
  let s = task.new();
  task.on_signals(s);
  let done = match net.listen(net.local(port)) {
    error(code) => io.Done.error(code),
    ok(l) => http.serve_until(l, 16, http.limits(), s, 5 * 1000000000, answer),
  };
  task.drop(s);
  done
}
```

`std/site.vow` makes answers and has no loop of its own: a server that uses `site.page` and `site.file` in the `answer` of `http.serve_until` ends in the same way.

**Why it is sound.** No checker has a new rule for this.

- *For the logic* everything here is a proc, about whose result nothing is known except what its type says. The type of tokens and the
  procs with `builtin` are declarations without a definition, as those of channels are, and `vow check` counts no axiom for them.
- *For ownership* a token is linear and is only passed as `ref`, except to `task.drop`. That several threads change one that is borrowed is the exception
  that channels are (section 3): all that a program can learn from a token is whether it was stopped, when it will be, and a number that nobody else gets, and only through procs.
- *Borrowing by several threads.* `run` is a function value that borrows from its caller, which LANGUAGE.md 7.2, rule 9, allows where it is an argument of a call. Whoever is called may only
  call it or pass it on: a program in which a function that borrows is kept, in a `fun.Proc` or by a `spawn`, is refused when it is built (`E2521`, and `E2533` for a `spawn` that gets it directly).
  `task.threads`, the one builtin that starts the threads of a group, returns when all calls have returned, whatever they do. So the borrow lasts no longer than the call, which is what
  rule 9 promises, and the threads only read what is borrowed, as the branches of a `par let` do (section 1). A function value consumes nothing from outside, so no two calls consume the same thing.
- *For memory* each thread of a group gives back a sender of a channel when its call has returned, and the caller waits for the last one. So what the calls did is visible to it, as what comes out of a channel is (section 3). [`internals/threads.md`](internals/threads.md) has how a wait for two things works.

**What it costs** (user and kernel cycles, medians of five runs with `perf` on x86-64, on a machine with much else to do):

| | Without `std/task.vow` | With a token | With a token that has a deadline |
|---|---|---|---|
| A value sent and received, nobody waits | 53 + 2 | 73 + 2 | 570 + 2800 |
| There and back between two threads that wait each time | 17,500 + 65,000 | 17,000 + 72,000 | |
| A request to a server (`http.serve`, `http.serve_until`) | 18,300 + 81,000, the same as before there were tokens | 21,600 + 96,000 | 23,300 + 98,000 |

- **A deadline makes every operation read the clock**, which is a system call. That is nothing for a request, and much for a channel through which numbers go. Where
  that counts, wait with a token without a deadline, or send more at a time.
- **100,000 small calls** with `task.all` cost 500 + 220 cycles each with 8 threads and 70 + 120 with one. Written by hand, with 8 threads that take jobs from a channel and send
  results into another one, they cost 3,200 + 19,000.
- **To start a thread and wait for its end** costs 13,000 + 260,000 cycles (for `pthread_create` and `pthread_join` in C 41,000 + 750,000), so a group is for calls that take
  longer than that together.

## 8. Every order of the threads: `vow test --schedules`

A program with threads that is wrong is usually wrong in few of the orders in which they can run, so a test of it passes, and fails once a month.
`vow test FILE --schedules N` runs a test with threads in up to `N` orders, decides each of them completely, and tells the simplest that
fails step by step. These two transfers take two cells, each the one it takes from first:

```vow
import "std/task.vow";

proc add(ref c: shared.Cell(i64), n: i64) {
  shared.use(c, n, proc(t, n) => shared.Did.did(t + n, Unit.unit))
}

proc move(ref from: shared.Cell(i64), ref to: shared.Cell(i64), n: i64) {
  shared.use(from, n, proc(a, n) => { add(to, n); shared.Did.did(a - n, Unit.unit) })
}

proc last(c: shared.Cell(i64)) -> i64 {
  let n = shared.read(c, Unit.unit, proc(ref t, u) => t);
  shared.drop(c, proc(n) => Unit.unit);
  n
}

proc test.transfers() -> Bool {
  let a = shared.new(10);
  let b = shared.new(20);
  task.start(2, proc(i) => if i == 0 { move(a, b, 3) } else { move(b, a, 5) });
  last(a) + last(b) == 30
}
```

```text
FAIL t.vow: test.transfers: a deadlock: both threads wait for ever
       main                  thread 1
    1. starts thread 1       begins
    2. |                     takes cell 2
    3. takes cell 1          |
    4. takes cell 2: waits   |
    5. :                     takes cell 1: waits
       waits for cell 2      waits for cell 1

  cell 1 was made by main (`shared.new` at t.vow:18)
  cell 2 was made by main (`shared.new` at t.vow:19)
    1. main starts thread 1 (`task.start` at t.vow:20)
    2. thread 1 takes cell 2 (`shared.use` at t.vow:8, in `move` at t.vow:20)
    3. main takes cell 1 (`shared.use` at t.vow:8, in `move` at t.vow:20, in `task.start` at t.vow:20)
    4. main takes cell 2 (`shared.use` at t.vow:4, in `add` at t.vow:8, in `shared.use` at t.vow:8), and has to wait
    5. thread 1 takes cell 1 (`shared.use` at t.vow:4, in `add` at t.vow:8, in `shared.use` at t.vow:8), and has to wait
  main waits for cell 2, which was taken by thread 1 in step 2 (`shared.use` at t.vow:4, in `add` at t.vow:8, in `shared.use` at t.vow:8)
  thread 1 waits for cell 1, which was taken by main in step 3 (`shared.use` at t.vow:4, in `add` at t.vow:8, in `shared.use` at t.vow:8)
  order 9, after 0.01 s, with 1 change of the thread, and none with fewer fails (3 tried)
  again: vow test t.vow --filter test.transfers --order 1:1
```

- **The drawing** has a column for each thread, and one line for each step. `|` stands where a thread could go on and `:` where it waits; a column is empty before the
  thread begins and after it ends. The numbers are those of the steps below, which have the places. A story of one thread, one that is wider than 118 characters and
  one of more than 61 steps have no drawing here; `--json` always has it.
- **What it says when a test passes** is one of two different things: `all 312 orders` means that there are no others, and `200 orders, not all` that 200 of
  many passed.
- **A deadlock is exact**: no thread can go on, and none waits for a time. The report has each thread with the place where it waits, what for, and who has that.
  A test with one thread that waits for itself is found in the same way.
- **The line with `again`** runs exactly that order again, and prints the same steps. The numbers hold as long as the program stays as it is.
- **`--seed N`** makes other random orders, `--timeout S` ends the search for one test (30 s, as for a test that runs once), and `--shrink S` limits the time in which a failure is made simpler.
  A single order that takes longer than `--timeout` is a failure.
- **Which tests.** Those with parameters, and those that have neither threads nor channels, run as they always do. A test with threads that reaches the outside world (files, the network,
  the standard input, an `extern proc`) is refused with the way there (`E5070`), since that would not be the same in every order. Give it a fake ([`LIBRARY.md`](LIBRARY.md),
  `std/fake.vow`): what several threads do with a file of `fake.files` is then tried in every order, too.

**How it works.** The test runs in the reference interpreter of the compiler, one thread at a time. Another one gets its turn only before an operation that others can notice: on a channel or a cell, on a token,
sleeping, the start and the end of threads, a branch of a `par let`. What a thread does in between nobody else can see, because threads share nothing that changes except channels and tokens (sections 1 to 3
and 7), so these orders have every result that a run on a machine can have, but for what the limits below name. Every choice is a number: 0 goes on with the same thread, and
the same numbers are the same run.

Two searches take turns. One goes through all orders, and leaves out those that differ from an earlier one only in the order of operations that have nothing to do with
each other: threads that share nothing have one order, however long they are. The other gives the threads random ranks, and changes them at up to three places. Most mistakes need one change or two at the right places, and this
finds those early in a test that has too many orders. The failure is then tried with fewer changes of the thread, down to none, until none with fewer fails or the time is over.

**Time is made up.** It stands still while a thread can go on, and when all wait it jumps to the first limit. So a test that sleeps for an hour ends at once, and a deadline that is an hour
away is never over because the machine is slow. A thread that only asks a token or the clock again and again lets the others go first, and after a while the time moves on.

**What it finds.** [`mistakes.vow`](../crates/cli/tests/orders/mistakes.vow) has six mistakes that people make. Two of them hang in every run. The other four depend on the order, and none of them failed in 40 usual runs on 12 processors. With `--schedules`, for 20 different seeds, on a machine with much else to do:

| Mistake | Found in order | At the latest after | Changes of the thread | In 40 usual runs |
|---|---|---|---|---|
| Two cells, taken in different order | 4 to 9 | 0.39 s | 1 | 0 fail |
| A channel with room for two, which only its reader writes | 1 | 0.05 s | 0 | all hang |
| A sender that is given back too late, so the channel never ends | 1 | 0.09 s | 0 | all hang |
| A lost wake-up: who waits says so after it has looked | 8 or 9 | 0.32 s | 1 | 0 fail |
| Check, then act: two threads see the last seat | 3 to 9 | 0.43 s | 1 | 0 fail |
| A counter that is read in one step and written in another | 4 or 5 | 0.27 s | 1 | 0 fail |

The corrected programs pass in all their orders, 1 to 120 of them (`crates/lower/tests/schedule.rs`). The tests of channels, cells and groups in `crates/lower/tests` run in this way, too.

**What it does not show.**

- *All orders* are those of one test with the values it has: other values, or more threads, have others.
- A deadline is over only when all threads wait. That a computation takes longer than its deadline is not tried.
- The numbers of `std/random.vow` are the same in every order.
- What is printed is no operation that others notice, so the order of the lines of two threads is not tried in all ways.
- A test that does very much is slow in the interpreter, which is far slower than the program. After 100,000 operations on channels, cells and tokens in one order it counts as one that does not end.
- When `main` returns, the threads that were spawned go on in one order until they wait, and the time does not move any more.
- The orders are those of the operations. That the runtime does each of them right on a processor that reorders memory accesses is tested in another way ([`internals/threads.md`](internals/threads.md)).
