# Threads

Reference and guide text for part F of version 2, in the style of `LANGUAGE.md` sections 5
and 9. Each section gives the rule, why it is sound, and what checks it.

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

1. **Meaning.** `par let x = f(a), y = g(b); e` means what `let x = f(a); let y = g(b); e` means.
   A compiler may produce the code of the second for the first, and for WebAssembly this one
   does.
2. **A branch is a call that can run on its own** (`E2530`): of a `fn` or `proc` declared with a body, or
   of a variable of function type, with all arguments. It is not a constructor, a `builtin` or an
   `extern proc`: write a `fn` that calls it.
3. **All arguments of all branches are evaluated first**, from left to right, before any
   branch starts. A proc call in an argument is hoisted to before the whole statement (5.7).
4. **A branch does not mention the result of an earlier branch**, neither in its call nor in its
   type (`E2531`).
5. **What one branch borrows no other branch consumes** (`E2532`). A branch borrows the roots
   (types.md, section 4) of what is passed for the `ref` parameters of its call, from the start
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
mark has no meaning for typing, reduction or equality: two terms that differ in marks are
equal, and nothing the kernel or the second checker knows about a term depends on one. No axiom and no
rule about parallel evaluation is added to the logic.

**Why it is sound.** That the meaning is the same has to be shown for the compiled program. Take two
branches `f(a)` and `g(b)` whose arguments are values.

- *Memory a branch can change or free* is reached from a linear value it owns: every block has one
  owner, and in place updates and `free` consume it (9.6). The linear values that `f(a)` owns are
  those among `a`, what it makes, and what those contain. Each was consumed when the arguments were
  evaluated, so by the rules of 9.5 the same value is not an argument of `g(b)`, and rule 5 says
  that `g(b)` does not borrow it or a part of it. Results of earlier branches could only be reached through
  their names, and rule 4 excludes that.
- *Memory both can reach* is reached through borrowed values. A borrowed value is only read:
  no builtin changes a value it borrows, except the counters inside a channel, which are read and
  written under a lock (section 3). The variable that owns it lives in the frame of the caller, or
  of a caller of that, and it is not consumed before the statement ends: not by a branch, by
  rule 5, and not by the caller, which waits.
- *The runtime library* has state of its own: the free lists of the allocator, the counters and
  the output that is held back. Section 5 says how threads share it.

So no memory is written by one branch and read or written by the other, their steps commute, and
the effect on memory of any interleaving is that of one after the other. The waiting at the end
makes everything a branch wrote visible to the caller.

**What checks it.** Rules 2, 4 and 5 are checked by the ownership checker (`crates/linear`), which sees
the elaborated term. The second checker (`crates/recheck`) checks rules 2 and 4 again, on its own
(`E2538`). It does not check rule 5, as it does not check the other rules of ownership (9.5): that `E2532` is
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
4. `vow build --target wasm` rejects a program that can reach a `spawn` (`E3050`): a WebAssembly module
   has one thread, and running the call to its end first would be another program.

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
thread that was spawned to reach the rest of the program.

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
// native only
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
   forgets one: the other side always learns that nobody is left, even when a thread returns early.
   After `refused` every later `send` is refused, and after `closed` every later `recv` says `closed`.
3. **Sharing.** `send` and `recv` borrow their end. Two branches of a `par let` may use the same one at the
   same time; a thread that is spawned gets one of its own.
4. **Values do not stay behind.** `chan.stop` returns `stopped` only for a receiver that is not the last one or when
   the channel is empty. From the first `stop` of the last receiver on, sends are refused, so the
   number of values left only falls. The type of `chan.stop` makes the caller say what happens to each. When the
   program ends while threads still run, what they and their channels hold goes with it.
5. `vow build --target wasm` rejects a program that can reach a channel (`E3050`), because an end of it is
   of no use without a second thread that could be waited for.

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

### Servers: `http.serve`

`http.serve(l, threads, limits, answer)` takes connections from the listener `l` on `threads` threads and answers the
requests of each with `answer`, which returns `http.Step.go(c)` or, to end the server, `http.Step.stop(c)`.

```vow
import "std/http.vow";

proc answer(w: http.Waiting, q: http.Request) -> http.Step {
  http.drop_request(q);
  http.Step.stop(http.respond(w, http.text(200, "hello, and good bye\n")))
}

proc run(l: net.Listener) -> i64 {
  match http.serve(l, 16, http.limits(), answer) { ok => 0, error(code) => code }
}
```

- **A client that is slow holds one thread**, for as long as `limits` lets it, and nobody else waits for it while
  another thread is free. So `threads` is the number of clients that are served at once: choose it
  for them, not for the processors. When all threads are busy, connections wait in the queue
  of the system, and the memory of the server stays within what `threads` requests need.
- **The threads share nothing.** `answer` gets the connection and the request and, being a function, holds
  nothing else. For state that all requests use, spawn a thread that owns it, and let `answer` send that
  thread a message with the sender for the reply in it. A database connection for each thread, and more, needs a
  loop of your own around `net.share_listener`, `net.accept` and `http.converse`.
- **After `stop`** no connection is accepted; those that are open are served until their client is done
  or a limit is reached, and then `http.serve` returns.

## 5. How threads share the runtime

This section is about the trusted code that the rules above rely on: the runtime
(`crates/backend/src/x86par.rs`), the allocator (`crates/lower/src/rt/shared.rs`) and channels
(`crates/lower/src/rt/chan.rs`). Each of the files begins with the details; this is the whole. A program that
reaches no `par let` with two calls worth it, no `spawn` and no channel has none of it:
its machine code is the one it had before threads existed.

**The pool.** The first `par let` that offers a call to other threads starts one thread for each processor the process may use
(`sched_getaffinity`) less one. The thread that reaches a `par let` puts all calls but the first on a list of its own, makes the first call,
and takes the others back from the end of its list, one by one; a thread that has nothing to do takes them from the
beginning of anybody's list. When a call was taken, the owner waits for its result, and meanwhile helps the
thread that took it: it runs a call that is part of the one it waits for, and never another one. So a stack is
no deeper than it would be without threads, and `par let`s inside each other cannot deadlock.

**What a program may rely on.** One rule connects it with the machine: *what a thread did before it
handed something over is visible to whoever gets it.* Things are handed over by a call that is taken and its result
that comes back, by `spawn`, by a lock (channels, the shared part of the allocator, the
output), and by nothing else.

**Atomic operations.** On x86-64 loads are not reordered with loads, stores not with stores, and a load not with a store that
follows it in the program; an instruction with the `lock` prefix, and `xchg` with memory, is
atomic and a full barrier; all processors see stores in one order. (Intel SDM volume 3, section 9.2; AMD's manual, volume 2, section
7.2.) From that:

| What | Written with | Read with | Why it suffices |
|---|---|---|---|
| a call that is offered | plain stores, then `lock add` on the list's word | `lock cmpxchg` on that word, then plain loads | the stores come before the `lock add`, and who takes the call has read the word after it |
| a call taken back or taken away | `lock xadd`, `lock cmpxchg` on the same word | | all changes of one word have one order, so exactly one of the two gets it |
| a result | plain stores, then `xchg` of the state | a plain load of the state, then plain loads | stores keep their order, and so do loads |
| what a lock protects | plain stores, then `xchg` of the lock | `lock cmpxchg` or `xchg` of the lock, then plain loads | as above |
| a thread falls asleep while another offers something | `lock add` on both sides, each followed by a look at what the other wrote | | store then load is the one order that x86-64 does not keep by itself, and the barrier between them does: one of the two sees the other |
| an event of a channel | the number changes under the lock, then `futex` wakes | `futex` compares the number with the one seen under the lock, and sleeps, in one step for the kernel | whoever saw the old state saw the old number, so it either does not fall asleep or is woken |

The optimiser treats every such operation, and a `Par` and a `Spawn`, as one that may read and
write all memory: no load or store moves across it, and nothing that was read before is
assumed to hold after it. Between two of them a thread's loads and stores are
optimised as if it were alone, which is right because no other thread may touch what it
touches.

**Memory.** Each thread takes blocks from and gives them back to lists of its own, without atomic
instructions. A block may be freed by another thread than the one that allocated it: it goes into the lists of the one
that frees it. Full lists go to a store that all threads share, under a lock, about once in 32 KiB of
blocks. A thread first gets back from it what it put there itself, and what others put there when the
store holds more than half of the memory in use; so what one thread only allocates and
another only frees goes round, and the memory of such a pair does not grow. The price of lists that are not shared:
a program with threads may use up to twice the memory of its largest live data, and 64 KiB for each thread
and size of block. Requests above 1008 bytes go to the shared heap under the lock. The memory grows from any thread;
the size is stored before an address behind the old end is given out.

**Output.** What a program prints is held back in one buffer, under a lock that a print takes once. So a line that
is printed by one call stays whole, and one that is put together from several prints may not: make the text first,
then print it. The buffer is written before anything that may wait, as without threads.

**The end.** `main` returning, memory running out, a stack that overflows and an abort end the process with all its threads
(`exit_group`), from whichever thread. The one that does it takes the lock of the output, writes what is held back,
and never gives the lock back, so that it is written once and nothing comes after it. Every stack has
the size of the first one, a page below it that cannot be touched, and a second stack for the
handler that reports the overflow.

**What was tested.** `crates/backend/tests/par.rs` compares random programs with nested `Par`s with the interpreter, natively and
in WebAssembly, and runs locks, events and growing memory from many threads.
`crates/lower/src/rt/shared/tests.rs` and `crates/lower/tests/chan.rs` run the allocator and channels in the interpreter,
which interrupts threads at any memory access in an order given by a seed. `crates/cli/tests/parallel.rs` has whole programs: 15 million
forks, more branches than processors, random pauses, faults, signals, the end of the program while threads
work, on one processor and on several. Mutations of the runtime (a lock left out, a wake-up left out, an instruction
without its `lock` prefix, a result announced too early) were planted to see that these tests fail.

## 6. Limits

- Deadlock is possible with channels (section 3). It is not with `par let` alone.
- A `par let` helps only when its branches do enough work. The compiler makes plain calls of one in which at most one call can take
  long: of functions without a loop and without calls. It knows nothing else about how long a call takes.
- Blocks above 1008 bytes (large arrays, long strings) are allocated and freed under one lock. A program whose
  threads do little else does not get faster with more of them.
- Measure what threads bring with 1, 2 and 4 processors (`taskset -c 0-3`); `bench/RESULTS.md` has two programs.
- Up to 1024 calls can be on offer in one thread; a `par let` that finds no room makes its calls in order.
- The number of threads of the pool is that of the processors at the first `par let`. A process that
  is limited to a share of the time of the processors (a container with a quota) still gets one for each it may run on.
- Threads that were spawned have no priority over the pool, nor the reverse; the system shares the processors.
- Nothing is freed for a thread that still runs when `main` returns.
- A message type cannot contain an end of a channel for messages of its own type: a data type may occur in
  its own fields only directly and as the element of a vector (`E2010`).
