# How threads share the runtime

The trusted code that the rules of [`../THREADS.md`](../THREADS.md) rely on: the runtime
(`crates/backend/src/x86par.rs`; `a64par.rs`, which does the same on ARM64 Linux and macOS; and `wasmpar.rs` for WebAssembly), the allocator (`crates/lower/src/rt/shared.rs`) and channels
(`crates/lower/src/rt/chan.rs`). Each of the files begins with the details; this is the whole. A program that
reaches no `par let` with two calls worth it, no `spawn` and no channel has none of it:
its machine code is the one it had before threads existed. Times on this page were measured on 25 December 2026 unless it says otherwise.

**The pool.** The first `par let` that offers a call to other threads starts one thread for each processor the process may use
(`sched_getaffinity`; on macOS, that are on) less one. The thread that reaches a `par let` puts all calls but the first on a list of its own, makes the first call,
and takes the others back from the end of its list, one by one; a thread that has nothing to do takes them from the
beginning of anybody's list. When a call was taken, the owner waits for its result, and meanwhile helps the
thread that took it: it runs a call that is part of the one it waits for, and never another one. So a stack is
no deeper than it would be without threads, and `par let`s inside each other cannot deadlock.

**What a program may rely on.** One rule connects it with the machine: *what a thread did before it
handed something over is visible to whoever gets it.* Things are handed over by a call that is taken and its result
that comes back, by `spawn`, by a lock (channels, the shared part of the allocator, the
output), and by nothing else.

**Atomic operations on x86-64.** There loads are not reordered with loads, stores not with stores, and a load not with a store that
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

On ARM64 none of that comes by itself: [`arm64.md`](arm64.md#threads) has the same table with the order of each access.

**Atomic operations in WebAssembly.** The engine may run on any processor, such as one that shows the stores of a thread to the others
in another order. So a module may rely only on what the threads proposal promises: all atomic instructions happen in one order,
and when an atomic read sees what an atomic write of the same size wrote, everything that the writing thread did before is
visible to what the reading thread does after. Plain loads and stores promise nothing between threads: neither an order, nor that a word is
read whole. So every row is an atomic write that an atomic read sees, with the plain accesses on the right sides of the two:

| What | Written with | Read with |
|---|---|---|
| a call that is offered | plain stores, then `i64.atomic.rmw.add` on the list's word | `i64.atomic.rmw.cmpxchg` on that word, then plain loads |
| a call taken back or taken away | `rmw.add`, `rmw.cmpxchg` on the same word | |
| a result | plain stores, then `i32.atomic.rmw.xchg` of the state | `i32.atomic.load` of the state, then plain loads |
| a call for a thread of its own | plain stores, then `i32.atomic.store` of what the thread is to do | `i32.atomic.load` of it, then plain loads |
| what a lock protects | plain stores, then `i32.atomic.rmw.xchg` of the lock | `rmw.cmpxchg` or `rmw.xchg` of the lock, then plain loads |
| a thread falls asleep while another offers something | `i64.atomic.rmw.add` on both sides, each followed by an atomic look at what the other wrote | |
| an event of a channel | `i64.atomic.store` of the number, under the lock, then `memory.atomic.notify` | `memory.atomic.wait64` with the number seen under the lock |
| the header of a block, whose lowest bit another thread changes under the lock of the shared heap while the owner reads the size without it | `i64.atomic.store` | `i64.atomic.load` |
| how many full lists the store has, which is looked at before the lock is taken | `i64.atomic.store` | `i64.atomic.load` |
| whether a token was stopped | `i64.atomic.store`, under the lock of the token | `i64.atomic.load` |
| the size of the memory, and how often it grew | `i64.atomic.store` and `i32.atomic.rmw.add`, under a lock | `i64.atomic.load`, `i32.atomic.load` |
| the data that a program starts with | copied by the first instance, then `i32.atomic.store` | `i32.atomic.load`, before an instance runs anything |

The rows with the event, the header, the store and the token are words that are read without the lock under which they are written. The runtime
library accesses them with `LoadWord` and `StoreWord` of the IR. On x86-64 those are the `mov` that was there before, since a plain load and
store of an aligned word are whole and ordered; in WebAssembly they are atomic. An access of 16 bytes has no such promise on any
processor, so the optimiser has two instructions of its own for these words (`LoadShared` and `StoreShared` in `mir.rs`), which the passes
for loads and stores do not know. Each happens where the program has it and as often. A loop that asks `task.flag` reads the word in every round, also when
nothing in the loop writes to memory, and what one read gave is not taken for the next one. Such an access is never half of a pair (`slp.rs`) or
part of a vector loop, and no store before it is left out because of one behind it. Up to 0.2.1 the read was a load like others for the pass that moves
loads out of loops, so a loop that wrote nothing asked once and could miss that it was stopped.

The optimiser treats every such operation, and a `Par` and a `Spawn`, as one that may read and
write all memory: no load or store moves across it, and nothing that was read before is
assumed to hold after it. Between two of them a thread's loads and stores are
optimised as if it were alone, which is right because no other thread may touch what it
touches.

**Waiting for a channel.** A thread that finds a channel empty or full gives the lock back and looks at the number of the event for a
microsecond or two. Only if that has not changed it counts itself among those who wait, and sleeps. So a value for a thread that
is only looking costs its sender no call of the system: 3 million numbers through a channel with room for 256 took 1.3 s on Linux
(ARM64, in a virtual machine on an Apple M4) when each thread counted itself at once, and take 0.1 to 0.2 s.

**Memory.** Each thread takes blocks from and gives them back to lists of its own, without atomic
instructions. A block may be freed by another thread than the one that allocated it: it goes into the lists of the one
that frees it. Full lists go to a store that all threads share, under a lock, about once in 32 KiB of
blocks. A thread first gets back from it what it put there itself, and what others put there when the
store holds more than half of the memory in use; so what one thread only allocates and
another only frees goes round, and the memory of such a pair does not grow. The price of lists that are not shared:
a program with threads may use up to twice the memory of its largest live data, and 64 KiB for each thread
and size of block.

Blocks from 1 KiB to 256 KiB stay with the thread that frees them, too, in a list for each of 64 classes of sizes, and
the thread looks there before it goes to the shared heap. A request is rounded up to the size with which a class begins, at most an
eighth more, so any block of the class will do. A thread keeps at most 4 MiB in this way, or its part of a quarter of the heap if that is more.
When it has more it gives half of it back in one go, the largest blocks first. `bench/threads/blocks.vow` replaces buffers of 1 to
32 KB: on an Apple M4, eight threads take 1.5 times the cycles of one for it, and took 12 times as many when
each of these requests needed the lock.

Blocks from 256 KiB to 2 MiB go into lists that all threads have in common, with a lock of their own that is held for a few instructions.
A block that one thread frees is there for the next request of any other, if it is at most an eighth larger than that asks for; up to four blocks
of each of two classes are looked at, and a request that finds none gets a block of its size from the shared heap. These lists have at most a quarter of what the program holds
in blocks of these sizes at that time, or 4 MiB for all threads together if that is more. So they become shorter while a program frees what it has:
four threads that fill and free 1.2 GB in blocks of 1 MB have 4 to 9 MB afterwards, in blocks of 300 KB 9 to 11 MB, and without these lists 3 to 4 MB.
Six threads that replace buffers of 320 to 800 KB made 76,000 to 120,000 `futex` calls in 600,000 rounds on x86-64 while each of these
requests needed the lock of the heap; now it is 8,000 to 17,000, and 201 ms of processor time, where it was 736.

Larger requests go to the shared heap under its lock. Whoever asks for so much also writes to it, and that takes longer: four threads that replace buffers of 3 to 6.5 MB and write all of each
wait for the lock of the heap 3 to 5% of the time (sampled every 0.1 ms on 8 virtual processors of an AMD EPYC with a load of 16 to 25), and with buffers of 1 to 1.5 MB, which have the lists above, it is no less.

**`bench/threads/trees`** does not wait for the lock either. Four threads execute as many instructions as one (4,396 M and 4,400 M), so nothing spins. The lock of the heap is 0.8 to 1.8% of the
time of the threads; 3 to 9.5% they wait at the ends of the 13 parallel steps of the program, and 2 to 6.5% they have no work. (C waits 1 to 1.4% there, and Rust 2%: they take three times as long for the same
work, so the same waits are a smaller part.) The steps with small trees get 2.5 to 3.2 times as fast with four threads, and the one with four trees of 4 MB each 1.6 times: the processor's last cache has 8 MB. The cycles
in user mode grow by 15 to 20% from one thread to four, in C by 25%.

**When the system has no more memory**, the thread that needs some gives back all that it has for later, the common blocks and the whole store, and looks again,
at every free block. `MemGrow` yields -1 for that; the program ends only if this does not help. What is asked for then is what the program needs: single blocks where
there is no room for the 64 KiB from which a thread cuts small ones, and the size itself, not the one to which it is rounded up.
So this is what "out of memory" says: no free block that is large enough is left with that
thread, in the store, or among those of 256 KiB and more. Lists that another thread has of its own stay with it, because taking from them would
need a lock for each allocation: for each thread that is at most two batches of each small size, a region of 64 KiB, and the blocks below 256 KiB
that it may keep. And free blocks that lie apart are not put together. A program that frees every sixth of 2,000 blocks of 60 KB and then asks for 300,000 of 64 bytes needs 124 MB,
where it needed 143. None of this costs anything as long as there is memory: `trees.vow` executes as many instructions as before.

The memory grows from any thread;
the size is stored before an address behind the old end is given out.

**Memory goes back to the system** in programs for Linux, macOS and FreeBSD, with threads or without (`crates/lower/src/rt/back.rs`). Each time 16 MiB
became free, the pages inside of all free blocks from 1 MiB on are given back, with `madvise` (`MADV_DONTNEED`) or, on macOS and FreeBSD, with a new mapping in
their place: `MADV_FREE` leaves them in what the system says the program uses. A program that fills 16 vectors of 32 MB and drops them has
1 MB afterwards on macOS and 2 MB on Linux, where it kept 490 and 520 MB. Getting pages back costs time: filling and dropping one array of
96 MB again and again takes four times as long if that happens in every turn. So there is a budget: for each byte that was given back and is needed
again, 4 ns have to pass before more is given back, and it may be overdrawn by three quarters of the heap. What is allocated counts as needed again, up to what
was given back, but for what the heap grew by, which is new memory. Vectors that grow by copying free blocks on the way and need them again. So that this does not use
up what is needed when they are dropped, a program that grows gives memory back only if the budget could still pay for all of it being needed again. It counts as growing until less is
in use than before that last became more, or less than a quarter of the heap. The time since it was last looked pays for what was needed again since then:
a program that fills and drops a large block after each pause has given it back in each pause. Of 60 programs whose arrays grow by a quarter, by half or to twice the size, up to 192 MB and in different orders, 26 kept
200 MB and more before this rule after they had dropped everything, and now none keeps more than 13 MB. A loop that fills and drops its whole heap in each turn gets it again once at the start, and then once in 16 s for 4 GB. A program that drops
all it has at the end pays nothing. One that builds 256 MB, drops them, and at once does the same again keeps them the second time. What the budget refuses stays with the program until another 16 MiB become free after that time, or until it waits. On an Apple M4, against a compiler that never gives memory back:

| Program | Time | Pages from the system |
|---|---:|---:|
| one array of 4 GB, filled and dropped 40 times | the same | 250,000 and 250,000 |
| 128 vectors of 8 to 16 MB, one replaced by another 1500 times | 3% more | 223,000 and 107,000 |
| 16 vectors of 16 MB, which grow and are dropped together, 60 times | the same | 88,000 and 18,000 |

"The same" is within the 3% by which runs differ. The first program fills its array with 0 in the first turn, which touches no page. The memory is given back with the lock of the heap held.

**While a program waits** the memory of its small blocks goes back, too (`crates/lower/src/rt/rest.rs`). To put blocks of 32 bytes together takes as long as freeing them did, so
this is not done while there is work. Before a thread waits for a pipe, a channel, a token, a time or several sockets, it looks whether 16 MiB or more could go back. If so, it first waits for at most 50 ms, or 10 ms if it
waits for a time. When nothing has come by then, it puts free blocks together. After that the pages inside of all free blocks from 128 KiB on go back. Then it waits as it would have.

A rest uses only time that nobody wants. It works in portions: 2,048 blocks put together, or 32 KiB of them with threads, or 4 MiB of pages given back, which takes half a millisecond with pages of 4 KiB. After each portion it
looks whether something has come and at the clock, and it goes on in the list where it stopped. A wait that has a limit keeps it: a rest uses at most half of the time, and the last wait ends at the time that was asked for, by the
clock. After a rest there is none for 32 times as long as it took. One that was stopped begins again later, if 2 MiB or more may be left; where the pages have gone back already it is quick. A rest asks for no memory, because a request may have to put all small blocks together first.

With threads each portion is one hold of the lock of the heap. The waiting thread looks after its 50 ms, and in each portion, whether another one has used the heap since. If so it stops, and tries again after twice the time, up to 1.6 s. It
stops, too, when another thread waits for the lock, and it does not wait for the lock itself before it knows that it is quiet.
Without that rule the idle threads of a server would take the free blocks, and the lock, from the one that works. What the other threads have in lists of their own stays with them until they wait. A thread that has never allocated does not rest.

A read may be one that must not wait, whoever has said that of the file. So there is a rest only before a read from a pipe that waits, and the system is asked for both (`fstat` and `fcntl`) when 16 MiB or more could go back. There is none before a read
from a terminal or a socket or before a connection is accepted, which can have a limit that a program does not see, and none before a read on Windows, which does not say whether a pipe waits. `http.serve` waits for several sockets. Pipes have this because a language server or an MCP server waits for the next message at one, often for hours.

On 8 virtual processors of an AMD EPYC, Linux 6.8, with a load of 4 to 12:

| Program | after the peak | later, before | later, now |
|---|---:|---:|---:|
| a tree of 128 MB in blocks of 32 bytes three times, then `time.sleep` for 4 s | 135 to 201 MB | the same | 2 to 4 MB |
| the same, then 0.1 s of sleep again and again | 168 to 184 MB | the same | 2 MB after five of them |
| `http.serve` with 4 threads, six requests that each need 64 MB | 119 to 128 MB | 128 MB after 4 s | 4 MB after 0.2 s |

Requests that follow each other take as long as before, and the first large one after a rest 20 to 30 ms longer, for 11,700 page faults. WebAssembly has none of this: a module cannot give memory back.

**Tokens and groups** (`crates/lower/src/rt/task.rs`, which begins with the details; [`../THREADS.md`](../THREADS.md), section 7). A token is a block with a lock, a word that says whether it was stopped, and
two lists: its children, and those who wait. They need nothing from the machine that channels do not need. A thread that waits for a channel or a token sleeps at the event of
the channel, and has put that event into the list of the token first. Who stops the token writes the word, and then makes each event in the list happen. The thread reads the word with
the lock of the channel held, after it counted itself among those who wait: so it sees the word, or the event happens after it read the event's number, and `futex` returns at once. That is the
last row of the table above with the token in place of a value. A thread that waits for a descriptor sleeps in `poll`, with one end of a pipe as a second descriptor: the other
end is closed when the token is stopped, which nobody can miss, at whatever time it looks. The pipe is made when somebody waits in this way for the first time. Locks are taken from a parent to its
children to channels, and never the other way round. The threads of a group are those of `spawn`. Each has a sender of a channel through which nothing is sent, and gives it back when its call has returned; the caller waits until the last one is back.

**Output.** What a program prints is held back in one buffer, under a lock that a print takes once. So a line that
is printed by one call stays whole, and one that is put together from several prints may not: make the text first,
then print it. The buffer is written before anything that may wait, as without threads.

**The end.** `main` returning, memory running out, a stack that overflows and an abort end the process with all its threads
(`exit_group`), from whichever thread. The one that does it takes the lock of the output, writes what is held back,
and never gives the lock back, so that it is written once and nothing comes after it. Every stack has
the size that the calls of the program need, if that has a bound (`crates/backend/src/stack.rs`), else that of the first one (on ARM64 at most 256 MiB), a page below it that cannot be touched (128 KiB on ARM64), and a second stack for the
handler that reports the overflow.

**In WebAssembly** the same runtime is written again in `wasmpar.rs`, which begins with the details. What is different:

- *When.* A module has threads when its program reaches a `spawn` or a channel, or a `par let` and was built with
  `--threads`. Every other module is, byte for byte, what it would be if there were no threads.
- *Instances.* Every thread is an instance of the module in a worker of its own. What belongs to one thread is in globals and
  locals; the memory is shared. The runtime's words lie below the program's memory, whose addresses the emitters move up by a constant,
  so nothing that a program computes reaches them, and the program's memory grows at its end.
- *The size of the memory.* An engine may tell an instance late, or never, that another thread made the memory larger, and then
  a valid access traps. So each instance compares a shared count of the growths with the one it has seen wherever it may get an address from another thread:
  after it took a lock, when it begins a call, after it waited for a result, and in an export with an `i64` argument. If they differ, `memory.grow` with 0
  brings its size up to date. An engine may also go wrong when an instance is made while the memory grows. So a host makes one with the
  lock held under which the memory grows. `wasmpar.rs` ("A size that is out of date") says which engine does what.
- *Threads.* An instance cannot start another. It asks the host (`wasi.thread-spawn`, as in the proposal wasi-threads). A thread that
  is done sleeps in the module until the next `spawn` needs one. The host may forbid a thread to sleep, as a browser forbids
  a page's own. Such a thread makes all calls of a `par let` itself, and goes on looking while it waits for a lock.
- *The host* is `web/vow-threads.js` and `web/vow-worker.js`. The thread that loaded the program calls its `extern proc`s and writes its output, which
  the others put into a ring in shared memory under a lock that a print takes once. While it waits for a lock of the program it only empties the ring and
  calls nothing of the page's, which could call the program: that has stopped in the middle of the allocator.
- *Sockets* are the host's, too (`web/vow-net.js`). An operation that has to wait is a promise there, and the thread that asked sleeps until the host writes the
  result. Only the standard input is read by the worker itself. A program that opens a socket is lowered with the allocator
  for threads and gets a module with threads: a host cannot wait on its own thread.
- *The end.* As above, the thread that ends the program takes the lock of the output for ever. Then the host ends the workers. Not every
  engine is able to end one that sleeps: so a thread tells the host where it is about to sleep (`vow.sleeping`), and is woken and leaves.

**What was tested.** `crates/backend/tests/par.rs` compares random programs with nested `Par`s with the interpreter, natively and
in WebAssembly, and runs locks, events and growing memory from many threads.
`crates/lower/src/rt/shared/tests.rs`, `crates/lower/tests/chan.rs` and `task.rs` run the allocator, channels and tokens in the interpreter,
which interrupts threads at any memory access in an order given by a seed. The programs of `chan.rs`, `shared.rs` and `task.rs` also run in every order of their operations, or in many
([`../THREADS.md`](../THREADS.md), section 8). `crates/cli/tests/parallel.rs` has whole programs: 15 million
forks, more branches than processors, random pauses, faults, signals, the end of the program while threads
work, on one processor and on several; and all of them as WebAssembly in Node, Bun and Deno. `crates/cli/tests/wasm_threads.rs` tests what a program in
JavaScript may do with such a module, `crates/cli/tests/browser/queens.mjs` a page. The order of memory accesses cannot be tested by running modules on
x86-64, which hides most mistakes. So `crates/backend/tests/common/race.rs` is a machine that runs a module, interrupts its threads in an order given by a
seed, and stops when two threads access the same bytes, one of them writes, and no chain of atomic accesses
is between the two, or when one accesses memory that another one got and whose size it has not asked for. (`crates/backend/tests/wasm_threads.rs` does
such accesses in the engines, too.) Without such a race a module does the same as if all its accesses were atomic. The runtime, the allocator and
channels run on it in thousands of orders. Mutations of the runtime (a lock left out, a wake-up left out, an instruction
without its `lock` prefix, a result announced too early, a plain store in place of an atomic one) and of the host were planted to see that these tests fail.
