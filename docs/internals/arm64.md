# Native code for ARM64

`vow build --target macos-arm64` and `--target linux-arm64` make programs for ARM64, on every machine and
without an assembler, a linker or `codesign`. `--target windows-arm64` uses the same code; what differs there is in [`windows.md`](windows.md#arm64). A program does the same there as on x86-64 Linux, byte
for byte: what it prints, its error numbers, its exit status, and how it ends when the stack or the
memory runs out. On Windows it ends as `windows-x86_64` does, for example with the status `0xC00000FD` when the stack runs out. Times on this page were measured on 24 and 25 December 2026 unless it says otherwise.

## Guide

- **macOS** needs version 11 or later, the first for ARM64; the tests ran on version 27. The program is one
  file that uses nothing but `libSystem`. It has an ad-hoc signature, which says what the bytes are and not
  who made them: after a change to the file the kernel refuses to start it (`codesign -f -s - FILE` signs it
  again). A file that comes from the network through a browser is in quarantine; Gatekeeper then wants a
  signature with a name, which Vow does not make.
- The first start of each new executable takes macOS about 0.2 s, in which it looks at the file.
  `vow run` pays that whenever it builds, and `vow test` once for each test.
- **Linux**: a static executable for kernels with pages of 4, 16 or 64 KiB. It needs nothing of the system
  but the kernel.
- `--no-opt` goes through the same emitter without the optimising passes, with a check of every address
  and divisor. (x86-64 has an emitter of its own for that, `x86.rs`.)

### What of macOS shows through

| | |
|---|---|
| names of files | the usual file system takes `a` and `A` for the same name, and refuses names that are not UTF-8 (error 84) |
| paths | at most 1023 bytes, not 4095 (error 36) |
| `/proc` | is not there. `std/env.vow` works all the same |
| lists of directories | `.` and `..` come last; Linux promises no order either |
| time of a file | up to the year 2262 |
| `O_PATH`, `O_TMPFILE` | errors 22 and 95; no module of the library uses them |
| processors | a program cannot be kept to some of them, so the pool of `par let` has a thread for each |
| the end of listening | wakes an `accept` with a time limit or a token within 20 ms, one without at once |
| the memory | is limited by that of the machine. There is no `ulimit -v`, so `vow test --memory` builds the limit into the test |

## How it works

`crates/backend/src/middle.rs` runs the passes of the optimiser as for x86-64, with other `Traits`, and `vector.rs` puts vector
loops in front of scalar ones ([below](#vector-loops)). Then:

1. `a64twins.rs` looks for branches whose two sides are the same but for the values they work on, as in a heap that moves up the
   smaller of two entries. One side is enough, with `csel` in front for up to four values, all of them integers: `csel` takes no
   others. That runs nothing that would not have run: one of the sides always did.
2. `a64low.rs` gives the graph the forms of the processor. An address of ARM64 is a register and
   either a constant or another register, not both, so `memory + base + constant` becomes a pointer that
   all accesses to an object share, and that moves out of the loops in which the base stays the same. Constants
   that no instruction holds go to registers. A shift, a product or a comparison that only one other
   instruction uses becomes a part of that one (`madd`, `add x, y, z, lsl 3`, `ubfx`, `csinc`).
3. `ra.rs`, the allocator of x86-64, gives values registers. What it has to know of a machine is a `Machine`:
   the registers, which a call destroys, and what each instruction wants where.
4. `a64opt.rs` writes the instructions, with the assembler in `a64.rs`.
5. `a64rt.rs` puts the runtime around them: the start, the memory, the output that is held back, the
   operations of the system, the ends. For macOS `a64mac.rs` translates each of these into functions
   of `libSystem`.
6. `elf.rs` or `macho.rs` makes the file.

**Same results.** `fmadd` rounds once where the program rounds twice, so products and sums of floats are
never joined. A division by zero gives 0 on ARM64 and does not trap, so code with checks (`--no-opt`, and
programs with axioms of their own) compares the divisor first and ends with `SIGFPE`. Shifts
take the amount modulo 64 on both. A NaN keeps other bits than on x86-64, which a program cannot see:
they are made canonical at `f64.to_bits` ([`FLOATS.md`](../FLOATS.md)). A conversion to `i64` saturates as the language says.

**Ranges.** An instruction reaches only so far: `b.cond` 1 MiB, `b` and `bl` 128 MiB, `tbz` 32 KiB, `adrp` 4 GiB,
a load some KiB. The functions of `a64.rs` that encode an immediate panic when it does not fit, and callers ask
first. A reference to a label starts short, and `Asm::finish` makes those longer that do not reach, until all
do; the longer forms destroy `x16`, which holds no value where a label is referred to.

**The language of the system.** `SYS_TABLE` has the operations with the numbers, flags and layouts of x86-64 Linux, and the standard
library is written for them. ARM64 Linux lacks the older calls (`openat` for `open`) and has another `struct stat`.
macOS has other numbers for nearly everything, so `a64mac.rs` turns operands and answers
into those of the table. Its first lines list where the systems do different things, not only name them differently.
Which of several errors of a name is reported was the longest list: after an error the
runtime looks at the name again and finds the one that Linux reports first. The interpreter's
`World` is the reference, and was itself compared with a Linux kernel.

**macOS files.** The loader fills the pointers to the functions of `libSystem` in a segment that is read-only
afterwards (chained fixups, bound at the start). There are no raw system calls: Apple changes their numbers. The
signature is a CodeDirectory with the SHA-256 of every page of 4 KiB, marked as made by the linker, so that `codesign` and
`strip` may replace it.

**`vow run` on macOS.** On Linux `vow run` starts the file that it has already deleted, through `/proc/self/fd`. macOS
starts only files with a name, and kills a program whose file goes away while it starts. So there the program deletes its
file itself as the first thing it does (`Options::deletes_itself`), and nothing is left however it ends. Linux kills the
tests of a `vow test` that is killed (`PR_SET_PDEATHSIG`); on macOS a shell at the end of a pipe does it
(`crates/cli/src/host.rs`).

## Speed

CPU cycles of the whole process relative to `clang -O3` (Apple clang 21) on an Apple M4, the least of 11 runs of `bench/run.py`.
Below 1 is faster than C.

| program | cycles | instructions | why |
|---|---:|---:|---|
| `sieve` | 1.11 | 1.38 | clang writes the loop that strikes numbers out four times |
| `matmul` | 1.07 | 1.27 | both do several turns at once in general registers: NEON has no product of 64 bits |
| `wordcount` | 1.06 | 1.13 | |
| `mandelbrot` | 1.07 | 1.08 | |
| `saxpy` | 1.03 | 1.05 | NEON in both |
| `blur` | 1.01 | 1.07 | NEON in both |
| `editdist` | 1.00 | 1.07 | |
| `queens` | 0.99 | 0.99 | |
| `maps` | 0.96 | 1.72 | |
| `json` | 0.95 | 0.94 | |
| `path` | 0.94 | 1.10 | both take the smaller child in the heap with `csel` |
| `nbody` | 0.88 | 0.95 | both compute two coordinates at once |
| `sorting` | 0.75 | 1.07 | |
| `vm` | 0.60 | 1.34 | Vow puts a copy of the dispatch behind each instruction of the machine; clang goes back to one |
| `wc` | 0.31 | 0.26 | NEON in Vow |
| `trees` | 0.26 | 0.18 | the program takes blocks from lists of its own; C calls `malloc` and `free` for each node |
| `life` | 0.09 | 0.13 | NEON in Vow |
| geometric mean | 0.71 | 0.82 | before narrow sums 0.73 and 0.84, before pairs and saves 0.74 and 0.89, before there were vector loops 1.24 and 1.48 |

`bench/results/arm64.json` has the numbers, also of the tuned ports and of Rust, and [`bench/RESULTS.md`](../../bench/RESULTS.md#arm64-24-december-2026)
shows them. They include the kernel's share of each process, unlike those from Linux.
Where the table gives no reason, nobody has looked for one. Runs differ by a few percent, those of `sieve` by half: it waits for memory, and
its cycles change with what else the machine does. Its median was 1.08 of that of C on a quiet machine
and 1.12 on a busy one, where the least of 12 runs was 1.20.

What changed most with pairs, saves and `chosen_sums` (a choice of what is added to a variable of a loop comes before the sum), in 40 runs of the
compiler before and after, one after the other: `nbody` 1.00 to 0.88, `sieve` 1.17 to 1.08 (medians of 200), `wordcount` 1.08 to 1.06, `maps` 0.99 to
0.97 and `sorting` 0.77 to 0.75. No program became slower by more than 0.5%.

Tried and left out: small counted loops written out two to four times. `matmul` gained a third, which pairs of registers bring as well,
`bigint` 4%, and `ordmap` lost 5%, for 200 lines that would have to be trusted.

## Words that were just stored

Two loads of words next to each other become one `ldp`, unless one of the words was stored shortly before (`recent.rs`). An M4 hands a word that
was just stored on to `ldr` at once, and to `ldp` after about seven cycles, also if `stp` stored both:

| in each round | ns |
|---|---:|
| `ldr`, `ldr`, add 1, `str` of the first word | 0.25 |
| `ldp`, add 1, `str` | 1.70 |
| `ldp`, add 1, `stp` of both | 1.71 |
| `ldp`, 16 additions that wait for each other, `str` | 5.26, and 3.88 with two `ldr` |

`vec.push` in a loop is the usual case: it reads the length and the capacity, and stores the length. It takes 6.3 cycles and not 8.0 now, and `deque` in
`bench/apps` takes 17% fewer (the median). A store counts if it is earlier in the block or in the same innermost loop, at the same distance from the same value.
Values that become each other at jumps are the same value here, because a vector that grows may move. Of 41 programs in `bench/`, 31 stay the same
to the byte.

## Values around rare calls

As on x86-64, a value may be in a register that calls destroy, if they are rare: `Alloc::saves` lists the registers to store in front
of a call and to load again behind it, and `Gen::save_around` does that. A constant is not stored but made again.

A call keeps the lower half of `v8`-`v15` only. So a register has one of three properties for the allocator (`Machine::lost`,
`Machine::halves`): calls destroy it, keep it, or keep it for a float and destroy it for a pair. `Fixed` asks for the kind of the value.
On ARM64 a value in memory costs an instruction for each use, while on x86-64 it is often a part of one that is there anyway,
so more is gained here: `wordcount` executes 10% fewer instructions, `maps` 7% and `sorting` 2%, for 2%, 3% and 3% fewer cycles.

## Threads

`crates/backend/src/a64par.rs` does what `x86par.rs` does, step by step: the same blocks, records, queues and pool
([`threads.md`](threads.md)). `x29` holds the address of the thread's block. Different are the order of memory, and
how a thread starts, sleeps and ends.

**What the systems are asked for.** On Linux `clone` and `futex`. On macOS only documented functions:
`pthread_create` on a stack from `mmap`, `pthread_join`, and for sleeping a mutex and condition variables. A word to sleep at
has no object of its own there, so the runtime keeps 16 lists of sleeping threads, chosen by the address of the word, each behind a
mutex, and every block has a condition variable. `__ulock_wait` is what the system's own libraries use, but it
is not documented; `os_sync_wait_on_address` is, and needs macOS 14.4, while programs run from 11 on. Sleeping is the slow path in any
case: a thread first looks at the word some hundred times.

**Atomic instructions.** ARMv8.1 has single instructions for them (`swp`, `ldadd`, `cas`), with `a` and `l` where the table says so.
Every Mac has them. The first servers (ARMv8.0) do not, so a program for Linux looks at its start whether the kernel says
that they are there (`AT_HWCAP`), and has a loop of `ldxr` and `stxr` beside each of them. Taking a free lock and
giving it back costs 8 cycles with them on an Apple M4, and 28 with the loops. When several threads want one lock, a thread that did not get it
makes 1 pause (`isb`), then 2, 4 and so on up to 64: without that, `cas` is slower than the loop with four threads, because the
cache line of the lock changes hands after every section.

On an Apple M4, macOS, best of 9 runs at a load of 10 to 50 from other programs; Rust 1.100.1 with `sync_channel` and `thread::spawn`:

| | loops, one pause | now | Rust |
|---|---:|---:|---:|
| 3 million numbers through a channel with room for 256, two threads | 142 ms | 41 ms | 56 ms |
| 2 million, four senders | 258 ms | 59 ms | 51 ms |
| 10 million sent and received by one thread | 215 ms | 77 ms | 134 ms |
| 100,000 numbers to and fro (`bench/threads/pingpong.vow`) | 34 ms | 31 ms | 345 ms |
| 20,000 threads, one after the other, each with a channel | 374 ms | 346 ms | 532 ms |
| `fib(35)` with a `par let` in every call | 30.5 ms | 14.8 ms | |

**The order of memory.** Two rules of the architecture carry all of it. What was written before a store that *releases*
(`stlr`, `stlxr`, `swpl`) is seen after a load that *acquires* (`ldar`, `ldaxr`, `casa`) and finds that store, or what other threads made of it with
atomic instructions. And a store that releases and a later load that acquires stay in this order. For the model a single instruction is a load and a store
as the two of a loop are, and it allows no execution with the one that it does not allow with the other. (`swp` and `ldadd` acquire only if the
old word goes to a register, which `a64::fetch` asserts.) Every word that two threads may
use at the same time, with who writes it, who reads it, and the order that takes:

| Word | Written | Read | Why |
|---|---|---|---|
| `QUEUE`, the records of a block that are in use and taken | its thread adds one: releases. Whoever takes one: acquires | `take`, `look`, `Await`: acquires | the arguments are there for whoever takes the record, also when another thread took one in between |
| | its thread takes one back (`Pop`): no order | | what it reads then it wrote itself; one word has one order for all |
| | its thread, when all records are taken: plain | | no one else changes it then |
| `STATUS` of a record | the thief, with `swp`: releases | the owner: acquires, also the change to "sleeps" that fails | the results are there. And what the owner finds in the queue of the thief before it sees "done" belongs to the call it waits for |
| `THIEF` of a record | the thief: plain | the owner: plain, then the queue at that address: acquires | 0 or a block; blocks are never given back to the system |
| `IDLE`, how many of the pool sleep and search | all changes: acquire and release | a push: acquires | a push writes `QUEUE`, then reads `IDLE`; who goes to sleep writes `IDLE`, then reads every `QUEUE`. One of them sees the other |
| `TOKENS`, what a thread of the pool sleeps at | who wakes one adds: releases | who wakes takes one away: acquires | the record it was woken for is there |
| `POOL`, whether there is one | the first push: plain | who moves a thread from sleeping to searching: plain | a thread sleeps only after it was started, and the change of `IDLE` acquires |
| `BLOCKS`, the first block of the list | who adds one: releases | acquires | what is in the block is there |
| `NEXT` of a block | before it is in the list: plain | plain | the address comes from `BLOCKS` |
| `BUSY` of a block | the thread that ends: releases. Whoever takes it: acquires | plain, before the attempt to take it | what the last thread wrote there comes before what the next one writes |
| `THREAD` of a block | the kernel at the end of the thread; on macOS the thread itself, before it gives `BUSY` back | who has taken the block | the stack is not in use any more |
| the locks: output, growth, files that are made up, `Lock` of the IR | `lock` acquires, `unlock` releases, and does not touch the word afterwards | | what they protect needs no order of its own: the buffer, the end of the memory, the allocator, channels |
| the size of the memory | under the lock of growth: plain | every check of an address: plain | who has an address got it after the memory grew |
| the word of an event (`Wait`) | the program, under a lock | `Wait`: plain | it only decides whether to sleep; what follows is read under the lock |
| the number of files that are made up (macOS) | under their lock | plain | 0 says that this file is not one: who opened it sees at least 1 |
| what the allocator and channels read without their lock (`LoadWord`, `StoreWord`): the header of a block, the number of full lists, the number of an event, whether a token was stopped | under the lock: plain | plain | each value is whole, as an aligned `ldr` and `str` are; what follows from it is read under the lock, or is the same for all values. Who sees that a token was stopped and takes the lock of a channel afterwards finds there what was sent before the stop: giving the lock back keeps the earlier read in front of it |
| `KEY` and `LINK` of a block that sleeps (macOS) | under the mutex of the list | the same | |

A lock taken by `swp` and one taken by `cas` are the same for this. A thread that is made sees what its maker did before, by
`clone` and `pthread_create`.

**How this was checked.** An order that is missing shows only sometimes, and on some processors never. So there are two tests.

- `crates/backend/tests/par.rs` has four programs that count what arrives too late: 44 words of arguments and of
  results, eight words behind a lock, a push while others go to sleep, a stack that is used again. In a copy
  each order was taken away, one at a time. On an M4 the tests failed within a second or two without: the release of a push,
  the acquire of `IDLE` in a push, the acquire of `QUEUE` in `look`, the change of `IDLE` by a thread that goes to sleep, the release and the acquire
  of `STATUS`, the release of `unlock`, and (once in six runs) the acquire of `lock`.
- For the others the processor kept the order by itself. `ci/arm_orders.py` goes through every execution that
  the architecture allows, for 16 short programs, one for each line of reasoning above. With the orders of the table nothing bad can happen;
  without one, for each that is needed, it can. It reads the orders in `a64par.rs`: its list `SITES` has each access there with the order it has to have and
  what it is called in the short programs. It fails if an order is another one, and if an access is new or gone. Whoever changes one changes `SITES`.

## Vector loops

The pass is the one for all targets ([`vectors.md`](vectors.md)). It has two kinds of "vector" here:

- **NEON** (`vector/arm.rs`, encodings in `a64/neon.rs`): 16 bytes, on every ARM64, so nothing is detected at the start. There is no
  form of 32 bytes. Instead a round has up to four copies of the body where an M4 can work on them at the same time, which is
  about what clang does. Widening and narrowing become a part of the instruction in front or behind where there is one
  (`uaddw`, `smlal`, `shrn`), and neighbouring loads and stores `ldp` and `stp`.
- **Pairs of general registers** (`vector/words.rs`), only for loops in which every lane has 64 bits and that NEON does not make
  faster. It has no product of such numbers (`matmul`), and a mask of two lanes gains little. What is left of the gain is
  that of the tests in front: the accesses do not get in each other's way, so `ldp` and `stp` move two numbers, and a
  round does several turns with one jump.

A kernel is a routine behind the functions. Its operands come in `x0` to `x12`; the turns done go back in `x13`. It
destroys `v0`-`v7` and `v16`-`v31` and saves the lower halves of `v8`-`v15` if it uses them, which hold floats of the caller. A pair
of the caller is lost in each of the 32 (`CLOBBERS`). Nothing is spilled. A loop that needs more registers than there are gets
fewer copies of its body, or stays scalar.

NEON has no `movmskpd`: a search reduces its mask with `umaxv` or `shrn`. `fmla` is never used, as in scalar code.
`float32` arithmetic that is rounded in each step has four lanes and no conversion.

## Pairs in straight-line code

[`slp.rs`](vectors.md#straight-line-code) puts two values of 64 bits into one register `v`, and `a64opt.rs` has one instruction of NEON for each
operation on them, or two (`Join` of integers, `Shuffle(0, 1)`). A pair on the stack takes 16 bytes at a multiple of 16, behind the
other slots. A constant pair is made by one `movi` or `fmov` where there is one, else it is behind the code, at a multiple of 16.

Moves between registers of floats copy all 16 bytes whatever they hold.
Moves between two places on the stack go through `x16` in halves, because one register for vectors is kept for moves in a circle and may be in use.

The costs in `slp.rs` were measured with small programs that go over an array, in cycles per round, without and with pairs:

| program | without | with | |
|---|---:|---:|---|
| `a += b * c` for two floats | 2.92 | 1.84 | |
| `min` and `max` of two each | 3.95 | 2.40 | one instruction, on x86-64 four |
| square root of two | 4.63 | 2.98 | also 4.57 to 2.61 when they have to be joined and parted |
| `a ^ b ^ c ^ d` for two integers | 3.50 | 2.19 | |
| two quotients | 2.64 | 1.79 | |
| the same, joined and parted | 2.62 | 2.91 | so a division counts little here: an M4 starts one in every cycle |
| a copy of four integers | 2.09 | 1.84 | `ldp` and `stp` against `ldr q` and `str q` |
| two sums in memory, always the same two words | 3.43 | 8.70 | left alone, see below |

The last line is the one to know. An M4 hands a word that a general register stored to the next load of it almost at once, but 16 bytes only after about seven
cycles, and floats take that long one by one, too. Cycles for one round of a loop that adds to two words in memory and does nothing else:

| each round reads and writes | two integers | two floats |
|---|---:|---:|
| word by word | 1 to 4.5 | 9.0 |
| 16 bytes | 8.0 | 9.1 |
| 16 bytes, written word by word | 10.5 | 11.5 |
| word by word, and the two change places | 1 to 4 | |
| 16 bytes, and the two change places | 10.1 | |

So `Slp::words_of_loops` finds the integers that a round of a short loop stores and where the next round finds them, at the same address or one that
moved by a constant. `Slp::carries` leaves two apart that the next round reads, changes with at most two operations and writes again, in their places or
in each other's. And a pair of integers that a round loads costs more in the estimate (`STALL`) if the round before did not
store it as this pair. In a register, or when the next round goes on to other words, a pair loses nothing.

On x86-64 the pass also moves square roots and divisions to the front of long blocks. Here that is off: an M4 finds them itself, and `nbody` spilled
so much for it that it executed 25% more instructions and took 5% more cycles.

Tried and left out: `ldp q, q` and `stp q, q` (no program in `bench/` has a place for one, and four copied words took 1.73 cycles instead of
1.69); and constants counting as much as other values for a register (`nbody` 2% fewer instructions in the same time).

## Vectors that a program names

The operations of `std/simd.vow` and `std/simd32.vow` ([`vectors.md`](vectors.md#vectors-of-the-program)) become instructions of NEON in
`a64opt/lanes.rs`. A `V256` is two registers. Two things are missing in NEON.

A shift to the right by a number that is not known takes three instructions: `neg`, `dup` and `sshl` or `ushl`. The only shifts of NEON by a register go to the left by the
signed lowest byte of each lane (`SSHL`, `USHL` and their forms that round or stop at the ends), so the number has to be negated, spread and used, and no instruction does two of these:
that is the shortest there is. (`LSR` by a vector is SVE, which Apple's processors do not have for this.) By a constant it is one instruction.

The highest bits of all lanes have no instruction like `pmovmskb` either. `sshr` fills each lane with its highest bit, `and` leaves another bit in each, and sums of neighbours (`addp`) bring
them together: three for bytes, then `umov`. Behind a comparison the lanes are full already, and `sshr` is left out. The 32 bytes of a `V256` have their sums in common: the first `addp` takes both
registers, so the 32 bits need two `and`, three `addp` and one `umov`, where it were 13 instructions with each half for itself. A shorter one, `shrn` by 4, gives four bits for each lane, which is another
number than the program asks for. No register keeps a whole vector across a
call, as for a pair ([above](#values-around-rare-calls)).

## Tests

`cargo test -p vow-backend` runs programs for the machine it is on, and compares them with the interpreter: on a Mac or an
ARM64 Linux that is this backend. Besides:

- `a64/tests.rs` compares every form the encoder has, with the numbers at the edges of each immediate, with what `clang` makes of
  its text, and labels at every distance around each limit with where they should go.
- `a64low/tests.rs` runs random graphs before and after the passes, and `a64twins/tests.rs` functions with two sides that are alike or
  nearly so.
- `a64opt/tests.rs` computes every operation on pairs in all ways in which its registers can be the same, with a small model of the
  instructions, and looks at where pairs are on the stack. `tests/straight.rs` and `tests/pressure.rs` run programs with them.
- `tests/simd.rs` compares the named vectors: each operation on numbers at the edges, the first and the last place of the memory, more
  vectors than registers, stack frames of more than 32 KB, and random programs with loops and calls.
- `tests/vector_shapes.rs` and `tests/vectors.rs` run each loop with NEON and once more with pairs of general registers, also where those would not pay.
- `tests/par.rs` and `ci/arm_orders.py` check threads; see above.
- `tests/arm64.rs` looks at the files (every page against the signature, no `svc` in a program for macOS), gives them to `codesign -v`,
  `otool`, `dyld_info` and `llvm-objdump`, changes a byte, and builds a function of more than 1 MiB.
- `tests/sys.rs` compares the operations of the system with the interpreter's world: thousands of pairs of names, and datagrams
  of every length.

A test that a system cannot run prints a line that begins with `skipped:` and says why.
macOS checks every executable before its first start, about twenty in a second. So the tests of random programs compile all of
them there but start those of every fourth program; `VOW_ALL=1` starts all, which takes ten minutes for each such test. On Linux
all are started, in one minute.

```sh
cargo test --workspace                 # on the machine itself
bench/run.py --langs vow,c-O2,c-O3     # needs no perf on macOS
# ARM64 Linux on a Mac. The image needs Rust, a C compiler and Node; with clang, llvm and strace no test is skipped for lack of them.
docker run --rm -v "$PWD":/src -w /src IMAGE cargo test --workspace
```
