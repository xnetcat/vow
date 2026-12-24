# Native code for ARM64

`vow build --target macos-arm64` and `--target linux-arm64` make programs for ARM64, on every machine and
without an assembler, a linker or `codesign`. A program does the same there as on x86-64 Linux, byte
for byte: what it prints, its error numbers, its exit status, and how it ends when the stack or the
memory runs out. Threads (`E3050`) and vector instructions are not there yet.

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
| the memory | is limited by that of the machine. There is no `ulimit -v`, so `vow test --memory` builds the limit into the test |

## How it works

`crates/backend/src/middle.rs` runs the passes of the optimiser as for x86-64, with other `Traits`. Then:

1. `a64low.rs` gives the graph the forms of the processor. An address of ARM64 is a register and
   either a constant or another register, not both, so `memory + base + constant` becomes a pointer that
   all accesses to an object share, and that moves out of the loops in which the base stays the same. Constants
   that no instruction holds go to registers. A shift, a product or a comparison that only one other
   instruction uses becomes a part of that one (`madd`, `add x, y, z, lsl 3`, `ubfx`, `csinc`).
2. `ra.rs`, the allocator of x86-64, gives values registers. What it has to know of a machine is a `Machine`:
   the registers, which a call destroys, and what each instruction wants where.
3. `a64opt.rs` writes the instructions, with the assembler in `a64.rs`.
4. `a64rt.rs` puts the runtime around them: the start, the memory, the output that is held back, the
   operations of the system, the ends. For macOS `a64mac.rs` translates each of these into functions
   of `libSystem`.
5. `elf.rs` or `macho.rs` makes the file.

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

CPU cycles of the whole process relative to `clang -O3` (Apple clang 21) on an Apple M4, the least of 7 runs of `bench/run.py`.
Below 1 is faster than C.

| program | cycles | instructions | why |
|---|---:|---:|---|
| `saxpy` | 8.90 | 8.57 | NEON: four `float32` in one instruction. Vow computes in `f64` and rounds, three conversions for each operation |
| `blur` | 6.77 | 8.09 | NEON: sixteen bytes in one instruction |
| `matmul` | 2.03 | 2.30 | clang does four turns at once and loads pairs with `ldp`; both multiply with `madd` |
| `wc` | 1.76 | 3.01 | NEON: clang looks at many bytes at once |
| `path` | 1.52 | 1.01 | the same number of instructions. clang takes the smaller child in the heap with `csel`; the program in Vow branches on it, which the processor guesses wrong half of the time |
| `sieve` | 1.30 | 1.37 | clang unrolls the loop that strikes numbers out four times |
| `nbody` | 1.13 | 1.78 | NEON: clang computes two coordinates at once |
| `wordcount` | 1.08 | 1.21 | |
| `mandelbrot` | 1.07 | 1.09 | |
| `queens` | 1.04 | 0.99 | |
| `editdist` | 1.00 | 1.07 | |
| `maps` | 0.99 | 1.79 | |
| `json` | 0.95 | 0.93 | |
| `sorting` | 0.81 | 1.05 | |
| `vm` | 0.61 | 1.34 | Vow puts a copy of the dispatch behind each instruction of the machine; clang goes back to one |
| `life` | 0.56 | 0.97 | |
| `trees` | 0.25 | 0.20 | the program takes blocks from lists of its own; C calls `malloc` and `free` for each node |
| geometric mean | 1.24 | 1.48 | without the four where clang uses NEON: 0.92 and 1.06 |

`bench/results/arm64.json` has the numbers. They include the kernel's share of each process, unlike those from Linux.
Where the table gives no reason, nobody has looked for one. Runs differ by a few percent, those of `sieve` by up to a third.

## Values around rare calls, when they come

On x86-64 a value may be in a register that calls destroy, if they are rare: `Alloc::saves` lists the registers that are
to be stored in front of a call and loaded again behind it, by the number of the instruction. `a64opt.rs` does not do that, so
`Machine::saves` is off for ARM64 and the allocator lists none. To turn it on, `Gen` stores (unless `at` is a constant)
before the instruction with that number and loads after it, as `x86opt.rs` does, and the test `no_saves_on_arm64` in
`ra.rs` goes. On x86-64 `sorting` takes 7% fewer instructions with it, and `wordcount` 4%.

## Threads, when they come

- `Target::threads()` in the backend and in the command say which targets have them. `par::in_order` rewrites `par let` for the
  others, and `crates/lower` reports `E3050`.
- x86-64 keeps the order of loads and of stores, and `x86par.rs` rests on it: a plain store publishes a result, and a plain load
  sees it. ARM64 keeps neither. Each place in the table of [`threads.md`](threads.md) needs its own instruction: `stlr` for what
  publishes, `ldar` for what looks, `ldaxr` and `stlxr` (or `casal` and `ldaddal`, which every Mac has and
  the first servers do not) for locks, and `dmb ish` where a store must be seen before a later load. The words that the allocator
  and channels read without a lock are `PrimOp::LoadWord` and `StoreWord` in the IR; `mir.rs` makes plain loads and stores of them for ARM64.
- Linux has `futex` and `clone` there, too. macOS has neither for programs: `pthread_create` and
  `os_sync_wait_on_address` (14.4) or a mutex with a condition are the documented ways.
- `disconnectx` wakes an `accept` of another thread on macOS, but not a `poll`.
- The runtime keeps its state at fixed places of one segment; a thread needs a register or `tpidr_el0` for its own.

## Vector instructions, when they come

- Straight-line code in pairs is apart from the loops: [`vectors.md`](vectors.md#what-another-machine-has-to-provide) lists
  what it needs. `nbody` takes 22% fewer cycles with it on x86-64.
- `a64opt::emit` does not call `vector::run`, so there are no vector loops. It needs an `Isa` in `vector.rs` with what
  the instructions can do, a file next to `vector/x86.rs` that writes a kernel (`Inst::Vector`), and the registers of
  one in `a64low::clobbers` and `hints`. Every ARM64 has NEON, so nothing has to be detected at the start.
- A call keeps only the lower halves of `v8`-`v15`. Kernels take and return integers and addresses, so that does not matter until
  a vector lives longer than one of them.
- NEON has no product of 64-bit integers, as SSE2, and no `movmskpd`: a search reduces with `umaxv` or `shrn`.
- `float32` arithmetic is done in `f64` and rounded, which costs three conversions for each operation. Four lanes of
  `float32` need none: for `+`, `-`, `*`, `/` and the square root both ways round to the same.

## Tests

`cargo test -p vow-backend` runs programs for the machine it is on, and compares them with the interpreter: on a Mac or an
ARM64 Linux that is this backend. Besides:

- `a64/tests.rs` compares every form the encoder has, with the numbers at the edges of each immediate, with what `clang` makes of
  its text, and labels at every distance around each limit with where they should go.
- `a64low/tests.rs` runs random graphs before and after the passes.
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
