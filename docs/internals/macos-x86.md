# macOS on Intel

`vow build --target macos-x86_64` makes a program for a Mac with an Intel processor, on every machine. It needs macOS 11
or later, uses only `libSystem` and the libraries of C that it names, and has an ad-hoc signature. A Mac with an Apple
processor runs it with Rosetta.

A program does the same as on the other targets. [`arm64.md`](arm64.md#what-of-macos-shows-through) lists what of macOS
shows through, and there is one difference more: the linear memory grows to 32 GiB at most.

## How it works

The code of the program and most of the runtime are those of x86-64 Linux (`x86opt.rs`, `x86.rs`, `x86rt.rs`, `x86par.rs`).
Where they have a `syscall` on Linux, they call a routine of `x86mac.rs` on macOS. It has the operands in the same registers,
leaves the registers alone that a system call leaves alone, calls a function of `libSystem`, and gives an error as minus
the number that Linux has for it. There is a routine only for the system calls that the runtime makes.

**Operations.** Files, sockets, clocks and the rest of `SYS_TABLE` take 2000 lines on macOS, because the
numbers, the structs and some of the rules differ from Linux (`a64mac.rs`). They are written once, for ARM64. For Intel the compiler
translates these routines instruction by instruction (`x86mac/arm.rs`): the registers of ARM64 are words in
a frame, and each instruction becomes a load, an operation and a store. Such a routine takes some hundred
instructions around a call into the system. How threads sleep (`wait` and `wake` in `a64par.rs`) and what lets go of a terminal at the end (`a64proc.rs`) are translated, too. A test
translates every operation; an instruction that is not known is an internal error of the compiler.

Four things differ between the processors and are in the translation: `open`, `fcntl` and `ioctl` take their last argument in
a register and not on the stack, `stat` and its relatives have `$INODE64` behind their names, the
return address of a routine is a word of the frame, and a store that goes with an exclusive load is a `lock cmpxchg` with what was
loaded.

**Addresses.** They are fixed, as on Linux, so the file is not position independent:

| Address | Segment | |
|---|---|---|
| 0 | `__PAGEZERO` | nothing |
| `0x40_0000` | `__TEXT` | the headers and the code |
| `0x1800_0000` | `__DATA_CONST` | pointers to functions, read-only once the loader has filled them |
| `0x1800_4000` | `__DATA` | the state of the calls of C and of the translated routines |
| `0x1900_0000` | `__LINKEDIT` | what the loader reads |
| `0x1FFD_C000` | `__RUNTIME` | the stack of the signal handler, the output buffer and the state of the runtime |
| `0x2000_0000` | `__MEMORY` | the linear memory: 32 GiB that nobody may touch until `mprotect` makes a part usable |

The memory is a segment because the system puts the stack, the loader and everything else behind the last segment. With one
of 64 GiB or more an ARM64 Mac ends the program before it starts: its kernel keeps the addresses from 63 GiB on
for itself.

**Threads** are made with `pthread_create` on a stack of the program, as on ARM64. The address of a thread's block is at
`gs:[0x30]`. `libSystem` keeps what belongs to a thread behind `gs`, and Apple leaves this word to programs that come from other systems;
Wine and Go have used it for years.

**Signals.** An access to a page that may not be touched is `SIGBUS` on macOS and `SIGSEGV` on Linux. The handler takes
both, says so if the stack is full, and ends the program with `SIGSEGV`.

## Tests

`crates/cli/tests/intel.rs` builds examples for this target and runs them with Rosetta on an ARM64 Mac. On an Intel Mac all tests run
programs for it, as they do for the target of any other machine.
