# FreeBSD on x86-64

`vow build --target freebsd-x86_64` makes a program for FreeBSD 14.4 and later, on every machine and without other tools. The file is a static ELF executable
that calls the kernel directly. CI runs programs and the tests of the library on 14.5 and 15.2.

A program does the same as on the other targets. What of FreeBSD shows through:

| | |
|---|---|
| Threads | A process has 1,500 at once unless the system says otherwise (`kern.threads.max_threads_per_proc`). A `spawn` beyond that ends the program with status 134 and a message, as on every system that starts no more threads. |
| `/proc/self/cmdline`, `/proc/self/environ` | can be read, and give what the program was started with. Nothing else below `/proc` is there. |
| Attributes of files (`fs.attribute` and others) | are those of the namespace `user`. Other names give the error 95. |
| `fs.copy_access` | copies the lists of POSIX.1e (UFS) and of NFSv4 (ZFS), between two files that have the same kind. |
| `dir.rename_new` on 14.x and 15.0 | has no call of the kernel. A file gets its second name with a hard link and loses the first one after that; for a moment it has both. A directory first becomes an empty one with the new name. |
| Paths | have 1,023 bytes at most, and Linux takes 4,095. A longer one is the error 36. |
| A listener | has 128 connections waiting at most unless the system says otherwise (`kern.ipc.soacceptqueue`), whatever the program asks for. More of them are reset. A listener that was shut down cannot listen again. |
| `kill -9` of a program that leads its session | leaves the terminal as it is, as on macOS ([TERMINAL.md](../TERMINAL.md)). |
| `tls.system_roots` on 14.x | finds nothing until there is an `/etc/ssl/cert.pem` ([TLS.md](../TLS.md)). |
| Locks of files (`fs.lock`) | belong to an open file, as on Linux. FreeBSD has only locks of a process, so the runtime keeps a list of its own. |
| `SIGPWR`, `SIGSTKFLT` | do not exist: `process.send` gives the error 22 for them |
| `localhost` and other names | are looked up as on Linux: `/etc/hosts` and the servers in `/etc/resolv.conf` |

## What is missing

- Calls of C (`E3900` for a program that reaches one) and libraries for C (`--emit`). So `std/ui` has no windows of its own there: `--window` is refused.
- FreeBSD on ARM64.
- `vow` for FreeBSD is not in the releases ([below](#vow-on-freebsd)).
- `vow build --symbols`, `vow profile`, and the counts of instructions of `vow bench`, which only Linux has.

## Decisions

**Versions.** The FreeBSD project supports 14.4 (until 31 December 2026), 14.5, 15.1 and 15.2 at the end of 2026. The oldest one decides which calls a program may use:
14.4 has all of them but `renameat2`, which came with 15.1, and the program asks for the release before it calls that. 13.x is no longer supported, and has no `kcmp`, which
the locks of files need.

**System calls, not libc.** A program for Linux is a static file without a C library, and the same is possible here:

- FreeBSD keeps the numbers and the structs of its system calls. A call that changes gets a new number, and the old one stays in the kernel (the `COMPAT` lines of
  `syscalls.master`; `GENERIC` has them for all releases since 4). `ino64` in 12.0 was done like this, and programs for 11 still run on 15.
- The other way needs the dynamic linker, `libc.so.7`, since 15 also `libsys.so.7`, and `libthr`, which keeps a block of its own for every thread. The runtime would have to start its
  threads with `pthread_create`, as on macOS, and a program would be as large as one that calls C.
- Nobody can turn the check of the origin of a system call against such a file: FreeBSD has none, unlike OpenBSD.

What it costs: the runtime does itself what libc would do. It is little here, because std asks for the operations of Linux and not for functions of C. A program that calls C
has to be made in the other way, and that is not there yet.

**Sources.** The headers and `sys/kern/syscalls.master` of releng/14.4 and releng/15.2, and the kernel of releng/14.5 and releng/15.2 for what the manual does not say.
`ci/freebsd_constants.py` compares every number of a system call, constant, size and offset of the runtime with the headers of 14.5 and 15.2, by a C compiler, and the tables of errors
and signals.

## How it works

The code of a program and most of the runtime are those of x86-64 Linux (`x86opt.rs`, `x86.rs`, `x86rt.rs`, `x86par.rs`). Where Linux has a `syscall`, the code calls a routine that keeps
the same registers (`bridge` in `x86bsd.rs`), and the routine calls a function of `x86bsd/system.rt`. Those are written in the small language that `x86win/lang.rs` translates, which
`system.rt` for Windows uses, too. `Asm::bytes` refuses a `syscall` anywhere else.

**System calls.** The list `kernel` in `system.rt` has the number and the name of each. The operands are in the registers of Linux. FreeBSD says with the carry flag that a call failed,
and `rax` has the number of the error then. It may change `rcx`, `rdx`, and `r8` to `r11`. A failed call becomes minus the number that Linux has for the error.

**The file** (`x86bsd/elf.rs`) has the byte for FreeBSD in its header and a note with the version 1404000 of the interface. No page can be written and executed, so
`kern.elf64.allow_wx=0` changes nothing. On Linux `rdi` is 0 at the start and on FreeBSD it is the stack pointer. Started on Linux, the program says `this program is for FreeBSD` and
ends with status 126.

**Memory.** It is at 0x20000000, reserved with `MAP_FIXED | MAP_EXCL`, which takes no address that is in use. The reservation is 1 TiB, or the largest half of it that the limits allow. If
nothing can be reserved there, the program says `out of memory` and ends with status 134. The file is not position-independent, so address space layout randomisation (`kern.elf64.aslr.enable`) moves the stack
and later mappings only. The memory can never become executable (`PROT_MAX`).

**Threads.** `thr_new` starts them, with the block of the thread in `fs`. The kernel writes the number of the thread into its block, and at its end, when nothing uses the stack any more, a 1;
so the block can be used again. `_umtx_op` with the operations 15 and 16 waits and wakes for one word, in place of the futex.

**Signals.** An access to the page below a stack is `SIGSEGV` or `SIGBUS`, by the state of the page. The handler runs on a stack of its own, prints the message for a full stack, and ends the
program by `SIGSEGV` (status 139 in a shell) in both cases. FreeBSD throws away a signal that is ignored even while it is held back, and `task.on_signals` would never see it; so such a signal has a handler
that does nothing for as long.

**Names.** Both systems refuse the same names, but not with the same error where there are several reasons. When a call failed with such an error, the runtime walks the path as Linux does and
gives the error that comes first there (`place` in `system.rt`). A call that works costs nothing more.

**Sockets.** An address begins with a byte for its length, and `AF_INET6` and all options have other numbers. `accept` and `connect` know no time limits there, so the runtime waits with `poll` first.
Sockets for version 6 also take version 4, as on Linux, and who connects to 0.0.0.0 or `::` gets this machine, which FreeBSD refuses since 15.0. What `epoll` does on Linux is `poll` in std on every system.

**Processes.** `vfork` and `execve`, with the errors of the start given back through the memory that both share. Standard files are `dup2`, and `close_range` closes the rest at the `execve`. The child has the memory of its parent until
then, so it puts every signal that has a handler back to what the system does before it lets signals through.

## Safety

`system.rt` and `x86bsd.rs` are trusted ([`TRUST.md`](../TRUST.md)): nothing proves that they do what the model of a system says. `crates/validate` checks the rest of the
program against its source, as on Linux.

## `vow` on FreeBSD

The compiler builds with `cargo build --release -p vow-cli` on FreeBSD, and CI runs its tests there. It makes the same files as `vow` on Linux. A release for it needs a
line in `ci/platforms.json`, where every target has a runner of GitHub, and there is none with FreeBSD; `vow update` and the installer know no FreeBSD either. `vow test` limits the memory of a
test as on macOS, by a limit that is built into the program.

## Tests

`python3 ci/freebsd.py build` makes the tests and examples for FreeBSD on Linux, and `python3 ci/freebsd.py run 14.5 15.2` runs them in virtual machines with the images
of the FreeBSD project, whose SHA-256 are in the script. It compares each example with what the same program prints on Linux, and builds it again there: the file has to be the
same. When something fails there, it also prints what each test that does not end was waiting for, and who had the memory when the least was free.
`crates/backend/tests/sys.rs` gives thousands of operations on files, sockets and processes to FreeBSD and to the model of Linux in `crates/backend/src/world.rs`.
