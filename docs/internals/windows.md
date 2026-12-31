# Windows

`vow build --target windows-x86_64` makes a program for Windows 10 (version 1809) or later, and `--target windows-arm64` one for Windows 11 on ARM64, on every machine and without other
tools. The file uses `kernel32.dll`, for sockets `ws2_32.dll`, for threads and access lists `ntdll.dll`, and nothing else that it names; a few functions of other
libraries of the system are looked up when a program needs them (random numbers, certificates, the addresses of name servers).

A program does the same as on the other targets. What of Windows shows through:

| | |
|---|---|
| Names of files | are UTF-8; one that is not gives the error 84. A `/` and a `\` both separate. Capitals do not matter, as the disk has it. A name may have half of a character of UTF-16, which has no UTF-8: it is written as three bytes (`ED A0 80` to `ED BF BF`), also in arguments, and these lead to the file. |
| `nul`, `com1.txt`, `a.`, `a `, `a:b` | give the error 22. Windows takes them for devices, for `a`, and for data that is hidden in `a`; a program that puts a name from elsewhere behind a directory would not get the file that it asked for. |
| `a/..` | gives an error if `a` is no directory, as on Linux. If `a` is a link, it is the directory that the link is in, and on Linux the one above its target. |
| `std/path.vow` | takes names apart only at `/`. A `\` in an argument is a character like any other for it: `fs.open` opens `src\main.vow`, and `path.name` of it is all of it. `fs.from_system` gives `src/main.vow` for it, and on other systems what it was given. `path.is_absolute` of `C:/x` and `C:\x` is false, and `path.resolve("D:/w", "C:/x")` is `D:/w/C:/x`, which gives the error 22 when it is opened. `path.is_local` refuses names with `\` or a disk, on every system. |
| `/dev/null`, `/dev/stdin`, `/dev/stdout`, `/dev/stderr` | work as elsewhere |
| `/a` | is `a` on the disk that the program runs on, and `//a` is the same. `\\server\share\a` is on another machine. |
| Permissions | only one: whether the owner may write, which is the attribute "read-only". A file has the mode 0644 or 0444, a directory 0755. `fs.set_mode` sets the attribute by the bit 0200 and does not keep the other bits; for a directory it is the error 1. All files belong to 0: `fs.set_owner` does nothing for 0 and -1, and gives the error 1 for any other number. `fs.sync_path` of a file that is read-only gives the error 13: Windows lets only those store a file who may write to it. Sync it before, by the handle that wrote it (`fs.sync`). |
| Names in an open directory | `std/dir.vow` opens a name relative to the handle of the directory (`NtCreateFile`) with `FILE_OPEN_REPARSE_POINT`, so a symbolic link or a junction is opened itself, and refused where a file or a directory has to be. |
| Access lists | `fs.copy_access` gives a file the DACL of another one, also whether its directory may add to it. A file that is made with the mode 0600 where none was (`O_CREAT` and `O_EXCL`) gets the rights that its directory gives, but until it is closed nobody else can open it to read or write it. Extended attributes are the error 95. |
| Links | `fs.link_metadata` sees them, and removing one leaves what it leads to. A junction is one, too. The size of a link is the length of what `fs.read_link` gives, or 0 where that is an error. `fs.read_link` gives the error 22 only for what is no link. A link may lead to a disk by its number (`\\?\Volume{..}\a`), which is no path for programs: `fs.read_link` then gives the path by which Windows calls the place, and the error 95 if there is none, or if programs cannot have the name (`a.`). `fs.real_path` does the same. A disk that is mounted in a directory and has no letter is there and nowhere else: `fs.link_metadata` says that it is a link, `fs.read_link` gives 22, and `fs.real_path` leaves the directory in the path. |
| `fs.current_dir`, `fs.real_path`, `fs.read_link` | give paths with `/` between the names: `C:/a` and `\\server/share/a`. `fs.disk_end` says where the disk or the machine ends in one. `fs.real_path` takes what `fs.open` takes, also `src\a` and `\\?\C:\a`. |
| The environment | `env.var` finds a variable by the name that Windows has for it (`Path`, `http_proxy`) and by that name in capitals (`PATH`, `HTTP_PROXY`). Any other spelling is `missing`. `process.env` and `process.without_env` take every spelling that Windows takes for the same name. A variable that was set as `HTTP_PROXY` is not found as `http_proxy`, so `client.with_env` does not take it, as elsewhere. |
| Arguments | are split as `CommandLineToArgvW` and the C library do; no `*` is replaced |
| `C:` | is `C:\`, and `C:a` gives the error 22: for Windows it is in the directory that a program used last on this disk |
| `net.stop_listening` | wakes all that wait, as elsewhere. Who connects between that and the end of the listener is not refused at once; the connection ends when the listener is closed. |
| The console | shows UTF-8 and colours. A line that is typed arrives as UTF-8. `std/term.vow` and `std/tui.vow` get its keys, its mouse and its size; `term.resize` of it is the error 95, because the window belongs to the user. The settings are those from before when the program ends. |
| `task.ready` | says of a console that it is ready when a line is complete, or a key while `std/term.vow` has it. Before that, moves of the mouse and keys before Enter do not count. |
| Locks of files | `fs.lock` is `LockFileEx`, on the same bytes as SQLite. Others get the error 16 when they read bytes that have a `write` lock or write bytes that have any. A part of a `write` lock cannot be given back or become `read`: that is the error 38, and nothing changes. A `read` lock is given back for a moment while it becomes `write`; if another program takes the bytes just then, that is the error 37 and the lock is gone. `fs.find_lock` takes the lock for a moment to see whether it can. |
| Arguments of programs | `std/process.vow` writes the one text that Windows gives a program so that `CommandLineToArgvW` and the C library find each argument in it as it was. A program that takes the text apart in another way may find others. |
| `.bat` and `.cmd` | run in `cmd.exe`, which would take orders out of an argument. One with a `"`, a `%` or the end of a line is the error 22, and so is one that ends with `\` and has a blank or a sign in it. All others arrive as they are. |
| How a program ended | is `exited(status)`. The status is at most 16777215; a larger one, and -1, is 255. An exception is the signal that it is elsewhere, such as `killed(11)`. `process.signal` with 9 or 15 ends it, and `killed(n)` says so. Of the group of a `process.group`, 1, 2, 3 and 15 are a Ctrl-Break, which the programs in it can wait for; others end them. If no program of the group is at the console of this one, nobody would hear it, and all signals end them. If only some are, the others hear nothing. A program that Windows is still loading could miss the request, so it is ended: it has run nothing of its own yet. Only one that another program of the group starts in the same moment can miss it and run on. |
| `process.shell` | needs a `/bin/sh`, which Windows does not have. `process.command("cmd")` with `/c` starts a line for `cmd.exe`. |
| `std/pty.vow` | is a ConPTY. Windows draws anew what the program wrote, so the bytes differ from those of the program and the picture is the same. When the window is closed, the program that was started in it gets a `SIGTERM`, and is ended if it is still there 6 seconds later. |
| 0.0.0.0 and `::` | are this machine for whoever connects or sends there, as on Linux |
| Signals | Ctrl-C and Ctrl-Break are `SIGINT`; closing the window, logging off and shutting down are `SIGTERM`, and the system then waits some seconds |
| The status | is that of `main` from 0 to 255. A full stack ends with `0xC00000FD`, a check that fails with `0xC000001D`, and in a library for C with `0xC0000409` (`emit_stop` in `x86rt.rs`). |
| Name servers and certificates | are those of the system. Windows downloads some roots only when a program of its own needs them; those that it has not downloaded yet are missing. |
| Renaming over an empty directory | takes two steps, and another program can see that there is none for a moment |
| Renaming over a file that is open | works on NTFS; on a file system without that, such as FAT, it is error 13 |

## What is missing

- Windows for `std/ui` (`--window` is refused).
- Of locks of files, what `LockFileEx` cannot do: see the table above.
- What a process that is ended from outside with `TerminateProcess`, as by the task manager, leaves at a console: its settings stay as `std/term.vow` made them. Every other
  end restores them, also a panic and a full stack.
- A program that is just starting in a terminal of `std/pty.vow` when the program with the window ends: on Windows 11 24H2 and Server 2025 nobody ends it.
- A way to stop a program as `Ctrl+z` does: Windows has no jobs of a shell. `term.suspend` gives the terminal back as it is, and `term.can_suspend()` is `false`.

## How it works

The code of the program and most of the runtime are those of x86-64 Linux (`x86opt.rs`, `x86.rs`, `x86rt.rs`, `x86par.rs`). Four things differ.

**Where the memory is.** On Linux it starts at a fixed address below 4 GiB. Windows chooses addresses itself and other programs may be in the way, so
the start is in `r15` for the whole run, and an access is `[r15 + index + offset]`. The program has one register less for that. The code does not
depend on its own address either, so the file can be loaded anywhere (`HIGH_ENTROPY_VA`). The memory is reserved at the start
and a part becomes usable when the program needs it. In front of it are the output buffer and the state of the runtime.

**The stack.** Windows makes it usable page by page, and only in order. A function with a frame of more than a page touches each page of it
first. Nothing is kept below `rsp`. Where a function moves values in a circle and has no register left, it lowers `rsp` by 128 for a few instructions. The
unwind data does not say so: a profiler that stops a thread just there reads a wrong caller. No function is called in between.

The first thread has 8 MiB, or more if `main` may need more (`vow check --stack`). That number is in the file, because Windows makes this stack before the program
starts. Every other thread gets what the calls of the program take, if that has a bound, and as much as the first one if not. The sum has three parts:

- the frames of the program. They are the same as on Linux: Vow calls its own functions with its own convention.
- the runtime, 70 to 150 KiB by what the program asks of the system. Its way to Windows is a call of `system.rt`, whose frames `x86win.rs` adds up along the deepest way that the program can
  reach (a path takes up to 16 KiB), with the registers that are saved and the 32 bytes that a function of Windows may use above its return address. 64 KiB are for the functions of
  Windows. They keep `xmm6` to `xmm15` themselves, in that part. No document says how much they take; a test on Windows measures files, sockets, processes and threads.
- 128 KiB on top, which `--stack` does not name, since no call of the program can use them: 64 KiB that Windows keeps to report an overflow, its guard pages,
  and what is on the stack before the program starts.

Windows only reserves the addresses. A page takes memory when it is touched, and if the system has none left at that moment, the program ends as if its stack
were full.

**What the program asks of the system.** The numbers, the structs and many rules differ from Linux: a socket is no file there, a console wants UTF-16,
a file that is open cannot be removed, and a name can be a device. All of that is in
`x86win/system.rt`, written in a small language with functions, `if`, `while`, 64-bit numbers and memory. `x86win/lang.rs` describes it and
translates the functions that a program reaches. Every operation gives the numbers that Linux gives, so the library in Vow is the same.
A routine of `x86win.rs` leads from the registers of Vow to those of the Microsoft convention.

- *Handles* are numbers from 3 on, in a table that counts who uses each. A program has at most 8192 open at once; then it gets the error 24, as on Linux.
- *Waiting* for one or two sockets is `select`, and for many (`std/watch.vow`, `http.serve`) `WSAPoll`. For what is no socket (a pipe, the console) both look
  every 10 ms, and for a connection that is on its way, since `WSAPoll` did not say before Windows 10 2004 that one failed.
- *A listener* has a second socket, which is connected to itself. Windows refuses `shutdown` for a listener, and a thread that waits for a connection
  would wait for ever. So `shutdown` sends a byte to the second socket, and all that wait in `select` for the listener also wait for that one.
- *Sending* on a stream is in pieces of 64 KiB. Windows takes any `send` whole, however slowly the other side reads, and keeps it in memory.
- *Threads* sleep with `RtlWaitOnAddress`. The address of a thread's block is in a slot of `TlsAlloc`.
- *A pipe* between threads of a program is a pair of sockets on this machine, because Windows can wait for those with a time limit. A pipe to another program is one of
  `CreatePipe`, since many programs cannot read from a socket.
- *Other programs* start with `CreateProcessW` and a list of the three handles that they get. No other handle of the program goes to them. The first
  one of a group starts in a job, by which the group is ended. The error of a program that cannot be started is known at once.
- *Locks of files.* Windows gives back only what was taken in one piece, and Linux any bytes. `system.rt` keeps a list of the pieces that each open file has, and cuts a `read`
  lock by taking the parts before it gives back the whole.
- *The console* has two handles, for keys and for the screen, and `/dev/tty` opens both. The settings are kept when `term.open` changes them, and `quit`, the handler of faults and
  the handler of Ctrl-Break and of the window that closes write them back.
- *A terminal for a program* is a ConPTY between two pipes. A thread waits for each program in it and closes the ConPTY after the last one, since only then the output ends. When the window goes first,
  the same thread ends the program after 6 seconds: Windows tells the programs of a console that it is closed, but does not reach one that is just starting.
- *A Ctrl-Break that nobody hears.* A new program is in the list of the console before it can hear one, and `GenerateConsoleCtrlEvent` says that it went well in any case. On busy machines with Windows 11 on ARM64
  (build 26200) and Windows Server 2025, 746 of 21,298 requests in the first 60 ms of a program were lost, each sent while the flag `ProcessInitializing` was set in the block that the process has about itself (`PEB`). None was lost after that.
  `end_beginners` in `system.rt` reads the flag before it asks. The block is not documented by Microsoft. If it cannot be read, the program counts as one that has begun.

### ARM64

`--target windows-arm64` makes a program for Windows 11 on ARM64. The code of the program and most of the runtime are those of Linux and macOS on ARM64 (`a64opt.rs`, `a64rt.rs`, `a64par.rs`).
`system.rt` is the same text; `x86win/arm64/lang.rs` translates it, and `x86win/arm64.rs` has what is written by hand. Everything above on this page holds for both processors. What differs:

- *Registers.* `x28` holds the start of the memory and `x29` the address of the thread's block, as on the other systems, so there is a slot of `TlsAlloc` only in a program that C calls back: there it has the address of the block. `x18` is the address of the thread's data of Windows. No instruction
  of a program names it: the compiler looks at each one that it writes for ARM64, for every system, and makes no file otherwise. The one exception is in a library, which reads there where the stack ends.
- *Addresses.* Code and data are reached with `adrp` and `add`, and no field in the code changes when the file is loaded elsewhere.
- *The stack.* A frame of more than half a page touches the stack in steps of at most a page, as Windows wants it. The code keeps nothing below `sp`.
- *Instructions.* The base is ARMv8.0. The atomic instructions of ARMv8.1, AES, SHA-1 and SHA-256 run only where `IsProcessorFeaturePresent` says that the processor has them. SHA-512 is asked for by a number
  that Windows knows since version 24H2; before that the plain code runs.
- *Frames.* The registers of the caller are saved in pairs of neighbours (`x19` and `x20`, `d8` and `d9`), because the tables of Windows know only those. So a function may save a register more than on Linux.
- *Division by zero* is no exception on ARM64. The code compares and ends the program with `0xC0000094`, the status that x86-64 gives.
- *Code pages* are never writable and no code is made at run time, so there is no instruction cache to flush.

**Unwind data.** `.pdata` has an entry of 8 bytes for each piece of code and `.xdata` the steps of its prologue, one code for each instruction (`x86win/arm64/unwind.rs`). A function that returns in several places is several pieces: each ends
with one epilogue, and all but the first say that the prologue ran before them. A piece has at most 1 MiB. The functions of `system.rt` and the first one of each thread have such data too, so exceptions, the vectored handler and debuggers find
their way from there to the start. The routines of `a64rt.rs` and `a64par.rs` that are written by hand have none, as those of x86-64; a walk that begins inside of one goes wrong. A frame of 256 MiB or more has no
code in the tables, and the compiler refuses the function.

**The order of memory.** x86-64 keeps the stores of a thread in order, and ARM64 does not. `system.rt` has four things that keep one:

- `AcquireSRWLockExclusive` acquires and `ReleaseSRWLockExclusive` releases.
- `swap` and `cas` have a barrier before and after.
- `shared u32[p]` and `shared u64[p]` acquire when they read and release when they write.
- A function of Windows that starts a thread, wakes one, or waits for one orders what came before it.

This is what each `state` relies on. A test compares the names with those of `system.rt`.

| State | Who uses it | What keeps it right |
|---|---|---|
| `heap`, `room` | all threads | are written once, before there is a second thread |
| `gate`, `inside`, `depth`, `ready` | threads that call a library | `gate` is the lock and the others are under it. `inside` is also read without it: only the thread itself writes its own number there, so any other value means "not me". |
| `watcher` | a library | is written while the library is loaded and unloaded, when no other thread is in it |
| `unfinished` | `say` | the lock of the output, or the one thread that ends the program |
| `typing`, `units`, `typed`, `typed_at`, `typed_end`, `typed_half`, `typed_more` | readers of the console | `typing` is the lock. `task.ready` looks at `typed_at`, `typed_end` and `typed_more` without it and can see an old value; then it looks again after 10 ms, as after a line that came a moment later. |
| `files`, `numbers`, `descriptions`, `standard` | everything with a handle | `files` is the lock. A description stays while its count is above zero, and the count changes under the lock. |
| `given` | `sys_dup` of the files 3 and 4, which only `gen.requests_once` and `gen.replies_once` ask for | has no lock. The program that `vow test` or `vow bench` makes asks before it starts a second thread. Elsewhere there is nothing to read, whichever thread comes first. |
| `random` | `sys_getrandom` | `shared`. Two threads may look the function up, and find the same. |
| `blocked` | `sys_sigmask`, the thread of a signal | a word by itself. A signal that comes while it changes is seen before or after the change, as elsewhere. |
| `came` | the same, `sys_sigwait` | `cas`, and `RtlWaitOnAddress` compares again before it sleeps |
| `listens` | `sys_sigmask`, `sys_hold` | `swap` |
| `children`, `family` | who starts and awaits programs | `family` is the lock. The number of a program is `shared`: it is written last, and `sys_wait` reads it without the lock before anything else of the entry. |
| `holding`, `held_keys`, `held_screen`, `held_modes`, `held_changes`, `held_text`, `held_size` | `std/term.vow` and every end of the program | who sets `holding` to `CHANGING` with `cas` has the others until the `swap` |
| `terminals` | `std/pty.vow` | is a lock |
| `held`, `locking` | `fs.lock` | `locking` is the lock of the list that begins at `held` |
| `started` | sockets | `shared`, written after `WSAStartup`. Two threads may both call it, which Windows counts. |

### Calls of C

`cabi.rs` has the convention of Microsoft beside those of System V and ARM64: the first four arguments by their position in `rcx`, `rdx`, `r8`, `r9` or `xmm0` to `xmm3`, a float behind `...` in both, a struct of
1, 2, 4 or 8 bytes as a number and any other one as the address of a copy, and 32 bytes for C above the return address. The tests compare it with what clang does for `x86_64-pc-windows-msvc`, on random signatures in both
directions (`crates/cli/tests/c_signatures.rs`).

- The DLLs of a program are no imports of the file. `bind_libraries` in `system.rt` loads them before `main` and fills a table with the addresses, so that a missing one gives a message and not a window of Windows. A call goes
  through that table.
- A proc that C calls, and a stub that calls C, keep `rdi`, `rsi`, `rbx`, `rbp`, `r12` to `r15` and `xmm6` to `xmm15`. They have unwind data with a handler: an exception or a `longjmp` that reaches it ends
  the program with a message.
- `r15` holds the start of the memory only while Vow runs. C keeps it, but a function that C calls cannot count on it: it reads the start from the state, which it finds relative to itself.

On ARM64 the convention is AAPCS64, with one change: for a function with `...` every argument is a number in `x0` to `x7` and then on the stack, floats and the named ones too, and a struct may be half in `x7` and half on the stack.
A proc that C calls keeps `x19` to `x30` and the low halves of `v8` to `v15`, and reads `x28` from the state. It finds the block of its thread in a slot of `TlsAlloc`, which only programs with such procs have.

### Libraries

`x86win/library.rs` lays out a library, `pe.rs` writes the DLL and `coff.rs` object files, archives and import libraries.

- There is no register for the memory as `gs` on Linux is. Each function of the library loads `r15`, on ARM64 `x28`, from its own data and gives C its value back, so two libraries in a process do not know of each other.
- `enter_library` and `leave_library` in `system.rt` hold the lock: an `SRWLOCK`, the number of the thread that has it and how often. The first call makes the memory.
- `loaded` is the `DllMain`. When the library is unloaded, it gives the memory back.
- Each function for C, and each stub that calls C, has unwind data with all that it saves and with a handler (`uncaught` in `system.rt`) that ends the process: C could catch the exception, and the library would stay locked.
  For a full stack there is a vectored handler as well (`full_stack`), since the routines of `x86rt.rs` have no unwind data. It acts only on a thread that is in the library. `loaded` removes it, and in a library
  that is a part of another file `atexit` of that file does.
- `enter_library` keeps 32 KiB at the end of the stack of the thread (`keep_stack`, `SetThreadStackGuarantee`). Windows writes the registers there before it calls a handler: 11,567 bytes on an Intel processor
  with AMX, and 1,663 to 3,263 on others. A thread keeps less than 12 KiB of its own, and without room the process ends with `0xC0000005`. If less than 41 KiB are left when C calls, the library keeps
  what Windows allows, down to 16 KiB. If C caught a full stack before and left the thread without a guard, `enter` makes a new one with `_resetstkoflw`. A stack that Windows did not make stays as it is: that of a coroutine can be from `malloc`.
- A library ends the process with `TerminateProcess`. `ExitProcess` would stop the other threads and then call every `DllMain`, which may wait for one of them or for the library.
- What a DLL calls is in its import table. In an object file each function of C is an external name, and `.drectve` names the libraries of the system for the linker.
- The object says that it knows Control Flow Guard (`@feat.00`, `.gfids$y`), so a program with `/guard:cf` can be linked with it.

### The file

`x86win/pe.rs` writes it. `.text` has no address that the loader would change, and nothing that can be written can be run.

## Safety

- `DYNAMICBASE`, `HIGHENTROPYVA` and `NXCOMPAT` are set.
- Control Flow Guard: the file lists the functions that may be called by address. The calls that the runtime makes through an address ask
  Windows first. Those of a program through its tables of functions stay inside of the table by their check, as on every target.
- The runtime loads libraries only from the directory of the system, so a `ws2_32.dll` next to the program is not used. The DLLs that a program names itself are looked for beside it first ([where](../FFI.md#libraries)),
  and never in the current directory.
- Every function has unwind data, so a debugger or a profiler can walk the stack. The hand-written routines of `x86rt.rs` and `x86par.rs` have none; a
  walk that begins inside of one of them goes wrong.

## `vow` on Windows

- `vow run` starts the program as a child in a job, which ends it with `vow`. Ctrl-C reaches the program.
- `vow test` cannot give a program files with the numbers 3 to 5. The program finds the ends of two pipes as handles in its standard input when
  `VOW_TEST_FILES` is set, and the number of its test in `VOW_TEST_NUMBER`, which it removes before the test starts (`given_files` and `test_number` in `system.rt`).
- A program on a disk with FAT32 or exFAT has no cache without `VOW_CACHE_KEY`. Those do not number their files, so `vow` cannot tell whether the key came with the program, and says so.
- `vow mcp` refuses a file on another disk or machine than its directory without asking for it: Windows would tell that machine who asks.
- `vow bench` counts the time and the memory of a program without those that it starts, and no instructions. `vow profile` is for Linux only.

## Tests

`crates/cli/tests/windows.rs` reads the files that the compiler writes on every system. On Windows `python3 ci/test.py` runs the tests that need no
other tools of Unix, among them all that compare compiled programs with the interpreter, and `crates/backend/tests/sys.rs`, which gives the same thousands of
operations on files to Windows and to the model of Linux in `crates/backend/src/world.rs`.

For ARM64 `crates/backend/src/x86win/arm64/machine.rs` runs the translation of `system.rt` on every system: it knows the instructions, a stack that has to be touched page by page, and the functions of Windows as the tests
of the translation to x86-64 have them. It runs random texts and compares what they do with `eval.rs`, and at each instruction it asks the unwind data for the caller. Programs for ARM64 run only on Windows on ARM64: CI has a
machine with Windows 11 for them.

The tests of C (`ffi`, `c_signatures`, `exports`, `library`) run programs for Windows on x86-64 on Linux, too, if `clang` and `lld-link` are there. `crates/cli/tests/windows_host/host.c` loads them: it has the
few functions of the system that these tests need, with the convention of Microsoft. It is no Windows: what depends on the system is tested on Windows.
