# What is trusted

A program that `vow check` accepts is right as far as these parts are right. Lines are of Rust, without blank lines, comments and tests.

| Part | Size | What a mistake in it can do |
|---|---:|---|
| `crates/kernel`, the type checker | 16,262 lines | accept a false proof, if the second checker does too |
| the search for proofs, in `crates/kernel` too (not trusted) | 2,880 lines | miss a proof; the kernel and the second checker check each proof that it finds |
| what writes out `x with { .. }`, `match ref x` and a last arm `other => ..`, in `crates/kernel` too | 444 lines | change what a program means, such as copy the wrong field, if the comparison with the text (below) misses it. No false proof gets through, because both checkers check what it writes |
| `crates/recheck`, the second checker | 15,573 lines | written separately; it checks every declaration that the first one accepts |
| `crates/arith`, the solver behind `auto` | 5,113 lines | accept a false fact, if the reader of certificates does too |
| what writes certificates, in `crates/arith` too (not trusted) | 2,449 lines | give a proof that the second checker does not follow, which refuses the program |
| the reader of certificates, in `crates/recheck` (`READER` in `ci/trusted.py`) | 1,104 lines | nothing alone: the solver has to claim the same false fact |
| what writes plans for `apps/vcheck`, in `crates/recheck` too (`PLANS` in `ci/trusted.py`, not trusted) | 1,718 lines | nothing in `vow check`, which does not use it |
| `crates/linear`, ownership | 1,603 lines | use after free, double free, a leak, if the second ownership checker does too |
| the second ownership checker, in `crates/recheck` too | 2,404 lines | nothing alone; both have to accept a program |
| `crates/validate`, the check of the passes and of the machine code | 15,843 lines | miss a mistake of the optimiser or in the allocation of registers; it only ever refuses programs |
| the code between a program and C: calls, libraries, the tables of the loader (`TO_C` in `ci/trusted.py`) | 6,239 lines | read or write anywhere, in a program that calls C or in a library |
| `axiom`s in `std/` | 38 | 6 on what memory does, 7 on strings, 9 on `vec.Vec`, 3 on `i64.ctz`; 13 on vector instructions, in a file that only programs with proofs about them import |
| trusted `builtin`s in `std/` | 486 functions, 27 types; 295 and 12 of them are vectors, about which only the 13 axioms of `std/laws/simd.vow` say something | a signature that promises more than the code does |
| functions that run in another way on some processors (`crates/lower/src/quick.rs`): CRC, SHA-1, SHA-2, base64; and `u64.quotient`, which is `div` on x86-64 (`crates/backend/src/wide.rs`) | 7 | another result than the body that the proofs are about. Four of them are, on such a processor, machine code written by hand (`crates/backend/src/crypt`), and a mistake there can also read or write memory that is not its own |

The other short forms are part of the first row. For types like `i64 where 0 <= self`, named arguments and `==`, the first checker builds finished terms and compares the types itself. If it left out
a comparison, only the second checker would find it.
`crates/kernel/src/ran.rs` and `sure.rs` belong there too. They write the test of a sum in front of the statement that needs it (LANGUAGE.md 5.13). The second checker sees that the proof
comes from a call that ran before, and the comparison with the text that the statement computes the sum. That nothing in front of it could end the program first is found by `sure.rs`
and checked by `crates/cli/tests/tested.rs` alone.

Also trusted:

- What the two parsers have in common: the reading of [`LANGUAGE.md`](LANGUAGE.md) by those who wrote them. The statement and the body of each declaration are read again by a second parser
  and compared with what was checked ([Language](LANGUAGE.md#96-checking-and-trust)). A mistake in the parser, in what it rewrites or in elaboration is found there if the second one does not make
  it, too. `bodies.rs` and `wrong_bodies.rs` in `crates/recheck/tests`, and `crates/cli/tests/statements.rs`, damage terms or put another program in their place, and want each fault to be told of.
- Which files a file imports and what its package says about sums (LANGUAGE.md 5.13): the comparison takes both from the loader.
- What a declaration says about a member of an interface for a type that has to be computed, `Rank.le` for `Op(true)`, or that the type which is expected can
  have decided ([Language](LANGUAGE.md#96-checking-and-trust)). It is not compared with its file, and `vow check` lists it as such.
- What the solver keeps of its answers while `vow` runs (`asked.rs` in `crates/arith`), as far as the first checker uses it. An answer counts for a question that is the same in every byte.
  The second checker takes the certificate from there, reads it, and remembers for the same facts and goal that it did (`decide.rs`). Nothing of this is written to a file.
- What hands declarations to several threads and collects the verdicts: [below](#several-threads).
- That the count of an `arc.Arc` ([Threads](THREADS.md#stdarcvow)) is the number of its handles: `crates/lower/src/rt/arc.rs`. With a count that is too low a value would be freed while others read it. The type system sees to it that
  each handle is given back once.
- The argument on paper that no function which borrows outlives the call that it is given to, behind the type of a generic function or kept in a stored function or by a thread: [`internals/hidden.md`](internals/hidden.md). Both ownership checkers follow it, each with code of its own. They believe of three builtins that they keep no function that is given to them: `fun.call`, `fun.run` and `task.threads`. Of every other builtin and every `extern` they take for granted that it keeps what it gets.
  Of three builtins they believe that the result is an element as it was put in: `Array.get`, `vec.at` and `arc.at`.
- What gives `vow` its own memory: `crates/cli/src/pool.rs`, and for large blocks the system.
- The compiler after the checkers: lowering, optimiser and code generators. They are tested against an interpreter with random programs. Optimised code has no bounds
  checks, so a mistake there can corrupt memory.
- Not the allocation of registers for x86-64 and ARM64, on Linux, macOS, Windows and FreeBSD alike: [a separate check](internals/validate.md), which runs in all builds [but these](internals/validate.md#the-check-of-the-machine-code), follows the finished machine code and refuses it if a
  value is not where it is needed, a call destroys a register that is still in use, a jump goes elsewhere, also by a table, a load or store uses another address or fills the register in another way, a comparison of
  64-bit integers asks something else, a word of the runtime is read from another place, the kind of step that an instruction is for, such as a multiplication, is not in its code,
  or its code gives another result than the instruction means for some chosen numbers.
- Not the passes from the loops on (unrolling, code moved out of loops, loads taken from stores, divisions as products and the others in [this list](internals/validate.md#the-passes)): the same check
  compares each function in front of them and behind them, for the same targets. A function that it cannot follow is made again with fewer passes. One that is too large for it even then is built, and `vow build` says so on stderr. It believes that a length which the program reads from its memory is at most 2^40.
- What that check does not compare. It tries the code of an instruction with 2 to 14 choices of numbers, so a mistake for other numbers only passes
  ([the whole list](internals/validate.md#what-it-does-not-check)). It believes the program that a `match` without a last arm gets no other number, and it takes any end of the program as that of a bounds check. It does not check that an address is
  in bounds, what vector loops compute and do with memory, the runtime, nor lowering, the inliner and [what else runs before the loop passes](internals/validate.md#what-it-does-not-check). Tests alone stand behind all of these.
- That nothing writes to a constant or a text of the program: the checkers lend them, and the rest rests on the compiler. The first 16 KiB of them are copied when
  a native program starts and can be written like any other memory. The others are pages of the program file, or a copy on Windows and where the system refuses to map
  them, and a write to one ends the program. The code that maps them (`map_constants` in `crates/backend/src/x86.rs` and `a64rt.rs`) is a part of the runtime.
- That no vector, string or `Bytes` has more than 2^40 elements. The allocator gives no block above 2^40 bytes, and each element takes one or more. The laws of
  the library do not say it: `vec.push_is` allows a length up to the largest `i64`. The code generators use it to tell which sums of lengths fit. The interpreter in the tests looks at each length
  that is read.
- That a sum has no test where the intervals say that it fits (`crates/backend/src/range.rs`), and that a loop has none behind the test that puts its first
  numbers below a power of two (`range/room.rs`). A mistake there gives a wrong number, or an index that was proved for another one. `crates/backend/tests/room.rs` compares
  such loops with the interpreter, with numbers that start at the edge.
- How many bytes a field takes ([Language](LANGUAGE.md#93-representation)). `crates/lower/src/small.rs` reads the ends of the numbers from the condition of the type, whose proof both
  checkers saw for every value. Where the condition computes something, the solver finds the ends, and each checker asks it (`narrow.rs` in both), the second one for a certificate. A mistake there cuts numbers off when they are stored. So does a condition that is not true: one that an `axiom` of the program
  says, or one that a library for C cannot test and its caller breaks. Numbers from C, JavaScript, files and the network are never of such a type before a test.
- Which function runs instead of which, after `compile fn` ([Language](LANGUAGE.md#515-a-function-that-runs-as-another)): both checkers accept the proof and compare
  the types, and the lowering reads the two names from the statement that they checked. For a proof a sum that ends the program is the one that wraps around, so
  no checker says whether `g` can end a program where `f` does not. The lowering does (`E3072`), and it lets nobody replace a function of another package (`E3071`).
  `vow check` lists them for the program and each package, and with `--json` also those of the parts of the library that the program loads.
- In a program for Windows, `system.rt` in `crates/backend/src/x86win`: 4,677 lines that do there what the kernel does on Linux, and the two translations of it to
  machine code (`x86win/lang.rs`, and `x86win/arm64` for ARM64 with the code around it). The check of the registers does not follow these, nor any other part of the runtime. A test runs random
  texts through both and compares what they do, and another one the unwind data with the instructions.
- In a program for FreeBSD, `system.rt` in `crates/backend/src/x86bsd`: 2,026 lines that turn the calls, structs, flags, signals and errors of Linux into those of FreeBSD, and
  `x86bsd.rs`, which starts the program and its threads. A C compiler has compared their numbers with the headers of FreeBSD 14.5 and 15.2 (`ci/freebsd_constants.py`).
- In a component and in a program for WASI 0.2: `crates/lower/src/wasi/two.rs`, which calls the host for files, streams, clocks and sockets, and
  `crates/cli/src/component.rs` and `wit.rs`, which describe the module. A mistake in the first can give a wrong answer, use the file or connection of
  another handle, or write outside of a buffer, but not outside of the memory of the module, which the engine keeps. It relies on the conditions of the builtins in `std/` for the ranges of
  buffers. What they leave open it tests: the numbers in `net.watch_once`, which it looks up among the open handles, the sizes and families of addresses, options, and places in files. A mistake in the others is a component that the host refuses or that reads an argument wrongly. The host itself is trusted, too, and so is the text of
  its interfaces, `wasi.wit`.
- In a program that calls C ([FFI](FFI.md)): each `extern "C"` declaration, which `vow check` lists, and the C library itself. A program with `--window` calls C, too: the declarations are those of
  the library, and `vow check --window` lists them. (That the program calls C as the
  declaration says is compared a second time, too.) A mistake in one of them can read or write
  anywhere.
- In a library for C (`vow build --emit`): whoever calls it. A function tests its conditions where a program can test them; the header lists the others.
- What `vow` remembers of earlier runs, in the directory `.vow-cache`: see below. `--no-cache` uses none of it.

A third checker, [`apps/vcheck`](internals/self.md), is written in Vow, with written rules and a proof that it follows them. It knows a part of the core language, with linear values, `ref`, procs and loops, and without texts and threads, and `vow check` does not
use it: nothing above is trusted less because of it. It is compared with the second checker in the tests.

`vow check FILE` lists the `axiom`s that your own files declare and the laws of the library that the program uses. A program with an `axiom` of its own is built with bounds tests. A library for C that uses memory of C
cannot have them, not even with `--no-opt`, so there an `axiom` is an error (`E3015`).

## What is remembered

`vow check`, `vow build` and `vow run` keep six kinds of entries in `.vow-cache` (or `$VOW_CACHE_DIR`), so that a second run is short.

| Entry | What it is believed to say | When it counts |
|---|---|---|
| a declaration | both checkers accepted it, and this is its elaborated form | the same declaration, and everything it mentions means the same |
| a file | the same of all its declarations | the same text and names from the files that it imports, and everything it mentions means the same |
| what a `derive` of the program made | the function gave this text for the type, in so many steps | the same type, and the same text of the file with the function and of all that it imports |
| a comparison | the second parser read the same in the file as was checked | the same file, and all that it asked about other files is answered the same |
| code | this is what the code generator makes of the program, and [the check of the machine code](internals/validate.md) accepted it, unless it is [one that is not compared](internals/validate.md#the-check-of-the-machine-code) | the same lowered program, target and options, `--no-validate` among them |
| a run | what the command said and built | the same command and options in the same directory, and the same files at the same paths |

- **Every entry belongs to one compiler.** The key has a hash of the sources of both checkers, and that of all others a hash of the whole compiler with its library.
- **With and without the second checker are two worlds.** What was checked with `--no-recheck` is found by runs with `--no-recheck` only. A run with the second checker
  checks it again. Code does not say that anything was checked, so both use the same.
- **What a `proc` does is not part of its meaning, but for whether it ends.** A proc never computes in a type, so a declaration that calls one depends on its type, and on what
  the kernel found in its body about its end ([`LANGUAGE.md`](LANGUAGE.md) 5.12): `ends`, `forever` or nothing. Both checkers keep to that; if
  one did not, a change in the body of a proc could go unnoticed by its callers.
- **What `auto` looked for by name is part of an entry.** It tries the lemmas `f_..` about a function `f` of its goal within fixed limits, so a new one can make it miss a proof
  that it found before. An entry of a declaration or a file has the names it asked for and the hash of what was found: which lemmas there are, and what they state. When
  that is different now, the entry does not count, and what you see is what an empty cache gives.
- **Files are compared by their SHA-256**, not by their times. The hash is of the text that was checked, also when the file changes during the run.
- **Only what you wrote counts.** Each entry has a code (HMAC-SHA256) that is made with a key of yours: 32 random bytes in a file that only you can read, outside of
  every project. A `.vow-cache` that came with a cloned repository or an archive was written with another key, so nothing in it is used, and your own entries take its
  place. An entry that is cut, changed or under another name counts as none, too.
- **The key** is `~/.local/state/vow/key`, or `$XDG_STATE_HOME/vow/key`, on macOS `~/Library/Application Support/vow/key`, and on Windows
  `%LOCALAPPDATA%\vow-key\key`. The first command that needs it makes it.
  If you delete it, everything is checked once more. `vow` says so and works without a cache if there is no key and none can be made, if the mode of the file lets others read or
  write it, or if the directory that it would be made in belongs to another user, as with `sudo` in the home of who called it. It does not look at access control lists,
  which macOS and some Linux systems have besides the mode.
- **On Windows** the key and its directory get a list that gives rights to you alone. `vow` refuses a key if it belongs to another user, or if its list gives any right to
  somebody other than you, the system and the administrators, who can take every file. It does not look at who can write to the directories of the cache: entries of others lack your key.
- **A key that is with the program is refused**, because it can have come with it: files that you unpacked belong to you. With links resolved, that is a key below the directory that
  holds the cache, below the one that `vow` runs in, or below one with a `vow.pkg`. One place counts always: the usual one that is named above, `.local/state`, `Library/Application Support` or `AppData\Local`, in the home that the system's list
  of users has for you. `$HOME` does not decide that. So a program directly in your home, or in `/` of a container, has a cache, and a directory with a program that is only
  declared to be the home has none. `vow` says so then, and `VOW_CACHE_KEY` can hold a key.
- **Who has the key can write entries**: make a program "check", and choose what `vow run` runs. That is every program that runs as you, which could also change your sources
  and `vow` itself.
- **On a computer with other users**, `vow` uses the cache and each directory in it only if it belongs to you, is no link, and nobody else can write to it. Otherwise
  it says so and does that part of the work again. Of a `.vow-cache` and the directories in it that it uses, it takes the right to write from others first: version 0.1.0 made them with the
  rights of all new directories. What others put there before lacks your key and is not used. It does not look at the directories above. Who can write to one of those can put another cache there while `vow` runs,
  and other sources, too.
- **In CI and in containers** the home is often new for each job. The key is new then, too, and a cache from an earlier job is not used. `VOW_CACHE_KEY` can hold a key
  instead: any text of 32 characters or more, such as `openssl rand -hex 32` prints. Jobs that share a `$VOW_CACHE_DIR` find what the others wrote if they have the same
  one, and otherwise each replaces the entries of the others. Treat it as a secret, and do not give it to jobs that run changes of strangers, which could write entries for all others:
  without it they only do not find what the others wrote. A program that `vow run` or `vow test` starts can read it.
- **The entries stay below 512 MiB.** Those that were not used for the longest time go first. Files that `vow` did not write stay, also if `$VOW_CACHE_DIR` has other things in it.

An entry of a file or a run is a shorter way to what the entries of the declarations said before. Neither makes something count that would not have counted declaration by
declaration, but for a mistake in `crates/cache` or in `units.rs`, `compared.rs`, `code.rs` or `again.rs` of `crates/cli/src`. A release should be built with `--no-cache`.

## Several threads

`vow check` and `vow build` work with several threads (`VOW_THREADS`, [`LANGUAGE.md`](LANGUAGE.md) 9.6). What a program is found to be, and every byte that is written, is the same with one.

- **Each thread has both checkers for itself.** They share no terms and no tables. A checker that needs a declaration which another thread checked reads the elaborated form that this one wrote down, in the format of
  the cache, as it reads one from the cache. It finds only declarations that come before the one it checks, and waits for one that is not ready.
- **The second checker looks at what the others get**: the kernel's result, written down and read again.
- **One thread decides.** It goes through the program in its order and takes the verdicts of the others one by one. At the first declaration that one of the checkers did not accept it stops the others,
  and checks that one and all that follow itself.
- **Every declaration is counted**, where a checker says that it accepted it. A program is right only if both counts are the number of its declarations. If a thread panics or says nothing about a declaration, the
  program is refused (`E2099`).
- The check of the machine code also has to say something about every function. A function that no thread followed to its end is an error.

A mistake in `crates/cache/src/ahead.rs` or in `crates/core/src/workers.rs` can make a declaration count that was checked against others than it should be. A build with `VOW_THREADS=1` uses neither for the two checkers.

## Which commands run a program

| Command | What it runs of a project |
|---|---|
| `vow run`, `vow profile` | the program, with your rights |
| `vow test`, `vow bench`, and the tool `test` of `vow mcp` | the tests and measurements, with your rights. `vow bench --against DIR` runs the executables in `DIR`, `vow bench -- COMMAND` the command |
| `vow doc --run-examples` | every example in the comments, with your rights |
| `vow doc` | the examples that do nothing outside of their own process, in a process with limits of time and, on Linux, of memory; the others are checked and not run |
| `vow check`, `build`, `lint`, `fmt`, `expand`, `effects`, `query`, `core`, `lsp`, `add`, `fetch`, and the other tools of `vow mcp` | no program. A `derive` that the project has, and what a proof computes, is evaluated in the compiler, where there are no files, no network and no other programs, within limits |

The lenses **Run**, **Run test** and **Run benchmark** of an editor start `vow run`, `vow test` and `vow bench` when you click them. `vow add` and `vow fetch` start `git`, which runs nothing of what it fetches.

For all of them a project is only text. They read the file that you name, what is in the directory of the project, what its `vow.pkg` names as a path, and what an import names with `..`:

- **A link in the place of a source file**, also of the one that you name, is followed only to a file whose name ends in `.vow`. That file can be anywhere, since many
  tools lay out sources as links; so its lines can be in a message. A link to any other file, to a pipe or to a device is an error.
  When you name a file with a directory in its path, such as `d/env`, that file is read, also when `d` is a link: you asked for it.
- **A link in the place of a `vow.pkg` or a `vow.lock`** is followed only inside of the directory of its package. But a source that a link leads to
  belongs to the package in which it is, so the `vow.pkg` there is read, too, and a line of it can be in a message.
- **`vow fmt` and `vow lint --fix` do not write through a link that leads out of the project**: out of the package that the file is in by its path, and of each package around that one. Without a
  package it is the directory of the file. A path such as `link/../a.vow` has to stay in the project both for the system, which follows the link first, and by its
  names. Name the file itself to change it.
- **Without `-o` nothing is written to a place that is a link**: `vow doc`, `vow build` and `vow profile` ask for `-o` then.
- **`vow mcp` reads nothing outside of its directory**, wherever a link leads.

Control characters in names, sources and the output of tests are printed as signs such as `␛`, so that a project cannot give commands to your terminal.

## What a check does not say

- **A number may be too large.** Where nothing proves that a sum, a difference or a product fits into an `i64`, the program tests it and ends if it does
  not. A package with `overflow prove` compiles only with the proofs; in one with `overflow wrap` such a number is wrong and nothing says so.
- **A `proc` may not end**, unless it says `ends`: then both checkers proved that it does a finite number of steps, which leaves waiting for a channel or a
  socket for ever ([`LANGUAGE.md`](LANGUAGE.md) 5.12). One that says `forever` goes on only in loops with that word. `vow check --ends` lists the others, and `vow check --stack` says which recursion has no bound. A `fn` always ends. `vow test --schedules` runs a test in many
  orders of its threads and finds deadlocks. `vow check --waits` lists where threads could wait for each other's locks, channels, cells and tokens in a circle, and says what it does not look at; that the list is complete is not checked a second time.
- **Only what is stated is proved.** If a type says that the result is not less than either argument, a function that returns one more than both is accepted.
- **The outside world.** What a file holds or a server answers is never a fact. Test it.
- **The cryptography** is tested against OpenSSL and has not been audited. [TLS](TLS.md) says what it rests on.

[Safety](../bench/safety/README.md) shows 14 common mistakes in Vow, C, Rust, C# and JavaScript and what happens to each.
[Roadmap](ROADMAP.md) lists what is missing.
