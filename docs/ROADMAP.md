# Roadmap: what is open

Only what Vow does not do yet. What it does is in [`LANGUAGE.md`](LANGUAGE.md) and the documents it
links. The order within a part is not a schedule. Times compared with other languages were measured on 23 to 26 December 2026.

## Trust

- **The path from the body of a function to core terms is the kernel's alone.** Statements are read by a second
  parser and compared with what was checked (LANGUAGE.md 9.6). The parsing, desugaring and elaboration of bodies happen
  once: a mistake there can make a program do something else than its text, within what its statements promise. The language
  server and the playground do not compare statements.
- **The checker in Vow knows a part of the core.** [`apps/vcheck`](internals/self.md) is proved to follow written rules for functions, data types and equality.
  Arithmetic by `auto` is there in part: what has [no plan](internals/self.md#plans) is not judged. `decreases`, linear values, procs and loops are open, in this order, and `vow check` does not use it.
- **The value of a first argument that a call leaves out is not compared with the text**, which does not say it. Both checkers check that
  the types fit it (LANGUAGE.md 9.6).
- **Lowering and the optimiser are tested, not proved.** They are tested against a reference interpreter
  with random programs; optimised code has no bounds checks, so a mistake can corrupt memory. The allocation of registers, the addresses in memory and the conditions are
  [checked in nearly all builds](internals/validate.md#the-check-of-the-machine-code), and the code of each instruction is tried with some numbers. The passes before it, what the code computes for all numbers, what vector loops compute, and that each load and store is in bounds are not yet.
- **What a load, a store and a vector instruction do is taken as true**: 38 axioms. Tests evaluate them in a model or run both sides.
- **Some properties of the library are only tested**: that a regex finds the leftmost match, that base64, hex and JSON read back what was
  written, that unpacking gives back what was packed (`gzip.checked` proves it for one text, by unpacking it), that `encoding.is_utf8` accepts what
  `encoding.of_chars` writes, that `floor` and `ceiling` of an `ordmap` give the nearest key, that a fold over a map goes through every key once, and
  that `bigint` is right for products beyond 200 by 1000 digits of 28 bits and for divisors of more than one digit.
- **`text.word` and `text.push_word` have no law**, and the solver knows nothing of `i64.and` with a constant of more than three runs of ones, such as
  `0x0f0f0f0f0f0f0f0f`. Hex, base64 and gzip read and write with them, so nothing about their bytes can be proved before.

## Proving

- **`auto` proves by induction only what it is asked.** `len(rev(a)) == len(a)` needs a lemma about `rev_onto(a, b)` for every `b`
  first. The message has that lemma, ready to be pasted, but `auto` does not declare it: a second induction needs a second function that calls itself, and
  a term has no place for one. A lemma with two new variables, or one that takes another lemma, is not found.
- **`auto` does not reorder `i64.or`**: `i64.or(i64.or(x, y), z) == i64.or(x, i64.or(y, z))` is not proved. Nor is one step of a loop that reads `a[from + i]` of an `I32s`, unless
  the two bounds of `from + i` are said before it.
- **No interface has a comparison with three results.** `vec.cmp` and `list.cmp` take one as an argument, since `std.Ord` has only `le`. What sorts, `ordmap`, `heap`
  and the equality of containers take it from the instance (LANGUAGE.md 5.14, `by`).
- **`table.Key` has no law.** Nothing proves that keys which are equal have the same hash. A table with keys of your own type is safe, but does not find a key when
  they have not. For the order of keys, `std.Ord`, the laws are proved.

## The language

- **Stored pure functions.** `std/fun.vow` stores functions with effects. One that proofs may call would need a rule in both checkers: a type `Fun(A, R)` with
  `Fun.make(E, env, f)` for `f: (ref e: E, a: A) -> R`, where `Fun.call(Fun.make(E, env, f), a)` computes to `f(env, a)`. `E` is a type hidden in a value, so `E` has to be
  smaller than `Fun(A, R)`: with `Fun` itself in the environment a function could call itself, and one that does not end proves anything.
- **A constant has at most about 400,000 numbers.** The kernel gives up after 20 million steps for a declaration. `vow check` takes about 2 KB of memory for each `i64` or text in a
  list, 5 KB for each `u8` and 11 KB for a row of three numbers. An
  empty `Array` cannot be written, a list stands only in a constant, and `T.unfold()` says what a table is, but `auto` does not read an element off it. On Windows the constants behind the first 16 KiB
  are copied when the program starts.
- **An `f32` outside of vector loops is computed with 64 bits** and a conversion on both sides of each operation. A sum in which each step waits for the last one takes three times as long as with `f64`.
  The code generators have instructions for 32 bits in vectors only.
- **A type argument `Half(100)` takes 8 bytes** with `type Half(n: i64) = i64 where 0 <= self && self * 2 in 0..n`: a field `x: Half(100)` takes one, but the elements of a `vec.Vec(Half(100))` have the
  layout for all `n`.

## The library

- **An expression that begins with a run of any length** and has no word to look for, such as `[a-z]+[0-9]+ [a-z]+`, takes 1.3 to 1.6 times the cycles of
  Rust's crate in `regex`: a match may begin at every letter. `is_match` of a short text takes 130 to 560 instructions.
- **`deque` is two vectors back to back**, not a ring, and takes 1.2 to 1.4 times what Rust's takes for a queue. A ring has empty places, and
  `vec` has no value for one. With an `option.Owned` in each place a ring took 1.35 times the cycles of the two vectors and 1.5 times their memory.
- **Digits are appended one at a time**, and the length of the text goes through memory for each. Writing numbers as JSON takes 1.5 (whole) to
  2.3 times (floats) what `serde_json` takes. A builtin that appends eight bytes at once would help: eight digits made at once and copied with the
  builtins of today take fewer instructions and as many cycles.
- **`sort.vec` takes 1.1 to 1.7 times what `sort_unstable` of Rust takes for numbers.** It gets the order as a function and may not copy an element, so
  for each pair it reads the place that the comparison has just chosen. `sorted.vec` copies the numbers and is as fast as Rust or faster for random ones up to
  80 and from 256 on. Around 100, and for few numbers that are almost in order, Rust is faster: 10 cycles for each of 48 with the last out of place, 23 here.
- **The search for more than three words, or for words of one or two bytes** (`std/search.vow`), looks up tables of 16 bytes, which is one instruction with
  AVX2, NEON and `simd128` and a loop on x86-64 without AVX2: there it takes 50 times as long, 12 to 17 cycles for each byte.

## Safety

- **A test is a fact only in a `proc`.** A `fn` can be called in a proof, where no test runs, so nothing is known there behind `a + b`. A loop that adds up numbers which may be
  anything keeps its test in each round, and so does a sum of values that were read from an array, also where the program never puts a large one there.
- **A `proc` may loop for ever unless it says `ends`, may deadlock, and recursion without a bound may overflow the stack.** `vow check --ends`,
  `--waits` and `--stack` name what has no reason. Locks and channels of `std/order.vow` cannot be waited for in a circle; `std/chan.vow`, cells and tokens have no order, and a program
  that wants one for its channels takes `order.channel`. `vow test --schedules` looks for deadlocks in tests, in many orders of the threads or all.
- **473 of the 3,978 procs of the library have no known end**, 77 of them for a reason of their own ([the list](../crates/cli/tests/library_ends/left.txt)); the others call these. They are TLS, certificates and SHA-1, whose loops have
  no measure yet, and so all that may read from a connection with TLS (HTTP, Redis, WebSocket); what runs a stored function (drivers of databases, tools of MCP, typefaces, and so the layout of pages); what calls the page; and servers.
- **"It ends" does not say when.** Many loops of the library end because they count their rounds, so what is proved is at most 2^63 of them. And it says nothing about waiting: that a thread which waits for a channel is woken is a
  property of `crates/lower/src/rt`, whose waits and wakes would have to be modelled and proved.
- **`derive (free, clone, eq, show)` of a type with itself in a vector has no known end**, as in `type T : Own { t(inner: vec.Vec(T)) }`. The kernel and the second checker would need the rule that an element of a vector is
  smaller than the value with the vector in it. The library writes these procs out and counts the levels.

## Targets

- **Windows** ([`internals/windows.md`](internals/windows.md)): a program there cannot call C, and there are no libraries for C. The first thing to settle is `c.long`,
  which has 64 bits in the proofs and 32 in the C of Microsoft. There is no target for ARM64: `x28` or another register would have to hold the start of
  the memory, and `system.rt` a second translation. Windows 11 on ARM64 runs the programs for x86-64. Also missing there are `term.suspend` and `path` functions for names as Windows writes them
  ([the list](internals/windows.md#what-is-missing)).
- **FreeBSD** ([`internals/freebsd.md`](internals/freebsd.md)): a program there cannot call C, there are no libraries for C, no windows for `std/ui`, no target for ARM64, and no
  `vow` in the releases. A program that calls C has to be linked dynamically and start its threads with `pthread_create`, as on macOS. The other BSDs have no target.
- **Libraries for C** ([`FFI.md`](FFI.md#calling-vow-from-c)) start no threads, and there are none for Intel Macs, Windows and FreeBSD. Several threads of C can call one, and it runs one at a time.
  On x86-64 Linux a thread of Vow has its block at `fs`, which belongs to the C library in a process of C. An array of structs needs fields in the order in which Vow stores them.
- **32 GiB of memory at most on Intel Macs** ([`internals/macos-x86.md`](internals/macos-x86.md)).
- **Programs for WASI have neither threads nor sockets**, because preview 1 has no way to start or open them, and **components have no
  streams, files or clocks**: they are for functions. Both would come with the interfaces of WASI 0.2 and 0.3.
- **WebAssembly in Safari is tested only as Playwright's WebKit** on a Mac.
- **A module with threads that a worker loads with `loadVow` can stand still in Firefox** while a WebDriver is attached. `new Worker` in a worker
  then sometimes never returns, also in a page without Vow (27 of 1,012 in Firefox 162, and none of 7,231 without a WebDriver): a wake-up goes to the
  wrong thread. By the source of Firefox its developer tools can cause it too; that was not seen. Pages of `--target web` and the playground start their threads from the page, where it does not happen.
- **TLS has had no outside audit** ([`TLS.md`](TLS.md)). It is TLS 1.3 without 0-RTT, and a client
  learns that a certificate was revoked only from the server's own answer or from a list that the program brings.
- **The stack of a thread in WebAssembly** is chosen by the engine everywhere but in Node. Bun 1.4 can stand still for ever, inside of the engine,
  when a process starts and ends several programs with threads at the same time (about once in 700); one after the other works.

## Speed

- **BLAKE3 takes 2.2 times the cycles of its C library with AVX2 on 1 MB**, SHA-512 1.5 times those of OpenSSL ([`internals/speed.md`](internals/speed.md), 11). The eight states of BLAKE3 are read from memory
  and written again in every round, because vectors of 32 bytes that a loop carries are split. AVX-512, VPCLMULQDQ and the x86-64 instructions for SHA-512 are not used.
- **Which functions run in another way on some processors** is a table in the compiler ([`internals/speed.md`](internals/speed.md), 11). A program cannot add its own.
- **gzip packs texts under 10 KB** at `usual` in 1.0 to 1.5 times the cycles of 0.2, up to 13% smaller. `Level.fast` packs as well as libdeflate's first level in 1.2 to 1.6 times its cycles.
- **The code generator** does not keep the length of a vector in a register while a loop appends or pops, takes `min(a, min(b, c) + 1)` in a loop
  two steps longer than needed, and uses one instruction more than clang to multiply four numbers by one factor ([`internals/speed.md`](internals/speed.md), 9).
  On ARM64 two operations on vectors that a program names take several instructions ([`internals/arm64.md`](internals/arm64.md#vectors-that-a-program-names)).
- **Maps lose to C**, because keys and values are kept apart from the index: a lookup is two dependent
  memory accesses.
- **Straight-line code is vectorised four numbers at a time only with AVX2.** AVX-512 is not used. Divisions by unknown numbers are
  not vectorised, and floats are only added in another order by `std/sums.vow`.
- **A quotient of 128 bits takes two divisions of 64 bits, three when it has more than 64 bits itself, and their corrections** (`i128.divided`, also for `i128.mul_div`), about 130 cycles, where
  x86-64 has one instruction for 128 bits by 64.
- **The register allocator parts a value's life only at calls.** Between them a value is in one place, and
  what memory holds is read again where two ways meet, if only one of them knows it: the length of a
  string after an append that may have made room.
- **`trees` gains less from four processors than C and Rust do** (on x86-64). It waits at the ends of its 13 parallel steps and for memory; the lock of the heap is 1 to 2% of it
  ([`internals/threads.md`](internals/threads.md)). Another way to share out the work would help, a change to the allocator would not.
- **Blocks under 1 KB go back to the system only when the program waits**, and only from 16 MiB on. A program that computes for hours after a peak keeps them until it allocates more than it ever had,
  and so does one whose threads wait in `net.accept` or in a read from a socket or a terminal, since those may have a time limit, or on Windows in any read; a read from a pipe, `http.serve`, channels, `task.ready` and `time.sleep` are fine. What a thread
  of a `par let` has for itself (up to 4 MiB, or its part of a quarter of the heap if that is more) stays with it while it has nothing to do. WebAssembly gives nothing back.
- **The heap of a program for Linux looks at every page of 2 MB when it asks for more memory, and not again when it uses pages that it gave back.** Whether that search is slow
  on a machine with scattered memory was only tried with a clock and answers that a test made up.
- **A small change to a list of 1,000 rows costs 2 to 4 ms of script with `std/ui/parts.vow`, and 0.6 to 0.8 ms when the DOM code is written by hand.** `view` still goes
  through all rows and hashes them ([`bench/WEB.md`](../bench/WEB.md#parts-that-are-drawn-again-only-when-they-change)).
- **Interfaces of `std/ui/` are on pages, in the terminal, and in windows on macOS and Linux only.** On Windows `--window` is refused.
  Files are chosen on pages only ([`UI.md`](UI.md#limits)).
