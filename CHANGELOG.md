# Changelog

## 0.5.0 (2 January 2027)

`vow check` refuses every program we know of that uses a text after it was freed. In 0.4.0 two kinds could pass it and were refused only by `vow build`: a function that borrows and leaves generic code inside another value, and one that is kept in a
`fun.Proc`, by a thread or in a channel. Both checkers look for them now, each on its own.

`vow build`, `vow run` and `vow test` check what the optimiser did: each function is compared with what it was before, for all native targets. This makes a build about 5 to 10 % slower. Not compared are the first step, which inlines and
simplifies, and loops that were made to work on several numbers at once (`docs/internals/validate.md`).

Functions that change a vector many times in a row can be checked, and `apps/vcheck`, the checker written in Vow, judges procs and loops.

Programs that `vow build` accepts with 0.4 need no change, but for three rare forms that are listed below.

### What has to be changed in a program from 0.4

- `vow check` asks generic code whether it could keep a function that borrows, or one that waits for more and holds a text, behind its `T`. A declaration that makes such a call is refused with `E2509` where it gets a type
  with a function in it: `keep((n: i64) -> i64, ..)` for a `keep` that calls its `k: (f: (n: i64) -> i64) -> T` with a lambda that borrows. It could call that after the text was freed. Let the call give a value that is no
  function, or write the code for the function type. Refused in the generic code itself are such a call inside of a lambda that has the type as its own parameter, in a loop with a type as its variable, and with a type from a
  field, and the name of such a declaration as an argument. `vec.fold(i64, (n: i64) -> i64, v, ..)`, whose result is called at once, is refused like the same with a `let`.
  A `compile fn` from a function that takes all types to one that does not is `E2720`. `fun.call` and `fun.run` in generic code ask for a type that is no function, too.
  Only proofs can meet this: code that runs with such types could not be built before either. Nothing in the library, the examples and the apps had to change.
- `vow check` refuses a call that gives a function which borrows to a declaration that keeps it (`E2521`): in a `fun.Proc` or `fun.Once`, for a thread, in a channel, behind a lock, or through others that do. Before, only
  `vow build` and `vow run` did. Three things that could be built are refused now. No program of ours has one:
  - Inside a lambda, a call of a parameter of that lambda with both a function that borrows and one that keeps: `fn(h) => h(fn(n) => n + Str.len(s), keep)`. Call the two apart, or offer both with a `service` and `provide`.
    A parameter of a declaration can be called so, but then the declaration can't be given on as a value.
  - A declaration that is wrong in this way and that nothing calls. `vow build` left it out.
  - A declaration with a parameter that gets two others, `proc h(x: .., body: .., k: ..) -> i64 { body(x, k) }`, called with an `x` that borrows and a `k` that keeps, also if this `body` does not give the one to the other.
  In all other cases give what is kept its own copy, or let it take what it needs as its environment (`docs/LANGUAGE.md` 5.7).
- A function in a data value, a vector or the variable of a loop may not be one that borrows or keeps, also where the program puts it there by way of another function. Such programs could not be built either (`E3003`).
- `compile fn g = f` is `E2720` if `g` keeps a function that `f` only calls.

### The language and its checkers

- The known gap of 0.4.0 is closed, as far as we know: a function that borrows does not get out of a call behind a type that the code does not see, in `vow check` too. This holds for a field of a data type, for a type that is
  computed, given in part or an axiom, for functions that hand it on, for `fun.call` and `fun.run`, and for a `compile fn`. Both checkers ask for it, each on its own. A generic function that cannot do this harm takes a function type as
  before. `docs/internals/hidden.md` has the rule and why it is enough.
- A lambda with a name that borrows a text can give a value with a function in it that borrows nothing. It was `E4107`, a disagreement of the two checkers.
- A lambda that mentions a borrowed text only in a `ghost let` or a ghost argument does not borrow it.
- `k((n: i64) -> i64, s)` with a `k: (ghost R: Type, a: Str) -> R` is `E2509`. Only the second checker saw this, and the message said that the two disagree.
- `a + b` with two `f32` says that the operators on them end with a dot, `+.`, as it does for `f64`. It advised to write an instance of `std.Add`, which does not help.
- `vow check` finds a function that is kept longer than what it borrows. Nothing has to be written for it: both checkers find for each declaration which functions it may not be given, each on its own, and the second one believes nothing of
  what the first one found. Before, a program could pass `vow check` and be refused by `vow build`. `docs/internals/hidden.md` has the rule, why it is enough, and which right programs it refuses.
- `k((n: i64) -> i64, fn(n) => n, 1)` with a `k: (ghost R: Type, a: R) -> R` is right, and no internal error `E2549` any more. The same for a `T` that is a function which takes an owned text, and for a type that is computed.
- A function that changes records in a vector several times in a row, each from what the change before left, is checked. After four changes or so it was `E2038: gave up after 20000000 steps`. Sixteen changes of
  records with 8 fields take 217,000 steps in the kernel and 122,000 in the second checker.
- The checker in Vow, `apps/vcheck`, judges procs and loops. It is proved to follow written rules for statements, tests, loop variables and their conditions, `continue` and `break`, and what a loop takes from outside. Of the 11,917 procs with a body in `examples/` it proves 6,390.
  2,661 more have types and ownership that follow the rules, and say that they end for a reason that the file does not have: they are `not judged`. `vow check` does not use this checker.
- The checker in Vow takes a data type whose argument is a name with a computed type, such as `Box(T())` after `fn K() -> Type(1) { Type }` and `fn T() -> K() { i64 }`. It was refused.

### The compiler and the tools

- `vow build`, `vow run` and `vow test` compare each function in front of the passes of the optimiser with what goes to the register allocator, for all native targets. A function that the check cannot follow is made again with
  fewer passes; one where something is not the same after that ends the build with `E4120` (`docs/internals/validate.md`). A function that is too large for the comparison is built with the fewest passes, and a note of `vow build` and `vow run` on stderr says so
  (`not_compared` in `--json`). `vow build --counts` says how many functions were compared and which have fewer passes, and why; `--no-validate` turns it off.

## 0.4.0 (1 January 2027)

Vow makes programs for two more systems, FreeBSD and Windows on ARM64, and whole programs as components of WASI 0.2. On Windows a program can call C and be called from C. `sort.vec(v)` and `ordmap.new(Str, i64)` find the
comparison of a type by themselves, there are `f32` and values with several owners, and a server can have several certificates and exchange them while it runs. The library sorts, hashes, searches and turns numbers into text faster.

`vow check` relies on less. What `auto` proves about numbers is written down step by step and checked again without the solver, and the body of every function is compared with its text by a second parser. `apps/vcheck` is a
checker written in Vow itself: it does not judge every program yet, but it is proved that what it accepts follows the rules that are written down for it.

Most programs from 0.3 need no change. The library has many new names that a program cannot use for its own: `vow check` says `E1003` at each, and another name is the repair. The section below has the rest.

### What has to be changed in a program from 0.3

- Names that belong to the library now are refused in a program with `E1003`. All that begin with `arc.`, `box.`, `crl.`, `f32.`, `files.`, `parts.`, `prose.` or `ptr.` are among them, also when a program does not import these
  modules, and so is a type `f32`. The others stand below, with the change that they belong to.
- A call with all arguments but the comparison is a call with the comparison of the type now, where it was a function that waited for one: `ordmap.new(Str, i64)`, `heap.new(i64)`, `ordmap.Map(Str, i64)`. For the function write
  `fn(le) => ordmap.new(Str, i64, le)`.
- `websocket.post_as` sends only messages, of text or of bytes.
- `hash.add`, and with it `derive (hash)`, gives other numbers than in 0.3. That matters only to a program that keeps them in a file or sends them.
- Helpers of the library that are gone: `hard.digest_once`, `hard.digest_text_once` and `hard.sha256` (`sha2.text256` does the same), `std.push_first`, `float.point`, `float.digits`, `i128.low`, `i128.digit`, `i128.below`,
  `i128.fewer` and `i128.zeros`.
- `auto` no longer works out the length of the text of a number that stands in the program, as in `Str.len($"{123}") == 3`: such texts are made with vectors of bytes now. Compare the length when the program runs.
- The names `jpeg.has_nothing`, `sort.by_key_len`, `sort.by_key_moves`, `sort.by_key_ordered`, `sort.len_kept`, `sort.stable_len`, `sort.vec_len`,
  `sorted.u64_len`, `sorted.vec_len`, `sorted.vec_ordered`, `ui.millis`, `watch.look_once`,
  `websocket.most_later` and `websocket.put_between` belong to the library now.
- `c.long` and `c.ulong` have 32 bits in C on Windows. A program for Linux or macOS does not change.
- `fs.turned` and `fs.with_slashes`, helpers of `std/fs.vow`, are gone: `winpath.turned` is the first one, and `winpath.slashes(p)` gives what the second one did.
- `x509.drop` and `http.clone_front` are procs, so an `fn` cannot call them.
- `http.Front` has one more constructor, `live`, and `x509.Why` two more, `revoked` and `unlisted`: a `match` on one of them needs these arms (`E2017`). `tls.begin` has one more parameter, the trusted certificates, before `old`. Programs that take `tls.Identity`,
  `tls.Session` or `x509.Pool` apart find other fields.
- A server with TLS refuses a client that asks for two names (alert 47), that sends a list of names that is not well formed (alert 50), or that asks for
  another name in its second hello (alert 47). Before, it did not look at them.

### The language and its checkers

- Known gap: `vow check` can accept a function that leaves generic code inside another value and reads something after it was freed. `vow build` and `vow run` refuse all such programs that we know of ([7.2](docs/LANGUAGE.md#72-the-rules), rule 9).
- `vow check` without a cache takes less processor time than in v0.3.1, although the second checker now follows a written proof for each `auto` about numbers: 201 s for 242 modules
  of the library, one after the other on one thread, where v0.3.1 took 217 s. The 60 programs in `examples/` took 37 s in both, 17 programs in `apps/` 37 s after 40 s. Modules whose proofs have become more
  take longer: `std/laws/map.vow` 5.7 s after 4.1 s.
- A library for C (`vow build --emit obj|lib|shared`) can have structs, arrays, several values of Vow and functions of C in its `export`s. The header declares the structs and tests their sizes and the places
  of their fields. Vow reads and writes an array of C in place. A `proc` parameter is a function pointer with a `void *`. [`FFI.md`](docs/FFI.md#calling-vow-from-c) has an example.
- `std/ptr.vow`: `ptr.To(T)`, a struct or a number behind a pointer of C, and `ptr.Parts(T)`, a result whose fields C gets one by one, so that a value that the function gives back keeps its pointer. A program that declares names which begin with `ptr.` has to rename them, also when it does not import this module.
- A number with a condition in its type (`m: Month`) can be a parameter of an `export` for C. It is an `int64_t`, and the function tests it.
- In a library for C, a pointer that a function has taken already, one to a value of another type and one that never came from the library end the process with a message. They were used as they were.
- In the header of a library, a parameter whose name has a capital or is a macro of C (`N`, `errno`) has a `_` behind it. Callers in C do not notice it.
- `vec.Vec(T)` and `Array(T, 8)` that a library gives to C have `.._data`, `.._size` and `.._free` in the header.
- A `const` can be a list of lists, a value with lists in it, or an `Array`: `const ROWS: vec.Table(vec.Vec(i64), _) = [[1], [2, 3]];`, `const DAYS: Array(i64, _) = [31, 28, 31];`. `_` is counted in the
  types of the inner lists, too, and `auto` proves an index into one of a `vec.Table(vec.Table(i64, _), _)`.
- `std/vec.vow` has new functions that lists are made of. A program that declares `vec.table_2`, `vec.table_3`, `vec.table_4`, `vec.table_8`, `vec.table_64`, `vec.table_and`, `vec.table_array` or `vec.table_array_from` has to rename it, and so has one that declares `hpack.Field` or `hpack.STATIC`.
- `std/f32.vow`: `f32`, an IEEE 754 number of 32 bits. It takes 4 bytes in arrays, vectors and recursive types, has the operators and literals of `f64`, prints the shortest digits that read back as the same
  `f32`, and `derive` knows it. `f32.of` and `f32.to_f64` convert. A program that declares a type `f32` of its own has to rename it.
- `std/arc.vow`: one value with several owners, also in different threads. The last handle that is given back gives the value to be freed.
- `std/box.vow`: a value in a block of its own, for a constructor that is much larger than the others of its type.
- A program that declares names which begin with `f32.`, `arc.` or `box.` has to rename them, also when it does not import these modules.
- Under `overflow trap`, which is the default, a loop ends where one of its variables is counted up by a sum: `loop (i: i64 = 0) { .. continue(i + 1) }`. The program ends at the latest when `i + 1` does
  not fit. It was `E2702`, unless the body compared `i` with something. With `overflow wrap` and `+%` nothing has changed. Programs that said `ends` and were refused for this alone are accepted.
- A measure that follows from the test of a sum, or from the length of a vector after a `push`, is found before everything that is known at the `continue` is worked out. A loop behind five `if`s about a function
  that unfolds took 740,000 blocks of memory to check, and takes 22,000; others were refused with `E2703`.
- In a `proc`, `auto` knows behind `a + b`, `a - b` and `a * b` that the result fitted, because the program would have ended there. `s[a + 1]` behind `let c = a + 1` needs no
  `if i64.add_fits(a, 1)`, and a loop `where 0 <= i` may go on with `i + 1`. Tests that the first one makes unnecessary are left out. In a `fn` nothing is known behind a sum: a
  proof may call it, and nothing runs there.
- `auto(f, !g)` looks for a proof with the lemma `f`, whatever it is called, and without `g`.
- `f.unfold(1, 0)` proves the equation that one writes for it also where `f` calls itself and proves a condition. It was `E2002`.
- Where a proof takes an induction about every accumulator, as `len(rev_onto(a, L.nil)) == len(a)` does, the message has the lemma that does it, ready to be pasted:
  `fn len_rev_onto(ghost a: L, ghost b: L) -> len(rev_onto(a, b)) == len(a) + len(b) { auto }`.
- `i64.add_must_fit(a, b)`, `i64.sub_must_fit` and `i64.mul_must_fit` are procs that give the proof that a result fits, or end the program.
- `auto` proves a goal that is word for word a fact in scope also where a function stands in it, and it knows that two masks one behind the other are one:
  `i64.and(i64.and(x, 1085102592571150095), 255) == i64.and(x, 15)`.
- True programs were refused with "the two checkers disagree" (`E2631`, `E2602`) where the type of a `let` or an argument was left out and has a condition about two literals in
  it, such as `0 <= 0`.
- **A call can leave an argument to the instance.** `le: (ref a: T, ref b: T) -> Bool by std.Ord.le` in the parameters of a `fn`, `proc` or `type` is an argument
  like any other, and a call without it takes the function that the type has: `sort.vec(v)`, `ordmap.new(Str, i64)` (LANGUAGE.md 5.14). `order: sort.Preorder(T, le) by sort.type_order`
  does the same for the laws of an instance. `vow expand` writes what a call takes.
- A call can leave out a function that the other arguments show: `ordmap.get(m, k, 0)` for a map in any order. `E2070` said before that it would compute `sort.str_le` again, and
  every call had to give all arguments.
- `E1128` says that `by derive` makes the instance.
- What `auto` proves about numbers is checked a second time. The solver writes down each step of a proof, and the second checker follows the steps with
  arithmetic of its own. Until now both checkers asked the same solver, so a mistake there was found by neither. `--no-recheck` leaves this out.
- The file that `vow core` writes says for each `auto` why its goal holds: that both sides are equal by definition, or the types it follows from and the steps of
  the proof. The first line of the file is now `vow-core 2`.
- `apps/vcheck`, the checker in Vow, judges an `auto` too: that both sides are equal by definition, and sums, differences, products with a constant, comparisons and conditions, also where they wrap.
  It is proved that such a goal holds for all numbers for which the facts do. In `examples/` 2,167 declarations are left that it does not judge because of `auto`; there were 3,700, with one program less.
- When a proof of the solver has too many steps, or numbers that are too large, to be written down, the message is `E2691` and says so. State a step of the proof in front of it.
- `apps/vcheck`, the checker in Vow, judges more: that a sum, difference or product fits into an `i64`, goals whose types have to be computed first, numbers that are an `if`, `i64.and`, shifts, `i64.div` and `i64.rem` by a constant,
  and `fn`s with `decreases`. Of the declarations of `examples/` it proves 16,059 outright; there were 15,159. For 306 the reason not to judge them is `auto`, before 2,167, and for none it is `decreases`, before 3,111. Most of the latter wait for linear values now.
- The first line of the file that `vow core` writes is now `vow-core 3`. The calls of a function with a measure are written with the two reasons why the measure falls ([the format](docs/internals/self.md#the-format)).
- `apps/vcheck`, the checker in Vow, judges linear values, `ref` and views (LANGUAGE.md 7.2, 7.3 and 7.5, but for loops and threads). Its rules stand in `uses.vow`, and `once.vow` proves of them that an owned variable is consumed once and not used after that, and that a borrowed one is not consumed, on each path through a body that does not end in a `match` without arms.
  Of the declarations of `examples/` it leaves 5,424 not judged, before 14,539, and proves 31,221, of these 11,646 with axioms and 2,950 with something that was not judged; there were 20,864, 3,771 and 1,034. It takes 7.3 s for them, before 2.1 s. `vow check` does not use it.
- The first line of the file that `vow core` writes is now `vow-core 4`. A `ref` parameter that `-> ref(a)` names has [a mark of its own](docs/internals/self.md#the-format).
- `vow check` reads the bodies of functions a second time, too, with the parser of the second checker, and compares them with the terms that were checked: a mistake of the parser or of the elaborator that would make a
  program do something else than its text is `E4109`, with its place. So far only statements were compared. That holds for all bodies: of a `fn`, a `proc`, a member of an instance, a law, a `bench` block and what
  `derive` writes. That includes when a sum is computed that can end the program, and which function an operator, `a[i]` or `$"{a}"` calls. `vow check` lists what it could not compare ([`LANGUAGE.md`](docs/LANGUAGE.md#96-checking-and-trust)).
- The language server and the playground make the same comparison, for the files of the program: the server when nothing has come in for 300 ms, the playground at every check.
- `LANGUAGE.md` says when a sum in an argument is computed that stands in front of a call of a proc (7.3), and that what stands behind the `}` of an `if` or a `match` without a `;` still belongs to it (3.2), and when the last arm of a `match` may have the name of a constructor as a name for the value (3.4).
- An argument of a `provide C = m(..)` that only calls something through a variable of its own or a member of an interface runs once, as 5.10 says. It ran again in each operation. A `provide` in the argument of another one of the same service no longer ends the compiler with a fault of its own, and the `?` in an operation of a `provide` in `v with { .. }` no longer keeps the new values from taking the fields of `v` (`E2050`). A loop variable whose type a function computes to a function type is `E3003` and no internal error.

### The compiler and the tools

- `vsed -i`, `vreplace`, `vdiff --apply`, `vtoml` and `vproto -o` read and replace a file in its open directory. A link that somebody else puts into a
  directory while `vreplace` goes through it, or into a name from a patch of `vdiff`, is not followed.
- `vreplace` and `vdiff --apply` keep at most 24 directories open, however deep or large the tree, and need a limit of open files of 8.
- On Windows these tools are `Permission denied` for a file in a directory that may be passed through but not be listed.
- `vow check` uses what it remembers of whole files also in a package with `allow` in its `vow.pkg`. Before, it read and parsed every file again there.
- An `f32` outside of vector loops is computed with instructions for 32 bits on x86-64 and ARM64, without conversions. A sum in which each step waits for the last one takes 29 % of the time it took.
- Whole numbers become text in half the time (`$"{n}"`, `std.push_i64`) and are read in 0.6 of it (`i64.parse`); an `i128` becomes text in half the time.
- `u64.div_wide(high, low, d)` divides 128 bits by 64. On x86-64 that is one instruction, also in `i128.mul_div` and `i128.div_rem`, which take 0.6 of the time.
- A loop that appends to a text or a vector keeps the length in a register, and what makes room stands outside of it. Programs are 8 % smaller on average.
- A loop with `new = min(a, min(b, old) + 1)`, as in the table of an edit distance, takes 0.77 of the time, and one with `max(a, max(b, old) - 3)` 0.58.
- New names in the library, which a program can no longer declare: `std.eight_digits`, `std.push_low`, `text.eight`, `text.few`, `text.eights`, `float.push_words`, `float.window`, `u64.fewer`, `u64.below`, `u64.digit`,
  `u64.quotient`, `u64.div_wide`, `i128.padded`. `std.push_first`, `float.point`, `float.digits`, `i128.low`, `i128.digit`, `i128.below`, `i128.fewer` and `i128.zeros` are gone. `std.push_short` takes at most eight digits.
- `vow bench -- CMD` on Linux said at least 5 MiB for the memory of every program, which was that of `vow` itself. It now runs each program once more and asks for the memory of that alone.
- On Windows, the language server could say for a moment that a file is not there while an editor replaced it.
- The constants of a native program are no longer copied when it starts, but for the first 16 KiB: their pages in the file become pages of the memory, on Linux and macOS and for both processors. On Windows they are
  copied. The program cannot write to those behind the first 16 KiB, on any of the three; the first 16 KiB are memory like any other.
- A constant of 100,000 numbers can be compiled. `vow check` takes about 2 KB of memory for each `i64` in a list, where it took 23 KB, and gave up on 100,000 numbers.
- A field `x: Half(100)` of a type `type Half(n: i64) = i64 where 0 <= self && self * 2 in 0..n` takes one byte.
- A field takes one, two or four bytes also where the ends of its numbers follow from a calculation in the condition of its type, as in `type Digit = i64 where self - 48 in 0..10`.
- `vow check` lists what each `compile fn` replaces: the function, the one that runs, and the lemma, for the program and for each package. `--json` has them in
  `replaced`, and `vow build` says how many there are.
- The hint "it would follow from .." of a proof that is not found names a fact that is not known yet. For `t[i..j]` it said `0 <= Str.len(t)`, which is always so,
  where `j <= Str.len(t)` was missing. For a measure it is about the first of the two goals that is not proved.
- A program for the web that ends itself with a number above 255 or below zero ends with its lowest eight bits, as on Linux. The upper bits were taken for the
  address of a message.
- A program for the web can read and write with a length of 2 GiB and more in Node: it gets a part, as on Linux, and not an error.
- `vsed -i` with a symbolic link needs no more open files than with the file itself when both are in one directory, and one more otherwise. When too many are open it
  says so. It said that the file had changed since it was read.
- In an editor "go to definition", hover and renaming of a constructor that has several patterns in one `match`, as in `ok(0) => .., ok(_) => ..`, mean that of the type in
  each of them. From the second on they went to the constructors with this name of all types.
- `vow fmt --light` and `vow expand` read each file with its `overflow` mode, as `vow check` does. A loop that ends because a sum is tested was refused by them.
- A program that needed much memory once and then waits gives it back, also that of small blocks, which it kept before. An HTTP server with four threads that had answered six requests of 64 MB each
  kept 128 MB; now it has 4 MB after 0.2 s without a request. It happens before a wait for a channel, a token, a time, a pipe (not on Windows) or several sockets, if 16 MiB or more could go back. In WebAssembly nothing goes back.
  A program that waits for one of these is 2.6 to 6.1 KB larger for it; others and WebAssembly modules are not.
- On Linux for x86-64 a heap that grows by small blocks gets memory pages of 2 MB, as one that grows by large ones did. Trees of 512 MB take about half the time.
- A program on Linux that stopped asking for such pages, because the system had none, asks again after about 10 s.
- A thread that is started with an end of `std/order.vow` gets one word less: the program is as large as one with the channel alone.
- `vow core FILE -o OUT` writes the elaborated declarations of a program and of all that it imports, in a format with a version, for other checkers.
- `apps/vcheck` is a third checker for a part of the core language, in Vow. It is proved that what it accepts follows the rules that are written down beside it, in Vow, too.
  `docs/internals/self.md` says what is proved and what is not. `vow check` does not use it.
- A loop that adds or multiplies floats one after the other, such as `sum +. f(a[i])`, computes `f` for several elements at once. The result is the same to the last bit. With a polynomial of degree 6 it takes half of the
  time, with a square root 0.3 of it. A plain sum or a sum of products is as fast as before.
- `/` and `%` by a number that is no constant run in vector loops: 0.11 to 0.3 of the time on x86-64 with AVX2. So do divisions by a constant for all `i64` up to 2^50 (0.36 of the time), and
  shifts by a number that is no constant (0.25 to 0.45).
- Four `f32` that are computed alike and written next to each other are computed at once on x86-64 and ARM64: a sum of two vectors takes a quarter of the time, a matrix by a vector 0.43 and a product of two matrices a third.
- On ARM64 `simd32.u8x32.bits` takes 6 instructions behind a comparison (13 before), and `simd.u8x16.bits` 5 (6 before).
- `vow build --target freebsd-x86_64` makes programs for FreeBSD 14.4 and later on x86-64, on every machine: static files with files, sockets, threads, processes and terminals. They cannot call C yet, and
  there are no libraries for C and no windows (`--window`). [`docs/internals/freebsd.md`](docs/internals/freebsd.md) says what of FreeBSD shows through.
- `vow` can be built on FreeBSD (`cargo build --release -p vow-cli`). The releases have none for it.
- On macOS `process.send` with the signals 16 and 30, which only Linux has (`SIGSTKFLT`, `SIGPWR`), gives the error 22. It sent `SIGTERM`.
- On x86-64, where a function needed all sixteen vector registers, a shift of a vector by a number that is not known before could take the number for the vector. The check of the machine code found it, so `vow build` ended with an error and wrote nothing. Only with `--no-validate` was there a wrong program.
- The compiler could end with an internal error at a product with 0, or of two constants, that was left behind its simplifications. Only a generated program did that; no source text that does is known.
- `vow build --target wasi2` makes a component of WASI 0.2 of a whole program, without an adapter: arguments, environment, streams, files, clocks, random numbers and sockets. wasmtime and
  jco run it. `net`, `http` as a client or for one connection after the other, and `tls` work there, with deadlines and tokens ([`docs/WEB.md`](docs/WEB.md#a-program-as-a-component)).
- The exports of a component (`--target component`) may use files, streams, clocks, random numbers, the environment and sockets. The component imports the interfaces that they need and
  no others. Before, this was `E3900`. A component whose exports only compute is the same, byte for byte.
- Pages of `std/ui.vow`, the playground and the site are tested in Firefox as well as in Chrome.
- In the playground in Firefox, a program with threads could stand still while a WebDriver was attached. The page starts the threads itself now.

### Targets

- `vow build --target windows-arm64` makes a program for Windows 11 on ARM64, on every machine and without other tools: files, the console, other programs, sockets, TLS, threads, vectors and calls of C, as `windows-x86_64` has them. A `vow` for ARM64 builds for it without `--target`; one for x86-64 on such a machine still builds for `windows-x86_64`.
- `--emit obj|lib|shared` makes libraries for C there, too: `NAME.obj`, `NAME.lib`, or `NAME.dll` with `NAME.dll.lib`.
- On Windows, `process.signal_group` reaches a program that has only just been started: a request to end could get lost there, and the program ran on. It is ended now if it cannot hear the request yet.
- Releases have `vow` and the tools of `apps/` for Windows on ARM64. `install.ps1` takes them where a release has them, and before that those for x86-64. `vow update` of a `vow` for x86-64 stays with x86-64; to change, run `install.ps1` again.
- A program on Windows can call C and be called back, with everything that [`docs/FFI.md`](docs/FFI.md) describes for Linux and macOS, and with threads. A library is a DLL: `"c"` is `ucrtbase.dll`, any other name `NAME.dll`,
  and `link NAME windows "FILE"` in `vow.pkg` names another file. If a DLL or a function in it is missing, the program says which and ends with status 127. The error `E4070` is gone.
- Libraries for C on Windows: `vow build --emit obj|lib|shared --target windows-x86_64` writes `NAME.obj`, `NAME.lib`, or `NAME.dll` with the import library `NAME.dll.lib`. Visual Studio, clang, Rust and Python use them, several in one process, from any thread, and a DLL can be
  loaded and let go of again and again.
- A number that does not fit into a `long` of 32 bits ends the program with status 133 where it goes to C. The text of the program and its proofs are the same on all systems.

### The standard library

- `dir.read_link_name` says where a link in an open directory leads (`fs.read_link_at_once`), on Linux, macOS, Windows, WASI and in a page.
- On macOS a native program passes through a directory that may be passed through but not be read, as on Linux.
- `checksum.crc32`, `crc32c` and `crc64` multiply without carries on processors that can. CRC-32 takes 0.48 cycles for each byte of 64 bytes (13.8 before) and 0.26 of 1 KB (1.4 before),
  CRC-64 0.25 of 1 MB (1.7 before). `gzip.decompress` takes 26 % fewer cycles for 256 KB of text.
- `sha1.of` takes 1.9 cycles for each byte (8.5 before) on processors with instructions for SHA-1, and SHA-512 and SHA-384 5.0 (9.2 before) on x86-64 with AVX2. On ARM64 they use the instructions of ARMv8 and ARMv8.2.
- `blake3.hash` takes 7.3 cycles for each byte of 1 KB (17 before) and 8.7 of 64 bytes (20 before).
- Base64 is written in 0.36 cycles for each byte (0.76 before) and read in 0.53 (0.87 before) with AVX2. ARM64 and WebAssembly use `shuffle` for it, too.
- A component (`vow build --target component`) may use SHA-256, HMAC and Ed25519. It was refused, as if the question what the processor has were one for the host.
- A program with only `sha2` is 9 KB larger on x86-64, one with `encoding` 2 KB. One with `blake3` is 9 KB smaller.
- New names: `blake3.Rows`, `blake3.columns`, `blake3.four_at`, `blake3.one`, `blake3.placed`, `blake3.rounds_of_one`, `blake3.turned`, `checksum.plain`, `checksum.plain64`,
  `checksum.run`, `checksum.shorter`, `checksum.words`, `encoding.base64_32`, `encoding.base64_plain`, `encoding.base64_shuffled`, `encoding.looked_up`, `encoding.numbers`,
  `encoding.table`, `encoding.unbase64_24`, `encoding.unbase64_plain`, `encoding.unbase64_shuffled`, `sha1.blocks`, `sha1.plain`, `sha2.block256`, `sha2.block512`, `sha2.blocks`,
  `sha2.pack256`, `sha2.pack512`, `sha2.plain`, `sha2.text256`, `sha2.text512`, `sha2.unpack256`, `sha2.unpack512` and `sha2.wipe`. `hard.digest_once`, `hard.digest_text_once` and
  `hard.sha256` are gone: `sha2.text256` does the same.
- A signal no longer makes a limit of time start again. `net.accept`, reads, writes and `net.connect` with a limit, on Linux, waited for ever in a program that
  got a signal more often than its limit is long. Such an operation now ends within twice its limit, a write within three times, or later if another
  thread takes the connection that it waited for, and without signals as before. `net.connect` gives `io.timed_out()` also where the system calls it "already in progress", and `watch.readable` no longer says "no" early because of a signal.
- `ui.after` and `ui.every` with a time that is longer than 2^31 ms wait that long. In a page they were over at once.
- `jpeg.read` passes over restart markers in front of the picture, as other programs do, and reads progressive files in about 12 % less time.
- `std/laws/sort.vow` says that `sort.vec`, `sort.stable` and `sort.by_key` keep the length (`sort.vec_len` and so on), and of `sort.by_key` that it keeps the
  elements and puts them in order. The new `std/laws/sorted.vow` has the length and the order for `sorted.vec`, and the length for `sorted.u64`.
- What a `websocket.Sender` sends while the connection sends a message in pieces waits for its last piece. It went out between them, which the protocol
  forbids, and the other side closed the connection. `websocket.post_as` takes only messages now, of text or of bytes.
- 3,505 of its 3,978 procs are known to end; it was 1,348 of 3,800. A program whose `main` says `ends` can read JSON, YAML, TOML, XML, Markdown, CBOR, MessagePack, Protocol Buffers, CSV, a grammar and
  regular expressions, and use channels, tasks, `std/shared.vow` and `std/par.vow`. For most of them the reason is a limit on how deep the input is or a number of rounds that is counted: at most 2^63.
- `chan.finish` and `chan.drop` end, so a program with channels can say `ends`.
- `task.jobs` says `forever`. A proc with `ends` that calls it is refused; before, nothing was known about it and it was refused as well.
- A read or a write that a signal interrupts is tried again as often as `io.tries()` says, in the last places that tried without a limit; then the error is given back.
- `chan.never(x)` is for an arm that is never taken: it takes `x` and gives any type, and ends the program if it is called.
- New names, which no program can declare any more (`E1003`): `chan.never`, `io.read_text_part`, `http.write_on`, `http.wire_bye`, `http.respond_with`, `json.free_values`, `md.free_nodes`, `toml.free_values`,
  `xml.free_nodes`, `protobuf.behind_comments`, `protobuf.Start`, and names with `_at` behind that of a proc of the library, such as `json.push_at`, `md.build_at`, `sqlite.eval_at` and `yaml.block_at`. The inner procs of these
  parsers that call each other have one parameter more.
- Reading grammars takes 2.3% fewer instructions, JSON, TOML, XML, YAML, Protocol Buffers and Markdown to HTML 0.2 to 0.9% more, and an answer of an HTTP server 0.4% fewer. SQLite, CBOR and MessagePack take as long as before.
- Checking the whole library from an empty cache takes 0.7% more work, counted in blocks of memory, although three times as many procs are shown to end.
- `sorted.vec` takes a third to a half of the time for 5 to 80 whole numbers: 12 cycles for each of 20 random numbers (38 before, 47 with `sort_unstable`
  of Rust) and 20 for each of 48 (40 before, 23 with Rust). A program with it is 3 KB smaller. New names: `sorted.few`, `sorted.pair`, `sorted.pair_in`, `sorted.eight`,
  `sorted.eights`, `sorted.across`, `sorted.ones`, `sorted.twos`, `sorted.fours`, `sorted.halving`, `sorted.merges` and `sorted.doubling`.
- The search for two or three words of three bytes or more (`search.words`, and with it a `regex` such as `unlikely|likely|barrier`) takes 0.5 cycles for each byte on an x86-64
  processor without AVX2, where it took 17. With AVX2 it is as fast as before. A program with such a search is 5 to 8 KB larger. New names: `search.Few`, `search.Bytes`, `search.Byte`,
  `search.all_three`, `search.few_at`, `search.few_from`, `search.few_of`, `search.lanes`, `search.place_of_three`, `search.skip_few` and `search.spread`, and the constructor `few`
  of `search.Search`.
- `regex` stays in its loop where a match may begin and comes to nothing, and looks for rare places of a match with vectors where up to 5 of 100 places fit (2 before).
  `[A-Z][a-z]+ [A-Z][a-z]+` takes 1.9 cycles for each byte of C headers (9.6 before, 6.3 with Rust's crate), `[a-z]+[0-9]+ [a-z]+` 10 (15 before, 6.3 with Rust).
  `(?m)^#define\s+\w+` takes 1 % more instructions and no more cycles. New names: `regex.Trace`, `regex.traced` and `regex.halts`.
- `gzip.Level.fast` packs 4 to 9 % smaller, as well as the first level of libdeflate, in 14 to 27 % more instructions. On texts that takes up to 1.2 times
  the cycles, on random bytes 1.5 to 1.7 times and on zeros 1.9 times. `Level.usual` takes 16 to 27 % fewer
  instructions for texts of 1 to 10 KB, which come out 0.1 to 0.9 % larger. A program that packs is 4 to 5 KB larger. New names: `deflate.alike_near`, `deflate.alike_far`, `deflate.enter_one`,
  `deflate.enter` and `deflate.Chosen`.
- A server that closes a connection behind its last answer goes on reading for longer, until it has heard nothing for a second instead of 200 ms, and for about 5 seconds at most. A client that is far away and still sends, for example an upload that was refused, gets the answer and no broken connection.
- `pty.start` on macOS: what a program wrote last is still there when nobody has read it half a second after its end. The system threw it away. There the program ends when it was read,
  and `p.over` is not true yet when a program has only closed its terminal.
- `pty.finish` on macOS comes back when nobody has read what a shell wrote. It waited for ever.
- New names, which no program can declare any more (`E1003`): `pty.begin` and `pty.loses_unread`.
- Without a comparison these take the `std.Ord` of the type: `sort.vec`, `sort.stable`, `sort.array`, `sort.sorted`, `sort.stable_sorted`, `sort.sorted_array`, `par.sort`, `ordmap.new`, `heap.new`,
  `heap.of_vec`, and the types `ordmap.Map(K, V)`, `heap.Heap(T)`, `sort.Sorted(T, v)`, `sort.SortedArray`, `sort.Preorder(T)`, `heap.Order(T)` and those of the results of `ordmap` and `heap`. `vec.eq`, `list.eq`, `map.eq`,
  `intmap.eq`, `box.eq` and `arc.eq` take the `std.Equal` of what is inside. With a comparison each means what it did.
- `interface table.Key` says how keys of a type are compared, hashed and copied. `table.set`, `update`, `change`, `insert`, `remove`, `take`, `find` and `eq`, `hash.of_vec`, `hash.of_list` and `hash.of_owned` take that, and calls that leave them out agree on
  how keys are compared. A call that is given another equality or hash still takes that, so whoever gives one has to give it in every call of the table. `instance table.Key(D) by derive` is enough for a type with `derive (eq, hash, clone)`.
- The laws of `std/laws/ordmap.vow`, `std/laws/ordcut.vow` and `std/laws/sort.vow` take the laws of the order from the instance: `ordmap.get_set(m, key, value, 0, right)` and `sort.vec_ordered(v, i, j)` are whole proofs.
- `table.Key` has instances for `i64`, `u8`, `u16`, `u32`, `u64`, `i8`, `i16`, `i32`, `i128`, `Bool` and `Str`. `f64` and `f32` have none, as a NaN is not equal to itself.
- With `std/operators.vow` in the program, `a <= b` of two `Str` and `std.Ord.le` stop at the first byte that differs without working out which of three results there is. What they mean is as before.
- **To change in programs:** a call with all arguments but the comparison was a function that waited for it. Now it is the call with the instance. That was allowed where no argument is linear or `ref`: `ordmap.new(Str, i64)` and
  `heap.new(i64)`, the types `ordmap.Map(Str, i64)` and `heap.Heap(i64)` as functions of the order, and any of these functions in a statement or a proof, such as `sort.vec(Str, v)`. A running `sort.vec(Str, v)` was `E2509`. Write
  `fn(le) => ordmap.new(Str, i64, le)` for the function. New names that a program cannot declare: `table.Key`, `sort.type_order`, `sort.type_total`,
  `std.le_str_from`, `std.le_step`, `std.le_differ`, `std.le_ends`, `std.le_str_from_is`, `std.le_str_short`, `std.le_str_is`.
- `std/laws/deque.vow` proves that a queue keeps the order of its values, for programs that prove something about their own: `deque.items(d)` is the
  sequence, and there is a law for each function that changes or reads it.
- `std/laws/map.vow` and `std/laws/intmap.vow` say what `change` does: `look_change`, `get_change`, `change_put`, and `.._other` for the other keys.
- `std/laws/ordmap.vow` proves that `ordmap` keeps its keys in order, that `get` finds what `set`, `update` and `insert` put in, and what `len`, `first` and `last`
  give. `std/laws/ordcut.vow` has the laws for `remove`, `pop_first` and `pop_last`.
- `std/laws/encoding.vow` proves that the characters of a text in UTF-8 come back, `std/laws/protobuf.vow` that a varint does. `std/laws/text.vow` has
  what both need: what a text holds after something was appended.
- `std/laws/bigmul.vow` proves products of `bigint` of up to 200 by 1000 digits of 28 bits, and `std/laws/bigdiv.vow` division by a number below 2^28 in size.
- `std/winpath.vow` reads names of files as Windows writes them (`C:\a`, `\\server\share\a`), on every system. `fs.is_absolute`, `fs.normal`, `fs.resolve`, `fs.name`, `fs.parent` and `fs.relative` do it by the system on which the program runs. `std/path.vow` is as it was.
- `fs.open` and others on Windows find `\\server\share` itself. It was taken for a name that ends in `.`.
- `term.can_suspend()` says whether `term.suspend` can stop the program. On Windows it is `false`, and `term.suspend` gives the terminal back as it is, without closing and opening it.
- New names: `winpath.slash`, `winpath.turned`, `winpath.past`, `winpath.slashes`, `winpath.disk_end`, `winpath.rooted`, `winpath.names`, `winpath.no_disk`, `winpath.is_absolute`, `winpath.normal`, `winpath.under`, `winpath.join`, `winpath.resolve`, `winpath.name`, `winpath.parent`, `winpath.lower`, `winpath.relative`; `path.way`; `fs.is_absolute`, `fs.normal`, `fs.resolve`, `fs.name`, `fs.parent`, `fs.relative`; `term.can_suspend`.
- A server with TLS can have several certificates: `tls.also(id, other)`. A client gets the one with the name it asks for (SNI), else one with a star for it, else the first; `tls.only_named(id)`
  refuses other names with `unrecognized_name`. `http.name_of(w)` and `tls.name_of(c)` are the name that the client asked for when it connected. One name may have certificates with keys of different kinds, and of several one goes first whose signatures the client can check. Each has its own chain, key and answer of OCSP, and a session goes on only with the name
  and the certificate it was made with. This holds for `http.serve_secure`, for HTTP/2 and for loops of one's own (`docs/TLS.md`, "A server with several certificates").
- Certificates can be exchanged while the server runs, and connections go on: `http.Front.live(l)`, `tls.live(id)` and `tls.exchange(l, id)`. `examples/two_names.vow` reads its files again every hour.
- `std/crypto/crl.vow` reads lists of revoked certificates (CRL, RFC 5280), and `crl.trust(roots, l)` makes a client, or a server that asks for certificates, refuse those that are on one or on which there is no
  list that is good now (`tls.unlisted()`, 4012). One that is trusted itself needs no list, but is refused, too, when it is on one. A list with 100,000 entries is read in 23 ms, looked up in 0.1 microseconds, and shared by all connections.
- New names: all that begin with `crl.`; `tls.Shown`, `tls.Live`, `tls.Signs`, `tls.Called`, `tls.Pick`, `tls.also`, `tls.only_named`, `tls.live`, `tls.clone_live`, `tls.drop_live`, `tls.current`, `tls.let_go`,
  `tls.exchange`, `tls.shown`, `tls.has_name`, `tls.clone_shown`, `tls.drop_shown`, `tls.signs`, `tls.called`, `tls.host_at`, `tls.pick`, `tls.bond`, `tls.unknown_name`, `tls.bad_entry`, `tls.unlisted`, `tls.lists_of`, `tls.Said`, `tls.drop_said`, `tls.way`, `tls.ways`, `tls.name_at`, `tls.name_of`;
  `x509.Extension`, `x509.List`, `x509.Lists`, `x509.Need`, `x509.Record`, `x509.next_extension`, `x509.serial`, `x509.apart`, `x509.no_lists`, `x509.drop_list`, `x509.drop_lists`, `x509.share_name`, `x509.is_at`,
  `x509.record`, `x509.mark`, `x509.lists_end`, `x509.fit`, `x509.struck`; `http.Meeting`, `http.live_front`, `http.drop_meeting`, `http.wire_name`, `http.name_of`.
- `std/ui/parts.vow`: parts of a page of `std/html.vow` that are drawn again only when their value changes. For the others neither their function runs nor
  are their elements compared. A part cannot show something that is not in its value; the checker refuses it. New names: everything that begins with `parts.`, and
  `html.stamp_at`, `html.take_some`, `html.unchecked_part`, `html.unchecked_again`, `ui.Frame`, `ui.is_frame`, `ui.happen`, `ui.turn`.
- `dom.first` of `std/ui/dom.vow` draws an interface of controls on a server, and `site.page_styled` of `std/site.vow` answers with it as HTML, its style sheet and its state. The program in
  the browser keeps the elements, corrects what is different, and keeps what the user has typed in the meantime. New names: `dom.First`, `dom.Names`, `dom.Told`, `dom.element`, `dom.entry`,
  `dom.first`, `dom.free_out`, `dom.is_layer`, `dom.names`, `dom.no_out`, `dom.past`, `dom.placed`, `dom.styled`, `dom.ten_thousandths`, `dom.told`, `site.inline`, `site.lines`, `site.page_styled`, `site.policy_with`.
- `std/ui/files.vow`: a field for files, and effects that open the dialog of the browser, read a file as text and send all of them to a server. New names: everything that begins
  with `files.`.
- `std/ui/prose.vow`: a field for Markdown with a bar for bold, italic, heading, list and link, and `prose.show`, which draws a parsed text without loading anything. New names: everything that
  begins with `prose.`.
- On a page of `std/ui/dom.vow` a paragraph is a `div` with the role `paragraph` and no `p`, so that boxes can stand in one that a server sends.
- `hash.add` mixes the hash of what came before once more, so `derive (hash)` gives different hashes to values that differ only in their constructor or in how they are nested. Before,
  `open(1, s)` and `done(0, s)` had the same one, and so had the lists `[[0]]` and `[[], []]`; tables with such keys were right but slower.
- A page that takes over the HTML of a server keeps what was typed, ticked or chosen only in the field with the same `id`.
- New names, which a program cannot use for its own: `env.entries`, `net.lookup_here`, `net.resolve_once`, `net.resolved`, `net.tcp_socket`, `net.udp_socket`, `time.read`.

## 0.3.1 (29 December 2026)

Repairs of mistakes that we found by attacking our own release, most of them in the tools that rewrite source files, in the HTTP server and in the clients for PostgreSQL and Redis. `vow check` and
`vow build` use several processors, and fields of small numbers take less memory.

Please update. In 0.3.0 `vow lint --fix` and `vow fmt --light` could delete comments, and `lint --fix` tests, too. A statement for PostgreSQL that had already run could be sent a second time after an error.

`vow update` renews the installed tools as well from this version on. The `vow` of 0.3.0 does not do that yet: run `vow update` twice.

### What has to be changed in a program from 0.3

- Checked queries for PostgreSQL: a whole-number parameter has 64 bits also beside an `integer` or `smallint` column, so the sum of such a value is a `numeric`, as that of a `bigint` is: `sum(n * ?)`, `sum(coalesce(n, ?))`,
  `sum(case .. then ? else n end)`, `sum(n % ?)`. A row type with an `integer` for it does not compile. The message names the cast: `cast(sum(n * ?) as bigint)`. Columns that are `bigint`, `numeric`, `real` or `double precision` are not concerned.
- `postgres.copy_in` with a statement that asks for no lines, and `postgres.copy_out` with one that gives none, are errors. Before, the lines were dropped without a word.
- `redis.together` refuses `multi`, `exec`, `discard`, `watch`, `hello`, `reset`, `quit` and the commands for subscriptions among its commands. While a `multi` of the program is open, `subscribe` and its like, `hello`, `reset` and
  `quit` are refused.
- `sql.Ask` has one more constructor, `checked`. A driver of your own for `sql.conn` does the same for it as for `query`, when its database asks each value for its type.

### The compiler and the tools

- Fields of small numbers take one, two or four bytes in arrays, vectors and recursive types: `u8`, `i8`, `u16`, `i16`, `u32`, `i32` and every other refinement of `i64` whose
  condition has constants for both ends, `Bool`, and the number that says which constructor a value has. An `Array(Rgb, n)` with `type Rgb { rgb(r: u8, g: u8, b: u8) }` takes 3 bytes
  for each element, 24 before, and a token `{ kind: u8, start: u32, len: u32 }` takes 12. Programs are written as before.
- `vow check` and `vow build` use several processors: as many as the process may use, at most 8. With 4 threads and nothing in the cache, `vow check` of `examples/http_server.vow` takes
  1.1 s where it took 2.1 s, and `vow build` of it 2.8 s where it took 4.1 s. `VOW_THREADS=N` sets another number, and `VOW_THREADS=1` works on one thread as before. The files that are
  built, the messages and the cache are the same with every number. A small program, and one that comes out of the cache, still takes one thread.
- `vow update` renews the tools (`vgrep`, `vjq` and the others) that `install.sh --tools` or `install.ps1` put beside `vow`. Before, they stayed at the version
  they were installed with. One that was changed since stays as it is. After the update that brings this version, run `vow update` once more.
- `vgrep`, `vfd`, `vsort`, `vwc` and `vjq` know `--version`, as the other tools do.
- What rewrites a source file keeps every comment, in its order, but for those of a declaration that is removed: `vow fmt`, `vow fmt --light`, `vow lint --fix`, renaming and the
  actions of an editor. `fmt --light` deleted comments in the second and later members of a `rec` group, and `lint --fix` in statements, imports and branches that it took out. A
  finding whose fix would take a comment away is reported without a fix, and says so. A comment in an expression no longer hides a finding about it.
- `vow lint --fix` leaves what `vow test` calls by its name, such as `T.gen` for a test with a parameter of the type `T`, and the words `f.says` of a message. A fix is only made when
  `vow test` makes the same of the tests afterwards.
- `vow lint --fix` removes an unused declaration alone when something else stands on its line. It took the whole line, tests too.
- `source.fixAll.vow` gives an editor changes that do not overlap, and the fix for an unused declaration also removes what only uses it, so that the program checks when an
  editor makes that fix alone.
- `vow fmt --light` is done after one run. `(97 <= b && b <= 122) || c` became `(b in 97..=122) || c`, and only a second run took the brackets away.
- Renaming a function takes `f.says` along, and says why `T.eq` cannot get another name while `==` needs it.
- An action of an editor that adds arms or an import puts them behind the comment of the line before.
- `vow lint --fix` on a file with many unused functions that use each other, and `source.fixAll.vow`: 200 in a chain take 0.3 s instead of 1.6 s, and 1,500 take 2 s.
- An editor went on showing the error `E2072` for `a[i]` or `for x in a` when the function `T.at` or `T.len` had been taken away and was there again. For the same reason
  `vow lint --fix` said that its fixes do not check together. It names the first error now when that happens.
- `vow fmt` leaves a file alone that is read-only, as `vow lint --fix` does, and says so.
- `vow test` on macOS: a test could have a file open that belonged to another test which started at the same moment.

### The standard library

- PostgreSQL: a statement that has begun to run is not sent again. After the error `0A000` or `26000` a prepared statement was sent a second time, also when the error came from a procedure that had
  committed. Now that happens only when the server refused the statement before it ran.
- `redis.together` sends the commands when the server has taken `multi`. Before, a server that refused `multi` ran each of them by itself. After an error the connection is out of the transaction that `redis.together` began, or closed. One that the
  program began itself stays open, and nothing is sent.
- `postgres.copy_in`, long parameters and many Redis commands at once no longer wait for ever when the server sends much before it has read everything. The time limit `wait` begins anew only with bytes that the server takes, and it can send at most 64 MB
  meanwhile.
- PostgreSQL: passwords with letters outside of ASCII are prepared for SCRAM as `libpq` and the server do it (SASLprep): `pa²ss` was refused. The tables for that
  add 90 KB to a program with `std/postgres.vow` (1.5 MB); other programs do not have them.
- PostgreSQL: a prepared statement that is given up is closed on the server, and there are at most 250, also in a transaction. Those that a program makes itself with `prepare` stay.
- Checked queries for PostgreSQL: `substring(t, ?)` with a whole number gave null or another part, because the server took the number for a pattern. It gives the part of the text now, as `substr(t, ?)` does.
- Checked queries for PostgreSQL take every `i64` for a whole number: `big = ? + 1`, `coalesce(small, ?)` and `id * ?` failed with "out of range" for one that does not fit into 32 bits. The first run of such a query on a connection asks the server for the types
  of the parameters, which is one round trip more.
- Redis: a `subscribe` that the server refuses leaves the connection as it was. Attributes of RESP3 are read and left out; they ended the connection.
- PostgreSQL: a carriage return ends a comment `--`, as it does on the server, also in checked queries.
- PostgreSQL: a driver call for a checked query with fewer or more values than the statement has parameters was an answer without rows, though nothing had run. It is the error of the server now.
- A server with HTTP/2 answers the other requests of a connection while a body is still on its way. Before, a slow body held up all of them, and one that did not come in time ended
  the connection. Now that request gets its 408, and the others go on, also when a frame has come only in part at that moment. The time
  of a body runs only while the server listens to the connection.
  A handler that reads its body in pieces still has the connection for itself.
- A program that calls `http.next` in a loop refuses a body that does not come after the time for a message. When the time for one read was longer, it waited for that.
- The HTTP/2 client takes an answer as soon as its end is there. `http.ask_all` and `http.ask` waited for more when a server sent the end of an answer and then nothing, and gave `timed out`
  for an answer that had come.
- `broken pipe` from the HTTP client says that the server has not looked at a request, also when the connection breaks while it is being sent: that is `connection reset` now. A program that
  sends again after `broken pipe` could do something twice.
- `no_proxy` and `client.via` take servers with a port (`shop.test:8080`) and addresses of IPv6 (`::1`, `[::1]`, `[::1]:8080`). Before, such an entry was ignored and the request went to the proxy.
- The HTTP/2 client refuses an answer to `HEAD`, or one with 204 or 304, that has a body, and one that is longer than its `content-length`, as soon as it is.
- A request that comes in time is not refused because all threads of the server were busy, over HTTP/1.1 or HTTP/2.
- `std/args.vow`: `args.version(p, "1.2.0")` gives a program `--version`.
- `std/yaml.vow`: a number that is too large for every `f64`, such as `1e999`, stays the text it is written as. It was read as an infinity, which is `null` in JSON.

## 0.3.0 (28 December 2026)

A sum that does not fit ends the program instead of going on with a wrong number, and each build checks its own machine code before it writes a program. The library has numbers of a
fixed width (`u8` to `u64`, `i128`), queries that are checked against the schema of a database, and files below an open directory. SQLite, consoles and other programs work on Windows.

Please update. In 0.2.2 and before, a package could declare a name of the library itself, and what the compiler had proved was then about something else than what a reader sees. Such a
declaration is an error now. Check packages of others again with this version.

### What has to be changed in a program from 0.2

- **A sum, difference or product that does not fit into an `i64`** ends the program; before, it wrapped around. Where it is meant to wrap, write
  `+%`, `-%` or `*%`, or put `overflow wrap` into `vow.pkg`.
- `sql.conn(..)`, for a driver of your own, takes the dialect in front of the state, such as `sql.Dialect.other()` (`E1008`). The constructor
  `sql.Conn.conn(..)` has the dialect in front, too, where it builds a connection (`E2002`) and in an arm of a `match` (`E2019`).
- `text.hex_digits` takes a `text.Part` and not a `Str` (`E2002`): give it `text.whole(s)`.
- A package may not be named like one of the new modules (`E4011`): `i8`, `i16`, `i32`, `i128`, `u8`, `u16`, `u32`, `u64`, `usize`, `operators`, `query`, `said`.
- A program that relied on `regex.find_after(r, s, from)` to find nothing for a `from` below 0 tests `from` itself.
- A package that writes with `std/archive.vow` and has an `allow` line in its `vow.pkg` needs the word `random` there.
- `archive.Draft` has a field more, `dir`. A program that takes one apart with `let draft(h, at, to) = d;` writes `let draft(h, dir, at, to) = d;`, and `at` and `to` are names in that directory
  and no paths.
- A page whose files are links to places outside of its directory does not open with `site.open` any more. Copy them, or open the directory in which they are.
- `std/client.vow`: a proxy whose address cannot be read, or begins with `https://` or `socks5://`, makes requests an error. Before, they went out without the proxy, and nothing told you.
- `std/client.vow`: a redirection to something that is no address, or with two `location` fields, is the error `malformed message` and not an answer with the status 302.
- A control character in a source file, other than a tab and the end of a line, is `E0001`, also in a comment or a string. Some editors show a form feed or U+0085 as the end of a
  line, and a terminal obeys an escape. A string writes them as `\x0c`, `\u{85}` or `\x1b`. They are errors in a comment of `vow.pkg`, too.
- A program can no longer declare a name that the library declares, also if it does not import that module: `fn heap.len` is `E1003` in every program. Import the module and use what is
  there, or call yours another name; the error proposes a free one, such as `my_heap.len`. Names that the library does not have, such as `heap.weight`, are as free as before.
  The words of `extern "C"` cannot be declared either: with a `type c.int` of the program, `c.int` was that type in one line and the `int` of C in another.
- `regex.Regex` has a field more, and `looks` is a number: only a program that builds or takes apart one itself notices.
- `std/toml.vow` reads TOML 1.1: what it refused before and 1.1 allows is taken now, `{` over several lines and `12:30` among it.

### The language and its checkers

- `a + b`, `a - b`, `a * b` and `-a` no longer wrap around. Where the compiler proves that the result is an `i64`, nothing changes. Where it does not,
  the program tests the result and ends with status 134 and the place: ``main.vow:3:11: the sum does not fit into an `i64` ``. One that never fits is the error
  `E1150`.
- `overflow prove` in `vow.pkg` accepts only results that are proved to fit, `overflow trap` is what holds without the line, and `overflow wrap` is what was
  before. The line holds for the files of its own package. **A program that wants its sums to wrap around needs `+%`, `-%`, `*%` or this line.**
- `a +% b`, `a -% b` and `a *% b` wrap around in every package.
- `i64.add_fits(a, b)`, `i64.sub_fits` and `i64.mul_fits` tell whether the exact result is an `i64`, and `auto` knows what they mean.
  `i64.add_or_stop(a, b)` and so on end the program under every setting.
- In a condition `+`, `-` and `*` still wrap around, and so they do where `T.check`, `from_json`, `gen` or a test with parameters computes it.
  `start + nights <= 365` alone holds for the largest `start`: bound each number first.
- Interfaces with laws. `interface Rank(T: Own) { fn le(ref a: T, ref b: T) -> Bool; law le_total(a: T, b: T) -> le(a, b) || le(b, a); }`
  says what a type has to have, `instance Rank(Seat) { fn le(a, b) { .. } }` gives it for one, and
  `fn least(ghost T: Type, a: T, b: T) -> T where T: Rank` asks for it. An instance with a law that is not proved does not compile. There is one instance for each type and
  interface, in the file of one of them, and calls cost nothing: they are specialised like all functions that are given as arguments.
- `+`, `-`, `*`, `<`, `<=`, `>`, `>=`, `==` and `$"{x}"` work for every type with an instance of `std.Add`, `std.Sub`, `std.Mul`, `std.Ord`,
  `std.Equal` or `std.Show`, and in a function with `where T: std.Ord`. An order has to be total and transitive, or the program does not compile.
- A refinement type uses the instances of the type of its values, so `p <= q` means the same in every function. An instance of these interfaces for the
  refinement itself is an error.
- `instance std.Ord(D) by derive` and `instance std.Equal(D) by derive` write the comparison of all fields with the proofs of its laws; `std.Equal` takes
  the `D.eq` of `derive (eq)`.
- `for x in v` and `v[i]` work for a type `D` with functions `D.len` and `D.at`. An `at` with the result `-> ref T` lends the element.
- A type parameter without `ghost` in a function that runs is `E3006` at that parameter, also in a function with `where T: ..`, and the message says what to write.
- `fn`s may call each other: `rec { fn even(n: i64) -> Bool decreases n { .. odd(n - 1) .. } fn odd(n: i64) -> Bool decreases n { .. } }`. Each has a
  measure of its own, and at a call that can come back the measure of the one that is called has to be smaller than that of the caller. Proofs use
  them as other functions with `decreases` (`docs/LANGUAGE.md` 5.9).
- Procs of a group that call each other in a circle and say what they end by (`ends by n`) have a stack bound in `vow check --stack` if their
  measures have one (`docs/LANGUAGE.md` 9.1). Before, only calls that come last had one.
- When a level is too low, `E2035` says which end of a channel waits for what, what other threads may wait for meanwhile, and what to change. When ends are given
  back in the wrong order or not at all, `E2002` says which.
- `E2709` is for everything in `std/order.vow` that docs/THREADS.md does not name.
- `E2708`, `E2709` and `E2710` are about these ends and procs, too, and `vow check --waits` lists nothing for a program that waits only in them.
- `f.says` beside a condition `f` is its message when it is not proved (`std/said.vow`).
- The value of a function without parameters is computed once for a declaration in both checkers, and not once for each use. The checkers keep it for the next declaration, which pays the same steps for it.
- A `match` finds the arm for a constructor at once when its arms are in the order of the type; before, it went through all of them and nobody paid for that. A partial call with more than eight arguments pays for each one that it copies: a file of 44 KB took 2.9 GB.
- A true goal is no longer said to be false, and its proof given up, when the search for a counterexample runs out of steps in its last comparison.
- **Types that double take memory for the different ones.** `let x1 = P.p(x0, x0); let x2 = P.p(x1, x1); ..` with 18 levels took 890 MB and takes 67 MB; so it is with functions of an
  instance. Both checkers keep and check a type once that stands in several places, and the cache writes it once. Each use still pays the steps of the whole type. This holds for data types
  applied to numbers, names, variables and other such types. Others, such as `N(m +% 1)` or one with a function type in it, are written out each time, and the kernel writes at most 1,000,000 parts for a declaration: 18 levels of
  these took 1.5 GB and are now `E2025` at 370 MB.
- **`derive (eq)` on nested types** took two or three times as much for each level, and `auto` failed from about ten levels on. 20 levels take 0.1 s, also when a constructor has one field.
- A search for a proof about many calls in each other holds at most 4,000,000 bytes of cases. A file of 700 bytes took more than 3 GB.
- The second checker passes over variables that state no fact. That is work for each sum whose result has to fit into an `i64`.
- The second checker refused `e18(0) == 262144`, where each `e` calls the one before it twice, with `E2690`. When a computation nests too deep it now computes numbers before the call that they are for.
  Where the limit is still reached, the message says what to do.
- **The statement of a declaration is compared with its file however long it is.** One with more than 20,000 operators was listed as not compared.
- **What `vow check` says about a file does not depend on the cache.** `auto` tries the lemmas `f_..` about a function `f` of its goal, up to 64 uses, so three new ones can use up the search
  before it comes to the one that it needs. The entry of the time before was still taken then: the program passed on one machine and was `E2034` with an empty cache, for example in CI. An entry now holds what
  was looked for by name, and counts only while the same is found. It was sound before, too: both checkers had checked that proof.
- `auto` tries one of several lemmas that say the same. Copies used up its search.
- An editor went on showing that `a == b` has no function after `T.eq` was written in front of it.
- Two long numbers of the form `succ(succ(..))`, or two long lists, are compared without a level of the stack for each part. In a page, where there is little of it, a proof about
  them ended as `E2026` from about 1700 parts on.
- A line ends with a line feed, or with a carriage return and a line feed, for the parser, the second checker and the language server alike. A carriage
  return alone is `E0001` everywhere in a file. Before, a comment ran on behind it, over text that an editor shows as lines of their own.
- The characters that change the direction of what an editor shows (U+202a to U+202e, U+2066 to U+2069), and U+2028 and U+2029, are `E0001` in comments and
  strings too. The message has the escape that a string can write instead, such as `\u{202e}`. What `derive.quote` makes has these characters as escapes.
- A byte order mark at the start of a file is still `E0001`, and the message says what it is.
- A proc can be given by its name where only its type says what a type parameter is: `ap(run, 4)` for
  `proc ap(ghost A: Own, f: proc(x: A) -> A, a: A) -> A`, and `fun.new(env, call, free)`. It was `E2015`.
- A signature in a `rec` group reads the field of a parameter also where a later member of the group has that path as its name. It was `E1008`.
- `auto` proves a condition that stands in the same words among the facts, however many parts it has. With more than about 95 it did not, so `T.check` and
  `derive (json)` of a type with such a condition were `E2035`.
- A `derive` cannot make a `compile fn` (`E1090`): only a file of the program says that one function runs in the place of another.
- The second checker compares every member of a `rec { .. }` with its text. It did so only for the first one.
- The second checker refuses a function that borrows as an argument of a call of a block, a `match` or a field, as the first one always did.
- `u64` and `i128` have the operators of `i64`: `==`, `!=`, `<`, `<=`, `>`, `>=`, `+`, `-` and `*`, and `$"{x}"`. A result that does not fit ends the program with status 134. `+%`, `-%` and `*%`
  wrap around, and so do `+`, `-` and `*` in a package with `overflow wrap`.
- A number is a `u64` or an `i128` where one is expected or compared with: `x + 1`, `x == 5`, `5 < x`, `x in 1..=12`, and in a pattern. `-1` is no `u64`.
- **The first check of a program**, with nothing in the cache, takes about half the time that it took before. An `auto` that fails on a goal with a function takes about a third of it or
  less. `auto` no longer looks for a proof of a goal that is false for small values, so an axiom that contradicts a computation, such as one that says `s(n) == 5`, does not prove it any more. Its proof can
  still be written out.
- The message of an `auto` that fails on a goal with a function no longer calls it false for values that cannot exist: it overlooked a fact `h: F(n)`
  where `F` computes a type, and values of a type like `type Never { more(x: Never) }`, which has none.
- That message names the same function in every run where it says which one stands in the way. It could be another one each time.
- `compile fn` before a lemma `Eq(T, f(x), g(x))` makes programs call `g` wherever `f` is written. So a function can be written to be easy to prove
  something about, and a fast one that is proved equal runs. Proofs keep seeing `f`. `E2720` is a statement of another form or about functions of different types, and `E3070`
  a second such lemma for one `f`, or a `g` that needs `f` while it runs. Only the package that declares `f` can replace it (`E3071`), and by a `g` that
  ends the program because of a sum only if `f` can, too (`E3072`). `examples/faster.vow` shows it.

### The compiler and the tools

- `vow.js`: a `VowAbort` says which sum of which line did not fit, in its message and as `reason`, and `app.main()` writes it to the standard error.
- `vow lint` has the rule `condition-may-wrap`: a sum in the condition of a type that wraps around for some values, so that the condition holds for them.
- The released compiler stops with an internal error where a computation of its own does not fit, instead of going on with a wrong number.
- `vow test` waits for the last answers of a test that ended its process. On a busy machine it named the wrong case, with "out of memory".
- In the language server `where x: Eq(..)` names a condition also when a parameter is called `x`.
- In an editor a measure with braces, as in `decreases if n < 0 { 0 } else { n }`, belongs to the signature of its function. It was cut at the first `{`,
  and in a `rec` group no fields were offered for the result of such a function that comes later.
- The editor shows no errors in the files of the library when the cache of the user is behind a symbolic link.
- `vow bench` takes up to eight runs, not five, when a comparison is still open at the end of its time. Before, one run that the system had held up was
  enough for "no verdict", also when one program took twelve times as long as the other.
- The hint "`X` is in the standard library; add `import ..`" stood at names that no module has, such as `text.List.free`.
- `vawk` and `vsed` no longer say that a program in Vow cannot start another one, when they refuse to.
- `vjq`: `nth(n; f)` gives nothing when `f` ends before that place; it gave the last value. `limit` and `nth` with a number that is no whole one do as jq does. The flags `x` and `s` keep
  matches of nothing, and `n` goes on to the next match that has something in it. A time beyond what a calendar has is an error. `abs` gives back what is no number.
- `vawk`: a field that is only read, or in which `sub` and `gsub` find nothing, leaves the line as it was. `$0` after a change of a field, and the keys of `for (k in a)`, are texts in a comparison.
  New are `and`, `or`, `xor`, `lshift`, `rshift`, `compl` and `strtonum`, and `getline` puts a line into a field that is not there yet.
- `vsed`: a `*` behind `\<`, `\>`, `\b`, `\B`, `` \` `` or `\'` is a character, and so is a `^`.
- `vdiff`: `-T`, `-t`, `-e`, `-y`, `-s`, `-a` and `--label` together print what GNU diff prints.
- `vtoml`: `set`, `del` and `fmt` refuse what is no regular file, and `fmt` settles in one pass in files with CRLF.
- Messages of all tools show names, options and other words of the command line without what a terminal would obey, and names that a tool adds to its output on a terminal, too,
  also on the console of Windows.
- `vjq`: `todate`, `strftime` and `gmtime` of a time before 1970 with a fraction give what jq gives. `vawk`: `gensub` with a number counts empty matches as gawk does, and the place of
  `getline a[NR]` and `getline $NR` is that from before the line is read.
- Four of the tools are compared with jq, gawk, GNU sed and GNU diff on random work in each run of the tests.
- A component (`vow build --target component`) kept the memory of every value that its host dropped: its resources had no destructor.
  Now each has one, and a value that the host drops is freed as `?` frees it. A value that an export takes is freed once, by the program.
- An export of a component with an owned type that nothing frees is `E3900`. Write `derive (free)` at the type.
- Where a `T.free` does not fit, `E2062` (at a `?`) and `E3900` show how it is declared and how it has to be. Where a type takes a `fn` for what it holds and
  only a proc frees that, they name the proc and say what to write.
- A build for x86-64 could end with an internal error (E3999) where the optimiser, after copying the end of a loop, left a choice between
  two constants, as `good && same` can become.
- `vow fmt`, `vow lint --fix`, `vow add` and `vow fetch` keep who may read a file. Before, a file with an access list lost it and its group could read it afterwards, a file of a second group went to the first group of the user,
  and extended attributes were gone. The new file has the owner, the group, the access list, the attributes and the permissions of the old one before anything is in it; if it cannot have one of them, the old file is written over in
  its place, or stays as it is with an error. On Windows nothing changes.
- These commands leave a file alone that somebody changed while they worked on it, and leave no temporary file when `ulimit -f` stops a write. A `vow.pkg` or `vow.lock` that is a link stays one; a `vow.lock` that is a link to nothing is an error.
- `vdiff --apply`: a line between the names and the first hunk, a damaged hunk after a whole one, a file without hunks, a patch of git that was cut off and a hunk without a file are errors. Before, the hunks were left out and the status was 0. Blank lines
  before the first hunk are passed over. A patch that was cut off right behind the lines about a mode, or behind `new file mode`, cannot be told from a whole one, and is applied, as by `git apply`.
- `vdiff --apply` changes all files or none, also when one of them cannot be removed or replaced: what was changed is put back, and directories and temporary files go away. What somebody else wrote in the meantime stays. A patch with a file `n` and a file `n/m` is refused.
- `vbat` shows a file without marks when numbers in a damaged pack or index are too large, where it ended with an error. A damaged pack in a directory with many files no longer takes hundreds of megabytes. There are no marks for
  an object over 16 MiB (64 MiB before), for one that takes more than 512 MiB to make out of others, and for more than 300,000 lines: a pack of 60 KB took 2 GB.
- `vsed -i`, `vreplace`, `vtoml set`, `vproto -o` and `vdiff --apply` say `File too large` and remove their temporary file when `ulimit -f` stops them. The system ended them before, and the file stayed.
- The counterexample of a failed `auto` has no value for a term without variables that the checker does not compute, such as `f64.to_i64(0.0 /. 0.0)`. The
  message says that the value is unknown.
- An error in the argument of an option, as in `@default(nope)`, is told at that argument if a `derive` of a program or of the library copies it. It was
  told at the word of the `derive`.
- A function given by name that takes fewer parameters than the one that is wanted is told as that, with the call to write: `par.tabulate(i64, 10, 4, square)`
  spoke of a call with three arguments that nobody had written.
- `vow expand` writes `type M = i64 where 0 < self;` without the `;`, which a type with constructors does not have.
- Threads share the blocks of 256 KB to 2 MB that they free, without the lock of the heap. Six threads that replace buffers of 320 to 800 KB
  need less than a third of the processor time. A few MB of such blocks stay after everything was freed; the rest goes back to the system.
- A program with threads that gets no more memory from the system uses every free block that its thread can reach before it ends with "out of memory": the blocks that
  the thread, the store and the lists for all threads have for later, and for small blocks also holes of less than 64 KB. What other threads keep for themselves stays there.
- The name of a function as a `proc` (`chan.finish(r, vec.drop)`), where calls leave out a parameter of the function: the message says to
  write `proc(v) => vec.drop(v)`, and not that a call lacks arguments. The names in it are free ones.
- `vow.js` writes what a program prints to the standard output of Node, Bun and Deno byte for byte. Until now it went through a text: bytes that are no UTF-8 became U+FFFD, a byte order
  mark at the start was lost, and so was a character without its end. A function given as `stdout` gets the byte order mark and what is unfinished, too.
- When a function of the page ends the program while a call of it is under way, with another call or with `app.stop()`, that call ends with the same error, also if the page has caught it.
  It went on, called the page again and gave a result. Node does not end when nobody awaits a call that `app.stop()` has ended.
- `fs.resize` works in a module for WASI, where it was the error 38. In Node on Windows it changes a file that was opened to append, which was the error 1, and a file that is only read is the error 22, as on
  the other systems.
- `fs.seek` to a place above 2^53 is the error 22 in Node, and the place in the file stays.
- `vow check --waits` also lists a bell, a socket that is watched, a signal, and a file that has another end, where a thread that waits for them may have a lock. What it does not
  list is said in the documentation: writing, and waiting for another process.
- `vow lint` and the editor give up a file that takes too much work, and say so: `left_out` in the output of `--json`. The command has the status 1 then, and `"ok": false`.
- The tools in `apps/` have the version of `vow`.
- `vow lint` and `vow lsp` needed memory with the square of the length of a function, and an editor lost its server.
- `vow lint --fix` took out an import that another file needed, which imports the fixed one. Where it cannot know who imports a file, it says that a fix changed a name.
- The hint of `E2002` names what does the same for values with one owner, such as `chan.send` for `chan.put`.
- The value of an option that looks like an option, such as `--filter "--watch"`, is a value; the tool `test` of `vow mcp` refuses a `filter` that begins with `-`.
- `vow fetch` counted what a package does not have, such as a submodule, for the limit of 20,000 files. After it gave a server up, an `ssh` could stay for as long as that server said nothing.
- On Windows, `vow` said of a file that an editor replaced at that very moment that it is a link to a file whose name does not end in `.vow`. It reads the new file now.
- `vow lint` looked for files that import one, and kept the texts of all the files beside it, however many there were. It gives up after 32 MiB, and then makes no fix that such a file could notice,
  unless `--rule` names the rule.
- `vow lint --no-cache` stopped with "the fixes do not check together" for a program that takes minutes to check.
- `vgrep`: `-w` is for the letters of all languages, as in ripgrep: `-w caf` no longer finds `café`. In text that is not all ASCII it
  takes more instructions than before, up to twice as many in the cases measured.
- `vtoml` reads TOML 1.1, and `vtoml fmt` keeps the lines of a table in braces.
- Loops that count or add up run without a test for each sum where one test in front of the loop shows that all of them fit, and become loops of vectors
  again. Sums of the lengths of vectors and strings have no test. The tuned `wc` takes 4% of the
  instructions that it took with version 0.2.0, the tuned `sieve` 25%, and `deque`, `gzip` and `regex` 93%.
- `\A` and `\z` are the ends of a line for `vgrep`: `vgrep -c '\z'` printed nothing.
- `vgrep -i élan` finds `Élan`, and `-S` knows the capital letters of all languages.
- `vow` keeps a cache on Windows without `VOW_CACHE_KEY`. Its key is in `%LOCALAPPDATA%\vow-key`, and only its user has rights there.
- The check of the machine code also finds out what an instruction computes, for x86-64 and ARM64: it runs the code of each one with a few chosen numbers and compares the result with
  what the program says. Operands in the wrong order, another comparison of floats, a wrong shift or order of lanes, a step too many or too few and a missing jump end the build with `E4120`. With cached proofs a build takes up to 3 %
  more instructions than before.
- **The machine code of a build is checked.** For x86-64 and ARM64, on Linux, macOS and Windows, a separate part of the compiler follows the finished bytes and makes sure that
  every value is where the code looks for it, through spills, calls, moves and jumps, that each result is made of all its operands and by the kind of step that the operation is, that loads and stores use the addresses of
  the program before the allocation, that jumps by a table take the right entry, and that comparisons of 64-bit integers ask the same. If not, the build ends with the new error `E4120` and writes nothing.
  `--no-validate` for `vow build`, `vow run`, `vow test` and `vow check --stack` leaves the check out, and `vow build --counts` says how much was compared, or why nothing was: WebAssembly is not, and for x86-64 neither is a program with `--no-opt` or with a function of more than a million instructions. [How it works](https://github.com/xnetcat/vow/blob/main/docs/internals/validate.md).

### The standard library

- `option.try_add`, `option.try_sub` and `option.try_mul` give an `Option`, `std.sat_add`, `std.sat_sub` and `std.sat_mul` the nearest number that fits.
- `std/sqlite.vow`: `order by .. limit 9223372036854775807 offset 1` gives the rows and not none, and a very large negative `pragma cache_size` is a
  large cache and not the smallest.
- Threads that cannot wait for each other in a circle, without a level: `order.pool` (one thread gives jobs, workers do them, one thread reads the
  results), `order.pipe` (a pipeline) and `order.serve` with `order.call` (a server that answers questions and is told to stop), in `std/order.vow`.
- Channels with levels for other shapes: `order.open`, `order.send`, `order.recv`, `order.ask`, `order.next` and more. A thread may wait only above what it owes for
  the ends that it holds, and anything else does not compile. They cost what `std/chan.vow` does.
- `std/query.vow`: a query is checked against the text of a schema while the program is compiled, for SQLite or for PostgreSQL. A wrong name, type or number of parameters, or a `null` where none can be, does not compile, and the message points at the place in the query.
- `floor` of a real number is a real number in `std/sqlite.vow`: read it with `sql.read_real`, or write `cast(floor(x) as integer)`. `group by 2`
  counts the columns that `*` stands for.
- `std/u8.vow`, `u16`, `u32`, `i8`, `i16`, `i32` and `usize`: numbers of a fixed width, as refinements of `i64`. A number goes in where its bounds are proved;
  `u8.check(x)` tests, `u8.wrap(x)` keeps the lowest bits, and `u8.sat(x)` takes the nearest one. `u16.swap` and `u32.swap` change the order of the bytes.
- `std/u64.vow`: whole numbers from 0 to 2^64 - 1 with their own comparison, division and decimal text.
- `derive (row)`: a field with a type of `u8` to `usize` is a column `integer`, and a cell outside of its bounds is an error when it is read. `u64` and `i128` are refused.
- `std/i128.vow`: the exact product of two `i64`, its quotients and its text. `i128.mul_div(a, b, d)` is `a * b / d` also where `a * b` is no `i64`.
- `net.parse_v4` reads an address in one pass, with 62 % fewer instructions. `net.parse_v6` and the size of an HTTP chunk look at parts of the text where
  they made copies, with 40 % and 45 % fewer. `net.part_v4` and `text.part_hex` read an address and a hexadecimal number from a `text.Part`.
- `std/args`: its messages show bytes that are no UTF-8, and U+0080 to U+009F, as `?`.
- `regex.compile_some`: an expression without its empty matches.
- `std/calendar.vow`, `std/dates.vow`, `std/zone.vow`, `std/cron.vow`, `std/rrule.vow`: a day, a time, a count or an offset at the end
  of its type no longer stops the program. What does not fit into an `i64` is the first or the last number that does, as with
  `time.after`. Days, dates, weekdays, weeks and what a rule of a zone says are right for every number.
- `dates.span_text` writes a span whose nanoseconds are a second or more, or have another sign than its seconds: 5 seconds and
  -300,000,000 nanoseconds are `PT4.7S`.
- `cron.is_due` is `false` at an hour or a minute that no clock shows; it took them modulo 64 and could say `true`.
- `regex.find_after`, `regex.captures`, `regex.each_after` and `regex.each_groups`: a start before the text is its beginning (it found
  nothing), and a start or a next place far behind it finds nothing without stopping the program. `regex.group` of a group that there is
  not is empty for every number.
- `text.nth`, `csv.field`, `csv.is` and `cbor.next` answer for every index.
- `blake3.finish` and `blake3.derive` with a length that there is no room for end the program with `out of memory`; beyond 2^60 they
  gave an empty text.
- `rational.pow` with the exponent -2^63 gives 1 for 1 and -1 (it gave `none`).
- `decimal.compare`, `decimal.eq` and a `decimal.div` whose quotient is far below the last digit no longer calculate the power of ten
  between two scales, which could take minutes and much memory.
- `std/ui`: `layout.px`, shares of the parent, the shapes, distances, blurs and percentages of `paint.box`, `paint.border`,
  `paint.shadow` and `paint.stamp`, and the times of `std/ui/motion.vow` can be any number.
- `http.serve` and its relatives start at most 1024 threads; with far more they answered nobody or the program ended.
- `dir.write` and `dir.keep` give the new file the permissions, the group and the access list of the file that it replaces, before anything is in it.
  What `std/archive.vow` unpacks has the permissions of its entry, as before.
- Unfinished files of `std/dir.vow` and `std/archive.vow` have a random number in their name, and nothing there makes, writes or moves a file with such a name (`.vow-*.part`, `.vow-*.new`): it is `io.invalid()`.
- **`tar`**: a length in the header of a link, a directory, a device or a pipe means nothing, as with GNU tar. Bytes were read over behind some of
  them, and entries could be missing. Archives that programs read in different ways are refused. The pax header of Solaris is read.
- **`jpeg`**: a progressive picture may not have the same scan twice, so that a short file cannot take any amount of time.
- `tar` and `html.field` take time in proportion to the length of what they read. A search in one part of a text went on to its end.
- **`zone`**: a file of a time zone whose last name has no end is `broken`. The name ran into the next one.
- New is `std/dir.vow`: an open directory, and files, directories and names below it. A path below it cannot lead out of it, no link on the way is followed, also not one that
  another process puts there in the meantime (in Node outside of Linux and in `node:wasi` such a process still can, see "Below an open directory" in `docs/IO.md`).
  `dir.place`, `dir.keep_new` and `dir.rename_new` give a name only if it is free. `std/archive.vow` writes with it, and `varc` packs with it, too.
- `vdiff` and the file manager of `examples/tui` no longer replace a file that another program made just before, where the file system has a rename that replaces nothing.
- `site.open`: a link in the directory of a page that leads out of it is an error.
- `std/sqlite.vow` and `std/kv.vow`: the files that root makes beside a database of another user (journal, log, lock) belong to that user, as with SQLite. A link beside a database is
  never followed. A store that makes its next copy takes away what has the name of that copy and writes into no file that it did not make. New are `fs.owner` and `fs.owner_of_handle`.
- `std/kv.vow`: each copy of a store has the mode of the store. Every second one had the mode 0644 less the umask, so that a store with the mode 0600 could be read by everybody after it.
- `mcp.tools`: a server that never ends its list is the error `io.too_long()`, and a tool that wants more than 100 arguments in headers is left out.
- `tls.read` ends with an error when the other side sends nothing but empty records.
- `std/redis.vow`: the values in all lists of an answer count together, 67,108,864 at most, as its documents said. `std/postgres.vow` keeps the first error of a statement and not all
  that a server sends.
- Certificates and answers of OCSP that are signed with RSA-PSS are accepted, as `docs/TLS.md` says: with SHA-256, SHA-384 or SHA-512, the same hash for the mask and a salt as long as
  the hash.
- The HTTP client follows redirections from and to addresses with characters such as `[`, `{`, `|` or `^` in the path or the query, with a space, and with letters above ASCII. It writes them
  with `%`.
- `redis.open` refuses an address in which an `@`, `/`, `?` or `#` of the password was not written with `%`, as `postgres.open` does. It could ask another server before.
- A server needs 3 to 6 percent fewer instructions for a request: the date of the answer is written without a text for each number.
- `lz4.unpack_block` with a limit above 2^36 refused every block of more than about 1,000 bytes as too long. `brotli.decompress` with a limit near the largest `i64` ended the program. Both take every
  number now, so that 9223372036854775807 means no limit.
- An LZ4 frame may have an empty block that is not packed. It was refused.
- `zstd.decompress` refuses a Huffman weight above 11. The weights 64 and more were read as if 64 or 128 had been taken away.
- `png.read` looks only at the bits of the transparent colour that the depth of the picture uses, as the format asks. In grey pictures of 1, 2 and 4 bits the others made it see no transparent pixel.
- `jpeg.read` gives the picture that libjpeg gives in three rare cases where it gave another one or none: a file that is not progressive and ends a block with a symbol of progressive files, a JFIF
  file whose components are named `R`, `G` and `B` or that Adobe's mark calls RGB, and a file with one component and factors above 1. It passes over a restart behind the last block, the marker `TEM`,
  the height given a second time, and tables for arithmetic coding in a file without it.
- `jpeg.read` refuses more damaged files: with restarts out of order, with data left behind the last block or before a restart (more than seven bytes, not counting zeros at the end), with a code word of ones only, and with a new number in
  a later scan that has no place.
- A file of `std/kv.vow` whose head has a number near 2^63, which no store comes to, is no store. A program that opened one ended when it was copied.
- SQLite has `reindex`: it fills all indexes again from the rows, or those of a table, one, or those with a collation. An index on a date or on a name in quotes that an older version of Vow wrote needs it once:
  `reindex;`. That also does for a table with `unique('email')`, which then need not be made again.
- SQLite has `->` and `->>`, which take a value out of a text that is JSON: `doc ->> '$.a.b[1]'`. `query.sqlite` knows them, too. JSON5 is not read, and the functions such as `json_extract` are not there.
- `query.postgres` knows `= any (?)`, `<> all (?)` and the like with a list as the one parameter, which `query.ints`, `query.reals` and `query.texts` give, and with a select in the brackets.
- SQLite: a search in an index copies one page and not one for each level. It takes about 5 % less time with pages of 4 KB and 22 % less with 64 KB.
- SQLite: `returning` gives a row as the statement wrote it, as in the C library. When a foreign key of the row led back to it, the values were those after the cascade. A subquery in `delete .. returning` sees the table
  without the row; it saw it before.
- SQLite: `update` and `delete` take `indexed by i` and `not indexed` behind the table, as `select` did. A view with `raise(..)`, which only a trigger can have, is refused: in the C library it is an error in the definition or in every use of the view.
- `process.start_once` of `std/process.vow` gives an `io.Value` and no longer the description of the program, in which there were addresses. `process.start` and the others are what they were.
- `u64` and `i128` are instances of `std.Ord`, `std.Equal`, `std.Show`, `std.Add`, `std.Sub`, `std.Mul` and `sorted.Order`, so `sorted.vec(v)` and every function with `where T: std.Ord` take them.
- `derive (hash, json, schema, gen, cli, api)` takes fields of the types `u64` and `i128`, and `vow test` makes values of them. In JSON they are texts of digits.
- `std.min_of(a, b)` and `std.max_of(a, b)` for every type with `std.Ord` that is copied.
- `i128.le`, `cmp`, `least`, `largest`, `mul_wraps`, `try_mul` and `parse`; `gen.bits` and `gen.words`; `json.read_digits` and `json.schema_digits`.
- `std/toml.vow`: TOML 1.1 (line ends, remarks and a last comma in `{ }`, `\e`, `\xHH`, times without seconds). 1.0 files mean what they did.
- **`gzip`, `zlib`, zip files and PNG pack smaller and mostly faster at the levels `usual` and `best`.** Text of words takes 6.5% fewer bytes than before and
  about half the time, JSON 12% fewer bytes, but a fifth more time. The packer plans the cheapest way through each 4 KB instead of taking the first long match. `Level.fast`
  is as it was.
- What packs worse at `usual` and `best`: texts under 10 KB take 1.3 to 2 times as long as before, and pictures of flat areas and zeros twice as long. Of
  short artificial texts 1.7% come out more than 0.5% larger, by 86 bytes at most. Data that begins again after a while can take 121 bytes more than `best`
  took: 2,653 instead of 2,532 for 300,000 bytes with a period of 4000.
- Unpacking them takes about 7% fewer instructions.
- `encoding.unhex` takes less than half the time it took, `encoding.unbase64` a quarter less, and `encoding.base64` a sixth less. What they refuse, and the
  place they name, is as before. With `--no-simd` the three take two to four times as many instructions as before.
- `sha1.of` takes about 60% and SHA-384 and SHA-512 (`sha2.of`) about 75% of the time they took.
- `checksum.crc64` is seven times as fast from 1024 bytes on, so unpacking an `.xz` file takes a tenth fewer instructions.
- `std/sorted.vow`: `sorted.vec(v)` sorts by the `std.Ord` of the type. Whole numbers are placed by their digits, which takes about half the time of `sort.vec` from 1,000
  numbers on when they differ. With few different values `sort.vec` is faster. `sorted.sort(v)` also gives the proof that the result is in order and has the same elements.
- `heap.pop` and `heap.replace` take 0.6 of the time for large heaps, and `ordmap` 0.8 for a million keys. A node of an `ordmap` has up to 63 keys, 31 before.
- `bigint`: products of more than about 220,000 bits, and some from 80,000 bits on, go through an exact transform, and so do division, powers, reading and printing of numbers that long. A million decimal
  digits are read and printed in about 0.35 of the instructions. `std/ntt.vow` has the transform.
- `float.parse` and `json.parse` read numbers of 20 and more digits with a twentieth of the instructions, where the first 18 digits do not decide the result.
- `std/regex.vow` reads a text once, forwards, and notes where a match begins while it reads. All matches of `\w+` in a log of 4.7 MB take
  0.13 of the cycles that they took, and dates 0.7. The longest runs of a class (`\w+`, `[a-z]{3,}`) are found 64 bytes
  at a time. A match that has to end at the end of the text or of a line, as those of `\s+$`, is read back from there. A plain word that is in
  every other line takes an eighth of the cycles.
- Groups are noted in one pass where only one way leads through a match: `([0-9]{4})-([0-9]{2})-([0-9]{2})` with `regex.fold` takes 0.55 of the cycles.
- `regex.is_match` of a short text takes 133 to 560 instructions, where it took up to 2014. Only `^$` on an empty text takes more, 83 for 52.
- `(?u)` in an expression makes `\d`, `\w`, `\s` and `(?i)` those of all languages, and `\b`, `\B`, `\b{start}`, `\b{end}`, `\b{start-half}` and `\b{end-half}` go by the
  letters of that `\w`. What an expression without `(?u)` means has not changed.
- With `lines`, as in `regex.compile_with(p, fold, true)`, `\A` and `\z` are the ends of the line. They were those of the text.
- `regex.compile_some` refuses an expression whose program is too large with its second copy: `a{0,6000}` made 24,000 instructions, and the most is 20,000.
- `std/unicode.vow` took U+40000 to U+40FFF for the characters from U+E0000 on: U+40100 was a mark and part of a word.
- `unicode.lower` writes `ς` behind the letters in squares and circles from U+1F130 to U+1F189, too: `🅰Σ` is `🅰ς`.
- `regex.compile_folded(p, fold, lines)` compiles for a search in which `fold` and `(?i)` are for the letters of all languages.
- Programs for Windows start other programs. `std/process.vow` has pipes, statuses, waiting with a limit, and signals there. Each argument arrives as it was given. An argument for a `.bat` or
  `.cmd` file that `cmd.exe` could take for an order is an error, and the file does not start.
- `std/sqlite.vow`, `std/kv.vow` and `fs.lock` work on Windows. The locks are on the same bytes as those of SQLite there.
- `std/sqlite.vow` works beside a program with the C library that leaves its journal there (`journal_mode` `truncate` or `persist`), on every system. On Windows it
  gave the error 16 before, and it took such a journal for one of a program that was killed.
- `std/term.vow`, `std/tui.vow` and all of `std/prompt.vow` work at a console of Windows, which gets its settings back at the end of the program and after a panic.
- `std/pty.vow` works on Windows from version 1809 on.
- `fs.from_system` writes a path from an argument or a variable as the library writes paths: `src\main.vow` on Windows becomes `src/main.vow`.

## 0.2.2 (27 December 2026)

Repairs of mistakes that we found by attacking the compiler, its tools and the library ourselves. Some are serious. Please update, and build programs again that use
SQLite or the network, that unpack deflate (gzip, zip, PNG), or whose loops ask `task.flag`.

### What has to be changed in a program from 0.2.0 or 0.2.1

- Run `vow fetch` once more in a project with dependencies: what is built from a package is now proved to be what its commit has, and older versions kept less than that needs.
- **A server that others reach under a name has to say it**, and nothing tells you before the first request gets a 403. `websocket.accept`, `site.is_own` and
  `http.is_own` are true now only for requests to `localhost`, `127.0.0.1` and `[::1]`, as `wire.answer` and `mcp.respond` already were. Write
  `websocket.accept_to("shop.example", w, q, "")`, `site.is_own_as(w, q, "shop.example")` and `http.is_own_as(w, q, "shop.example")`, with commas between
  several names and without ports. Behind a proxy it is the name that the proxy sends.
- `http.is_own` and all that ask it, and `wire.answer`: a `GET` for a picture, a script or a frame in a page of another site is none of the server's own, and neither is a `GET` of a script there.
  Following a link is allowed as before. Answer what other sites may show, such as a logo, before you ask. With `wire.answer_to` give the origins whose scripts may read.
- Ask `site.is_own` before every answer that is not for everybody, also to a `GET`. If your server began as `vow new --server` or `vow new --page`, take the check over from a new one.
- `wire.answer_to` on a server without TLS that others reach under a name: a browser that does not send `sec-fetch-site` is refused there unless the server gives its own address as one
  of `sites`, `"http://shop.lan"`.
- `cookie.text` and the answers of `std/http.vow`: a cookie that browsers throw away is an error (the answer is a 500) and not sent in vain. That is one with `__Secure-` or `cookie.Site.none`
  that is not `secure`, one with `__Host-` that has a `domain` or another path than `/`, and one of more than 4096 bytes.
- `tls.begin` has a fourth parameter, `strict`. Write `false` for what it did before. `tls.Session.mk` has one field more, `checked`: 0 if nothing is known.
- `zip.Entry` has a new field `raw`: the name that programs see which do not know the field for names in UTF-8, or `""` if it is the same.
- SQLite: drop and create again an index on a date, or on a name in quotes such as `on t('email')`, that an older version made, and make tables with `unique('email')` or `primary key('email')` anew (see below).

### Security

- `vow check`, `vow doc`, `vow lint`, `vow test` and `vow mcp` printed lines of a file outside of the project when its `vow.pkg`, its `vow.lock`, the
  `vow.pkg` of a dependency or an imported file was a symbolic link to it. A manifest and a lock are now read only from the directory of
  their package, an import only from a file whose name ends in `.vow`, and `vow mcp` reads nothing outside of its directory, a `vow.pkg` above it
  included. What is read is the file that was judged, also when a link takes its place meanwhile.
- `vow check`, `lint`, `fmt` and every other command that takes a file printed lines of any file to which that file was a symbolic link, and `vow fmt` and
  `vow lint --fix` rewrote it. A link is now followed only to a file whose name ends in `.vow`, and nothing is written through one that leads out of the project.
- `vow doc`, `vow build` and `vow profile` without `-o` wrote to where a link of the project led. They ask for `-o` now.
- `vow doc` and `vow doc --check` ran every example in the comments as a program with all rights of the user. One that reaches files, the network, the
  environment, other programs or C, or that rests on an `axiom` of the project, is now checked and not run; the output says how many and why, and `--run-examples` runs them.
  `docs/TRUST.md` lists which commands run what is in a project.
- Control characters in the names, sources and test output of a project reached the terminal as they were. They are now shown as signs, such as `␛`.
- A `vow.lock` that recorded the hash of another package made a build take that package from the cache of fetched packages, though address and commit were those of
  `vow.pkg`. A build now proves from the commit that the files are its own.
- A small git repository could make `vow fetch` take all memory, and a server could send without end, or nothing at all. All are given up early.
- `vow fetch` took a package with two paths that differ only in their capitals, which no build on Windows or macOS could use. It is refused everywhere.

### The compiler and the tools

- A loop that asks `task.flag` or `task.stopped` and writes nothing hears that it is to stop. In optimised native programs it read the word once, in
  front of its first round, and ran on for ever or to its own end. WebAssembly and `--no-opt` were right.
- `vsed -i`, `vreplace`, `vtoml set`, `del` and `fmt`, `vdiff --apply` and `vproto -o` leave the access rights of a file as they were. The new file has the access list of the old
  one (POSIX ACL, the ACL of macOS, the DACL of Windows) and none that only its directory gave it, its owner, its group, setuid and setgid, and on Linux and macOS its extended
  attributes, all before anything is written to it. Before, the list was lost, and with it the owning group or somebody in the list of the directory could read a file that was closed to them.
- Where a new file cannot have all of that, for example because the old one belongs to somebody else, the old one is written over, and if it would lose something by that or may not be
  written, it stays as it is and the tool says so. Before, it became a file of whoever ran the tool.
- What these tools read, whose rights they take and what they write over is one and the same file. If something else has its name when the new one is complete, or somebody changed it, that stays as it is and the tool says so. Before, what they wrote over
  or whose rights they took could be another file than the one they read. `vsort -o` opens its file before it reads, and writes into that one. If one of its inputs cannot be opened, it makes no file.
- `install.ps1` stopped with "used by another process" when Windows or a virus scanner still had the new `vow.exe` open. It now tries again for five seconds;
  the old version stays when that is not enough.
- On Windows, `vow` said of a file that an editor replaced at that very moment that it is a link to a file whose name does not end in `.vow`. It reads the new file now.

### The standard library

- **`gzip`, `zip`, `png` and all else that unpacks deflate**: a block whose first literal, length and distance together take 50 to 55 bits could be unpacked
  wrongly. With a checksum, as in gzip, zlib, zip and PNG files, that was an error; `gzip.inflate` for data without a header gave wrong bytes. No packer that we
  tried writes such blocks, but they are valid.
- SQLite: `create`, `alter` and `drop table` damaged a database when the text of a table was longer than a page: the list of unused pages or the number of pages was wrong afterwards. A file with one long table
  whose table was dropped could not be opened by the C library. Neither happens now, and `pragma integrity_check` sees the second kind.
- SQLite: a file with `auto_vacuum` is never written, as the documentation says. The first statement on a new connection did write to it, and damaged it.
- SQLite: `update` works out the new values of a row when its turn comes, as SQLite does, and not all of them first. After `update or replace t set id = id + 1, n = n + 1` a row had the name of one row and
  the number of another. A row that a foreign key changes or takes away during the statement is looked at again.
- SQLite: an index that names a column twice, `on t(b, b)`, hid rows from `where b = ..`, from joins and from `delete`.
- SQLite: the first number for a new row after negative ones is the greatest plus one, as in SQLite. It was 1.
- SQLite: a text in quotes that stands alone in an index, a `primary key` or a `unique` is the name of a column, as in the C library. `create index i on t('abc')` made a file that the C library could not open.
  An index like `on t('email')`, where the column is there, had the text in it and not the column: drop it and create it again. A table with `unique('email')` or `primary key('email')` that an older version made misses
  rows in the same way: create a new table and copy the rows with `insert into .. select`.
- SQLite: `create table`, `create index`, `create view` and `alter table` refuse what the C library does not take. Each of these made a file that it could not open: a type like `varchar(10)` in a column added to a `strict`
  table, `strict strict`, names like `if`, `left`, `cast` and `nothing` where they are none, `default abs(1)` without brackets, expressions in `primary key` and `unique`, `rowid` and `t.a` in an index, `decimal(x)` for a column or in a `cast`, a
  foreign key of one column to two, more than 2,000 columns in a table, a key or an index, and more than 500 selects joined by `union`. `alter table` reads what it wrote as a new `create table` before it is done. Files
  that have one of these are still read, and `drop index` now drops an index that cannot be read. `default abc` is the text `abc`, `t window` and `t 'x'` name a table, and `constraint c` may stand alone, as in the C library.
- SQLite: `default -9223372036854775808` is that whole number. It was the real number -9.2e18. `pragma table_info` tells a default in brackets without them, as the C library does.
- SQLite: a table that is looked up by `in (..)` is gone through in the order of the values, as in the C library, and not in that of the list. An `update` with a subquery about the same table can see the difference.
- SQLite: `alter table .. rename` finds a name in single quotes, as in `references t('a')` or `on 't'(a)`. It stayed the old one, so that a foreign key was about a column that is not there.
- SQLite: the functions of dates give what the C library gives. `date('2023-02-30')` was null and is `2023-03-02`; the modifier `utc` did nothing; `localtime`, `%k`, `%l` and years before 0 were null;
  `subsec` was ignored; `unixepoch` took any text. `localtime` and `utc` use the zone of `TZ` or `/etc/localtime`, and an error says so when it cannot be read. An index or a check with them is refused, as one with `now` is.
  `now` is one moment for a whole statement. An index on a date that an older version wrote can have other values: `reindex` is not there, so drop it and create it again.
- SQLite: a chain like `a = 1 or a = 2 or ..` with thousands of parts and a join of 64 tables ended the program. The limits are those of the C library now, each with an error: 1000 operators in each other, and 64 tables (it was 60).
- SQLite: a value has at most 1,000,000,000 bytes, and what would be longer is the error `string or blob too big` before memory is taken for it. `replace` in a statement of 70 bytes took 40 GB, and `zeroblob(2000000000)`
  gave half of what was asked for, without an error.
- `sql.quoted` keeps a zero byte in a name, and the databases refuse the query. It left the byte out, so `"a\0b"` named the table `ab`. SQLite also took a text with a zero byte: in `create table` it made a file that no other
  program could open.
- WebSockets and `is_own` believed that a request came from a page of this server when it named the same host twice. The host has to be one of the server's own names now. The servers
  of `vow new` ask it for every request.
- `http.is_own` takes `origin: https://shop.example` with `host: shop.example:443`, as some proxies write it, and port 80 without TLS.
- The cookies of the HTTP client follow RFC 6265bis: a cookie with a new value keeps its place among the others, an answer without TLS neither replaces nor deletes nor hides a cookie that is `Secure`, `__Secure-` and `__Host-` hold what they
  promise, `SameSite=None` needs `Secure`, a cookie for a domain without a dot is not kept, dates are read as browsers read them, a cookie lives for 400 days at most and has 4096 bytes at
  most, and a client keeps 3000 of them, 100 for one domain.
- Reading takes time in proportion to the bytes, whatever they say and in however many pieces they come. It did not for long events in `std/sse.vow`, for cookies, for `content.wanted`,
  `http.query` and the head of a message in `std/jsonrpc.vow`, for the cookies and cut frames of HTTP/2, and for long answers in `redis.wait`.
- With `strict`, `std/tls.vow` goes on with an old session only as long as the server's proof is good that its certificate was not revoked. Before, it did not ask for one then.
- HTTP/2: a setting that makes the window of a stream larger than 2^31 - 1 ends the connection with `FLOW_CONTROL_ERROR`, as RFC 9113 says.
- `page.start` gets what `site.page` wrote for it, or `""`, also when an element or a heading of the page has the id `vow-data`.
- `html.attr` refuses a name such as `xlink:a:b`, for which a browser throws an error. `std/xml.vow` writes an instruction without the white space at the beginning of its text, which no
  reader gives back.
- `text.find_byte_until(s, b, from, to)` looks for a byte in a part of a text.
- **`zip`**: `zip.open` reads the whole directory of an archive. It believed the number of entries in the end record, so a file with another number
  there had fewer entries than for other programs. An archive that contradicts itself, so that programs could see different files in it, is refused
  and the message says where: two ends, two directories, another number of entries, or an entry that is not what the directory says.
- **`yaml`**: names, tags and empty values that come through an alias count for the limit, too, and all documents of a text share it.
- `fs.copy_access`, `fs.attributes`, `fs.attribute`, `fs.set_attribute` and `fs.remove_attribute`: access lists and extended attributes of open files.

## 0.2.1 (26 December 2026)

Two repairs. Nothing has to be changed in a program from 0.2.0.

- SQLite with a write-ahead log (Linux and macOS): what Vow commits is no longer lost, and the database no longer gives an I/O error, when
  another program that uses the C library was killed right before and the system has not yet taken away all of its locks. Vow waits for
  them now, as `pragma busy_timeout` says. The time between the two locks is very short, so this was rare. Programs that use
  `std/sqlite.vow` have to be built again.
- On Windows, about one `vow` command in a thousand never ended on a busy machine, after it had done and printed everything: Windows
  killed its second thread while that held a lock, and the first one waited for the lock. The second thread now ends first.

## 0.2.0 (26 December 2026)

### What has to be changed in a program from 0.1.0

- **`regex`**, and nothing tells you: in a class, `&&`, `--` and `~~` put classes together now, as in Rust: `[a-z&&[^aeiou]]`. Before, these
  were plain characters. `[a&&b]` still compiles and no longer matches `&`: write each character once. Look through your expressions for them.
- **`regex`**: a `[` in a class for itself is `\[` now.
- **`sort.vec` and `sort.array`**, and nothing tells you: elements that compare equal come out in another order than before. Neither ever
  promised one. Where the order matters, use `sort.stable`, which has not changed.
- A `match` on `http.Step` or `http.Turn` has a new constructor, `left`: the connection has left HTTP, as with a WebSocket, and is closed by
  then. Add the arm `left => ..` (`E2017`).
- `site.is_own(q)` is `site.is_own(w, q)`, with the `http.Waiting` that the server gives.
- `fs.Files` has a new operation, `sync`. A `provide fs.Files { .. }` that lists the operations needs `sync(path) => ..` as well (`E1053`).
- A package may not be named like a module of the library (`E4011`), and there are many new modules: `api`, `archive`, `arena`, `bench`, `blake3`,
  `bloom`, `brotli`, `brotli_words`, `cbor`, `cells`, `checksum`, `cli`, `client`, `content`, `cookie`, `cron`, `dates`, `deflate`, `derive`,
  `disk`, `fft`, `fuzzy`, `gif`, `grammar`, `graph`, `hpack`, `http2`, `image`, `inflate`, `jpeg`, `jsonrpc`, `jwt`, `kv`, `lru`, `lz`, `lz4`,
  `matrix`, `mcp`, `msgpack`, `multipart`, `order`, `pack`, `peer`, `png`, `postgres`, `process`, `prompt`, `protobuf`, `pty`, `rational`, `redis`,
  `row`, `rrule`, `snappy`, `soa`, `sql`, `sqlite`, `sse`, `stats`, `stream`, `sums`, `tar`, `term`, `trie`, `tui`, `unicode`, `unitables`, `vt`,
  `watch`, `websocket`, `xml`, `xz`, `yaml`, `zip`, `zone`, `zones`, `zstd`, `zstd_pack`, `zstd_unpack`. Give the package another name.
- A program can no longer declare these names itself (`E1003`): `Str.at`, `Str.at_in`, `Str.at_push`, `Str.at_concat`, `Str.at_to_str`,
  `Str.Answer`, `Str.counted`, `Str.ext`, `Str.clone_is`, `Str.eq_is`, `Str.eq_same`, `Str.eq_true`, `Bytes.at`, `Bytes.at_in`,
  `Bytes.at_to_bytes`, `i64.ctz_is` and all that begin with `std.mem.`. Give your own function another name, such as `text.at`.
- A function of your own with the name of one in a module that the program imports is `E1003`. Modules of the library import more modules
  than in 0.1.0, so this also happens with a module that the program does not name. `fs`, `args`, `env`, `net`, `site`, `tls` and `fake`
  bring `path`; `http`, `tls`, `site` and `fake_http` bring parts of `crypto/`; `http`, `site` and `fake_http` bring `hpack`, `http2` and
  `watch`; `gzip` and `site` bring `checksum`, `deflate`, `inflate`, `lz`, `stream` and `simd`; `csv` brings `search` and `simd`; `url`, `encoding`,
  `float`, `gen` and `math` bring `simd`. With `import "std/fs.vow";` your own `path.join` needs another name.
- `http.digits` and `semver.compare_words` take a `text.Part` where they took a `Str`. For a whole text write `http.digits(text.whole(s))`
  (`E2002`).
- `http.Limits.mk(..)` has one field more, `known`. Write `http.limits() with { body = 5000000 }`, naming the fields that differ from the
  defaults; that stays right when fields are added.
- Types that have another shape: `keys.Key` has a new constructor, `ed`, and `gcm.Key` one called `hard`; `site.File.file` has a `tag`,
  `fake.Disk.disk` has `past`, `fake.Out.out` has `number`, `x509.Extensions.mk` has `staple`, and `tls.Identity.mk` has eight fields.
  `text.digits` takes the end of the text too: `text.digits(s, i, Str.len(s), m, negative, first)`. Internal parts of `gzip`, `regex` and
  `http` are gone.
- `i64.ctz_range` says more than before. A function whose result type is the old statement no longer takes its result as it is: write
  `{ let h = i64.ctz_range(a); auto }`, which works in both versions.
- `path.is_local` is false for a name with a `\` or with a disk in front (`C:/a`, `c:a`), on every system.
- `vow fetch` and `vow add` refuse a package with a file that is called `vow.pkg` in other capitals.
- Gone from `std/`, because `auto` finds what they proved: `par.empty`, `par.middle_is`, `par.within`, `heap.last_is_first`,
  `heap.swapped_first`, `sort.str_in`, `sort.when_false`, `sort.when_true`, `text.no_keys`, `diff.edit_is`, `diff.given`, `diff.otherwise`
  and `diff.then`. Write `auto` where a program named one.
- Proofs that use the laws of vectors, `heap`, `ordmap` or `sort`:
  - `vec.swap_is` and `vec.pop_is` say what each element is afterwards, and not that the whole vector is `vec.put(..)` or `vec.prefix(..)`.
    Use `vec.len_put`, `vec.at_put_same`, `vec.at_put_other` and `vec.swap_value` for a swap, and `vec.len_rest`, `vec.at_rest` and
    `vec.pop_value` for a pop.
  - `vec.put` and `vec.prefix` are functions that run now, for elements that may be copied (`T: Type`). For others write
    `vec.swap(T, v, i, x, lo, hi).rest` for `vec.put(T, v, i, x, lo, hi)`. Instead of `vec.prefix` compare the elements with `vec.ext`.
  - `vec.set_is` and `vec.exchange_is` have `vec.swap(..).rest` where they had `vec.put(..)`.
  - `heap.Popped` has the heap that the value came from as a parameter, `heap.Popped(T, le, h, n)`; `heap.replace` gives a `heap.Replaced`.
  - `ordmap.Index(n)` is `ordmap.Index(K, left, keys, key)`.
  - `sort.first`, `sort.longer` and `sort.check_from`, parts of `sort.vec`, are gone.
- A function made by a call that could keep or lose a value or a borrow passed to it is `E2509`. The checkers of 0.1.0 accepted some such
  programs, which `vow build` then refused (`E3003`).
- A `.vow-cache` of 0.1.0 is written anew; there is nothing to do. `vow` takes the right of others to write to it away and uses it. A
  directory that `VOW_CACHE_DIR` names keeps its rights if it has another name: `chmod go-w DIR DIR/*` once, or delete it. A CI job or
  container that keeps the cache and begins with an empty home needs the key in `VOW_CACHE_KEY`.
- `vgrep` and `vjq` are in `apps/`, no longer in `examples/tools`.

### The language and its checkers

- Refinement types: `type Month = i64 where 1 <= self && self <= 12`, also over records, owned types and other refinements, and with
  parameters. A value whose condition `auto` proves goes in as it is, `Month.check(x)` tests one when the program runs, and a `Month` takes
  the same memory as an `i64`.
- `for i in 0..n { .. }` and `for x in v { .. }`, with `with sum: i64 = 0` for a value from round to round. `auto` knows the bounds.
- `x with { field = e }`, `match ref x { .. }` that leaves `x` whole, and `other => ..` as the last arm, a name for the whole value.
- `==` for `Bool`, `Str` and every type with an `eq`, such as the one of `derive (eq)`. `x in 0..n`, `b in "+-*/"`.
- Strings over several lines (`"""`) and without escapes (`r"\d+"`).
- `const` declares a constant: a number, a text, a record, or a table such as `const PRIMES: vec.Table(i64, _) = [2, 3, 5];`. The length of a
  table is in its type, so `auto` proves the bounds of an index.
- An argument can have the name of its parameter: `transfer(bank, from = 0, to = 1, amount = 60)`. So can the values of a `continue`.
- `auto` proves equations of any type and facts about recursive functions, by induction with a lemma in its own body:
  `fn sum_is(n: i64) -> Eq(i64, 2 * sum(n), n * (n + 1)) where 0 <= n { auto }`. It multiplies equations. What it finds is a proof that both
  checkers check. When it fails, the message has the case that is left, values for which the goal is false, or a lemma to paste.
- `match f(x) { .. }` and `match v[i] { .. }` tell `auto` in each arm what the value is, as `match x` does.
- A `proc` can say that it `ends`, and both checkers prove it. A loop ends when one of its numbers gets smaller or larger in every round, or
  goes on with a part of a data value; else `ends by MEASURE` says what gets smaller. A server says `forever`: only its loops with that word
  may go on (`E2702`, `E2703`). A proc that calls C or the host of a page can say neither.
- A function may return a part of what it borrows, without a copy: `fn longer(ref a: Str, ref b: Str) -> ref Str`, or `-> ref(a) Str`.
  `let x = v[i]` and `let x = p.name` name a part in the same way, and a loop variable may be one: `loop (ref rest: List = l) -> ..`
  ([`docs/LANGUAGE.md`](docs/LANGUAGE.md) 7.5).
- A tail call between the procs of a `rec` group is a jump, so a state machine with one proc for each state can run for ever.
- The second checker checks ownership too (`E4100` to `E4108`), and reads the statement of each declaration again from its file with a
  parser of its own (`E4109`, `E4110`).
- `extern "C" proc` calls a function of a shared library on macOS and Linux, with structs, buffers, handles that are freed once, variadic
  functions and calls back. Only a package that says `ffi` may do it ([`docs/FFI.md`](docs/FFI.md)). On macOS the system's frameworks can be
  used with messages of Objective-C.
- `derive` takes words that a program declares: `derive (cli)` with `import "std/cli.vow";` calls a Vow function that gets the type as data
  and returns the text of new functions, which is checked like other code ([`docs/DERIVE.md`](docs/DERIVE.md)). Options behind fields,
  constructors and types: `port: i64 @default(8080)`. `derive (json)` reads `@rename("userId")`, `@omit_empty` and `@default(5)`.
- A recursion with a bound, by its `decreases` measures, does not overflow the stack of a native program: each thread gets as much as its
  calls can need. A program that calls C keeps the usual stack for `main`.
- Calls may leave out the element type of a map: `map.len(m)`, `let m: map.Map(i64) = map.new();`.
- `break(x)` may consume an owned `x` from outside the loop, and `a && { .. }` an owned value in its second part. `put(v, i, f(v[i]))` is
  accepted.
- Fixed: after the names of two fields were swapped, the cache kept a proof about the old field, and `vow run` read it.
- Fixed: in the signature of a function `ring.len`, a path `ring.len` that reads the field `len` of its parameter `ring` was `E2004`.
- Fixed: a field with the name of a constructor of its type, as in `type Box { box(n: i64, left: Way) }` with `type Way { left, right }`, was
  `E2083` in code that only read the field.

### The compiler and the tools

- `vow check`, `build` and `run` after no change say and write again what the last run did, without checking or building. After a change,
  only what depends on it is checked. The cache counts
  only if it was written with your own key, and stays below 512 MiB ([`docs/TRUST.md`](docs/TRUST.md)).
- `vow check --watch` and `vow test --watch`. `vow test` says why a test ran again, and takes `--exact`. The tests of a file share one
  executable.
- `vow bench` and `bench "name" { .. }` blocks, with `--save` and `--against` to compare with an earlier version.
- `vow lint`, with `--fix`. `vow doc` writes the documentation of a package or of the library, and runs the examples in comments.
- `vow profile` says where a program spends its time, or with `--heap` what allocates (Linux on x86-64).
- `vow check` prints the statement of each `export`ed function; with `--json` they are in `exports`.
- `vow check --stack` says how much stack each thread needs, and with `--most` makes more an error (`E2700`, `E2701`). `vow check --ends`
  lists which procs end and what is in the way in the others.
- `vow run` and `vow check` take the address of a program of one file at `https://`, with `#sha256=`.
- `vow update` puts the newest release in the place of the `vow` that runs. `vow completions bash`, `zsh` and `fish`.
- `vow mcp` gives an agent `check`, `query`, `expand`, `guide` and `test` as tools.
- `vow guide vec` prints the functions of a module with their types, `vow guide vec.push` one of them, and `vow guide instead` what to write
  in Vow for what people write by habit. Messages name the repair in more cases.
- `vow new NAME --cli`, `--lib`, `--server` and `--page`. Each checks, passes its tests and runs at once.
- `windows-x86_64` is a native target, and `vow` runs on Windows. `vow build --target windows-x86_64` makes a program for Windows 10
  (version 1809) and later on every machine. A program for Windows cannot call C (`E4070`), lock files, and so not use `std/sqlite.vow` or
  `std/kv.vow` (`E3900`), start other programs or run a terminal interface yet ([the list](docs/internals/windows.md#what-is-missing)).
  `vow` keeps no `.vow-cache` there without `VOW_CACHE_KEY`.
- `vow check --waits` lists where threads wait without an order of locks, and where one waits while it may have a lock.
- `macos-x86_64` is a native target: `build`, `run` and `test` work on Macs with an Intel processor
  ([limits](docs/internals/macos-x86.md)).
- `vow build --emit obj|lib|shared` makes an object file or a library of the `export`s, with a header for C, for Linux and macOS on ARM64.
  An `export` can have a `where`, which is tested when the host calls it.
- `vow build --window` and `vow run --window` give a page of `std/ui/` a window of its own on macOS and Linux, without a browser. A package
  with `allow` needs the kind `window` for it ([what works where](docs/UI.md#windows)).
- WebAssembly: `--small` for small modules, `--target wasi` for hosts of WASI preview 1, `--target component` for a component with its
  `.wit` file, `--stoppable` and a time limit for pages that never come back, sockets in Node, Bun and Deno, and types for TypeScript.
- `vow build --cpu native|avx2` leaves out the code for x86-64 processors without AVX2. `--symbols` names functions for `perf` and `gdb`.
- `vow effects` and `allow` know the kinds `programs` and `window`.
- The language server knows what a `derive` made, shows what `vow lint` finds, and has inlay hints and buttons that run a test, a benchmark
  or `main`.
- `vow test --schedules` draws the order of threads that fails, a column for each thread.
- Programs with threads: numbers go through a channel faster, and threads do not wait for each other to allocate and free blocks of up to
  256 KiB. Programs for Linux and macOS give memory back to the system while they run. A heap on Linux no longer waits for pages of 2 MB
  when the system has none.
- Faster code: sums and counts in loops on ARM64, four numbers at a time in straight-line code on x86-64 with AVX2, loops that write and then
  test as vector loops, and large numbers, which take about half the cycles for products and divisions
  ([`docs/internals/speed.md`](docs/internals/speed.md)).
- Fixed: `vow test` said that a program is stuck when its running thread only slept while calls of a `par let` waited to begin.

### The standard library

- Values that name each other: `std/arena.vow` owns lists in two directions, graphs and trees with a way up. The name of a value that was
  taken out finds nothing.
- Locks without deadlock: `std/order.vow` has locks with levels. A thread that has one may only take one of a higher level, or the program
  does not compile.
- Without copies: `vec.Part` and `text.Part` are slices with bounds that are proved once, and `map.at`, `intmap.at` and `ordmap.at` give the
  value at a key.
- `std/row.vow`: `derive (row)` makes the columns of a table from a type, and reads and writes its rows for `std/sql.vow`.
- Command lines: `std/cli.vow` makes a type the command line of a program, with `--help` and completions. `std/api.vow` makes a type an HTTP
  API: `derive (api)` writes the router, a client, the requests of a page and an OpenAPI 3.1 description.
- The network: WebSocket, HTTP/2 and the Model Context Protocol (`std/websocket.vow`, `std/mcp.vow`, `derive (schema)`). HTTP/1.1 with
  bodies in pieces, ranges, compression, forms with files, cookies and events (`std/sse.vow`), and `std/client.vow`, which keeps connections
  and follows redirections. `http.serve` waits for slow and silent connections with one thread. TLS 1.3 resumes sessions and has client
  certificates, ML-KEM and Ed25519; `std/crypto` has Ed25519, SHA-3 and ML-KEM.
- Databases: SQLite files written and read in Vow (`std/sqlite.vow`, without triggers and window functions), PostgreSQL (`std/postgres.vow`),
  Redis (`std/redis.vow`), one interface for SQL (`std/sql.vow`) and a store of keys that survives a crash (`std/kv.vow`).
- Programs and terminals: `std/process.vow` starts programs, `std/term.vow`, `std/prompt.vow` and `std/pty.vow`, and `std/tui.vow`, which
  shows the interfaces of `std/ui/` in a terminal ([`docs/TERMINAL.md`](docs/TERMINAL.md)).
- Interfaces: `std/ui/` has controls for pages, with keys, names for screen readers and tests without a browser (`std/ui/stage.vow`), and
  `std/ui/picture.vow` draws one as a picture ([`docs/UI.md`](docs/UI.md)).
- Compression and archives: streams for `gzip`, `std/zstd.vow`, `std/lz4.vow`, `std/snappy.vow`, `std/brotli.vow` (unpacks only),
  `std/xz.vow` (unpacks only), `std/tar.vow`, `std/zip.vow`, `std/checksum.vow`, `std/blake3.vow`. The words of brotli are under the MIT
  licence (`std/LICENSE-brotli`), which goes with programs that import the module.
- Pictures: `std/image.vow`, `std/png.vow`, `std/jpeg.vow`, `std/gif.vow` (reads only).
- Time and text: time zones (`std/zone.vow`), formats of dates (`std/dates.vow`), `std/cron.vow`, `std/rrule.vow`, `std/unicode.vow`,
  `std/yaml.vow`, `std/msgpack.vow`, `std/cbor.vow`, `std/protobuf.vow`, `std/xml.vow`, `std/jwt.vow`, `std/jsonrpc.vow`, `std/grammar.vow`.
  `std/semver.vow` reads ranges, `std/decimal.vow` exponents.
- Numbers and data: `std/rational.vow`, `std/matrix.vow`, `std/stats.vow`, `std/fft.vow`, `std/graph.vow`, `std/lru.vow`, `std/trie.vow`,
  `std/bloom.vow`, `std/fuzzy.vow`, `std/sums.vow` (floats added in one order on every target), and `std/soa.vow`, where `derive (soa)` makes
  a container with one array for each field.
- `std/laws/` proves more about maps, sorting, big integers and vector instructions. The library rests on 38 axioms where 0.1.0 had 69, and
  13 of the 38 are about vector instructions ([`docs/TRUST.md`](docs/TRUST.md)).
- Fixed: `net.parse_v4` took `-0` for a number, so `1.2.3.-0` was an address, and so did what reads an address with it, such as
  `net.parse_v6`.
- `regex` has classes in classes, `\b{start}` and `\b{end}`, `[[:alpha:]]`, `regex.each_after` and `regex.each_groups`. `sort.by_key` sorts
  by a number. `fs.current_dir`, `fs.read_link`, `fs.real_path`, `fs.set_mode`, `fs.set_owner`, `fs.resize`, `fs.lock` and `fs.find_lock`.
- `io.read`, `io.write`, `io.write_all`, `net.connect`, `net.send_to`, `fs.open_with`, `fs.sync`, `time.sleep_until` and `random.fill` try an
  operation that a signal interrupted a million times in a row, and then give the error `io.interrupted()`. They tried without an end.
- `fake.survives` (`std/fake.vow`) tests that a save survives a disk that fails at each of its operations in turn.
- Faster: base64, hexadecimal digits, UTF-8, CSV, regular expressions, numbers in texts and in JSON, and sorting.

### Around it

- **Seventeen command line tools written in Vow** in `apps/`: `vawk`, `vbat`, `vdiff`, `vdu`,
  `vfd`, `vgrep`, `vhash`, `vjq`, `vloc`, `vmd`, `vproto`, `vps`, `vreplace`, `vsed`, `vsort`, `vtoml`, `vwc`. A release has an archive with all of them, and
  `install.sh --tools` installs them, on Windows
  `install.ps1` with `$env:VOW_TOOLS = 1` ([`apps/README.md`](apps/README.md)). Most print what the program that they are like prints. `vps`
  shows the processes of a Linux machine, and `vproto` writes Vow for the messages of `.proto` files.
- On 30 MB of records jq takes 4.3 to 33 times as long as `vjq` ([measured](apps/vjq/README.md)).
- Documents: [`docs/COOKBOOK.md`](docs/COOKBOOK.md) with tasks as complete programs that the tests run, [`docs/TRUST.md`](docs/TRUST.md) on what has to be
  right for a proof to mean something, and shorter documents than in 0.1.0.
- The site has a new start page, a search, programs that can be changed and run in their place, and a playground with more examples.
- `agents.txt` on the site leads an agent from nothing to a program that runs. `bench/agents` measures the texts for agents.
- Release archives for Macs with an Intel processor and for Windows on x86-64 (`vow-x86_64-pc-windows-msvc.tar.gz`), which
  `irm https://raw.githubusercontent.com/xnetcat/vow/main/install.ps1 | iex` installs.

## 0.1.0 (25 December 2026)

The first published version.

### The language and its checkers

- A small dependent type theory: preconditions are ghost arguments, invariants are ghost fields
  and ghost loop variables, specifications are result types. `fn` is total, `proc` may loop.
- Linear ownership checked at compile time, so there is no garbage collector.
- A kernel and a second checker, written separately, that both check every declaration.
- `auto`, an arithmetic solver that proves bounds and shows values when it cannot.
- Data types, pattern matching, generics over copied and linear values, functions passed as
  arguments, functions that are stored and returned (`std/fun.vow`), `f64`.
- `derive (free, clone, eq, cmp, hash, show, json)` after a type writes these functions for it as ordinary declarations,
  which both checkers check, and `vow expand` prints them. `gen` makes random values of a type for tests.
- `rec { proc .. proc .. }`: procs that call each other. Data types may contain themselves through lists, options and other types
  that only contain their parameter, so `Expr` can contain a `List(Stmt(Expr))`.
- A syntax with infix operators, `&&`, `||`, patterns, `let .. else`, and facts that calls may
  leave out. A `ref` argument of a type that may be copied is any expression: `ordmap.get(i64, V, le, m, 5, other)`.
  Characters by number in literals: `"\u{fffd}"`. Patterns may leave out any proofs at the end.
- Short forms, each the same core term as the long one: conditions as types (`ghost ok: 0 <= i`) and after `where`, types and sizes
  that a call leaves out because its other arguments say them (`vec.push(v, x)`), `a[i]`, texts with values (`$"seat {i}: {name}"`),
  `print` and `print_line`, lambdas without parameter types, procs without a result, `proc main() { .. }`, `0xff`. `vow expand` prints a file in
  full, `vow fmt --light` writes it short, and messages show `i < n` instead of `Eq(Bool, i < n, true)`.
- In the arms of `match x`, `auto` knows what `x` is, so facts about `x` are facts about its fields. It knows the length of a
  string literal, and finds laws about a function of a call by their names, such as `Str.len_push` and `vec.len_push`.
- What a proc asks of the world in its signature: `proc save(..) -> io.Done needs fs.Files`, given by `main` for real or by a test with
  `provide`. The library has services for files, clocks, random numbers, the environment, the log and HTTP, and a fake of each
  (`std/fake.vow`). They are parameters after parsing: no checker has a rule about them, and they cost nothing at run time.
  An operation may have a condition, `read(at: i64) -> i64 where 0 <= at`.
- `let s = fs.read(path)?;` passes a failure on, after freeing everything owned that is alive. The compiler writes that `match` out before
  the checkers see it, and `vow expand` shows it.
- A lambda may borrow linear variables when it is an argument of a call or the value of a `let`.

### The compiler and the tools

- Executables for Linux (x86-64 and ARM64, static) and macOS (ARM64), WebAssembly modules and
  browser pages, from every system, with no external toolchain and no runtime library. `--loader` writes `vow.js` beside a
  WebAssembly module, which runs it in Node, Bun, Deno or a page; a module of `export`s alone needs no `main`.
- Recursion under a constructor, `cons(x, f(rest))`, is a loop on every target, with or without the optimiser.
- An optimiser for all targets, tested against a reference interpreter, with loops turned into
  vector instructions (SSE2 and AVX2, NEON, `simd128`) and straight-line code computed two numbers at a time.
- Vectors that a program names: `std/simd.vow` (16 bytes) and `std/simd32.vow` (32), whose loads and stores are proved to be inside their
  arrays. On x86-64 one program has the code for processors with and without AVX2. The results are the same on every target.
- `vow check`, `build`, `run`, `test`, `fmt`, `expand`, and packages from paths or git commits, locked by
  SHA-256. Checked declarations are cached.
- Tests with parameters: `vow test` makes values for them, and shows the smallest for which the test fails, crashes or never
  ends, with a line to run them again (`std/gen.vow`, [how small](docs/internals/properties.md)).
- `vow test` does not run a test again that can only pass again, because nothing it reaches has changed. `--rerun` runs all.
- `vow test --schedules N` runs a test with threads in up to `N` orders of them, in all if there are no more, with made up time. It finds results that are wrong in
  some orders, and deadlocks exactly, and tells the simplest order that fails step by step, with a line to run it again.
- `vow effects` says what a program and each of its dependencies reach of the system: files, network, clock and so on. With `allow` in
  `vow.pkg`, a program or a dependency that reaches more is refused.
- `vow lsp`, a language server, with an extension for VS Code and setups for other editors, and
  `vow query`, which gives the same facts to agents: types, goals, what is in scope. A rename changes nothing but names:
  what is found by its name, such as `T.free` by `?`, goes along, or the rename is refused with the reason.
- `vow fmt` writes the same text again for what it wrote, wherever there are comments.
- `vow guide`: the guide for agents out of the compiler, whole or in parts, and for the usual codes of errors a program that has it
  with its repair; diagnostics end with the command. `vow help CMD` has the options of one command and an example. `vow new`
  writes an `AGENTS.md`. A skill in `skills/vow`.
- The site at https://xnetcat.github.io/vow/, whose pages a Vow program makes from the documents (`site/build.vow`).
- Documents for people who are new: installing, a first program, a tour in ten steps, how to prove things, tests, and tables for those
  who know Python, TypeScript, Rust, Go or C (`docs/INSTALL.md` to `docs/FROM.md`).
- The compiler and both checkers as a WebAssembly module, for a page that checks and runs programs without a server
  ([`site/play`](site/play/README.md)).

### The standard library

- Strings, arrays, narrow arrays, vectors, lists, hash maps with a secret per process, sorting.
- Queues, heaps, sets and ordered maps; big whole numbers, decimal numbers, calendar dates.
- `std/search.vow`: words and bytes in a text, 32 places at once. `std/regex.vow` looks with it for the words that every match must have,
  which makes such expressions 20 to 60 times as fast, and `std/json.vow` goes over strings and white space with vectors.
- Regular expressions in linear time, URLs, base64, CSV, gzip, UUIDs, versions, paths, logs, command lines with `--help`.
- Markdown as on GitHub, to a tree, to HTML that is safe for texts from others, and to plain text (`std/md.vow`).
- The shortest list of changes between two sequences or texts, with a proof that it leads from the one to the other, and patches in
  the unified format, made and applied (`std/diff.vow`).
- TOML 1.0: reading with the line and column of what is wrong, and writing (`std/toml.vow`).
- Files, arguments, time, random numbers, TCP and UDP, TLS 1.3, an HTTP/1.1 server and client with HTTPS, JSON,
  HTML.
- `par let`, `spawn` and channels, without data races, on every native target and in WebAssembly, where threads are
  workers of the browser, Node, Bun or Deno. `std/shared.vow`: a value that several threads use in turn, and
  `http.serve_with`, a server whose threads each have a state.
- `std/task.vow`: tokens with deadlines that end every wait (channels, cells, sleeping, sockets), and groups that return when all their calls have:
  all results, the first error, the first success, the first of all, a queue of jobs. `http.serve_until` finishes what it has begun and ends, such as at Ctrl-C.
- `std/model.vow`, a model checker: it goes through every state of a protocol and prints a shortest way to one that is wrong or
  has no next one.
- A page in the browser and its server from one program.
- `examples/tools`: `vgrep`, which prints what ripgrep prints, and `vjq`, which prints what jq prints, with measurements against both
  (`bench/tools`).

### Around it

- Licence: Apache-2.0 with the LLVM exception, so that built programs can be distributed without
  the notices of the compiler.
- Release archives for Linux and macOS on x86-64 and ARM64, with an install script, CI, and
  highlighting for VS Code.
