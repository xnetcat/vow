# Calling C, and being called

This document is about both directions. For a library that C, Rust, Python or Swift can use, see [Calling Vow from C](#calling-vow-from-c).

A program can call functions of a shared library: one of the system, a framework of macOS or one of your own. The compiler writes the
calls and the tables for the loader itself. It needs no C compiler, no linker and no headers.

`vow.pkg`:

```text
package count
version 0.1.0
ffi
link z macos "/usr/lib/libz.dylib" linux "libz.so.1"
```

`count.vow` beside it:

```text
extern "C" proc count.crc(start: c.ulong, ref data: Str, size: c.uint) -> c.ulong
  where size <= Str.len(data) = "z" "crc32";

proc main() {
  let s = "hello";
  print_line(count.crc(0, s, 5));
  Str.drop(s);
}
```

```text
$ vow run count.vow
907060870
```

`examples/sqlite` uses the SQLite of the system, and `examples/cocoa` opens a window on macOS.

| | macOS | Linux | WebAssembly |
|---|---|---|---|
| Functions of C | yes | with the C library of GNU | `E3900` |
| Messages of Objective-C | yes | refused | `E3900` |
| Together with `spawn`, `par let` and channels | yes | refused | |

## What is assumed

Nothing checks that a function does what its declaration says. If the declaration is wrong (another number of parameters, a buffer
that C keeps, a handle that is freed elsewhere), the program can read or write anywhere, like one in C.
Everything around the calls is checked as usual: a proof never depends on what C gives, because a declaration
cannot contain a promise by C (`E4043`), and the caller proves what the `where` demands. A number that C gives has only the range of its type.
A type with a condition, such as `type Month = i64 where 1 <= self && self <= 12`, is refused in a declaration (`E4042`); `Month.check(n)` tests the number.
Such a number never becomes the length of a buffer: in `size: c.inout(c.size), b: c.inout(Bytes(size))` the buffer that comes back has the size that the caller passed.

`vow check` lists each function that the program or one of its packages declares:

```text
$ vow check count.vow
ok: 204 declarations, 202 reused from cache, 2 re-checked by the second checker; axioms used: none
assumed of C by package count: 1 function
  count.crc is "z" uint64_t crc32(uint64_t, const void * /* lent */, uint32_t)
```

It is the prototype to compare with the one in the header of C. Behind each pointer is what the declaration says of it:

- `lent`: the caller keeps it, and C must not free it or keep it. `lent, and changed`: C may write there during the call.
- `taken`: it belongs to the function that is called from then on. `given`: it belongs to the caller. `may be null` can stand after both.
- `copied`: a text that stays with C, of which the program makes a copy. `untracked`: a `c.address`, for which only the declaration answers.

- Only a file of a package with the line `ffi` in its `vow.pkg` can declare a function (`E4040`). A type for C alone (`extern "C" type`)
  assumes nothing, so it needs no `ffi`.
- A package that uses such a package, directly or through others, says `ffi` at the end of the `dep` line (`E4041`): `dep count path "../count" ffi`.
- `vow check --json` has them under `"foreign"`.

## Declarations

```text
extern "C" type NAME;                                     a pointer to something that only C knows
extern "C" type NAME { CTOR(FIELD: CTYPE, ..) }           a struct
extern "C" proc NAME(PARAMS) -> RESULT where .. = "LIBRARY" "FUNCTION";
```

`where` and `ghost` parameters say what the caller has to prove. C gets none of it. `FUNCTION` has letters, digits, `_` and `$` (`E4044`).

Every parameter and field has a name of its own, which is not that of a type for C, such as `i64` or an `extern "C" type` (`E4042`). So a type
means the same everywhere in a declaration.

### Numbers

| Type | In C | In Vow |
|---|---|---|
| `c.schar`, `c.short`, `c.int`, `c.long` | `signed char`, `short`, `int`, `long` | `i64` |
| `c.uchar`, `c.ushort`, `c.uint`, `c.ulong` | the same without a sign | `i64` |
| `i64` | `int64_t` | `i64` |
| `c.size` | `size_t` | `i64` |
| `c.bool`, `Bool` | `bool` | `Bool` |
| `c.float`, `c.double`, `f64` | `float`, `double`, `double` | `f64`; an [`f32`](FLOATS.md#f32) goes in as `f32.to_f64(x)` and comes out as `f32.of(..)`, both exact |
| `c.address` | `void *` | `i64` |

An argument has to fit. `count.crc(0, s, 4294967296)` is refused, since `c.uint` ends before. For a `c.size` the caller proves
that it is not negative. A `c.ulong` of 2^63 or more is a negative number in Vow, and a `c.size` in a struct
that C gives and that is so large ends the program.

### Pointers to one value

| Parameter | C gets | The caller |
|---|---|---|
| `p: c.in(T)` | a pointer to a copy | passes a number or a struct |
| `p: c.out(T)` | a pointer to room for one | passes nothing, and gets the value back |
| `p: c.inout(T)` | a pointer to a copy that it may change | passes one, and gets it back |

When more than one thing comes back, the result is a record `NAME.Result` with the constructor `got`: first `result`, if the function has one,
then the parameters by name.

```text
extern "C" proc t.divide(a: c.int, b: c.int, q: c.out(c.int), r: c.out(c.int)) where b != 0 = "t" "divide";

let got(q, r) = t.divide(17, 5);
```

A type knows the parameters in front of it, and in the result it still means what the caller passed: with `s: c.inout(t.S), b: c.inout(Bytes(s.n))`
the length of the buffer that comes back is the old `s.n`. A `const` can be a size or stand in a `where`.

### Buffers and texts

- `ref s: c.string` is a `Str` that C gets as `const char *`. A zero byte in it ends the program with a message, because C would see a shorter text.
- A result `c.string` is copied to a new `Str`, which the program owns. C keeps its own. Declare a text that has to be freed as an `extern "C" type`.
- `ref a: Str`, `Bytes(n)`, `Array(i64, n)`, `I32s(n)`, `I16s(n)` or `F32s(n)` gives a pointer to the contents. C must not write there or keep the pointer.
- `a: c.inout(Bytes(n))`, and the same for the other buffers, takes the buffer and gives it back. C may write to it during the call. The elements of an `Array` are `i64` or `f64` there, since C may write any bits.

C gets no length on its own. Pass it, and let the `where` tie it to the buffer: `where size <= n`.

### Handles

A type without contents stands for a pointer that C hands out. Values of it are linear. The function that frees one takes it,
the others borrow it with `ref`:

```text
extern "C" type notes.Db;
extern "C" proc notes.open(ref path: c.string, db: c.out(option.Owned(notes.Db))) -> c.int = "sqlite3" "sqlite3_open";
extern "C" proc notes.close(db: notes.Db) -> c.int = "sqlite3" "sqlite3_close_v2";
```

Using one after it was freed, freeing it twice or forgetting it does not compile (`E2501`, `E2502`, `E2503`).

A pointer that may be null has the type `option.Owned(T)`, also for `c.string`. Where the declaration has no `option.Owned` and C
gives null, the program ends with status 133 and a message.

Lifetimes between two handles are not in the types. If a query must be freed before its database, wrap both in one type of your own.

### Constants, and `...`

`p: c.is(5)` always passes 5, which has to be a literal, and `p: c.null` a null pointer; the caller does not see them. `rest: c.rest` stands where the `...` of
a variadic function begins, and the parameters behind it are the arguments for this declaration. A function can be declared several times.

```text
extern "C" proc t.print(ref format: c.string, rest: c.rest, n: c.int, x: c.double) -> c.int = "c" "printf";
```

A `float` is always passed as a `double` there: write `c.double`.

### Calls back

A parameter of a proc type is a function pointer. C can call it as often as it likes, also after the call has returned.

```text
extern "C" proc t.each(
  ghost T: Own, n: c.int, ref data: c.data(T), step: proc(ref data: c.data(T), n: c.int) -> Unit,
) = "t" "each";
```

- C gets the address of the code alone, so the proc must be a declared one or a lambda without variables from outside (`E4045`). `c.data(T)` is the
  usual way to give it something: a value that C passes on as `void *`. That C passes on this value and no other is a promise of the declaration.
- C can give back a `c.data(T)` only in a call that got one of the same type, and as an owner only if the function took it (`E4043`). For a pointer that
  comes from C use an `extern "C" type` or `c.address`: nothing tests what is behind it.
- A function pointer without parameters, `void (*)(void)`, is `proc(none: c.int) -> Unit`: the proc gets a number that means nothing.
- The numbers are not proved to be in range: test them with `if`.
- C may call it on a thread that the program started, `main` included. On any other thread the program ends with status 133 and a message.
- A null pointer for a `c.in(T)` ends the program with status 133 and a message.
- An exception of C++ or Objective-C, a `longjmp`, `pthread_exit` or the cancellation of a thread must not pass through a proc. An exception that gets
  there ends the program.

## Libraries

The first string of a declaration names a library, as `-l` does for a linker. Which file that is stands in `vow.pkg`:

```text
link NAME macos "PATH" linux "SONAME"
```

Without a line for it:

- on macOS `"c"` and `"m"` are the C library, a name with a capital letter is a framework of the system (`"AppKit"`), and any other name is `/usr/lib/libNAME.dylib`;
- on Linux `"c"` and `"m"` are the C library, and any other name is `E4046`, because the file name has a version in it that you have to choose.

All functions are looked up before the program starts. If a library or a function is missing, the loader says which, and
nothing of the program runs. A program that calls no C is linked as before: on Linux it is static.

An executable for Linux that calls C needs the C library of GNU (Debian, Ubuntu, Fedora, Arch). On a system with another one (Alpine) it does not start.

What the program has printed is held back in a buffer of its own, so its order with what C prints is not fixed. Both are written at the end.

## Objective-C

`"-[Class message:]"` as the name of a function sends a message to the first parameter, and `"+[Class message:]"` to the class:

```text
extern "C" proc app.text(ref s: c.string) -> c.address = "Foundation" "+[NSString stringWithUTF8String:]";
extern "C" proc app.length(text: c.address) -> c.ulong = "Foundation" "-[NSString length]";
```

The class of `-[..]` is only for the reader; the object decides which method runs. There is one parameter for each `:`.

**Who owns an object.** A message whose name starts with `alloc`, `new`, `copy` or `init` gives an object that the program has to release. Give it
an `extern "C" type`, whose freeing function is `objc_release`. Every other message gives one that somebody else keeps: `c.address`, valid until the pool is emptied. To keep it,
pass it to `objc_retain`, declared as `(object: c.address) -> app.Object`.

**Pools.** Make one with `objc_autoreleasePoolPush` at the start of `main`, and empty it with `objc_autoreleasePoolPop` at the end. Inside of
`-[NSApplication run]` AppKit has its own for every event.

**Actions and delegates.** Make a class while the program runs: `objc_allocateClassPair`, `class_addMethod` with a proc
for each method, `objc_registerClassPair`. The proc has the object and the selector as its first parameters, both `c.address`.
`examples/cocoa/objc.vow` has these declarations, and `main.vow` beside it is a window with a button that works. State belongs in an object that the
method can reach: the view that sent the message, or an associated object (`objc_setAssociatedObject`).

Only the first thread, the one of `main`, may use AppKit.

## Floating point

A proof takes `x *. y` for one value, each time. So Vow always computes with floats as a process does at its start: rounded to the nearest, with the
numbers near 0, and without traps. C, or a library that was built with `-ffast-math`, can tell the processor to do it in another way
(`fesetround`, `feenableexcept`, flush-to-zero).

- That is undone before Vow goes on, in programs and in libraries: at the start, after each call of C, and where C calls a proc or a function of a library. So a
  mode that C sets does not last: a later call of C does not see it either. Set it and use it in one function of C.
- C that Vow calls always sees the usual mode, in a library too, whatever the host has.
- When a proc or a function of a library returns to C, C has the mode again that it had before.

## Calling Vow from C

`vow build --emit` makes a library of the `export`s of a program, and a header beside it. The program needs no `main`.
No C compiler or linker takes part.

```sh
vow build series.vow --emit shared     # libseries.so, on macOS libseries.dylib
vow build series.vow --emit lib        # libseries.a, a static library
vow build series.vow --emit obj        # series.o, an object file
cc main.c libseries.a -o main
```

`--target` can be `linux-x86_64`, `linux-arm64` or `macos-arm64`, on any machine. `examples/library` has a library and programs in C, Rust, Python and Swift that
use it.

### What a function looks like

`export fn series.mean(ref s: series.Series) -> f64 where 0 < s.count` becomes

```text
/* `series.mean`
   s stays valid
   ends the process unless 0 < s.count */
double series_mean(series_Series *s);
```

A `const` in the `where` has its value there. The tables and texts of a library are in its file, and each library has its own.

| Vow | C |
|---|---|
| `i64`, `f64`, `Bool`, result `Unit` | `int64_t`, `double`, `bool`, `void` |
| parameter `Str` or `ref Str` | `const char *s, size_t s_size`; the function copies the bytes |
| result `Str` | `char *`, which the caller gives to `free()`. A last parameter `size_t *size` gets the number of bytes, unless it is null. A zero follows the text |
| at most one parameter, and the result, of a linear type | a pointer to a struct without contents |

- Every name in C starts with that of the library, which is that of the file: in `series.vow` both `series.mean` and `mean` become `series_mean`, and
  `stats.mean` becomes `series_stats_mean`. So a function does not take the place of one that the host or its C library calls.
  `E4051` are two functions with the same name in C, and a name that belongs to the C library, to a header or to a function that the library calls itself
  (`pthread.vow` with `mutex_lock`).
- Two libraries in one process need different names. If both come from a `util.vow`, rename one of the source files, for example to `shop_util.vow`: the names in C change
  with it. `-o` changes only the name of the file that is written. Otherwise the linker reports the same function twice, or, with shared libraries, one of the two is
  called in place of the other.
- A program without an `export` is `E4050`.
- A parameter whose name is a word or a macro in C or C++ has another one in the header (`linux_` for `linux`), and the comment says so.
- No function gives C a part of what it was lent: an `export` with the result `-> ref T` is `E2550`, because C would not know how long it may use
  it. Give a copy (`Str.clone`). The same holds for a proc that C calls (`E2050`) and for the result of an `extern "C" proc` (`E2550`).
- A function with `T` takes the value: the pointer is not valid any more. One with `ref T` leaves it.

### What the caller has to make sure of

C proves nothing, so the header says what is expected, in one of two forms:

- `ends the process unless ..`: the function tests the `where` first. If it is false, the process ends with status 133 and a message. The same happens
  for a null pointer in place of a value or of a text that is not empty.
  For each such function there is a second one, `NAME_unchecked`, without the test.
  A number with a condition in its type (`m: Month`) is refused (`E3015`): take an `i64` with the condition in the `where`.
- `YOU PROMISE, and nothing can test: ..`: what is said about all numbers, for example, has no test. If it is false, everything that was proved with it is, too.

Nothing can test that a pointer came from the library, that it was not used after a function took it, or that a text has as many bytes as the caller says.
Rust, Python and Swift need the same care, so wrap the functions in a type of that language that frees its value once.

### Threads, stacks and failures

- Every thread may call a library, and one at a time runs in it: the others wait. So a function that calls C must not wait for another thread that calls the library.
- Two libraries of Vow in one process have a lock each. If a function of the first calls the second one through C, and on another thread a function of the second calls the first,
  each thread can have the lock that the other one waits for, and both wait forever. Vow does not notice it. Let only one of the two call the other, or keep a lock of the host around every call from outside.
- C that a function calls may call the library again.
- `spawn`, channels and locks are `E3900` in a library. `par let` runs its parts one after the other.
- A `fork` while another thread is in the library leaves the lock closed in the new process, where a call then waits forever: call `exec` there, or fork before
  there are threads.
- The library uses the stack of the thread that calls it. A recursion that is too deep hits the guard page of that stack, and the process ends.
  `vow check --stack series.vow` says how many bytes each function needs at most, so a host can give its threads enough. A function that calls C has no such number.
- When memory runs out or a sum does not fit into an `i64` (status 134), or a condition is false, the whole process ends. So it does when a library that was built with `--cpu avx2` is called on a processor
  without AVX2 (status 134). It ends at once, because other threads may wait for the library: handlers of `atexit` and destructors do not run, and what
  the host holds back in its `stdio` is lost. What the library printed is written.
- An exception, a `longjmp`, `pthread_exit` or the cancellation of a thread must not pass through a function of the library, and a signal handler must not call one.
- What `print` writes is out when the function returns.
- A library changes no signal handlers. Its memory is one for all threads. A value may be freed on another thread than the one
  that made it, and what large blocks took goes back to the system some time after they are freed. The addresses stay taken until the process ends, also after `dlclose`.
- `env.args` and `env.var` give what the process has that uses the library.
- On Linux the process needs the C library of GNU.
- A process can have any number of libraries made by Vow, and they can call each other through C. Each has a memory of its own.
- The memory is where the system finds room. On x86-64 a library reaches it through the segment register `gs`. Each function sets it, and gives back
  what was there when it returns. C that a library calls sees the value of the library.

## How a call is made

The compiler makes a small function, a *stub*, for each declared one that is reached. It moves the arguments from the registers of Vow's
own convention to those of C (AAPCS64, Apple's variant of it, or System V for x86-64), aligns the stack, calls through a pointer that the loader has filled in, and turns the result back.
When all arguments are numbers in registers, a call costs a few moves more than one in C, and the look at the register with the mode for floats
(`mxcsr`, `fpcr`): about half a nanosecond on ARM64, and up to four on x86-64.
`crates/backend/src/cabi.rs` says which part of a value goes where, `a64c.rs` and `x86c.rs` write the code, and `macho.rs` and `elfdyn.rs` the tables of the loader.
`crates/cli/tests/ffi/lib.c` is a library that the C compiler of the system builds in the tests, with a function for each of these cases.

For a library, `library.rs` says what happens before and after each of its functions, and `object.rs` writes object files and archives.
On x86-64 the code of a function reaches the memory through `gs`. `segment` in `x86opt.rs` ends the compiler with an error if an access does not say that it is one
to the memory, in every program. The tests that make up programs also build some of them as a library, load it, and compare what it prints with the interpreter
(`crates/backend/tests/common/library.rs`).
