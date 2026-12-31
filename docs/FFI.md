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

| | macOS | Linux | Windows | WebAssembly |
|---|---|---|---|---|
| Functions of C | yes | with the C library of GNU | yes | `E3900` |
| Messages of Objective-C | yes | refused | refused | `E3900` |
| Together with `spawn`, `par let` and channels | yes | refused | yes | |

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
  count.crc is "z" unsigned long crc32(unsigned long, const void * /* lent */, uint32_t)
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

`long` has 64 bits on Linux and macOS and 32 on Windows. `c.long` and `c.ulong` are numbers of 64 bits in Vow on every system, so the same program checks and builds for all of them.
On Windows a number that does not fit ends the program where it goes to C, with status 133 and `a number does not fit into a `long` of C, which has 32 bits on Windows`. No proof says that it
fits: ask with `if` where it matters, or use `i64` for a `long long` or an `int64_t`. An `extern "C" type` with a `c.long` in it has the layout of the system.
Only an array that a library reads in place cannot have one there: an `export` with an `Array(T, n)` of such a `T` is refused for Windows (`E3015`).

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

`p: c.is(5)` always passes 5, which has to be a literal (C takes as many of its bits as its parameter has: `c.is(5000000000)` for a `long` is cut on Windows, and for an `int` everywhere), and `p: c.null` a null pointer; the caller does not see them. `rest: c.rest` stands where the `...` of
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
  there ends the program. On Windows it does so with status 133 and a message.

## Libraries

The first string of a declaration names a library, as `-l` does for a linker. Which file that is stands in `vow.pkg`:

```text
link NAME macos "PATH" linux "SONAME" windows "FILE"
```

Without a line for it:

- on macOS `"c"` and `"m"` are the C library, a name with a capital letter is a framework of the system (`"AppKit"`), and any other name is `/usr/lib/libNAME.dylib`;
- on Linux `"c"` and `"m"` are the C library, and any other name is `E4046`, because the file name has a version in it that you have to choose;
- on Windows `"c"` and `"m"` are `ucrtbase.dll`, the C library of Windows 10 and later, and any other name is `NAME.dll`.

On Windows a `FILE` without a directory is looked for beside the program, then in the directory of the system, then in those of `PATH`, and never in the current directory. One with a directory
(`"C:/sdk/bin/foo.dll"`, with `/`) is that file, and `"lib/foo.dll"` is beside the program. What is empty or relative in `PATH` is left out. If a library or a function is missing, the program ends before `main` with status 127 and says which:
`the library foo.dll is not there, or one that it needs`.

All functions are looked up before the program starts. If a library or a function is missing, the loader says which, and
nothing of the program runs. A program that calls no C is linked as before: on Linux it is static.

A program for FreeBSD cannot call C yet (`E3900`).

An executable for Linux that calls C needs the C library of GNU (Debian, Ubuntu, Fedora, Arch). On a system with another one (Alpine) it does not start.

What the program has printed is held back in a buffer of its own, so its order with what C prints is not fixed. Both are written at the end. When C ends the process itself with
`exit`, what Vow holds back is lost.

On Windows a program whose threads call C is possible, too; on Linux `spawn` in a program that calls C is `E3900`. What C prints there has the ends of lines of Windows, and what Vow prints does not.
The functions of the C library with a format (`printf`, `snprintf`, `sscanf`) are no functions of `ucrtbase.dll`, only of the headers: Vow has those itself, for the names of C99.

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

For Windows the files have the names of Windows:

```bat
vow build series.vow --emit shared --target windows-x86_64
rem series.dll, and series.dll.lib for the linker
cl /MD main.c series.dll.lib
vow build series.vow --emit lib --target windows-x86_64
rem series.lib, a static library, with a name of its own beside the other one
cl /MD main.c series.lib
```

`cl /MD` and `clang -fms-runtime-lib=dll` use the C library that a DLL of Vow takes its memory from. With another one (`/MT`, or `/MDd` for tests) `free` belongs to another library than the `malloc` of a
result: link `series.lib` or `series.obj` there, which take both from the program.

`--target` can be `linux-x86_64`, `linux-arm64`, `macos-arm64`, `windows-x86_64` or `windows-arm64`, on any machine. `examples/library` has a library and programs in C, Rust, Python and Swift that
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
| `m: Month`, a number with a condition | `int64_t m`; the function tests the condition |
| parameter `Str` or `ref Str` | `const char *s, size_t s_size`; the function copies the bytes |
| result `Str` | `char *`, which the caller gives to `free()`. A last parameter `size_t *size` gets the number of bytes, unless it is null. A zero follows the text |
| `p: geo.Point`, a type with one constructor and without `Own` | `geo_Point p`, a `struct` with the same fields ([Structs](#structs)) |
| `ref p: ptr.To(geo.Point)` | `const geo_Point *p` |
| `p: ptr.To(geo.Point)`, given back in the result | `geo_Point *p`, which the function changes |
| `ref a: Array(T, n)`, where `n` is another parameter | `const T *a`, without a copy ([Arrays](#arrays)) |
| `a: Array(T, n)`, given back in the result | `T *a`, which the function changes |
| any other linear type | a pointer to a struct without contents ([Values that C holds](#values-that-c-holds)) |
| `f: proc(x: f64) -> f64` | `double (*f)(void *data, double x), void *f_data` ([Functions of C](#functions-of-c)) |

- Every name in C starts with that of the library, which is that of the file: in `series.vow` both `series.mean` and `mean` become `series_mean`, and
  `stats.mean` becomes `series_stats_mean`. So a function does not take the place of one that the host or its C library calls.
  `E4051` are two functions with the same name in C, and a name that belongs to the C library, to a header or to a function that the library calls itself
  (`pthread.vow` with `mutex_lock`).
- Two libraries in one process need different names. If both come from a `util.vow`, rename one of the source files, for example to `shop_util.vow`: the names in C change
  with it. `-o` changes only the name of the file that is written. Otherwise the linker reports the same function twice, or, with shared libraries, one of the two is
  called in place of the other.
- A program without an `export` is `E4050`.
- A parameter or a field whose name is a word of C or C++ or may be a macro there has another one in the header (`linux_` for `linux`, `errno_`, `small_`, and any name with a capital, `N_` or `LoadImage_`),
  and the comment says so. A field with the name of a type in the header has one, too.
- No function gives C a part of what it was lent: an `export` with the result `-> ref T` is `E2550`, because C would not know how long it may use
  it. Give a copy (`Str.clone`). The same holds for a proc that C calls (`E2050`) and for the result of an `extern "C" proc` (`E2550`).

`curve.vow` has a struct, arrays, a value that C holds and a function of C:

```vow
import "std/vec.vow";

type curve.Point { point(x: f64, y: f64) }

/// How long the way through the points is.
export proc curve.length(n: i64, ref points: Array(curve.Point, n)) -> f64 {
  loop (i: i64 = 1, sum: f64 = 0.0) -> f64 where 1 <= i {
    if i < n {
      let a = points[i - 1];
      let b = points[i];
      let dx = b.x -. a.x;
      let dy = b.y -. a.y;
      continue(i + 1, sum +. f64.sqrt(dx *. dx +. dy *. dy))
    } else { break(sum) }
  }
}

/// Moves every point.
export proc curve.move(n: i64, points: Array(curve.Point, n), by: curve.Point) -> Array(curve.Point, n) {
  loop (i: i64 = 0, points: Array(curve.Point, n) = points) -> Array(curve.Point, n) where 0 <= i {
    if i < n {
      let p = points[i];
      continue(i + 1, Array.set(points, i, curve.Point.point(p.x +. by.x, p.y +. by.y)))
    } else { break(points) }
  }
}

/// The points of a function from 0 to `n - 1`.
export proc curve.sample(n: i64, f: proc(x: f64) -> f64) -> vec.Vec(curve.Point) where n in 0..=1000 {
  loop (i: i64 = 0, all: vec.Vec(curve.Point) = vec.new(curve.Point)) -> vec.Vec(curve.Point) where 0 <= i {
    if i < n {
      let x = f64.from_i64(i);
      let y = f(x);
      continue(i + 1, vec.push(all, curve.Point.point(x, y)))
    } else { break(all) }
  }
}
```

`vow build curve.vow --emit obj` writes `curve.o` and `curve.h`. `main.c`, built with `cc main.c curve.o -o main`:

```c
#include "curve.h"
#include <stdio.h>

static double times(void *factor, double x) { return x * *(const double *)factor; }

int main(void) {
    curve_Point p[] = {{0, 0}, {3, 4}, {3, 5}};
    printf("%g\n", curve_length(3, p));
    curve_move(3, p, (curve_Point){10, 1});
    printf("%g %g\n", p[2].x, p[2].y);

    double factor = 2;
    curve_vec_Vec_curve_Point *line = curve_sample(5, times, &factor);
    const curve_Point *q = curve_vec_Vec_curve_Point_data(line);
    printf("%g %g\n", q[4].x, q[4].y);
    printf("%g\n", curve_length(5, q));
    curve_vec_Vec_curve_Point_free(line);
}
```

```text
6
13 6
4 8
8.94427
```

### Structs

A type with one constructor whose fields are numbers, `Bool`s or other such types is a `struct` in the header, by value as a parameter, as a result, in an array and
in a function of C. Its fields have the names and the order that they have in Vow. An `i64`, an `f64` and a `Bool` are `int64_t`, `double` and `bool`. A number with a condition
has the narrowest type that holds it: `u8` is `uint8_t`, `i32` is `int32_t`, `type Percent = i64 where self in 0..=100` is `uint8_t`, and an `f32` is a `float`. A `ghost` field is not there.
The header tests the size of each struct and the place of each field with `_Static_assert`, or `static_assert` in C++.

The function tests the conditions of the fields when it is called, and `ghost` fields that are an `Eq(Bool, .., true)`. A type with a proof that no program can test is refused.

A `ptr.To(T)` (`std/ptr.vow`) is a struct or a number behind a pointer of C. A null pointer ends the process.

The wide numbers of the library are structs with their words: a `u64` is `struct { int64_t bits; }`, so `(uint64_t)x.bits` in C, and an `i128` is `struct { int64_t high, low; }`, the high word first and `low`
without a sign. That is no `__int128`, which has the low word first: `(__int128)((unsigned __int128)x.high << 64 | (uint64_t)x.low)`.

A `bool` of C is 0 or 1. C makes no other one, and nothing tests memory that something else has filled.

### Results in parts

A linear type with several fields is one value, to which C has a pointer. With `ptr.Parts(..)` around it (`std/ptr.vow`) C gets its fields one by one. A field with the name and the
type of a parameter that the function took is that parameter, given back: C keeps its pointer. The first of the other fields is what the function returns in C, and each one after it goes
to a pointer at the end of the parameters, which must not be null. A field that is a new `ptr.To(T)`, and no parameter, always goes to such a pointer, also if it is the first: the function
returns the next one. If no field is left to return, or there is none, the function is `void`.

```text
type geo.Popped : Own { popped(path: geo.Path, point: geo.Point, left: i64) }
export fn geo.pop(path: geo.Path) -> ptr.Parts(geo.Popped) where 0 < vec.len(path.points)

geo_Point geo_pop(geo_Path *path, int64_t *left);
```

The function ends with `ptr.Parts.parts(geo.Popped.popped(..))`.

A result with an array or a `ptr.To` that the function took has parts without that word. C has this memory, so there is no other way.

### Arrays

The type of the array names its length, which can be computed: `ref a: Array(f64, rows * cols)`. Vow reads and writes the memory of C itself. The elements are numbers, `Bool`s or structs, and
`Bytes(n)`, `I32s(n)`, `I16s(n)` and `F32s(n)` are arrays of `uint8_t`, `int32_t`, `int16_t` and `float`.

- A null pointer is right for no elements. With another length, or if the length is negative or larger than any memory, the process ends.
- Elements with a condition in their type are all tested when the function is called, and so are those with a `c.size` in them, which must be below 2^63.
- C promises that there are as many elements as it says, and that nobody else writes to them before the function returns, or uses them if the function changes them. That is also true
  for a function of C that is called meanwhile: what it writes there is not tested.
- The process ends if two arrays of one call share memory and one of them is changed. The same holds for an array of a call that has not returned yet, because it called C. Two that are only read may be the same.
- A function that changes an array has to give it back: `-> Array(T, n)`, or a field of the result. If it gives back another one, the process ends. If it gives none back, it does not compile (`E3055`).
- A function keeps nothing of an array. It copies what it needs later, into a `vec.Vec` for example.
- A program that declares an `axiom` of its own can have no such array (`E3015`): each of its addresses is tested, and nothing knows where the memory of C ends. The same holds for a
  `ptr.To(T)` and for a part of a result that goes to a pointer.
- Vow puts the fields of a struct in an order that leaves few gaps, and C keeps them as they are. An array of a struct is refused (`E3055`) where the two differ: put the larger fields first, and leave no gap.

### Values that C holds

C has a pointer to a value of a linear type and cannot look inside. A function with `T` takes the value: the pointer is not valid any more, also if the result is of the same type, for
which C gets another pointer. One with `ref T` leaves it, and one that gives the value back as a [part of its result](#results-in-parts) changes it, so the pointer stays valid.
There can be several of them in one call.

The process ends with a message when C passes

- a pointer that a function has taken already, twice the same in one call where one of the two is taken or changed, a null pointer, one to a value of another type, or any other address;
- a value to a function that takes or changes it, while another function that has it has not returned yet, because it called C.

One mistake is not found: the pointer to a value that was taken, when the library has made a new value of the same type in the same place since then. It is that value.

A `vec.Vec(T)`, or an `Array` whose length is in its type, of numbers or structs, has three functions more: `.._data` gives a pointer to the elements without a copy, `.._size` their number, and
`.._free` frees it. The pointer is good until a function changes or takes the value. C must not write there: the elements are not tested again. Any other type needs an `export` that frees it.

### Functions of C

A parameter of the type `proc(..) -> R` is a function pointer, and behind it a `void *` that the function gets as its first argument. Vow calls it as it calls any other
`proc`. It takes numbers, structs and `ref Str`, and gives a number, a struct or nothing. What it gives is tested like an argument of an `export`.
A function without effects, `(x: f64) -> f64`, is refused, since one of C may give something else each time.

- It may call the library again.
- It has to return: `longjmp`, an exception, `pthread_exit` and the cancellation of the thread are not found, and leave the library locked and its values half changed.
- It must not wait for another thread that calls the library, since that one waits for the lock.
- `exit` in it ends the process without what the library has printed since C called it, which is written when the function returns.
- It is called on the thread that called the library, before that call returns. If the library puts it into a value that it gives to C, it can be called as long as that value is there, and the `void *` has to be good for as long.
- A text that it gets is there until it returns.

### What the caller has to make sure of

C proves nothing, so the header says what is expected, in one of two forms:

- `ends the process unless ..`: the function tests the `where` first. If it is false, the process ends with status 133 and a message. The same happens
  for a null pointer in place of a value or of a text that is not empty.
  For each such function there is a second one, `NAME_unchecked`, without the test.
  It leaves out the conditions of numbers and structs, too. Null pointers, lengths and values that C holds are always tested.
- `YOU PROMISE, and nothing can test: ..`: what is said about all numbers, for example, has no test. If it is false, everything that was proved with it is, too.

Nothing can test that a text or an array has as many bytes or elements as the caller says.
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
- A DLL that `--emit shared` made leaves no memory behind when a program loads it and lets go of it again and again: `FreeLibrary` gives all of it back. No thread may be in the library then.
  A library from `--emit obj` or `--emit lib` in a DLL of C keeps its memory and its addresses until the process ends, so load such a DLL once.
- A library for Windows names the DLLs that it calls without a directory, and Windows looks for them where the program looks for its own. A `link` with a directory is an error there.
- A full stack in a library for Windows ends the process with `0xC00000FD` and without a message. For this a thread that calls the library keeps 32 KiB of its stack free from then on. A thread that has less than
  30 KiB left when it calls for the first time, beside the structs that it passes, cannot, and the status can be `0xC0000005` then.
- On Windows a library that ends the process does so at once, with `TerminateProcess`: no `DllMain` runs. A full stack ends it as long as its thread is in the library, also in C that the library
  called, and nobody can catch it.
- On Windows a check that fails in a library ends the process with `0xC0000409`, as `abort` of C does, and no `__except` or handler of the process is asked.
- A process can have any number of libraries made by Vow, and they can call each other through C. Each has a memory of its own.
- The memory is where the system finds room. On x86-64 Linux a library reaches it through the segment register `gs`. Each function sets it, and gives back
  what was there when it returns. C that a library calls sees the value of the library.

## How a call is made

The compiler makes a small function, a *stub*, for each declared one that is reached. It moves the arguments from the registers of Vow's
own convention to those of C (AAPCS64, the variants of it by Apple and Microsoft, System V for x86-64, or that of Microsoft for x86-64), aligns the stack, calls through a pointer that the loader has filled in, and turns the result back.
When all arguments are numbers in registers, a call costs a few moves more than one in C, and the look at the register with the mode for floats
(`mxcsr`, `fpcr`): about half a nanosecond on ARM64, and up to four on x86-64.
`crates/backend/src/cabi.rs` says which part of a value goes where, `a64c.rs` and `x86c.rs` write the code, and `macho.rs`, `elfdyn.rs` and `x86win/pe.rs` the tables of the loader.
`crates/cli/tests/ffi/lib.c` is a library that the C compiler of the system builds in the tests, with a function for each of these cases.

For a library, `library.rs` says what happens before and after each of its functions, and `object.rs` writes object files and archives, those for Windows `x86win/coff.rs`.
`crates/lower/src/side.rs` says what an `export` is in C, and `cross.rs` writes the tests and the conversions around it.
A pointer of C is an address of the program: the distance from the start of its memory, which can be negative. So an array of C is read with the instructions for one of Vow. A library that uses memory of C (an
array, a `ptr.To`, a part of a result that goes to a pointer) has no bounds tests in the code of `--no-opt` either. A program that needs them, one with an `axiom`, is refused as such a library.
On x86-64 Linux the code of a function reaches the memory through `gs`, and on Windows on x86-64 through `r15` ([how](internals/windows.md#calls-of-c)). `segment` in `x86opt.rs` ends the compiler with an error if an access does not say that it is one
to the memory, in every program. The tests that make up programs also build some of them as a library, load it, and compare what it prints with the interpreter
(`crates/backend/tests/common/library.rs`).
