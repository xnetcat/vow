# Vector instructions and arrays of narrow numbers

The compiler turns loops into vector loops on its own: there is nothing to write, and
nothing a program can see but the time it takes. `--no-opt` leaves it out, as it does all
of the optimiser. This file says which loops qualify and describes the arrays `I32s`, `I16s` and
`F32s`, whose declarations are listed at the end of [`LANGUAGE.md`](LANGUAGE.md). Where that is not enough,
as in a search for a word, a program can [name the vectors itself](#vectors-that-a-program-names). Why the results
are the same bit for bit, and how it is built, is in [`internals/vectors.md`](internals/vectors.md). Times on this page were measured on 23 to 26 December 2026 unless it says otherwise.

## Which loops

A loop qualifies if it

- is innermost and tested at the top by a counter that moves by a constant step towards a
  limit that does not change (`<`, `<=`, `>`, `>=`, `!=`);
- calls nothing and prints nothing;
- reads and writes memory at addresses that move by a constant per turn (or stay);
- carries from one turn to the next only counters and reductions: a sum, `and`, `or`, `xor`,
  or a minimum or maximum, also under a condition. Floats that are added or multiplied one after the other are carried too, in
  [the order of the program](#floats-in-their-order).

Branches inside are fine if the two sides meet again. A second way out of the loop, as in a
search, is fine if what it tests was not read behind a write in the same turn. What this covers: element-wise maps over any
number of arrays, fills, copies, sums, counts of a condition, minima and maxima, updates
under a condition, searches, comparisons of two ranges, and the inner loops of matrix
products and stencils.

### Floats in their order

Another order of additions gives another sum of floats, so the compiler keeps the one that is written. In
`sum = sum +. f(a[i])` it computes `f` for several elements at once and then adds the results one after the other. The sum is the same
to the last bit. The additions wait for each other as before, so this helps where `f` is the longer part: a polynomial of degree 6 takes half
of the time, one of degree 10 or a square root 0.3 to 0.4. A plain sum of an array or of products would gain nothing, and stays
scalar. The same goes for products, `f64.min` and `f64.max`, for steps under a condition, and for several such sums in a loop.

### Division

No processor divides vectors of integers, so `/` and `%` go through floats, which give the exact quotient for operands up to 2^50, or -2^50.
A loop whose numbers may be larger looks at them in each round. When one is, the scalar loop does the rest, from that turn on. The divisor can
be a constant, a number that stays the same during the loop, or come from memory. Nanoseconds for each of 1,000 numbers in `sum +% a[i] / d` (31 December 2026,
EPYC with AVX2, `gcc -O3 -mavx2`):

| | before | now | C |
|---|---|---|---|
| `i64` by 1000 | 0.55 | 0.20 | 0.49 |
| `i64` by a number that stays the same | 1.79 | 0.20 | 1.75 |
| `i64` by one from memory | 1.79 | 0.33 | 1.76 |
| `i32` by one from memory | 1.52 | 0.34 | 1.76 |
| `i16` by one from memory | 1.53 | 0.18 | 1.75 |
| `i32`, remainder by a number that stays the same | 1.54 | 0.24 | 1.75 |

With SSE2 alone and on ARM64, both operands have to be known to have 32 bits, or be a number that stays the same, which is looked at once in front of the loop.

## Which straight-line code

Outside of such loops, two numbers of 8 bytes that go through the same operations are computed
together, in one register of 16 bytes: two components of a vector in space, two sums that a loop
carries along, two fields that are read, changed and written. Where an x86-64 processor has AVX2, four of
them are computed together in one register of 32 bytes. It qualifies if

- the numbers are next to each other in memory, or are used for the same thing: as the two operands of
  one sum or product, as two variables of a loop, or as two square roots or quotients;
- each of them is computed the same way (`+. -. *. /.`, `f64.sqrt`, `f64.min`, `f64.max`, `f64.abs`,
  `f64.neg`; `+ - & | ^` and shifts by a constant on integers), in one block, and none needs the
  other;
- no write that may touch what they read or write lies between them. Two places are known to be
  different if they are in one array at different constant distances from the same index.

Floats of 4 bytes are computed four at a time (`f32`, or `F32s` and `F32s.round`), in the registers of 16 bytes that every x86-64 and ARM64 processor has. This
begins with four of them that are written next to each other: a vector of four times a number, or a matrix of four columns times a vector.
Nanoseconds for one, on the same machine as above:

| | before | now | C |
|---|---|---|---|
| sum of two vectors | 1.15 | 0.28 | 0.25 |
| quotient of two vectors | 2.99 | 0.64 | 0.62 |
| a vector divided by its length | 3.24 | 1.75 | 1.81 |
| matrix by vector, in columns | 2.62 | 1.12 | 1.00 |
| product of two matrices | 13.1 | 4.4 | 1.6 |

It is done where it is estimated to pay: two floats that come from different places first have to be put
into one register. Four numbers of 8 bytes at a time also need a second copy of the function, for processors with AVX2, and have to save more
than choosing between the copies costs. ARM64 and WebAssembly have registers of 16 bytes, so there it stays at two of them.

A loop that is entered with constants and ends after a few turns is written out, one turn after the
other, if that gives at most about 500 instructions; loops inside it too. The turns can then be pairs of
each other, and what one turn wrote and the next one reads stays in a register.

## Arrays of narrow numbers

An `Array(i64, n)` takes 8 bytes for each number, and so half of a vector register of SSE2 or NEON.
`I32s(n)` and `I16s(n)` hold whole numbers of 4 and 2 bytes, and `F32s(n)` floats of 4
bytes. They are used like `Bytes(n)`: owned, freed with `drop`, read through `ref`, changed in place by
`set`, which consumes the array and gives it back.

| type | an element is | what `set` and `new` ask for |
|---|---|---|
| `I32s(n)` | an `i64` in -2147483648..2147483647 | a proof that the value is in the range |
| `I16s(n)` | an `i64` in -32768..32767 | a proof that the value is in the range |
| `F32s(n)` | an `f64` that is a binary32 number | nothing: the value is rounded |

An element is an ordinary `i64` or `f64` in the program, and all arithmetic is that of
64 bits. Only the place in memory is narrow, and there is no conversion to write. That a
value fits is a `ghost` argument, which `auto` fills in like the bounds of the index; that what
is read is in the range is a law it knows. So a sum of two elements cannot overflow, and
nothing has to be said about it:

```vow
// The greatest difference between neighbours.
proc roughness(n: i64, ref a: I16s(n)) -> i64 {
  loop (i: i64 = 1, top: i64 = 0) -> i64 where 1 <= i {
    if i < n {
      let d = a[i] - a[i - 1];
      let size = if d < 0 { -d } else { d };
      continue(i + 1, if top < size { size } else { top })
    } else {
      break(top)
    }
  }
}

proc main() {
  let a = I16s.new(5, -32768);
  let a = I16s.set(a, 2, 32767);
  print_line(roughness(a));
  I16s.drop(a);
}
// prints: 65535
```

A value that may not fit has to be made to fit first, and how is for the program to say: with
a test that proves it, with a mask, or with a shift that repeats the sign.

```vow-error
// expect: E2035
fn store(a: I32s(8), x: i64) -> I32s(8) { I32s.set(8, a, 0, x * 3) }
```

```vow
type Fits {
  mk(v: i64, ghost lo: -2147483648 <= v, ghost hi: v < 2147483648),
}

// The nearest number in the range.
fn clamp(x: i64) -> Fits {
  if x < -2147483648 { Fits.mk(-2147483648) } else if x < 2147483648 { Fits.mk(x) } else { Fits.mk(2147483647) }
}

// a[i] = a[i] * 3, or the nearest number that fits.
proc triple(n: i64, a: I32s(n)) -> I32s(n) {
  loop (i: i64 = 0, out: I32s(n) = a) -> I32s(n) where 0 <= i {
    if i < n {
      let mk(v) = clamp(out[i] * 3);
      continue(i + 1, I32s.set(out, i, v))
    } else {
      break(out)
    }
  }
}

proc main() {
  let a = triple(I32s.set(I32s.new(2, 14), 1, 2000000000));
  print_line(a[0]);
  print_line(a[1]);
  I32s.drop(a);
}
// prints: 42
// prints: 2147483647
```

`F32s.set` rounds as IEEE 754 says: to the nearest binary32 number, ties to even, and to
an infinity from 2^128 - 2^103 on. `F32s.round` is the same function on its own. The laws say
that an element is what was stored, rounded once, and that rounding a second time changes nothing,
so a copied element is the same number. Nothing is stated about how far a number moves when
it is rounded, and nothing about which numbers are binary32 numbers: `F32s.round(0.5)` is
`0.5` when the program runs, but no proof says so, as with everything that is computed on
floats ([`FLOATS.md`](FLOATS.md)).

```vow
proc main() {
  let a = F32s.set(F32s.new(2, 0.5), 1, 0.1);
  print_line(f64.to_i64(a[0] *. 1.0e12));
  print_line(f64.to_i64(a[1] *. 1.0e12));
  F32s.drop(a);
}
// prints: 500000000000
// prints: 100000001490
```

An array has the layout of `Array`: a word with the length, then the elements next to
each other. A length whose size in bytes does not fit in memory stops the program with
"out of memory", as for the others.

### Arithmetic in binary32

[`f32`](FLOATS.md#f32) rounds after every operation, so with an `Array(f32, n)` there is nothing to write for what follows.

An element of `F32s` is an `f64` in the program, and `+.` and `*.` round to 53 bits. A vector
loop computes with 4 or 8 floats at once instead of 2 or 4 (on ARM64 with 4 instead of 2) only where every single operation is
rounded to binary32, by `F32s.set` or by `F32s.round`. For one `+.`, `-.`, `*.`, `/.` or
`f64.sqrt` of binary32 numbers, rounding first to 53 bits and then to 24 gives the same number as
rounding once to 24, because 53 >= 2 * 24 + 2; so the narrow instruction is right. For two
operations in a row it is not, and `F32s.set(n, y, i, a *. x +. b)` is computed with 8 bytes and
rounded once. To have what C's `float` does, and its speed, round every step:

```vow
// y[i] = a * x[i] + y[i], as with C's `float`.
proc axpy(n: i64, a: f64, ref x: F32s(n), y: F32s(n)) -> F32s(n) {
  let a = F32s.round(a);
  loop (i: i64 = 0, y: F32s(n) = y) -> F32s(n) where 0 <= i {
    if i < n {
      let product = F32s.round(a *. x[i]);
      let sum = product +. y[i];
      continue(i + 1, F32s.set(y, i, sum))
    } else {
      break(y)
    }
  }
}

proc main() {
  let x = F32s.new(100, 0.1);
  let y = axpy(3.0, x, F32s.new(100, 0.2));
  print_line(f64.to_i64(y[99] *. 1.0e9));
  F32s.drop(x);
  F32s.drop(y);
}
// prints: 500000000
```

Here the constant is rounded once in front of the loop. A constant that is a binary32
number anyway (`0.5`, `3.0`) needs nothing.

### Sums of narrow numbers

A sum has 64 bits, and the vector loop adds up 64 bits, with products and elements of 2 or 4
bytes widened on the way. Where the program knows that 32 bits are enough and says so with a mask,
twice as many are added at once: `i64.and(sum + x * y, 4294967295)`, as C does with a sum
of the type `uint32_t`. What the mask cuts off is cut off, in both languages.

## Vectors that a program names

`std/simd.vow` has vectors of 16 bytes and `std/simd32.vow` the same ones of 32:

| 16 bytes | 32 bytes | lanes | loaded from and stored to |
|---|---|---|---|
| `simd.u8x16` | `simd32.u8x32` | numbers from 0 to 255 | `Bytes(n)`; loaded from a `Str`, too (`load_str`) |
| `simd.i16x8` | `simd32.i16x16` | whole numbers of 2 bytes with a sign | `I16s(n)` |
| `simd.i32x4` | `simd32.i32x8` | of 4 bytes | `I32s(n)` |
| `simd.i64x2` | `simd32.i64x4` | of 8 bytes | `Array(i64, n)` |
| `simd.f32x4` | `simd32.f32x8` | floats of 4 bytes | `F32s(n)` |
| `simd.f64x2` | `simd32.f64x4` | floats of 8 bytes | `Array(f64, n)` |

A vector is a value like an `i64`: it is copied, and can be an argument, a result, a field, a loop variable, an element of an
`Array` or a `vec.Vec`, and what a thread is given. There is no literal and no `==` for it.

A load and a store ask for a proof that the vector lies in the array, from its first lane to its last, and `lane(v, k)` and
`with_lane(v, k, x)` that there is a lane `k`. Mostly `auto` finds it, and there is no check when the program runs:

```vow
import "std/simd.vow";

// How many bits of `x` are 1.
proc ones(x: i64) -> i64 {
  loop (x: i64 = x, k: i64 = 0) -> i64 {
    if x == 0 { break(k) } else { continue(i64.and(x, x -% 1), k + 1) }
  }
}

// How many bytes of `a` are `b`.
proc count(n: i64, ref a: Bytes(n), b: i64) -> i64 {
  let wanted = simd.u8x16.splat(b);
  loop (i: i64 = 0, found: i64 = 0) -> i64 where 0 <= i {
    if i <= n - 16 {
      let same = simd.u8x16.eq(simd.u8x16.load(a, i), wanted);
      continue(i + 16, found + ones(simd.u8x16.bits(same)))
    } else if i < n {
      continue(i + 1, if a[i] == b { found + 1 } else { found })
    } else {
      break(found)
    }
  }
}

// prints: 48
proc main() {
  let a = Bytes.new(50, 'a');
  let a = Bytes.set(a, 0, 'b');
  let a = Bytes.set(a, 49, 'b');
  io.print_i64(count(a, 'a'));
  Bytes.drop(a);
}
```

A load that begins in the array and may end behind it is refused. The message has numbers for which that happens, here
`i = 0, n = 1`:

```vow-error
// expect: E2035
import "std/simd.vow";

fn first(n: i64, ref a: Bytes(n), i: i64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < n, true)) -> i64 {
  simd.u8x16.lane(simd.u8x16.load(n, a, i), 0)
}
```

### What the functions do

Lane 0 is the one that comes from the lowest address, on every target. All names have the type in front, as in
`simd.u8x16.eq`.

| Function | For | Result |
|---|---|---|
| `load(n, ref a, i)`, `store(n, a, i, v)` | all | The lanes are the elements from `i` on. `store` consumes the array and gives it back. `i` can be any place, not only a multiple of the lanes. |
| `splat(x)` | all | `x` in every lane: its low bits, or `x` rounded to the format of the lane |
| `lane(v, k)`, `with_lane(v, k, x)` | all | the number in lane `k`; `v` with `x` in lane `k`, as `splat` has it |
| `add`, `sub`, `mul` | all; no `mul` for `u8` and `i64` | lane by lane; whole numbers keep the low bits |
| `add_sat`, `sub_sat` | `u8`, `i16` | the nearest number that fits the lane |
| `div`, `sqrt`, `neg`, `abs` | floats | as the scalar operations, in the format of the lane |
| `min`, `max` | all but `i64` | for floats as `f64.min` and `f64.max`, so NaN if one is NaN |
| `eq`, `lt`, and `le` for floats | all | a mask: all bits of a lane are 1 where it holds, else 0. For floats the mask has whole numbers of the same size as lanes. With a NaN nothing holds. |
| `select(mask, a, b)` | all | the lane of `a` where the highest bit of the lane of `mask` is 1, else that of `b` |
| `and`, `or`, `xor`, `not` | whole numbers | bit by bit |
| `shl`, `shr_u`, `shr_s` | whole numbers; `shr_s` for `i16` and `i32` | all lanes by the same count, taken modulo the bits of a lane. `shr_u` fills with zeros, `shr_s` with the sign. |
| `bits(v)` | whole numbers | an `i64` whose bit `k` is the highest bit of lane `k` |
| `shuffle(v, at)` | `u8` | `v[at[k]]` in lane `k`, or 0 where `at[k]` is above 15 |
| `narrow(a, b)` | `u8`, `i16`, `f32` | the lanes of `a` and then those of `b`, which are twice as large: the nearest number that fits, or the float rounded |
| `widen_lo(v)`, `widen_hi(v)` | `i16`, `i32`, `i64`, `f64` | the lower or the upper half of lanes that are half as large |
| `bytes(v)`, `of_bytes(v)` | `i16`, `i32`, `i64` | the same bits as `u8` lanes, the lowest byte of a number first, and back |
| `i64x2.make(a, b)`, `f32x4.of_ints(v)` | | two numbers; the floats nearest to those of an `i32x4` |
| `lo(v)`, `hi(v)`, `join(lo, hi)` | 32 bytes | the halves |

With 32 bytes, `shuffle`, `narrow`, `widen_lo` and `widen_hi` do in each half what they do with 16: nothing goes from one half
to the other. `bits` has all lanes in a row.

### What a program can rely on

- **It stays in its arrays.** That is proved, like every index.
- **The results are the same everywhere**, bit for bit, but for which NaN a NaN is. The interpreter, the scalar code of `--no-opt` and
  `--no-simd`, and the instructions of each target are compared with one another by tests, on edge cases for every function and on
  random programs.
- **What is in a vector is known in proofs when a program imports `std/laws/simd.vow`**, see below. Without it a place that comes out
  of `bits` has to be tested once before it is an index (`if at < n`), which costs next to nothing beside the search. The 295 functions
  and 12 types are [trusted](../README.md#what-is-trusted) to do what the table says.

### Proofs about vectors

`std/laws/simd.vow` has the table above as a function, `simd.says(k, op, i)`: what lane `i` of the result of the operation `op` on vectors of the type
`k` is, computed from the lanes of its arguments. 13 axioms say that the functions do that, that loads and stores move the
elements, that vectors with equal lanes are equal, and which bits `bits` has. A program that does not import the file assumes none of them, and
`vow check` names those that one uses. A test takes each axiom for every type, operation and lane, lets the kernel compute both sides, and
compares them in a program.

`simd.run_is` is the axiom for operations on integers. The last arguments are proofs that there is such an operation and such a lane:

```vow
import "std/laws/simd.vow";

// Adding to every lane adds to lane 2.
fn third(v: simd.i32x4, x: i64) -> Eq(
  i64, simd.i32x4.lane(simd.i32x4.add(v, simd.i32x4.splat(x)), 2),
  i64.shr_s(i64.shl(simd.i32x4.lane(v, 2) + i64.shr_s(i64.shl(x, 32), 32), 32), 32)
) {
  ghost let sum = simd.run_is(simd.Ints.i32x4, simd.Op.two(simd.Two.add, v, simd.i32x4.splat(x)), auto, 2, auto, auto);
  ghost let all = simd.run_is(simd.Ints.i32x4, simd.Op.splat(x), auto, 2, auto, auto);
  auto
}
```

For a search there are theorems that need no table: `no_byte` (the mask is 0, so the byte is none of the 16), `first_byte` (else `i64.ctz` of the
mask is where it is) and `no_byte_before` (and it is not before that). For 16 bytes they start with `simd.u8x16.`, for 32
with `simd.u8x32.`. Here the type of the result says that the search finds the first place:

```vow
import "std/laws/simd.vow";

// Where the byte `b` is first in `s`, from byte `i` on.
type Found(s: Str, b: i64, i: i64) {
  nowhere(ghost none: (ghost j: i64) -> (ghost lo: i <= j) -> (ghost hi: j < Str.len(s)) -> Eq(Bool, Str.at(s, j) == b, false)),
  at(k: i64, ghost is: Str.at(s, k) == b, ghost none: (ghost j: i64) -> (ghost lo: i <= j) -> (ghost hi: j < k) -> Eq(Bool, Str.at(s, j) == b, false)),
}

// 16 bytes at a time, and the last ones one by one.
fn find(ref s: Str, b: i64, i: i64) -> Found(s, b, i) where 0 <= b && b < 256, 0 <= i decreases Str.len(s) - i {
  if i <= Str.len(s) - 16 {
    let m = simd.u8x16.bits(simd.u8x16.eq(simd.u8x16.load_str(s, i), simd.u8x16.splat(b)));
    if m == 0 {
      match find(s, b, i + 16) {
        nowhere(none) => Found.nowhere(
          fn(ghost j, ghost lo, ghost hi) => if j < i + 16 { simd.u8x16.no_byte(s, i, auto, auto, b, auto, auto, j, lo, auto) } else { none(j, auto, hi) }
        ),
        at(k, is, none) => Found.at(
          k, is, fn(ghost j, ghost lo, ghost hi) => if j < i + 16 { simd.u8x16.no_byte(s, i, auto, auto, b, auto, auto, j, lo, auto) } else { none(j, auto, hi) }
        ),
      }
    } else {
      ghost let first = simd.u8x16.first_byte(s, i, auto, auto, b, auto, auto);
      Found.at(i + i64.ctz(m), auto, fn(ghost j, ghost lo, ghost hi) => simd.u8x16.no_byte_before(s, i, auto, auto, b, auto, auto, j, lo, auto))
    }
  } else if i < Str.len(s) {
    if s[i] == b {
      Found.at(i, auto, fn(ghost j, ghost lo, ghost hi) => auto)
    } else {
      match find(s, b, i + 1) {
        nowhere(none) => Found.nowhere(fn(ghost j, ghost lo, ghost hi) => if j == i { auto } else { none(j, auto, hi) }),
        at(k, is, none) => Found.at(k, is, fn(ghost j, ghost lo, ghost hi) => if j == i { auto } else { none(j, auto, hi) }),
      }
    }
  } else {
    Found.nowhere(fn(ghost j, ghost lo, ghost hi) => auto)
  }
}

// prints: 40
proc main() {
  match find("a vector is a list of numbers, its lanes!", 33, 0) {
    nowhere(_) => print_line("nowhere"),
    at(k, _, _) => print_line(k),
  }
}
```

### What it becomes

| Target | 16 bytes | 32 bytes |
|---|---|---|
| x86-64 with AVX2 | one instruction for nearly all | the same |
| x86-64 without | SSE2: some take two to six instructions, and `shuffle` a loop over the lanes | two times 16 |
| ARM64 | NEON | two times 16 |
| WebAssembly | `simd128` | two times 16 |
| WebAssembly with `--no-simd` | numbers in ordinary registers | the same |

A function with vectors is compiled two times for x86-64, and its first instruction picks the one for the processor. So the
program runs on every x86-64. `vow build --cpu avx2` leaves the first one out, and `--cpu native` does when this machine has AVX2: the
file is smaller, all code of numbers may use the instructions of AVX, and on a processor without AVX2 the program says so and
ends with status 134. Without AVX2, a search that needs `shuffle` can be slower than one
byte at a time; in the library only the search for four words or more, or for some of one or two bytes (`std/search.vow`), does. `std/encoding.vow` uses `shuffle` for base64 only where it is one instruction
([`internals/speed.md`](internals/speed.md), 11), and otherwise `i64x4`, whose sums, shifts and bits are one instruction for each word also with `--no-simd`. `--no-opt`, and a program with `axiom`s of its
own, whose accesses are checked when it runs, have no vector instructions.

## What it brings

`bench/RESULTS.md` ("Vector instructions") has all programs against clang and Rust. The loops over
arrays and bytes reach the C ports that are tuned for clang's vectoriser with `-O3`: from half of
their cycles (`editdist`) to as many (`mandelbrot`). `nbody` has no long loops: there the pairs count,
and that its loops over five bodies are written out. It takes 0.87 times the cycles of clang `-O2`,
which was 1.12 without (as Wasm: 0.6 times what it was).

The routines of the library that work on bytes are loops like all others, in Vow or in the
compiler's own runtime, and the pass finds them there. So nothing in the runtime is written with
vector instructions by hand. Cycles for one call, strings of so many bytes, with and without:

| | 7 | 31 | 100 | 1,000 | 50,000 |
|---|---:|---:|---:|---:|---:|
| `text.find_byte` | 18 / 18 | 61 / 64 | 61 / 175 | 115 / 1667 | 3404 / 83318 |
| `text.compare` | 19 / 21 | 72 / 73 | 115 / 264 | 558 / 3331 | 23640 / 121307 |
| `text.same_ignoring_case` | 44 / 42 | 151 / 161 | 264 / 510 | 1124 / 5180 | 49472 / 245430 |
| `==` on `Str` | 8 / 10 | 17 / 16 | 37 / 37 | 145 / 334 | 4766 / 15352 |
| `text.common` | 23 / 21 | 33 / 26 | 40 / 38 | 116 / 261 | 3743 / 12619 |
| a copy | 32 / 25 | 34 / 33 | 55 / 46 | 164 / 310 | 4131 / 11187 |

Short strings pay up to 9 cycles for the tests in front. (`==`, `text.common` and copies go 8 bytes at a
time without vectors.) `text.contains`, which starts a comparison at every byte, ends nearly all of them in the first turn
and gains nothing.

Programs with vectors of their own (cycles, least of eight runs on the busy machine of `bench/RESULTS.md`):

| | without | with | clang `-O3` | with `-march=native` |
|---|---:|---:|---:|---:|
| `nbody`: a place is one vector, four square roots at once | 1,009 M | 718 M | 915 M | 737 M |
| `json`: strings are scanned 16 bytes at a time instead of 8 | 525 M | 439 M | 477 M | 499 M |
| `mandelbrot`: 8 points at a time instead of 16 in a loop | 164 M | 160 M | 266 M | 145 M |

These are `bench/apps/*/*.simd.vow` against the tuned ports of Vow and C, which have no intrinsics. In `mandelbrot` the compiler finds
the same vectors itself; naming them only makes the program a quarter shorter. `wordcount` got no faster (149 M and 155 M) and has no such port: its
words are short, and its time goes into the table.

In the library, `std/search.vow` looks for a word in 0.2 cycles for each byte and for several words in 0.5 to 0.8.
`std/encoding.vow` makes base64 and hexadecimal digits, reads them and checks UTF-8 32 bytes at a time, `std/csv.vow` looks for the
ends of fields and `std/json.vow` goes over strings and white space 16 at a time. `std/regex.vow` looks for the words that every match
must have, for places that few bytes fit, or for the bytes with which one can begin if they are in three ranges or fewer, until that
saves less than it costs. It finds the runs of one class 64 bytes at a time.
Cycles for each byte of 4 MB of C headers (`include/` of Linux 6.8, the first files in the order of their names), in the library before
27 December 2026, now, and in the crate `regex` 1.13 of Rust (for bytes, without Unicode). They are the least of 3 runs on a machine with other work, and
differ by up to a fifth from one measurement to the next. The row of `[A-Z][a-z]+ [A-Z][a-z]+` is from 29 December, over 2.6 MB of such headers:

| Expression | before | now | Rust |
|---|---:|---:|---:|
| `define` | 5.1 | 0.61 | 0.83 |
| `(?i)struct` | 1.5 | 0.62 | 1.3 |
| `[a-z]+_lock\(` | 0.08 | 0.09 | 0.15 |
| `unlikely\|likely\|barrier` | 0.22 | 0.23 | 0.33 |
| `\bint\b` | 1.2 | 0.35 | 0.82 |
| `struct\s+\w+\s*\*` | 1.9 | 0.99 | 0.97 |
| `(?m)^#define\s+\w+` | 14.0 | 6.0 | 7.7 |
| `[A-Z][a-z]+ [A-Z][a-z]+` | 8.0 | 1.9 | 6.3 |
| `[0-9]+` | 24.2 | 6.2 | 10.7 |
| `\w+` | 60.5 | 17.9 | 34.3 |
| `"[^"]*"` | 0.32 | 0.34 | 0.17 |
| `/\*[^*]*\*/` | 2.0 | 0.97 | 1.2 |
| `0x[0-9a-f]{8}\b` | 0.29 | 0.38 | 0.20 |
| `(?m)\s+$` | 9.5 | 8.6 | 6.8 |
| `\s+$` | 8.1 | less than 0.01 | less than 0.01 |

Reading 8 MB of JSON
took 24% fewer cycles when it got vectors. [`apps`](../apps/README.md) has a `grep` and a `jq` that are made of this, measured against ripgrep and jq.

## Limits

- **Vectors that a program names** are the subset above: no table of 32 bytes, no gather and scatter, no masks of AVX-512, no
  product of `u8` or `i64` lanes, no fused multiply-add, whose result is another one than that of two operations.
- **Sums of floats** are added one after the other, as in C without `-ffast-math`, because another order gives another result. So
  the sum itself is never faster, only [what goes into it](#floats-in-their-order).
  [`std/sums.vow`](LIBRARY.md#stdsumsvow) adds in an order of its own, in vectors.
- **Two or four at a time outside of loops** (four numbers of 8 bytes only with AVX2). Four floats of 4 bytes have to be written next to each
  other, and their sum over the four lanes is scalar. WebAssembly has them only in vector loops.
- **Innermost loops only.** `mandelbrot` as it is usually written iterates one point at a time and
  stays scalar; `mandelbrot.tuned.vow` keeps 16 points in an array and has a loop over them inside.
- **Steps through memory** other than one element ahead or back are read one element after another,
  which pays only where the loop does much else. A write with such a step keeps the loop
  scalar, and so does an address that comes out of memory (a table, a permutation).
- **Integers of 64 bits.** SSE2 has no product and no comparison of them; they are put together from
  narrower ones, or the loop waits for AVX2. NEON has no product either, and such a loop does two turns at once in
  general registers. Intervals decide what is narrow: a value read from a
  narrow array, or masked, is.
- **Division and remainder** of numbers above 2^50 are scalar. On ARM64, and on x86-64 without AVX2, so are those of numbers that are not known to have 32 bits.
  A **shift** by another number for each element needs AVX2 or NEON; one by the same number does not. **`f64.to_i64`** has no instruction and keeps a loop scalar, and so does every
  call that is not inlined. `f64.floor` and its like need AVX2, NEON or Wasm.
- **Two ways out.** What a second way out tests must be read before the turn writes anything.
