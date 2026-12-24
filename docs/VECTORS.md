# Vector instructions and arrays of narrow numbers

The compiler turns loops into vector loops on its own: there is nothing to write, and
nothing a program can see but the time it takes. `--no-opt` leaves it out, as it does all
of the optimiser. This file says which loops qualify and describes the arrays `I32s`, `I16s` and
`F32s`, whose declarations are listed at the end of [`LANGUAGE.md`](LANGUAGE.md). Why the results
are the same bit for bit, and how it is built, is in [`internals/vectors.md`](internals/vectors.md).

## Which loops

A loop qualifies if it

- is innermost and tested at the top by a counter that moves by a constant step towards a
  limit that does not change (`<`, `<=`, `>`, `>=`, `!=`);
- calls nothing, prints nothing and divides by nothing but constants;
- reads and writes memory at addresses that move by a constant per turn (or stay);
- carries from one turn to the next only counters and reductions: a sum, `and`, `or`, `xor`,
  or a minimum or maximum, also under a condition. The sum of floats is not one.

Branches inside are fine if the two sides meet again. A second way out of the loop, as in a
search, is fine if no write comes before it. What this covers: element-wise maps over any
number of arrays, fills, copies, sums, counts of a condition, minima and maxima, updates
under a condition, searches, comparisons of two ranges, and the inner loops of matrix
products and stencils.

## Which straight-line code

Outside of such loops, two numbers of 8 bytes that go through the same operations are computed
together, in one register of 16 bytes: two components of a vector in space, two sums that a loop
carries along, two fields that are read, changed and written. It qualifies if

- the numbers are next to each other in memory, or are used for the same thing: as the two operands of
  one sum or product, as two variables of a loop, or as two square roots or quotients;
- each of the two is computed the same way (`+. -. *. /.`, `f64.sqrt`, `f64.min`, `f64.max`, `f64.abs`,
  `f64.neg`; `+ - & | ^` and shifts by a constant on integers), in one block, and none needs the
  other;
- no write that may touch what they read or write lies between them. Two places are known to be
  different if they are in one array at different constant distances from the same index.

It is done where it is estimated to pay: two floats that come from different places first have to be put
into one register.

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
  loop (i: i64 = 1, top: i64 = 0, ghost lo: Eq(Bool, 1 <= i, true)) -> i64 {
    if i < n {
      let d = I16s.get(n, a, i) - I16s.get(n, a, i - 1);
      let size = if d < 0 { -d } else { d };
      continue(i + 1, if top < size { size } else { top })
    } else {
      break(top)
    }
  }
}

proc main() -> i64 {
  let a = I16s.new(5, -32768);
  let a = I16s.set(5, a, 2, 32767);
  io.print_i64(roughness(5, a));
  I16s.drop(5, a);
  0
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
  mk(v: i64, ghost lo: Eq(Bool, -2147483648 <= v, true), ghost hi: Eq(Bool, v < 2147483648, true)),
}

// The nearest number in the range.
fn clamp(x: i64) -> Fits {
  if x < -2147483648 { Fits.mk(-2147483648) } else if x < 2147483648 { Fits.mk(x) } else { Fits.mk(2147483647) }
}

// a[i] = a[i] * 3, or the nearest number that fits.
proc triple(n: i64, a: I32s(n)) -> I32s(n) {
  loop (i: i64 = 0, out: I32s(n) = a, ghost lo: Eq(Bool, 0 <= i, true)) -> I32s(n) {
    if i < n {
      let mk(v) = clamp(I32s.get(n, out, i) * 3);
      continue(i + 1, I32s.set(n, out, i, v))
    } else {
      break(out)
    }
  }
}

proc main() -> i64 {
  let a = triple(2, I32s.set(2, I32s.new(2, 14), 1, 2000000000));
  io.print_i64(I32s.get(2, a, 0));
  io.print_i64(I32s.get(2, a, 1));
  I32s.drop(2, a);
  0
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
proc main() -> i64 {
  let a = F32s.set(2, F32s.new(2, 0.5), 1, 0.1);
  io.print_i64(f64.to_i64(F32s.get(2, a, 0) *. 1.0e12));
  io.print_i64(f64.to_i64(F32s.get(2, a, 1) *. 1.0e12));
  F32s.drop(2, a);
  0
}
// prints: 500000000000
// prints: 100000001490
```

An array has the layout of `Array`: a word with the length, then the elements next to
each other. A length whose size in bytes does not fit in memory stops the program with
"out of memory", as for the others.

### Arithmetic in binary32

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
  loop (i: i64 = 0, y: F32s(n) = y, ghost lo: Eq(Bool, 0 <= i, true)) -> F32s(n) {
    if i < n {
      let product = F32s.round(a *. F32s.get(n, x, i));
      let sum = product +. F32s.get(n, y, i);
      continue(i + 1, F32s.set(n, y, i, sum))
    } else {
      break(y)
    }
  }
}

proc main() -> i64 {
  let x = F32s.new(100, 0.1);
  let y = axpy(100, 3.0, x, F32s.new(100, 0.2));
  io.print_i64(f64.to_i64(F32s.get(100, y, 99) *. 1.0e9));
  F32s.drop(100, x);
  F32s.drop(100, y);
  0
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
time without vectors.) The check for UTF-8 is not a loop that qualifies and stays as it was, and
`text.contains`, which starts a comparison at every byte, ends nearly all of them in the first turn
and gains nothing.

## Limits

- **Sums of floats** stay scalar, as in C without `-ffast-math`. A program that may add up in
  another order can keep 16 sums in an array and add 16 elements to them in an inner loop,
  which is a vector loop. For an array of 4,096 numbers that took half the time of one sum.
- **Two at a time outside of loops**, and only numbers of 8 bytes. Four in a register of AVX2, or
  floats of 4 bytes, are only computed in vector loops.
- **Innermost loops only.** `mandelbrot` as it is usually written iterates one point at a time and
  stays scalar; `mandelbrot.tuned.vow` keeps 16 points in an array and has a loop over them inside.
- **Steps through memory** other than one element ahead or back are read one element after another,
  which pays only where the loop does much else. A write with such a step keeps the loop
  scalar, and so does an address that comes out of memory (a table, a permutation).
- **Integers of 64 bits.** SSE2 has no product and no comparison of them; they are put together from
  narrower ones, or the loop waits for AVX2. NEON has no product either, and such a loop does two turns at once in
  general registers. Intervals decide what is narrow: a value read from a
  narrow array, or masked, is.
- **Division and remainder** need a constant above 1 and a value known to be in 0..2^32. **Shifts**
  need a constant. **`f64.to_i64`** has no instruction and keeps a loop scalar, and so does every
  call that is not inlined. `f64.floor` and its like need AVX2, NEON or Wasm.
- **Two ways out.** A search must not write before it knows that it goes on.
