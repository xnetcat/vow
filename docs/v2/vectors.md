# Version 2, part G: vector instructions

The compiler turns loops into vector loops on its own: there is nothing to write, and
nothing a program can see but the time it takes. `--no-opt` leaves it out, as it does all
of the optimiser.

This file says which loops qualify, why the results are the same bit for bit, and how it is
built. The code is `crates/backend/src/vector.rs` and the files next to it.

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

## Why the results are the same

The scalar loop stays as it is. In front of it comes a vector loop that does some number of
its first turns, a multiple of the vector's width, and hands the counters and reductions
over to it. So whatever the scalar loop does in the end (leave through a second exit, wrap a
counter round, run no turn at all) it still does itself. What has to be shown is that doing
`F` turns at once is the same as doing them one after another:

- **Traps, output, endless loops.** Nothing in the loop can trap, print or fail to end: the
  number of turns is known before the first one.
- **Integers.** All arithmetic is that of 64 bits, wrapping. A lane is narrower only where
  that cannot be seen: where only the low bits of a value are used and the low bits of the
  operands determine them (`+ - * & | ^ <<`, down to the store that keeps 8 bits), or where
  the interval of the value shows that it fits. Comparisons, right shifts, divisions and
  conversions need the whole value and so an interval that fits.
- **Reductions** of integers are associative and commutative. So are the minimum and the
  maximum of floats with the rules of `docs/v2/float.md` (every NaN is one value, and `-0.0`
  is below `0.0`). The sum of floats is neither, and stays scalar.
- **Floats.** Each operation is the one of IEEE 754 on each element, with the same
  operands, rounded once. Nothing is fused, reordered or replaced by an estimate.
- **Order of memory.** The reads and writes of one turn keep their order, each for `F` turns
  at once. That is different from the scalar order only if the access `B` of an earlier turn
  touches what `A`, which comes before `B` in the turn, touches in a later one. When both move by
  `s` bytes a turn, this can happen only if the distance `B - A` lies strictly between 0 and
  `F * s`. For addresses that differ by a constant this is known when compiling. For others
  (two arrays, or two parts of one) a test in front of the vector loop looks at the distance,
  and the scalar loop does everything if it is a bad one. Accesses that move at different
  speeds must not share any byte in the whole loop.
- **What is read and written.** In a loop with one exit every access of the vector loop is one that
  the scalar loop makes, too, but for those under a condition. A write under a condition
  becomes a read, a choice and a write only where the turn reads or writes that place anyway;
  otherwise the loop stays scalar, because the place may not exist or may belong to another
  thread. In a loop with a second exit the vector loop reads elements behind the place where
  the scalar loop stops, and it ignores them, as it does what is read under a condition that does
  not hold. A test in front makes sure that all elements up to the counter's limit lie
  inside the memory, so that such a read can neither fault nor trap. It is left out where the same
  turn reads below and above the place without a condition.

### Whether two arrays are the same

Every array has one owner, so two different owned arrays do not overlap. But the operand of
a load is an address, two `ref` parameters may be one array, and after inlining and with
two halves of one array the question is about parts, which ownership does not answer. The test
at run time answers all of these with three to five instructions for each pair of arrays, it moves
out of the outer loops with everything else that does not change there, and it is always
right. So nothing about ownership is handed down from the language.

## Short loops and remainders

The number of turns is compared first with the least that pays: what the vector loop costs once
(the tests, the call, the constants, adding up the lanes) divided by what it saves in a turn, and
at least one full vector. A loop of fewer turns costs one comparison and one jump more than
before. With AVX2 the wide loop is followed by one of 16 bytes for what is left, if there is
one, and then by the scalar loop. No vector instruction is executed for fewer turns than its
width.

If nothing is known about the number of turns, the blocks for the vector loop stand behind
the rest of the function's code, so that the short case reads no more code than before.

A search tells nothing by its limit: it often ends after a few bytes of a long text. So the
first 18 turns of a loop with a second exit are done by copies of the scalar loop, two of them
before anything is tested at all, and only then the tests and the vector loop follow
(`crates/backend/src/vector/first.rs`).

## Arrays of narrow numbers

An `Array(i64, n)` takes 8 bytes for each number, and so half of a vector register of SSE2.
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
floats (`docs/v2/float.md`).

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
loop computes with 4 or 8 floats at once instead of 2 or 4 only where every single operation is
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

## How it works

The pass runs on the control-flow graph of a function after inlining, on the same graph for
both targets, and only looks at loops. A program in which none qualifies has the same machine
code as without the pass.

1. The loop's body becomes one expression graph without branches: a condition becomes a
   mask, and values that meet are chosen by it. Counters, reductions, invariant values and
   addresses are recognised in it.
2. Each value gets a width of lanes, from its interval and from which of its bits are used.
3. The graph is written as instructions on whole registers for each kind of vector the target
   has: 16 bytes with SSE2, 32 with AVX2, 16 with Wasm's `simd128`. Loops that reduce something
   are unrolled, so that one addition does not wait for the one before.
4. If the estimated cost is lower than that of the scalar turns, the block with the vector
   loop goes in front of the scalar one.

The vector loop is one instruction of the graph (`Inst::Vector`), with addresses, invariant
values, the number of turns and the reductions so far as operands, and the turns done and the
new reductions as results. No other pass has to know about vectors, no vector register is
live outside of it, and calls and spills around it are those of integers. Inside, the
registers are given out in one pass over straight-line code; constants and invariant values
that do not fit are read from memory, and others are spilled to an aligned area of the
stack. Loops that are the same up to their operands share one kernel, a routine of its own on both
targets: after inlining a program has many copies of the loop that copies a string.

### x86-64

Every program has the code for SSE2, which all processors have, where that pays, and the code
for AVX2. Which one runs is decided by one byte in the program's state. It is set at the start
by `cpuid` and `xgetbv` (the processor has AVX2 and the system saves the registers), only in
programs that have a vector loop. The test of it comes behind the test of the number of
turns. The AVX2 code uses VEX encodings only and ends with `vzeroupper`, so that no state
transition is paid. FMA is not used: it rounds once where the program rounds twice.

### WebAssembly

`simd128` is on by default: all browsers since 2023, Node, Bun and Deno have it. With `vow
build --no-simd` a module does not contain any of its instructions. A vector loop is a
function of its own in the module, which engines compile to fast code after a few calls.

### Tests

`crates/backend/tests/vector_shapes.rs` has every kind of loop named here with 0 to 70 turns, arrays
that overlap by any number of bytes, elements at both ends of the memory, counters at the ends of
the numbers, and loops that must stay as they are. `vectors.rs` makes random loops and near misses
of them. Each program gives in the interpreter, natively (with AVX2, without it, and compiled for SSE2
only) and in Wasm the same output. `VOW_SEEDS=from..to cargo test -p vow-backend --test vectors --
--ignored chosen_seeds` runs more of them.

## What it brings

`bench/RESULTS.md` ("Vector instructions") has all programs against clang and Rust. The loops over
arrays and bytes reach the C ports that are tuned for clang's vectoriser with `-O3`: from half of
their cycles (`editdist`) to as many (`mandelbrot`). `nbody`, which has no long loops, does not.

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
- **Loops only.** Four assignments in a row that do the same are not joined (clang's SLP
  vectoriser does that).
- **Innermost loops only.** `mandelbrot` as it is usually written iterates one point at a time and
  stays scalar; `mandelbrot.tuned.vow` keeps 16 points in an array and has a loop over them inside.
- **Steps through memory** other than one element ahead or back are read one element after another,
  which pays only where the loop does much else. A write with such a step keeps the loop
  scalar, and so does an address that comes out of memory (a table, a permutation).
- **Integers of 64 bits.** SSE2 has no product and no comparison of them; they are put together from
  narrower ones, or the loop waits for AVX2. Intervals decide what is narrow: a value read from a
  narrow array, or masked, is.
- **Division and remainder** need a constant above 1 and a value known to be in 0..2^32. **Shifts**
  need a constant. **`f64.to_i64`** has no instruction and keeps a loop scalar, and so does every
  call that is not inlined. `f64.floor` and its like need AVX2 (or Wasm).
- **Two ways out.** A search must not write before it knows that it goes on.

## Reference

```text
type I32s(n: i64) : Own  // linear; `n` numbers of 4 bytes each, in -2147483648..2147483647
fn I32s.new(n: i64, fill: i64, ghost nonneg: Eq(Bool, 0 <= n, true), ghost lo: Eq(Bool, -2147483648 <= fill, true), ghost hi: Eq(Bool, fill < 2147483648, true)) -> I32s(n)  // `n` elements `fill`
fn I32s.len(ghost n: i64, ref a: I32s(n)) -> i64  // the length, at run time
fn I32s.get(ghost n: i64, ref a: I32s(n), i: i64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < n, true)) -> i64  // element `i`
fn I32s.set(ghost n: i64, a: I32s(n), i: i64, v: i64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < n, true), ghost vlo: Eq(Bool, -2147483648 <= v, true), ghost vhi: Eq(Bool, v < 2147483648, true)) -> I32s(n)  // consumes `a`; element `i` becomes `v`
fn I32s.drop(ghost n: i64, a: I32s(n)) -> Unit  // frees the array
axiom I32s.len_is: (ghost n: i64) -> (ghost a: I32s(n)) -> Eq(i64, I32s.len(n, a), n)  // law: the run-time length is `n`
axiom I32s.len_nonneg: (ghost n: i64) -> (ghost a: I32s(n)) -> Eq(Bool, 0 <= n, true)  // law: every array has `0 <= n`
axiom I32s.get_lo: (ghost n: i64) -> (ghost a: I32s(n)) -> (ghost i: i64) -> (ghost lo: Eq(Bool, 0 <= i, true)) -> (ghost hi: Eq(Bool, i < n, true)) -> Eq(Bool, -2147483648 <= I32s.get(n, a, i, lo, hi), true)  // law: an element is in the range
axiom I32s.get_hi: (ghost n: i64) -> (ghost a: I32s(n)) -> (ghost i: i64) -> (ghost lo: Eq(Bool, 0 <= i, true)) -> (ghost hi: Eq(Bool, i < n, true)) -> Eq(Bool, I32s.get(n, a, i, lo, hi) < 2147483648, true)  // law: an element is in the range
axiom I32s.get_irrel: (ghost n: i64) -> (ghost a: I32s(n)) -> (ghost i: i64) -> (ghost lo1: Eq(Bool, 0 <= i, true)) -> (ghost hi1: Eq(Bool, i < n, true)) -> (ghost lo2: Eq(Bool, 0 <= i, true)) -> (ghost hi2: Eq(Bool, i < n, true)) -> Eq(i64, I32s.get(n, a, i, lo1, hi1), I32s.get(n, a, i, lo2, hi2))  // law: a read does not depend on the bound proofs
axiom I32s.get_new: (ghost n: i64) -> (ghost fill: i64) -> (ghost nonneg: Eq(Bool, 0 <= n, true)) -> (ghost flo: Eq(Bool, -2147483648 <= fill, true)) -> (ghost fhi: Eq(Bool, fill < 2147483648, true)) -> (ghost i: i64) -> (ghost lo: Eq(Bool, 0 <= i, true)) -> (ghost hi: Eq(Bool, i < n, true)) -> Eq(i64, I32s.get(n, I32s.new(n, fill, nonneg, flo, fhi), i, lo, hi), fill)  // law: a new array holds `fill` everywhere
axiom I32s.get_set_same: (ghost n: i64) -> (ghost a: I32s(n)) -> (ghost i: i64) -> (ghost v: i64) -> (ghost lo: Eq(Bool, 0 <= i, true)) -> (ghost hi: Eq(Bool, i < n, true)) -> (ghost vlo: Eq(Bool, -2147483648 <= v, true)) -> (ghost vhi: Eq(Bool, v < 2147483648, true)) -> (ghost lo2: Eq(Bool, 0 <= i, true)) -> (ghost hi2: Eq(Bool, i < n, true)) -> Eq(i64, I32s.get(n, I32s.set(n, a, i, v, lo, hi, vlo, vhi), i, lo2, hi2), v)  // law: a read of what was written
axiom I32s.get_set_other: (ghost n: i64) -> (ghost a: I32s(n)) -> (ghost i: i64) -> (ghost v: i64) -> (ghost lo: Eq(Bool, 0 <= i, true)) -> (ghost hi: Eq(Bool, i < n, true)) -> (ghost vlo: Eq(Bool, -2147483648 <= v, true)) -> (ghost vhi: Eq(Bool, v < 2147483648, true)) -> (ghost j: i64) -> (ghost lo2: Eq(Bool, 0 <= j, true)) -> (ghost hi2: Eq(Bool, j < n, true)) -> (ghost ne: Eq(Bool, i == j, false)) -> Eq(i64, I32s.get(n, I32s.set(n, a, i, v, lo, hi, vlo, vhi), j, lo2, hi2), I32s.get(n, a, j, lo2, hi2))  // law: a write leaves the other elements alone
type I16s(n: i64) : Own  // linear; `n` numbers of 2 bytes each, in -32768..32767
fn I16s.new(n: i64, fill: i64, ghost nonneg: Eq(Bool, 0 <= n, true), ghost lo: Eq(Bool, -32768 <= fill, true), ghost hi: Eq(Bool, fill < 32768, true)) -> I16s(n)  // `n` elements `fill`
fn I16s.len(ghost n: i64, ref a: I16s(n)) -> i64  // the length, at run time
fn I16s.get(ghost n: i64, ref a: I16s(n), i: i64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < n, true)) -> i64  // element `i`
fn I16s.set(ghost n: i64, a: I16s(n), i: i64, v: i64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < n, true), ghost vlo: Eq(Bool, -32768 <= v, true), ghost vhi: Eq(Bool, v < 32768, true)) -> I16s(n)  // consumes `a`; element `i` becomes `v`
fn I16s.drop(ghost n: i64, a: I16s(n)) -> Unit  // frees the array
axiom I16s.len_is: (ghost n: i64) -> (ghost a: I16s(n)) -> Eq(i64, I16s.len(n, a), n)  // law: the run-time length is `n`
axiom I16s.len_nonneg: (ghost n: i64) -> (ghost a: I16s(n)) -> Eq(Bool, 0 <= n, true)  // law: every array has `0 <= n`
axiom I16s.get_lo: (ghost n: i64) -> (ghost a: I16s(n)) -> (ghost i: i64) -> (ghost lo: Eq(Bool, 0 <= i, true)) -> (ghost hi: Eq(Bool, i < n, true)) -> Eq(Bool, -32768 <= I16s.get(n, a, i, lo, hi), true)  // law: an element is in the range
axiom I16s.get_hi: (ghost n: i64) -> (ghost a: I16s(n)) -> (ghost i: i64) -> (ghost lo: Eq(Bool, 0 <= i, true)) -> (ghost hi: Eq(Bool, i < n, true)) -> Eq(Bool, I16s.get(n, a, i, lo, hi) < 32768, true)  // law: an element is in the range
axiom I16s.get_irrel: (ghost n: i64) -> (ghost a: I16s(n)) -> (ghost i: i64) -> (ghost lo1: Eq(Bool, 0 <= i, true)) -> (ghost hi1: Eq(Bool, i < n, true)) -> (ghost lo2: Eq(Bool, 0 <= i, true)) -> (ghost hi2: Eq(Bool, i < n, true)) -> Eq(i64, I16s.get(n, a, i, lo1, hi1), I16s.get(n, a, i, lo2, hi2))  // law: a read does not depend on the bound proofs
axiom I16s.get_new: (ghost n: i64) -> (ghost fill: i64) -> (ghost nonneg: Eq(Bool, 0 <= n, true)) -> (ghost flo: Eq(Bool, -32768 <= fill, true)) -> (ghost fhi: Eq(Bool, fill < 32768, true)) -> (ghost i: i64) -> (ghost lo: Eq(Bool, 0 <= i, true)) -> (ghost hi: Eq(Bool, i < n, true)) -> Eq(i64, I16s.get(n, I16s.new(n, fill, nonneg, flo, fhi), i, lo, hi), fill)  // law: a new array holds `fill` everywhere
axiom I16s.get_set_same: (ghost n: i64) -> (ghost a: I16s(n)) -> (ghost i: i64) -> (ghost v: i64) -> (ghost lo: Eq(Bool, 0 <= i, true)) -> (ghost hi: Eq(Bool, i < n, true)) -> (ghost vlo: Eq(Bool, -32768 <= v, true)) -> (ghost vhi: Eq(Bool, v < 32768, true)) -> (ghost lo2: Eq(Bool, 0 <= i, true)) -> (ghost hi2: Eq(Bool, i < n, true)) -> Eq(i64, I16s.get(n, I16s.set(n, a, i, v, lo, hi, vlo, vhi), i, lo2, hi2), v)  // law: a read of what was written
axiom I16s.get_set_other: (ghost n: i64) -> (ghost a: I16s(n)) -> (ghost i: i64) -> (ghost v: i64) -> (ghost lo: Eq(Bool, 0 <= i, true)) -> (ghost hi: Eq(Bool, i < n, true)) -> (ghost vlo: Eq(Bool, -32768 <= v, true)) -> (ghost vhi: Eq(Bool, v < 32768, true)) -> (ghost j: i64) -> (ghost lo2: Eq(Bool, 0 <= j, true)) -> (ghost hi2: Eq(Bool, j < n, true)) -> (ghost ne: Eq(Bool, i == j, false)) -> Eq(i64, I16s.get(n, I16s.set(n, a, i, v, lo, hi, vlo, vhi), j, lo2, hi2), I16s.get(n, a, j, lo2, hi2))  // law: a write leaves the other elements alone
fn F32s.round(x: f64) -> f64  // the nearest binary32 number, ties to even; an infinity from 2^128 - 2^103 on; NaN for NaN
type F32s(n: i64) : Own  // linear; `n` numbers of 4 bytes each, IEEE 754 binary32
fn F32s.new(n: i64, fill: f64, ghost nonneg: Eq(Bool, 0 <= n, true)) -> F32s(n)  // `n` elements `F32s.round(fill)`
fn F32s.len(ghost n: i64, ref a: F32s(n)) -> i64  // the length, at run time
fn F32s.get(ghost n: i64, ref a: F32s(n), i: i64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < n, true)) -> f64  // element `i`, as the `f64` equal to it
fn F32s.set(ghost n: i64, a: F32s(n), i: i64, v: f64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < n, true)) -> F32s(n)  // consumes `a`; element `i` becomes `F32s.round(v)`
fn F32s.drop(ghost n: i64, a: F32s(n)) -> Unit  // frees the array
axiom F32s.round_twice: (ghost x: f64) -> Eq(f64, F32s.round(F32s.round(x)), F32s.round(x))  // law: a rounded number stays as it is
axiom F32s.len_is: (ghost n: i64) -> (ghost a: F32s(n)) -> Eq(i64, F32s.len(n, a), n)  // law: the run-time length is `n`
axiom F32s.len_nonneg: (ghost n: i64) -> (ghost a: F32s(n)) -> Eq(Bool, 0 <= n, true)  // law: every array has `0 <= n`
axiom F32s.get_rounded: (ghost n: i64) -> (ghost a: F32s(n)) -> (ghost i: i64) -> (ghost lo: Eq(Bool, 0 <= i, true)) -> (ghost hi: Eq(Bool, i < n, true)) -> Eq(f64, F32s.round(F32s.get(n, a, i, lo, hi)), F32s.get(n, a, i, lo, hi))  // law: an element is a rounded number
axiom F32s.get_irrel: (ghost n: i64) -> (ghost a: F32s(n)) -> (ghost i: i64) -> (ghost lo1: Eq(Bool, 0 <= i, true)) -> (ghost hi1: Eq(Bool, i < n, true)) -> (ghost lo2: Eq(Bool, 0 <= i, true)) -> (ghost hi2: Eq(Bool, i < n, true)) -> Eq(f64, F32s.get(n, a, i, lo1, hi1), F32s.get(n, a, i, lo2, hi2))  // law: a read does not depend on the bound proofs
axiom F32s.get_new: (ghost n: i64) -> (ghost fill: f64) -> (ghost nonneg: Eq(Bool, 0 <= n, true)) -> (ghost i: i64) -> (ghost lo: Eq(Bool, 0 <= i, true)) -> (ghost hi: Eq(Bool, i < n, true)) -> Eq(f64, F32s.get(n, F32s.new(n, fill, nonneg), i, lo, hi), F32s.round(fill))  // law: a new array holds `fill` everywhere, rounded
axiom F32s.get_set_same: (ghost n: i64) -> (ghost a: F32s(n)) -> (ghost i: i64) -> (ghost v: f64) -> (ghost lo: Eq(Bool, 0 <= i, true)) -> (ghost hi: Eq(Bool, i < n, true)) -> (ghost lo2: Eq(Bool, 0 <= i, true)) -> (ghost hi2: Eq(Bool, i < n, true)) -> Eq(f64, F32s.get(n, F32s.set(n, a, i, v, lo, hi), i, lo2, hi2), F32s.round(v))  // law: a read of what was written, rounded
axiom F32s.get_set_other: (ghost n: i64) -> (ghost a: F32s(n)) -> (ghost i: i64) -> (ghost v: f64) -> (ghost lo: Eq(Bool, 0 <= i, true)) -> (ghost hi: Eq(Bool, i < n, true)) -> (ghost j: i64) -> (ghost lo2: Eq(Bool, 0 <= j, true)) -> (ghost hi2: Eq(Bool, j < n, true)) -> (ghost ne: Eq(Bool, i == j, false)) -> Eq(f64, F32s.get(n, F32s.set(n, a, i, v, lo, hi), j, lo2, hi2), F32s.get(n, a, j, lo2, hi2))  // law: a write leaves the other elements alone
```
