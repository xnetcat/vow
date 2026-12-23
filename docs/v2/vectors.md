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
- **What is read.** In a loop with one exit every access of the vector loop is one that the
  scalar loop makes, too. An access under a condition is made only if the same turn makes
  accesses below and above it without a condition (a stencil's middle), and a write under a
  condition becomes a read, a choice and a write only where the turn reads or writes that place
  anyway. In a loop with a second exit the vector loop may read elements behind the place where
  the scalar loop stops. It ignores them. One test in front makes sure that all the
  elements up to the counter's limit lie inside the memory, so that such a read can neither
  fault nor trap.

### Whether two arrays are the same

Every array has one owner, so two different owned arrays do not overlap. But the operand of
a load is an address, two `ref` parameters may be one array, and after inlining and with
two halves of one array the question is about parts, which ownership does not answer. The test
at run time answers all of these with four instructions for each pair of arrays, it moves
out of the outer loops with everything else that does not change there, and it is always
right. So nothing about ownership is handed down from the language. (The numbers are below.)

## Short loops and remainders

The number of turns is compared with the width first: a loop of fewer turns costs one
comparison and one jump more than before. With AVX2 the wide loop is followed by one of 16
bytes for what is left, if there is one, and then by the scalar loop. No
vector instruction is executed for fewer turns than its width.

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
stack.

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
