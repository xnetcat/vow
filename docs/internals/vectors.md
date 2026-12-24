# The vector pass

The code is `crates/backend/src/vector.rs` and the files next to it. Which loops qualify is in
[`../VECTORS.md`](../VECTORS.md).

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
  maximum of floats with the rules of [`../FLOATS.md`](../FLOATS.md) (every NaN is one value, and `-0.0`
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

## How it works

The pass runs on the control-flow graph of a function after inlining, on the same graph for
all targets, and only looks at loops. A program in which none qualifies has the same machine
code as without the pass.

1. The loop's body becomes one expression graph without branches: a condition becomes a
   mask, and values that meet are chosen by it. Counters, reductions, invariant values and
   addresses are recognised in it.
2. Each value gets a width of lanes, from its interval and from which of its bits are used.
3. The graph is written as instructions on whole registers for each kind of vector the target
   has: 16 bytes with SSE2, 32 with AVX2, 16 with NEON and with Wasm's `simd128`. Loops that reduce something
   are unrolled, so that one addition does not wait for the one before, and with NEON all short ones.
4. If the estimated cost is lower than that of the scalar turns, the block with the vector
   loop goes in front of the scalar one.

The vector loop is one instruction of the graph (`Inst::Vector`), with addresses, invariant
values, the number of turns and the reductions so far as operands, and the turns done and the
new reductions as results. No other pass has to know about vectors, no vector register is
live outside of it, and calls and spills around it are those of integers. Inside, the
registers are given out in one pass over straight-line code; constants and invariant values
that do not fit are read from memory, and others are spilled to an aligned area of the
stack (on ARM64, with 32 registers, the body is copied less often instead). Loops that are the same up to their operands share one kernel, a routine of its own on all
targets: after inlining a program has many copies of the loop that copies a string.

### x86-64

Every program has the code for SSE2, which all processors have, where that pays, and the code
for AVX2. Which one runs is decided by one byte in the program's state. It is set at the start
by `cpuid` and `xgetbv` (the processor has AVX2 and the system saves the registers), only in
programs that have a vector loop. The test of it comes behind the test of the number of
turns. The AVX2 code uses VEX encodings only and ends with `vzeroupper`, so that no state
transition is paid. FMA is not used: it rounds once where the program rounds twice.

### ARM64

Every processor has NEON, so there is one version and no test for it. For lanes of 64 bits, where NEON often does not pay, a
"vector" can also be two general registers. [`arm64.md`](arm64.md#vector-loops) has both.

### WebAssembly

`simd128` is on by default: all browsers since 2023, Node, Bun and Deno have it. With `vow
build --no-simd` a module does not contain any of its instructions. A vector loop is a
function of its own in the module, which engines compile to fast code after a few calls.

### Tests

`crates/backend/tests/vector_shapes.rs` has every kind of loop named here with 0 to 70 turns, arrays
that overlap by any number of bytes, elements at both ends of the memory, counters at the ends of
the numbers, and loops that must stay as they are. `vectors.rs` makes random loops and near misses
of them. Each program gives in the interpreter, natively (on x86-64 with AVX2, without it, and compiled for SSE2
only; on ARM64 with NEON and with general registers only) and in Wasm the same output. `VOW_SEEDS=from..to cargo test -p vow-backend --test vectors --
--ignored chosen_seeds` runs more of them.
