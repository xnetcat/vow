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
  is below `0.0`). The sum and the product of floats are neither: their steps keep the order of the turns (below).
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

### Floats in the order of the turns

`Update::Chain` is a variable that takes steps with floats: `+.`, `-.`, `*.`, `/.`, `f64.min`, `f64.max`, each perhaps under a condition. The vector loop computes the operands
of the steps, takes the lanes out one after the other, and does each turn's steps with scalar instructions on a scalar variable. A step under a condition is a
choice between the old and the new value. So the same operations run in the same order as in the scalar loop, and a NaN or a `-0.0` goes the same way.

A step on `f32` is a step on `float` that is rounded. It becomes one instruction for binary32, without a rounding, only if the running value is a number of binary32 in
front of the loop and after the steps of every path through the turn. If one path leaves it unrounded, or it begins as any other `float`, the roundings stay where
the program has them (`links` in `graph.rs`).

This pays only if the rest of the turn takes longer than the steps, which wait for each other in both loops. `in_order` in
`vector.rs` estimates the cycles of both and wants a clear gain. `sum +. a[i]`, `sum +. a[i] *. b[i]` and the like stay scalar for that reason.

### Quotients

`quotient.rs` has the proof that a quotient of floats, cut off, is that of the integers, and the largest numbers for which that holds: 2^21 for floats of 32 bits, 2^50 with a margin for those of
64. A number that stays the same is one multiplication for each quotient, by a reciprocal that is rounded up. Vow rounds towards 0, as the conversion does. Divisions
of floats do not trap, so a divisor of 0 in a turn that does not divide does no harm. `least / -1` has a result only in the scalar loop.

An operand that nothing is known about is compared with these limits: once in front of the loop if it stays the same, else in each round (`Vop::LeaveAny`, with
AVX2 and in WebAssembly). If one is too large, the vector loop ends before the round has written anything, and the scalar loop goes on. Because the first number may be such a one, the loop
has to be long enough that what stands in front is less than about a sixteenth of it.

After the first number that is too large the scalar loop does all the rest, so the vector loop is not tried again. A short loop with such numbers in it still loses:
`sum +% a[i] / 1000` with every second number above 2^50 takes 0.70 ns instead of 0.35 for each of 40 numbers and 0.82 instead of 0.39 for each of 70. From 200 numbers on it takes
as long as without the vector loop. The scalar loop has the same instructions in both; only its short runs are slower behind the test.

A multiplication by a constant with the upper half of a product (what a scalar division by a constant is) takes about 20 instructions for four lanes, because AVX2 has only products
of 32 bits. So constants go through floats too, with the test.

### Shifts

Vow takes the number of a shift modulo 64, a vector instruction does not: from the width of a lane on it gives 0 or the sign. So the number is masked with 63, unless its interval says that it is
small, and with narrower lanes the difference is exactly what is wanted, but in WebAssembly, where the number counts modulo the width. NEON shifts to the right by shifting to the left by a negative number.
A loop that puts up to eight bytes into a word is short: with a shift in it, two whole rounds are the least.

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

(This and what follows is about loops; the end of this file is about straight-line code.)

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

With `Vectors::Avx2` (`--cpu avx2`) there is only the second body of each function, and scalar floats use the forms with three operands
in all of them. The start of the program then ends it with a message where the byte says no.

### ARM64

Every processor has NEON, so there is one version and no test for it. For lanes of 64 bits, where NEON often does not pay, a
"vector" can also be two general registers. [`arm64.md`](arm64.md#vector-loops) has both.

### WebAssembly

`simd128` is on by default: all browsers since 2023, Node, Bun and Deno have it. With `vow
build --no-simd` a module does not contain any of its instructions. A vector loop is a
function of its own in the module, which engines compile to fast code after a few calls.

## Vectors of the program

`std/simd.vow` and `std/simd32.vow` declare builtins that lower to `PrimOp::Simd` (`crates/ir/src/simd.rs`, which defines each operation lane by
lane) on values of the types `Ty::V128` and `Ty::V256`. There are three ways to run it, and `crates/backend/tests/simd.rs` compares them for every
operation on numbers at the edges, and on random programs:

- the interpreter runs the definition (`simd/meaning.rs`);
- `simd/scalar.rs` rewrites a program into one without vectors, in which each is two or four numbers of 64 bits. That is what
  runs with `--no-opt`, with `--no-simd`, and where accesses are checked;
- `simd/lanewise.rs` turns the operations into `Inst::Lanes` of `mir.rs`, whose meaning is `Lanewise`. What a target lacks is put
  together from what it has there, once for all targets; `x86opt/lanes.rs`, `a64opt/lanes.rs` and `wasmopt/lanes.rs` write the instructions.

On x86-64 a function with vectors has two bodies, for SSE2 and for AVX2, behind one entry that looks at a byte which the start of the
program sets. Only the second has registers of 32 bytes; elsewhere a `V256` is two of 16. Registers are assigned as for pairs.

The upper halves of the registers have to be cleared (`vzeroupper`) before code that uses SSE encodings. `x86opt/upper.rs` does that
where the last value of 32 bytes has ended, not at every call and return, so a function that uses them in one branch pays there only.
Behind the clearing, and in blocks without such values, registers are copied 16 bytes at a time: a copy of 32 may count as writing the
upper halves again.

A load gets its proof in the front end and loses it there: the back end sees an address, and knows only that all 16 or 32 bytes may be read.

## Straight-line code

`crates/backend/src/slp.rs` puts two values of 64 bits into one register. A pair is a value of the
graph with a class of its own (`Class::Pair`), and `Inst::Wide` computes one: two operations at once,
or two numbers put together or taken apart. The passes after it, the register allocator and the emitters
treat it as any other value; it is spilled to two slots of the stack.

The rules that keep the results the same are at the top of the file. In short: both members of a
group are in one block, so nothing is computed that was not before; each lane does what the scalar
instruction did; and the instructions of a block are put in an order in which each still follows what it
needs, which for an access to memory are all accesses that it may overlap and that do not both
read. If the members of a group need each other through anything between them, it is none.

Groups grow from seeds, against the flow of values: from two stores next to each other, from
the operands of one sum, from two variables of a loop, from two square roots. Each group's operands are
tried as groups. Then those are given up again that cost more than they save, counted in halves of an
addition and weighted with how often their blocks run. Two integers cost more to put together than
two operations save, so for them mostly copies and updates in memory qualify, and an update of two words by
one instruction each stays as it is. On ARM64 two words also stay apart that each round of a short loop changes in memory at
one address: there a pair takes longer than a word from a store to the next load.

In a block of more than 150 instructions the order is not only kept but used: the pass puts
square roots and divisions first, at most twelve at a time, with what they need. They take 13
to 20 cycles each, and a processor that finds them only when it has got there waits for them at
the end. In `nbody` this is worth 12%.

`slp/four.rs` runs after it on the body for AVX2 and puts pairs together in the same way: two pairs that go the same way become a value
of 32 bytes (`Class::Quad`). A function gets a second body for this only when all groups together save more than the choice of the body
and the clearing of upper halves cost, so most programs have none. Four sums over an array of 1024 numbers, written out, took 634
instead of 890 million cycles.

`slp/short.rs` puts four floats of 32 bits into one register, on x86-64 and ARM64. It runs late, behind `single.rs`, because only that pass knows which values have 32 bits. Its groups begin
with four stores next to each other. A group is computed where its last member was, so the graph needs no new order. What the four lanes have in common with nothing is put together by `SingleOp::Zip`
(`unpcklps`, `zip1`), one number for all lanes by the same. Divisions and square roots of such numbers are left out of the pairs of `slp.rs`, whose conversions cost more than
the pair saves. In WebAssembly there is no `single.rs`, so nothing has 32 bits there outside of vector loops.

`unroll.rs` writes out loops with a known number of turns before that. It walks through the
loop as it will run, with the numbers that are known: if every branch on the way is decided and
at most 512 instructions remain, their list takes the place of the loop. Stores that a later turn
writes again go away.

### What a machine has to provide

x86-64, WebAssembly and ARM64 have pairs. An emitter that turns `Traits::pairs` on needs

- **every `WideOp`** of `mir.rs`, with the bits that `Inst::FBin` and `Inst::FUn` give in each lane: `Min` and `Max` treat a NaN
  and the two zeros as the scalar ones do, and a product and a sum are never joined into one that rounds once;
- `Inst::Copy` of a pair, and `LoadAs` and `StoreAs` of 16 bytes (`Elem::Pair`) at any address, a multiple of 16 or not;
- **moves between blocks** of pairs in registers and on the stack, also in a circle. A pair on the stack has the places
  `Loc::S(n)` and `n + 1`; `Loc::P` is a pair of constants, which is made again at each use;
- registers: pairs share those of floats (`Machine::floats`). Where a call keeps only the lower half of some, as on ARM64,
  `Machine::halves` names them: they then count as kept for a float and as destroyed for a pair;
- costs: `cost`, `join_cost`, `splat_cost` and `lane_cost` in `slp.rs` are those of x86-64, which WebAssembly shares, with those of
  ARM64 where they were measured to differ ([`arm64.md`](arm64.md#pairs-in-straight-line-code)). They decide whether an integer in a
  general register is worth moving. The order in which square roots and divisions go first counts on a processor that
  starts one while others are under way and does not find them by itself; an Apple M4 does, so it is off for ARM64.

The saves around calls are another matter: `Machine::saves` in `ra.rs` turns them on, for an emitter that writes `Alloc::saves` out
around the instruction they belong to. x86-64 and ARM64 have them.

### Tests

`crates/backend/tests/straight.rs` has random straight-line code and loops with it: arrays that overlap,
chains with an odd operation, members that something else needs, and accesses, calls, output and an end
of the program between them. `short.rs` has the same for four floats of 32 bits.

`crates/backend/tests/vector_shapes.rs` has every kind of loop named here with 0 to 70 turns, arrays
that overlap by any number of bytes, elements at both ends of the memory, counters at the ends of
the numbers, and loops that must stay as they are. `vectors.rs` makes random loops and near misses
of them, and of loops with floats in their order (`chosen_sums`), quotients (`chosen_quotients`) and shifts (`chosen_shifts`). Each program gives in the interpreter, natively (on x86-64 with AVX2, without it, and compiled for SSE2
only; on ARM64 with NEON and with general registers only) and in Wasm the same output. `VOW_SEEDS=from..to cargo test -p vow-backend --test vectors --
--ignored chosen_seeds` runs more of them.

## AVX-512: a plan, not built

There is no code for AVX-512, because it could not be tested in every run of CI. The `ubuntu-24.04` machines of GitHub for public repositories are of several kinds, and nobody can ask for one.
[A count of December 2026](https://runs-on.com/benchmarks/github-actions-cpu-performance/) found 43 of 100 jobs on an EPYC 7763, which has no AVX-512. The EPYC 9V74, the EPYC 9V45 and the Xeons have it, though
not every virtual machine shows it. `qemu-x86_64` does not know these instructions, and Bochs emulates a whole computer, which has to be started first. None of the machines on which Vow was measured has them.

If a machine that has it is always there, a job can ask with the first two steps below, and has to fail, not pass, if the answer is no. Then:

1. **Which processor.** `cpuid` leaf 7: F (EBX bit 16), DQ (17), BW (30) and VL (31), all four, and `xgetbv` with the bits `0xE6` set: the system saves the mask registers, the
   upper halves of the first 16 registers and the other 16. `SysOp::Processor` gets one more bit, and `quick.rs` a row for each function.
2. **SHA-512** first: it stays in registers of 32 bytes. The schedule has two rotations and a shift for each of its two functions. With AVX2 a rotation is two shifts and an `or`; here it is one `vprorq`, and
   `vpternlogq` does two exclusive ors. So one such function takes 4 instructions in place of 9. The rounds themselves are scalar and stay, so the gain is at most the part that the schedule has.
3. **BLAKE3** next. A step of its mixing has two sums with three operands, an exclusive or and a rotation, twice: with AVX2 the rotations by 16 and 8 are a shuffle and those by 12 and 7 are three instructions,
   18 in all; with `vprord` 14. The 16 lanes of the state fill all 16 registers of AVX2, so words of it go to memory. 32 registers hold state and message. Sixteen blocks at a time double that once more, on processors that run
   registers of 64 bytes at the full rate.
4. **The end**: `vzeroupper` as today. It also clears what the registers 0 to 15 have above; 16 to 31 have no transition to pay.
5. **The check**: EVEX encodings have to be decoded, with their meaning, in `crates/validate`.

These are counts of instructions and no measurements. They also say where to begin without AVX-512: BLAKE3 takes 2.2 times the cycles of its C library, which has the same AVX2 ([`speed.md`](speed.md), 11).
