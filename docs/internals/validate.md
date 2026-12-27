# The check of the machine code

`crates/validate` compares the finished machine code of a program with the graph that the register allocator was
given. It does so for x86-64 and ARM64, for programs for Linux, macOS and Windows, programs that call C, and libraries. If the two do not fit, the build ends with `E4120` and writes
nothing.

What is not compared:

- a build with `--no-validate`;
- WebAssembly, where the engine allocates registers;
- x86-64 with `--no-opt`, where values are on the stack only;
- a program for x86-64 with a function that is too large for the optimising code generator, which has a limit of a million instructions and one for the size of a stack frame and of the
  program: all of it is made as with `--no-opt` then.

In each of these cases `vow build --counts` says that the code was not compared, and why.

It shares no code with `crates/backend`. It has types of its own for the graph, decoders of its own for both
machines, and works out by itself which registers a call destroys. `crates/backend/src/told.rs` fills in what it asks for.

## What it is told

- The graph of each function as it was before registers were allocated: blocks with parameters, instructions with
  operands and results, and how each block ends.
- The bytes of the program, and the address of each function and of each block.
- For each instruction of the graph that is more than a move: which bytes are its code, and the places (registers,
  words of the stack, constants) where the emitter took its operands from and put its results.
- For each instruction of the graph, which operands the code may leave out, and whether the result is one of them.
- Which kinds of steps its code has to have, with their width: a multiplication of 64 bits, an exclusive or, a count of zeros. `crates/backend/src/told/steps.rs` has them for
  each operation. Where the two machines or two ways to write the code differ, an entry has all kinds that would do.
- For each load and store the address as the graph has it, how many bytes, and what fills the rest of the register; the same address for an instruction that only computes one;
  for a comparison what it asks.
- Where the runtime keeps the size of the memory, the start of what belongs to a thread, and what it knows of the processor. That comes from the
  layout of the runtime's data and not from the code that reads it.
- For a sum that ends the program if its result does not fit, the address of the message.
- The registers that hold the same all the time (`x28` and `x29` on ARM64, `r15` on Windows), and how many bytes below the stack pointer belong to the program: 128 on
  x86-64, none on ARM64 and Windows.
- The routines of the runtime and the loops in vector instructions, numbered: where each starts, and in which registers it takes its operands and gives
  its result.

A wrong place, address or range makes the check fail, as the code does not fit it then. Two things are believed: the exceptions listed below, which come from the
operation and its constants, and the table of the routines, which comes from their definitions and not from what a call does. Moves, saved
registers, spills, the start and the end of a function are not told at all: the validator finds them in the bytes.

## How it checks

It follows the code of each block and knows of each register and each word of the stack which value of the graph is in it.
A move copies that knowledge; a computation gives its result a new one; two exclusive ors that swap registers are
understood. Then it checks:

- **Operands.** In front of the code of an instruction each operand is in its place. The code reads no other register and no other
  word of the function's stack. It does not read an
  operand after it has written over it.
- **What a result is made of.** While it follows the code of an instruction, the validator knows of each register, each word of the stack and the flags which operands
  went into it. A result has to be written on every way through the code, and all operands have to be in it. The same holds for what is stored,
  for the address of a store, and for the flags that a branch looks at. So code that is missing, that uses one operand twice, or that computes something and drops it is refused.
- **What the instruction is for.** The decoders say of each machine instruction what kind of step it is, and the validator knows of each register which of the kinds
  that the graph asks for went into it, on every way. Those of a result, of a store and of the flags of a sum have to be all there. So `add` for `sub` is refused, a multiplication or a bit count that is
  missing at the end though the steps before it have read all operands, and one of 32 bits in place of 64. Where an instruction only takes words of a vector to other places, each word of the result has to be the right one.
- **Whole words.** The result of a comparison and a float of 32 bits are made a whole word: of a register of which `setcc` wrote one byte, two bytes are no more than that. A division has the sign in the
  upper half of what it divides.
- **Constants.** An operand that is a constant has to be in the code: as the number in an instruction, as the scale of an address, as a zero register, or built in a
  register or loaded from the data of the program. A comparison may have the number next to it, because `x < 5` is `x <= 4`; which of the two it is comes under Conditions.
- **Pairs.** If one machine instruction loads or stores the words of two instructions of the graph, the first register is for the lower address.
- **Calls.** Arguments and results are where the called function has them. Of a function of C that is the code in front of it. After the call only those registers are known that the
  code of the called function leaves alone, which is taken from the check of that function. For a function that is checked later, and for
  the runtime, it is what the convention says. A call to the runtime goes to the start of the routine that the graph names, with all operands of that routine.
- **Jumps.** They go to the block that the graph names. A jump by a table is followed step by step: which numbers the comparison in front of it lets through, without a sign; that
  each of them has an entry; that the entry is read at the number times its size, with its width and its sign; and that it is added to the address of the table. The other numbers go to
  the last block. If the graph says that there are none, the code need not ask. Where ways meet, a value is only in the places that
  it has on all of them; loops are gone through until nothing changes.
- **Memory.** Outside of the stack, code reads and writes the memory of the program only at the addresses of the loads and stores of the graph, as base, index,
  scale and distance, and as many bytes. All of a store has to be there, and of 64 bits the right value. A load of
  fewer bits fills the register with zeros or with the sign, as the graph says, and a store of a float of 32 bits has made one of the value. An address that is only computed (`lea`, `add` with
  a shift) has the same parts. In a library for x86-64 each has the segment of the library, and nothing else has it. On Windows each is relative to `r15`.
- **Sums that do not fit.** A `+`, `-` or `*` that ends the program if the result is no `i64` has a jump on the overflow flag, or for a product on ARM64 on a comparison
  of the upper half with the sign of the lower one. The flags are of all operands, and so is the result. The way of an overflow leads to the routine that ends the program,
  with the address of the message of this sum, and the other way goes on.
- **The words of the runtime.** The size of the memory and the start of what belongs to a thread are read from where the runtime has them: register, distance and segment, load by load.
- **Bounds checks.** Only programs with an `axiom` of their own have them. The address is compared with the size of the memory, without a sign, and goes to the end of the program if it is not below.
- **Conditions.** A jump, a choice or a result by a comparison of two integers of 64 bits asks what the graph asks, or the opposite with the two
  ways exchanged. Code that uses the flags of an earlier comparison finds those of the same operands. If both sides are constants, the check works out the answer itself: the code may have the right
  side only.
- **Code for some processors.** Of a function that is there twice, with AVX2 and without, calls go to the first one. It compares the word of the runtime that says what the processor has
  with 0, and goes to the second one if they are not equal. The second one has no such jump.
- **Encodings.** The decoders know what the emitters write. Everything else is refused, also where a processor would ignore the difference: a field that has to be 0, a prefix that means nothing, an
  instruction that does not exist with that prefix.
- **The caller.** At each return the stack pointer, the return address and the registers of the caller are back, and nothing above the function's own
  part of the stack was written but its results. The same holds where the function jumps to another one at its end, and that one finds its arguments.
- **Registers that never change.** `r15` on Windows and `x28` and `x29` on ARM64 hold at each call and at each return what they held at the start.

Routines for vector loops have no graph. Their code is followed for the registers they destroy and for their use of the stack. They may not store through an address
of the stack that they did not make for themselves.

### Constants that are the same number

A value is known by a number of its own, and a constant by its value. On the first way into a loop two variables can both be 3, and then they look like one. That is
right for this way, but it must not become a reason to refuse the program. So the check does not depend on which of the two is meant:

- When a register gets a value that has the number of an operand, what is known of the operand stays, and the same is said of the new one.
- A comparison of two constants has an answer. Two such comparisons are the same question if they have the same answer, and else opposite ones. If the code asks something else, that shows on the
  ways where the numbers are not known. Blocks are followed again, with less knowledge, until nothing changes.

Without the first of these, `x < 9; z = y + 2; x < 9` in a loop that starts with `x = 3` and `y = 1` was refused for ARM64: `z` took the comparison away from `x`.

Knowledge is kept per block and dropped when the block is done, so memory grows with the size of a block and not with the number of ways into it.

### Where an operand may be missing

`loose` in `told.rs` has the whole list. An operand may be left out if

- it is a part of an address that is not there (0), or one that the operation does not have (some of `Arm`, `Lanes` and `Wide`);
- it is 0 and the operation is `+`, `-`, a shift, `|` or `^`, or the other operand of `*` or `&` is 0;
- both operands are constants, so the emitter has the result;
- both operands of a vector operation are the same;
- the condition of a choice is known, so one side is left out.

An instruction may have no code at all if its result is an operand that is in the same place already. A shift may have its count modulo the size of the word. A branch whose
ways all lead to the same block needs no comparison.

## What it does not check

- **All of what an instruction computes.** The kinds of its steps are compared, and nothing else of them. These pass:
  - `a - b` as `b - a`, a quotient the same way, and a choice with its two sides exchanged where the condition is not compared;
  - one step too many, and of several steps of the same kind all but one missing, such as one of the two `minsd` for the smaller of two floats on x86-64;
  - the numbers in a step: by how much an operand is shifted, and which bits are taken out or put in, inside of an instruction of ARM64 that does two things;
  - comparisons of floats, and conditions that code with jumps or a loop inside of one instruction works out, also if such a jump is missing: without the one of `f64.to_i64` on x86-64 a
    number that does not fit gives the wrong end of the integers;
  - the order of lanes of 32 bits and fewer. That there is a step that orders lanes is checked, and of words of 64 bits that `Wide` moves, which goes where;
  - the search in a table with SSE2 (`Act::Steps`), which is a loop, and a constant that fills a vector (`Act::Repeat`): of these only the operands are compared;
  - an instruction with a constant that leaves nothing to compute, such as a sum with 0.
- **That a number has an edge.** If the graph says of a `match` that there are no other numbers, the code asks nothing, and the check believes it.
- **Which end a bounds check has.** Any routine that ends the program will do, whatever it prints.
- **Addresses that are a sum in the graph.** `a + b * 8` that the graph has as two operations is two operations here, of which the first point holds.
- **Where a constant goes**, outside of addresses and comparisons. It has to be in the code of its instruction, but not as the right part of it.
- **The passes before.** The graph is taken as it comes from the optimiser.
- **Bounds.** A load or store is where the graph has it. That this is within the memory comes from the proof and the passes before, and is not checked again.
  Of an integer with fewer than 64 bits that is stored, only the address and the size are compared. Vector loops may touch any memory.
- **The runtime.** That a call goes to the right routine is checked, not what the routine does. The code between a program and C belongs to it. In a library, distances to its
  data are filled in after the check.
- **The builds that are listed at the start.**

## With the cache

`vow build` and `vow run` keep the finished program under a key that has the version of the compiler, the lowered program and all options, `--no-validate` among them. A program is kept only
if the check has accepted it, or if it is one of those that are not compared at all, such as with a function that is too large. So one that comes from the cache was compared when it was made if a
build without the cache would compare it. One that was built with `--no-validate` is another entry, and a build without that option does not take
it. The same goes for the results that `vow test` remembers. `--counts` makes the program again, as there is nothing to count otherwise. What protects the files of the cache themselves is in
[TRUST.md](../TRUST.md).

## How it is tested

`crates/validate/src/tests.rs` and `tests/exact.rs` have small functions in bytes with one thing wrong. `crates/backend/src/faults.rs` lets the allocator or
an emitter make one mistake at one place: a value in another register, a register not saved, a move that is missing, moves in the wrong order,
a register missing from what a call destroys, no code for an instruction, an operand in place of another, a wrong constant, the two registers of a pair exchanged,
the arguments of a routine exchanged, a load 8 bytes further, `<=` for `<`, flags of another comparison, a jump by a table that lets a number without an entry through, asks nothing, or asks with a sign, or that takes
another entry, a load that fills the register in the other way, a last step that is missing, the wrong side of a known condition, no last machine instruction in the code of one, two bytes taken of a comparison's result, a field that has to be 0 and is not, code for AVX2 that runs without it, another word of the runtime, a bounds check that lets the first address behind the memory through,
an address with another scale or distance, a sum that goes on if it does not fit or ends with another message, a stack pointer that is not given back. Two tests make such programs, run them, and count: of those that print something else, 95 in 100 have
to be found. They are `the_validator_finds_mistakes_of_the_compiler` in `crates/backend/tests/random.rs`, on random programs, and
`crates/cli/tests/validate.rs`, on the examples and some programs with sums that do not fit. `VOW_FAULTS=100` makes more of each kind. A third one makes them in programs for ARM64 and Windows, which it
does not run: there 95 in 100 of those that change the code have to be found.

`crates/backend/tests/small.rs` looks for right programs that are refused: loops whose variables are small constants that become equal. It builds them for the five native targets, with and without the optimiser,
and so do tests in `random.rs`, `simd.rs` and `vectors.rs` with the programs of those files.

One mistake of the past has a test of its own in `x86opt.rs`: the allocator asked which registers a call destroys with a function that did
not know the values with other names. It changes no byte of any program in `std/`, `bench/` and `examples/`, so tests that only run programs did not see it.

The check has a limit of its own: in `crates/backend/tests/bench.rs` a build of 3,000 functions with it may take 1.75 times the processor time of one without.

`vow build --counts` prints how many instructions were compared, and how many constants were found in the code. The number of constants that were not compared is
that of the exceptions above. With `--json` it prints neither.

`vow check --stack` makes the machine code to see how much stack it takes, and checks it, too, unless it has `--no-validate`.

When the validator refuses a program that is right, `vow build --no-validate` builds it. That is a bug of the validator: it does not know an instruction or
a way to write code. The message has the function and the address, and the block and the instruction if it is about one.
