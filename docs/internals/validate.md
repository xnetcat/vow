# The check of the machine code

`crates/validate` compares the finished machine code of a program with the graph that the register allocator was
given. It runs in every build for x86-64 and ARM64: programs for Linux and macOS, programs that call C, and libraries. If the
two do not fit, the build ends with `E4120` and writes nothing.

It shares no code with `crates/backend`. It has types of its own for the graph, decoders of its own for both
machines, and works out by itself which registers a call destroys. `crates/backend/src/told.rs` fills in what it asks for.

## What it is told

- The graph of each function as it was before registers were allocated: blocks with parameters, instructions with
  operands and results, and how each block ends.
- The bytes of the program, and the address of each function and of each block.
- For each instruction of the graph that is more than a move: which bytes are its code, and the places (registers,
  words of the stack, constants) where the emitter took its operands from and put its results.

None of that is believed. A wrong place, address or range makes the check fail, as the code does not fit it then. Moves, saved
registers, spills, the start and the end of a function are not told at all: the validator finds them in the bytes.

## How it checks

It follows the code of each block and knows of each register and each word of the stack which value of the graph is in it.
A move copies that knowledge; a computation gives its result a new one; two exclusive ors that swap registers are
understood. Then it checks:

- **Operands.** In front of the code of an instruction each operand is in its place. The code reads no other register and no other
  word of the function's stack. It does not read an
  operand after it has written over it.
- **Calls.** Arguments and results are where the called function has them. Of a function of C that is the code in front of it. After the call only those registers are known that the
  code of the called function leaves alone, which is taken from the check of that function. For a function that is checked later, and for
  the runtime, it is what the convention says.
- **Jumps.** They go to the block that the graph names, also through a table. Where ways meet, a value is only in the places that
  it has on all of them; loops are gone through until nothing changes.
- **Memory.** Outside of the stack, code reads and writes the memory of the program only at the addresses of the loads and stores of the graph, as base, index,
  scale and distance, and as many bytes. All of a store has to be there, and of 64 bits the right value. In a library for x86-64 each has the segment of the library, and nothing else has it.
- **Conditions.** A jump, a choice or a result by a comparison of two integers of 64 bits asks what the graph asks, or the opposite with the two
  ways exchanged. Code that uses the flags of an earlier comparison finds those of the same operands.
- **The caller.** At each return the stack pointer, the return address and the registers of the caller are back, and nothing above the function's own
  part of the stack was written but its results.

Routines for vector loops have no graph. Their code is followed for the registers they destroy and for their use of the stack.

## What it does not check

- **What an instruction computes.** `add` instead of `sub`, or the wrong of two operands of a difference, passes as long as the registers fit. So do
  comparisons of floats, and conditions that code with jumps inside of one instruction works out.
- **The passes before.** The graph is taken as it comes from the optimiser.
- **Bounds.** A load or store is where the graph has it. That this is within the memory comes from the proof and the passes before, and is not checked again.
  Of a number with fewer than 64 bits that is stored, only the address and the size are compared. Vector loops may touch any memory.
- **The runtime**, and that a call to it goes to the right routine. The code between a program and C belongs to it. In a library, distances to its
  data are filled in after the check.
- **WebAssembly**, where the engine allocates registers, and `--no-opt` for x86-64, where values are on the stack only.

## How it is tested

`crates/validate/src/tests.rs` has small functions in bytes with one thing wrong. `crates/backend/src/faults.rs` lets the allocator or
an emitter make one mistake at one place: a value in another register, a register not saved, a move that is missing, moves in the wrong order,
a register missing from what a call destroys, a load 8 bytes further, `<=` for `<`. Two tests make such programs, run them, and count: of those that print something else, 95 in 100 have
to be found. They are `the_validator_finds_mistakes_of_the_compiler` in `crates/backend/tests/random.rs`, on random programs, and
`crates/cli/tests/validate.rs`, on the examples. `VOW_FAULTS=100` makes more of each kind.

One mistake of the past has a test of its own in `x86opt.rs`: the allocator asked which registers a call destroys with a function that did
not know the values with other names. It changes no byte of any program in `std/`, `bench/` and `examples/`, so tests that only run programs did not see it.

When the validator refuses a program that is right, `vow build --no-validate` builds it. That is a bug of the validator: it does not know an instruction or
a way to write code. The message has the function, the block, the instruction and the address.
