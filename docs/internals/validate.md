# The check of the machine code

`crates/validate` compares the graph of each function in front of the passes of the optimiser with the one behind them ([The passes](#the-passes)), and then the finished machine code of the
program with the graph that the register allocator was given. It does so for x86-64 and ARM64, for programs for Linux, macOS, Windows and FreeBSD, programs that call C, and libraries. If the two do not fit, the build ends with `E4120` and writes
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
- What it computes, in the words of the validator (`crates/validate/src/meaning.rs`): a difference, a choice by a comparison of floats, a vector from the
  lower halves of two. `crates/backend/src/told/meaning.rs` only translates the names of the graph and says nothing of the code.
- For each load and store the address as the graph has it, how many bytes, and what fills the rest of the register; the same address for an instruction that only computes one;
  for a comparison what it asks.
- Where the runtime keeps the size of the memory, the start of what belongs to a thread, and what it knows of the processor. That comes from the
  layout of the runtime's data and not from the code that reads it.
- For a sum that ends the program if its result does not fit, the address of the message.
- The registers that hold the same all the time (`x28` and `x29` on ARM64, `r15` on Windows on x86-64), and how many bytes below the stack pointer belong to the program: 128 on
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
- **What comes out.** The checks above say which operands and which kinds of steps are behind a result, and not what it is. So the validator also runs the code of each instruction, on a
  model of the processor that it has for that (`crates/validate/src/trial.rs`), and compares what is left with what the instruction means. More about that is
  [below](#the-trial).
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
  scale and distance, and as many bytes. All of a store has to be there, and what is written has to be the value of the graph or its lowest bytes. The result of a load is what was read and nothing made of it. A load of
  fewer bits fills the register with zeros or with the sign, as the graph says, and a store of a float of 32 bits has made one of the value. An address that is only computed (`lea`, `add` with
  a shift) has the same parts. In a library for x86-64 each has the segment of the library, and nothing else has it. On Windows on x86-64 each is relative to `r15`.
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
- **Registers that never change.** `r15` on Windows on x86-64 and `x28` and `x29` on ARM64 hold at each call and at each return what they held at the start.

Routines for vector loops have no graph. Their code is followed for the registers they destroy and for their use of the stack. They may not store through an address
of the stack that they did not make for themselves.

### The trial

For the code of one instruction the validator puts numbers in the places of the operands, runs it on its model of the processor up to its end, and looks at the result, at what was stored, and
at whether the program ended. That has to be what `meaning.rs` says for these numbers. It goes along jumps and through loops, also into code that is far away. The model is separate from the decoders above
and from the emitters. It knows the instructions that the emitters write, and code with another one is refused.

One rule finds all of these: operands in the wrong order, a step too many or too few, a shift by another number, lanes in another order, the wrong one of two sides, another comparison of floats, and
a jump that is missing inside of an instruction.

The numbers are chosen for the operation (`trial/tries.rs`), 2 to 14 for each:

- two rounds of random bits, each the opposite of the other, for operations such as `a - b`, `a ^ b` and shifts;
- for a comparison, equal numbers and those next to them, and for floats NaN on each side and both zeros;
- for a sum or a product that may end the program, the two ends of the integers in all pairs, so that it fits or does not fit on either side, and small numbers; for a product also one that just fits
  and one that just does not, whose upper half is 0;
- for a division, both signs, 0, `-1`, the least number, and pairs below and above 2^32;
- for a conversion to an integer, NaN, both infinities, and the numbers next to the ends of the integers;
- for lanes, different numbers in each lane, and those at which a lane is full.

An operand that is a constant keeps its value, and two operands that are the same value get the same number. For a branch by a comparison of floats, the trial looks at which block the code goes to.

This is a trial and no proof: code that is wrong only for other numbers passes. Results that are both NaN count as the same, whatever their bits.

These instructions have a jump in their code. The trial goes both ways for each of them, except where the table says who asks instead.

| Instruction | x86-64 | ARM64 |
|---|---|---|
| `f64.to_i64` | `jo` to the code for what does not fit, there `jp` for NaN and `ja` for the sign | no jump |
| `f64.floor`, `ceil`, `trunc` without AVX | `jo` | no jump |
| `f64.round` without AVX | `jae` | no jump |
| `==` and `!=` of floats as a result | `jnp` | no jump |
| a branch by `==` or `!=` of floats | a second jump, `jp` | no second jump |
| `/` and `%` by a variable | `je` for short numbers, `jne` for a divisor other than `-1` | `cbz` for 0, in builds that test for it |
| `+`, `-` and `*` that end the program if they do not fit, also in memory | `jo` | `b.vs`, for a product `b.ne` |
| a search in a table of 16 bytes with SSE2 | `jne`, a loop | no jump |
| a bounds check | `jae`, compared exactly | `b.hs`, compared exactly |
| `match` by a table or with three ways | compared exactly | compared exactly |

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

## The passes

`crates/validate/src/passes.rs` gets two graphs of each function: a copy that the backend makes in front of the loop passes (`mopt::begin`), and what the register allocator gets. So one comparison
covers `unroll.rs`, `lengths.rs`, `strength.rs`, `chain.rs`, `slp.rs`, `slp/short.rs`, `single.rs`, `near.rs`, `a64low.rs`, `tails.rs`, what `range.rs` finds out, and of `mopt.rs` all that runs there: `rotate`, `past_dispatch`,
`spread_dispatch`, `hoist`, `lower`, `number_values`, `legalize`, `combine`, `sink`, `fold_memory`, `thread`, `merge_args`, `switches`, `convert_branches` and those that only tidy up.

Each run of the new graph has to do what the run of the old one with the same arguments does: the same calls and system calls with the same arguments in the same order, the same bytes in the memory at
each of them and at the end, the same results or the same end of the program, and no more turns of a loop. It may read an address only where the old one has read or written it, or surely will before anything that can be seen.

How it goes (`walk.rs`): it goes through the new graph along the tree of dominators and lets the old one follow. At each branch of the new graph it notes what holds from there on, and the old one goes on as long as that says
where to. Where ways meet, the values of both graphs that are the same on all ways stay so, and one that is not gets a new name; it begins again with what turned out to be different, until nothing changes.

- **Terms** (`terms.rs`). A value is written in one form, whichever way it was computed: sums with factors, quotients by a constant however they were made, lanes as words, a load by what was stored there. The rules are of
  the validator. `rules.rs` builds random terms and compares each with what the operations give for numbers near all ends, one after the other, and tries the rule for quotients with each divisor and multiplier in
  turn. `bits.rs` compares two forms bit by bit where shifts, masks and exclusive ors are mixed.
- **Facts** (`facts.rs`). Between which numbers a term lies, and which comparisons hold, from the branches in front.
- **Memory.** A load gets what a store in front of it wrote only if both are at the same address, and passes a store only if the difference of the addresses says that they have no byte in common.
  A store needs, as a load does, that the old graph has used the address before or surely will before anything that can be seen: a store in front of its bounds check is refused.
- **Promises** (`settle.rs`). The optimiser lets a function know between which numbers its arguments and the results of its calls lie. Most functions are the same without that. For those that are not, each
  promise that they depend on is looked at at every call or every return, with what is promised to the function where that is. One that may be broken is taken back, and so is one that somebody who has to
  keep it was not asked about. The functions that depended on it are compared again without it. What a call may write is compared with what the called function does.

- **Checks.** What ends the program if it does not hold, such as a sum that has to fit, is asked in the same order in both. The new graph may ask something before the old one does if the old one asks the same on each way from there before
  anything else can be seen, or if it holds on the ways that do not ask. So a check may move in front of a branch or a loop.
- **Places where ways meet.** Words of the memory that were written in front of such a place, or that the old graph reads right behind it, are compared on all ways, and those that are the same are known behind it. If nobody says what a
  parameter is and it is as far from one of the old graph on all ways that are there, that is taken for a claim, and tested on each way like those that the passes make.
- **Sizes of values.** Each result has as many words as its instruction makes, and each operand as many as it takes (`wide.rs`), in both graphs. So a value of two words never stands for one of four.
- **Jump tables.** The code of a table with `exact` asks for no number without an edge. The new graph may have that only if the old one is at an exact table of the same number, or if the number is known to have an edge.

#### Loops

A block of the new graph with several ways to it has one state: the place where the old graph is then, which values of both are equal, what the memories have in common, and which facts hold. Three things are shown of it.

- **The same values.** Every way into the block that a run can take is compared with that state, those that lead back among them, and so is one that only turns up after the block was looked at, as in a loop with two entrances. What is not so
  on one of them is taken out of the state, and all that followed from it is done again. In the end the state holds on the first way in, and if it held at the start of a turn it holds at the start of the next one. So it holds at each turn, and
  what is known at a way out is what the last turn has left.
- **The same events.** Between two such places both graphs do the same calls and writes, give the same results, and stop in the same way.
- **The same end.** Each round trip of the new graph has an edge that leads back in the order in which its blocks are looked at, whatever entrances the loop has. On the way to such an edge the old graph has to have gone along at least one edge of its own
  since the new one was in that block. So if the new graph goes on for ever, the old one does, too. A block that says of itself that it goes on behind a value of the old graph (`Was::Behind`) does not count as such a step.

The argument asks nothing of the order of the entrances, so a loop with two of them that stays as it is passes. One where the passes changed which block begins a turn mostly does not, and the function gets fewer passes.
Where both ways of a branch of the old graph are brought together to go on behind it, no way may lead through a block that all ways go through once more: values behind the branch would be those of another turn.

It is told three things, and believes none: which block of the old graph a block with several ways to it was (or that it is where a loop is entered, `Was::Entry`), what a parameter that a pass has made is in values of the
old graph, and between which numbers the parameters of blocks lie. A wrong hint makes the comparison fail, or it is dropped.

It believes this:

- a value that is the length of something in the memory is not negative and at most 2^40 (`vow_ir::MAX_LEN`), since the program keeps its data so;
- the first 65,536 bytes of the memory are there from the start to the end (`vow_ir::INITIAL_MEMORY`), and it has less than 2^63;
- what a routine of the runtime and a vector loop may write, and that two vector loops do the same if their descriptions are equal.

### If it cannot follow

Two graphs that do the same can be too different for this. Then the backend makes the function again from the copy, with fewer passes: first without those that copy blocks or make pairs, then also without those that move
code, then only with what code generation needs, and at last with that and without anything that it is told of other functions. The last two have the blocks of the copy. If the walk does not get through them either, `direct.rs` compares them one by one, without a word about the ways through
them and without facts: each block has to do the same with the same values, and go on to the same blocks. All functions of `apps/vgrep`, `vjq`, `vdiff` and `vreplace` pass this comparison alone if they are made in this way. If a
promise cannot be shown and a function does not do without it, that function is made again and its passes are told nothing. Then it has to be the same without any promise, or it gets fewer passes, too. Its callers have been made by then: if it destroys a register now that it did not destroy before, the whole
program is made again.

There are two ways to fail, and they end differently if the last try fails, too.

- **A difference**: the comparison came to an end and a value, an address, an event or an edge is not what it was. The build ends with `E4120` and writes nothing. With the fewest passes the two graphs are so close that each difference is a mistake of the compiler or
  of the validator.
- **Nobody knows**: the comparison was given up, since the function is too large or a fault of the validator itself stopped it. The function is built as it is, `vow build` says on stderr how many of them there are (`--json` has them as `not_compared`), its callers may rely on
  nothing that it promises, and the program is not kept in the cache. A right program must not be refused for its size. What was seen to be wrong is never built.
  The last try still runs what code generation needs (`legalize`). If that comparison is given up, too, a mistake in there is in the program and this check has not seen it.

The limit counts steps and not seconds: 8,000,000 for a function and 4,000 more for each instruction and each end of a block, in the copy and in the finished graph, so a program gives the same code on each machine. Each term that is made or looked at, each fact that is asked and each instruction that is followed costs steps.
In the build of a release a panic of the validator is caught and counts as the second way; in the tests it ends the build.

So a mistake of a pass that changes what a function does gives a function without that pass, and one of the checker costs speed in one function. `vow build --counts` says which functions have fewer passes, those whose passes are told nothing among them, and where the check stopped. In 119
programs of `examples/`, `apps/` and `bench/` these are 12 of 5,752 functions for x86-64 and 12 of 5,548 for ARM64, and none is too large to be compared. None is in the programs that `bench/run.py` compares with C. What is left:

- `calendar.day` and `mont.prepare` get a promise about their arguments that cannot be shown where they are called. They are made again without it;
- `checksum.shorter`, a loop that is written out to more than a thousand instructions, and `vdu.start` take too many steps;
- in `vdiff.row` the passes know of a call that it never returns, which the check is not told;
- in `answer` of `examples/chat.vow`, `tls.record`, `http.attend`, `shared.use`, and `main` of `examples/handlers.vow` and `examples/samples.vow` a number is the same and was not found to be.

## What it does not check

- **An instruction for all numbers.** The trial runs it for some. A mistake that shows at one number in the middle of the integers only passes.
- **What the compiler knows of numbers.** That both operands of a short division are below 2^32, that the operand of a count of zeros is not 0 where the graph says so, that a count for lanes is less than their
  bits, that a mask has whole bytes, and on ARM64 that no divisor is 0, unless the program has an `axiom` of its own. The trial takes no other numbers there.
- **Which NaN a result is.**
- **A choice behind a comparison of two numbers that are known on the only way there.** It is checked which side it takes, and its code is not run.
- **Vector loops.** They have no graph, so nothing says what they compute.
- **That a number has an edge.** If the graph says of a `match` that there are no other numbers, the code asks nothing, and the check believes it.
  `simplify` makes such tables before the copy, so if it is wrong about that, nobody finds it: both graphs say the same. Where a graph says so first (`exact` in `mir.rs`) the number of ways could be kept, and compared with the edges at
  the copy. That would find an edge that got lost before. It would not find a table that `simplify` or another pass wrongly says it of.
- **Which end a bounds check has.** Any routine that ends the program will do, whatever it prints.
- **What comes before the passes.** Lowering, the passes over the program (`opt.rs`), building the graph, the inliner and `simplify` in `middle.rs`, `thin.rs`, `same.rs`, the loops that `vector.rs` makes,
  operations on vectors in lanes (`simd/lanewise.rs`) and `a64twins.rs`. The copy is made behind these. Some rules of `mopt.rs` run there, too: a mistake in `convert_branches` shows only where it changes
  something behind the copy. For a vector loop the check would need the scalar loop as a second description of the routine: what one turn does to each running value and each element, and that so
  many turns at once give the same.
- **The passes for WebAssembly.**
- **Bounds.** A load or store is where the graph has it. That this is within the memory comes from the proof and the passes before, and is not checked again.
  Vector loops may touch any memory. To check the bounds, each load and store would have to name the condition that was proved for it: the checkers would hand on the address, the size and the `where` with each access, lowering and
  the inliner would keep them as an assumption in the graph, and the comparison above would show each access of the graph from the assumption and the branches in front of it. The proof itself would stay with the checkers.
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

`crates/validate/src/tests.rs` and the files in `tests/` have small functions in bytes with one thing wrong; `tests/tries.rs` has those that only the trial finds. `crates/backend/src/faults.rs` lets the allocator or
an emitter make one mistake at one place: a value in another register, a register not saved, a move that is missing, moves in the wrong order,
a register missing from what a call destroys, no code for an instruction, an operand in place of another, a wrong constant, the two registers of a pair exchanged,
the arguments of a routine exchanged, a load 8 bytes further, `<=` for `<`, flags of another comparison, a jump by a table that lets a number without an entry through, asks nothing, or asks with a sign, or that takes
another entry, a load that fills the register in the other way, a last step that is missing, the wrong side of a known condition, no last machine instruction in the code of one, two bytes taken of a comparison's result, a field that has to be 0 and is not, code for AVX2 that runs without it, another word of the runtime, a bounds check that lets the first address behind the memory through,
two operands of a difference, a quotient or a shift exchanged, another comparison of floats or another answer for NaN only, another shift inside of an instruction of ARM64, lanes from
the other half or the other operand, a machine instruction that is there twice or not at all, a jump missing inside of an instruction,
an address with another scale or distance, a sum that goes on if it does not fit or ends with another message, a stack pointer that is not given back. Two tests make such programs, run them, and count: of those that print something else, 95 in 100 have
to be found. They are `the_validator_finds_mistakes_of_the_compiler` in `crates/backend/tests/random.rs`, on random programs, and
`crates/cli/tests/validate.rs`, on the examples and some programs with sums that do not fit. `VOW_FAULTS=100` makes more of each kind. A third one makes them in programs for ARM64 and Windows, which it
does not run: there 95 in 100 of those that change the code have to be found.

The rules of the passes have three tests of their own in `crates/validate/src/passes/`.

- `every.rs` goes over all rules. Each place in `terms.rs`, `bits.rs` and `facts.rs` that gives a term in another form is written in `rule!(..)`, which counts in tests how often it was used. Random terms, questions and facts about numbers near all ends are
  put together, and each answer is compared with what the operations give. The test fails if a rule was used less than 500 times, and if a line of these files returns something and has no mark. `VOW_RULES=n` makes n times as many.
- `graphs.rs` makes random graphs with loops, jump tables, calls, memory, pairs, lanes and floats of 32 and 64 bits, changes them in right and in wrong ways, with true and with wrong hints, and runs both for many arguments where the check says that they are the same. One more test does so for programs of several functions with promises, and a third
  one gives it graphs that are broken in themselves: none with a missing block or value, an empty table or a wrong number of arguments may pass. `VOW_GRAPHS=n` tries n seeds, and `VOW_GRAPHS_FROM` says where they start.
- `large.rs` has graphs that grow in one direction: rows of one operation, whole numbers of each other, stores, calls, branches, loops behind each other and in each other. Each comparison has to come to an end within the limit and with the stack of a
  thread. `VOW_LARGE=n` makes them n times as large.

`crates/validate/src/passes/tries.rs` has pairs of small graphs. Each pair that does not do the same is tried with many wrong hints, too. `crates/backend/src/faults/passes.rs` has 56 mistakes of the passes: a wrong multiplier for a
division, a load that passes a store or a test, a store that is gone, a call that is there twice, a loop with a turn less, two lanes exchanged. `it_finds_mistakes_of_the_passes` in `crates/cli/tests/validate.rs` plants them in
the examples and some benchmarks. A mistake counts as found if no program with it comes out, and of each kind at least one has to be found. Nine kinds find nothing or one single place to change in these programs, since `simplify` has done all of it
before the copy is made; `a_wrong_rule_is_found_where_no_program_needs_it` gives a small graph for each of them to the pass itself. One of these, two questions that become one (`ranges`), is not followed at all: a function
where that happens behind the copy has fewer passes.

`crates/backend/tests/small.rs` looks for right programs that are refused: loops whose variables are small constants that become equal. It builds them for the five native targets, with and without the optimiser,
and so do tests in `random.rs`, `simd.rs` and `vectors.rs` with the programs of those files.

One mistake of the past has a test of its own in `x86opt.rs`: the allocator asked which registers a call destroys with a function that did
not know the values with other names. It changes no byte of any program in `std/`, `bench/` and `examples/`, so tests that only run programs did not see it.

`it_finds_the_mistakes_of_the_review` in `crates/cli/tests/validate.rs` has a program for each of eight mistakes that the first version of this check let through (`crates/cli/tests/passes/`): none may be missed.
`a_program_that_took_long_to_compare_does_not` builds one of 63 lines that took 82 s.

`hot_programs_keep_all_their_passes` builds the programs that `bench/run.py` compares with C, and the tuned ones, for both processors and for AVX2. None of their functions may have fewer passes.
`programs_with_fewer_passes_do_the_same` in `crates/backend/tests/random.rs` and its like in `loops.rs` make random programs with each of the four levels, as if the check had refused all functions, and once as if all comparisons had been given up, and run them.

The check has a limit of its own: in `crates/backend/tests/bench.rs` a build of 3,000 functions with it may take 1.75 times the processor time of one without.

`vow build --counts` prints how many instructions were compared, which functions have fewer passes and why, and how many constants were found in the code. The number of constants that were not compared is
that of the exceptions above. With `--json` it prints neither.

`vow check --stack` makes the machine code to see how much stack it takes, and checks it, too, unless it has `--no-validate`.

When the validator refuses a program that is right, `vow build --no-validate` builds it. That is a bug of the validator: it does not know an instruction or
a way to write code. The message has the function and the address, and the block and the instruction if it is about one.
