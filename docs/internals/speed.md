# Speed of the standard library and of scalar code

This part made the sort, the maps, the text functions, the allocator and the scalar code of the
optimiser faster, by measurement. It says what a program can count on, what the numbers are,
and what was tried and left out. [`../LIBRARY.md`](../LIBRARY.md) and [`../IO.md`](../IO.md) describe the libraries themselves. Times on this page were measured on 23 to 26 December 2026 unless it says otherwise.

## 1. What changed for a program

Nothing that worked before works differently, and nothing that was proved is no longer proved. There
are no new axioms. New are two functions of `std/sort.vow`: `sort.stable` and `sort.stable_sorted`.

One thing costs more: `text.sort` takes memory for four numbers per string while it runs (section 4).

```vow
import "std/sort.vow";
import "std/text.vow";
import "std/vec.vow";

type Run { run(points: i64, name: i64) }

fn more_points(a: Run, b: Run) -> Bool { b.points <= a.points }

proc main() {
  // Runs with as many points stay in the order in which they came.
  let v = vec.push(vec.push(vec.push(Run, vec.new(), Run.run(3, 1)), Run.run(5, 2)), Run.run(3, 3));
  let v = sort.stable(v, more_points);
  io.print_i64(vec.fold(v, 0, fn(n, r) => n * 10 + r.name));
  vec.drop(v);
  let words = text.words("pear apple fig apple");
  let words = text.sort(words);
  let line = text.join(words, " ");
  text.drop_list(words);
  std.print_line(line);
}
// prints: 213
// prints: apple apple fig pear
```

## 2. Sorting: `std/sort.vow`

`sort.vec` was a heapsort, proved to end in order. It jumps through memory and decides every
step by a comparison that the processor cannot predict. Now it is a quicksort:

- *The division has no branch that depends on the elements.* Each one is exchanged with the border
  of the smaller ones, and the comparison only decides whether the border moves.
- *Its order is not proved but checked.* A look at every two neighbours of the result is a proof that all
  are in order (`sort.check`). If one pair is not, the heapsort follows, whose proof stayed. So
  what `sort.sorted` returns is as strong as before: the result is ordered, and it is the argument after a
  list of exchanges.
- *Its work is limited.* `sort.quick` gives up after about twice the comparisons that good pivots need
  (`sort.budget`), and the heapsort does the rest. An input made against the pivots is among the tests.
  The smaller part is sorted first, so the stack holds at most log2 n calls.
- *Eight elements or fewer go through a sorting network* (`sort.few`), a fixed list of pairs. The comparison of a pair decides a
  position and not a branch, and most pairs do not wait for the one before. Five million random numbers take 1.46 Gcycles where
  insertion took 1.67, with half the wrong guesses of the processor.
- Input that is in order takes n comparisons, input in the opposite order 2 n and one pass of exchanges, and many equal
  elements are taken out together.

`sort.stable` keeps the order of equal elements. It merges in place with exchanges only, so the proofs hold
for it as well and it allocates nothing, but it needs O(n log n log n) exchanges. For a million pairs of numbers it takes
1480 cycles per element, `sort.vec` 137 and Rust's stable sort, which takes memory, 170. Where that matters, sort with
`sort.vec` by a number of the place after everything else (`sort.both`).

`sort.by_key` sorts by a number: it counts the elements by the highest eight bits in which they differ, exchanges them into 256 parts
(`sort.deal`), does the same with parts of more than a thousand, and leaves the rest to `sort.quick`. All of it is exchanges, so
the proof is the same look at the result with the same heapsort behind it. Rust's `sort_unstable` is a tenth faster on five million
random numbers. It keeps one element outside of the vector while it moves others, which is no exchange.

`par.sort` sorts its pieces with `sort.vec`, so it is faster too. On one processor it is now slower than `sort.vec`.

## 3. Maps: `std/map.vow` and `std/intmap.vow`

The layout stayed: keys and values in two vectors, in the order in which they came, and an index of
slots of 8 bytes, each with the number of a key and half of its hash, at most three quarters full. What
changed is the search (`table.probe`):

- One comparison without sign tells whether the hash in the slot is the right one and the number is in range.
- A search that fails says where the free slot is. An insertion used to search again for it.
- The index grows from the hashes that it holds: keys are not hashed again, and not looked at.

Updates take 0.82 to 0.85 of the cycles of before, insertions 0.92 to 1.00, hits 0.93 to 0.97, and
misses and removals 0.91 to 0.99, for maps of 100 to a million numbers.

**Against the C port of the `maps` benchmark Vow stays behind.** That port keeps key and value in the slot itself:
one access to memory finds them, where a map that keeps an order needs one for the number of the key and
another for the key, and only then. A model in C with this library's layout takes as long as the Vow program. The
order is part of what `map.fold` and `map.each` promise. Rust's `HashMap`, with a hash that resists attacks, takes longer than
Vow's map (section 7).

### Keys that an attacker chooses

Both hashes take a secret that each process draws when it starts ([LIBRARY.md](../LIBRARY.md#stdmapvow-and-stdintmapvow)): strings
go through SipHash-1-3 with two of its words as the key, as in Rust's `HashMap`, and numbers through
`a = x + s0; b = (a ^ a >>> 32) * (s1 | 1); h = (b ^ b >>> 32) * (s2 | 1)`. Whoever chooses keys without
seeing the secret cannot tell which of them share a slot. Before, the hashes were fixed and 100,000
numbers chosen to start at one slot took 16 seconds to put into a map; 100,000 numbers made in the same way
for a secret that is known (the interpreter's) take 0.08 seconds natively, with making them and starting the
process (`crates/lower/tests/hashes.rs`). In the interpreter, 1,500 such keys take 65 times the steps of other
keys under the secret they were made for, and the same steps as other keys under another one.

Instead of a secret, a hash that is fixed could be made safe by the structure around it:

- *Buckets that become trees* (Java's `HashMap`): an attack then costs a search in a tree, `O(log n)` with
  a miss of the cache at each level, instead of `O(n)`. But this table has no buckets: linear probing
  shares a run of slots among keys of different homes. It would need chains, which cost a pointer and a
  miss more for every key, attacked or not, an order of the keys, and a balanced tree with removal whose
  bounds, ends and frees are all proved: more than `std/table.vow` is now.
- *Cuckoo hashing* finds a key in two places at most, but an insertion can go round in a cycle and then
  needs other hash functions, so it needs randomness anyway; with fixed ones an attacker makes the cycle.
  Robin Hood probing makes the runs even but not shorter when all keys have the same home.

The secret costs almost nothing in the common case and no proof, so it was taken.

What is known about the two functions:

- SipHash was made to be a pseudo-random function of its key (Aumasson and Bernstein, 2012); SipHash-1-3 has
  fewer rounds than the SipHash-2-4 of the paper and so less margin. No collision that holds for every key is
  known, and finding one would be an attack on SipHash itself. MurmurHash2 and 3 and CityHash64 have such
  collisions ([Aumasson, Bernstein, Boßlet](https://martinbosslet.dev/en/blog/2012/breaking-murmur-hash-flooding-dos-reloaded/));
  [wyhash and rapidhash](https://liams.website/articles/seed-independent-collisions-on-wyhash-and-rapidhash)
  have them while their secret is the published default; and [foldhash and several other hashes built on
  products](https://thomasahle.com/blog/adversarial-examples-for-hashes/) have pairs that collide for every
  seed. These are the reasons for SipHash here; it also needs only additions, rotations and exclusive ors of
  64 bits, where the fast ones need the 128-bit product, which Vow does not have.
- The mix of numbers is not cryptographic. It is a bijection, so two numbers never have the same hash, and
  the last product by a random odd number gives two different inputs to it the same high `k` bits with a
  probability of about 2/2^k (Dietzfelbinger and others, 1997), as long as they differ in their low 32 + k bits.
  That is a bound for pairs, which is not enough for linear probing in theory: Pătraşcu and Thorup (2010) give
  inputs where products and shifts make linear probing slow, and 5-wise independence is what suffices. What
  holds is tested: over 64 secrets, 46 families of numbers with a structure (numbers in a row, multiples of
  every power of two from 2 to 2^52, pointers, floats, grids, the same number in both halves) give searches as
  long as a random function does, within 6% on average and 1.5 times in the worst secret, and so do 9 families
  of short strings. A first version without the shift before the first product failed this: under the worst of
  256 secrets, multiples of 2^48 plus one took 59 slots per search instead of 2.4, since a product moves no bit
  downwards. No collision of slots that holds for every secret is known, but the mix was not
  analysed further than this.
- Time tells which keys share a slot. Someone who can time a great many operations of one process finely may
  learn enough about the mix of numbers to choose keys that collide; for SipHash that would again be an attack on
  SipHash. Where numbers come from strangers and that matters, use `std/map.vow` with their digits.

The secret is no protection when it is shown: a program that prints `table.mix` of something, the index of a map, or
a word of the secret gives it away. `table.secret0` and the others are ordinary functions of the library that a
program can call; nothing stops one from printing them. Iteration is in the order of insertion, so it shows nothing.

What it costs, at the median of interleaved runs on a machine that others used heavily (load 13 to
50, which moves single runs by 10%): `maps` natively 2122 against 2110 million cycles at the median of 100 runs
(+0.6%, 1.4% fewer instructions), in Wasm 3526 against 3483 at the median of 40 (+1.2%, 0.7% more instructions);
a second set with the final compilers gave 2022 against 2084 natively (40 runs) and 3261 against 3244 in Wasm (16);
`wordcount` has its own table and its executable and module are the same bytes as before.
Maps with short strings as keys pay for SipHash, which is not in `bench/apps/maps`: a program that makes 5 million
updates of a map with 30,000 words of 4 to 10 bytes as keys runs 21% more instructions natively (1900 against 1573
million, 65 more per update) and 19% more cycles at the median of 30 runs (3379 against 2850 million); in Wasm 7% more
instructions with Node's own, and the same cycles within the noise (5072 against 5058 at the median of 12). The
hash before was FNV-1a over the bytes and a fixed mix, which costs less for short texts and nothing against
collisions.
`bench/results/maps.json` has the runs.

What such keys cannot do is break anything but time: all that is proved holds for them.

### Other input from strangers

Each measured in steps of the interpreter at sizes from 500 to 4000 that double (`crates/lower/tests/strangers.rs`),
where steps that grow fourfold per doubling show work that grows with the square of the size:

| What | Before | Now |
|---|---|---|
| `http.query` of a target `/?a&a&..` without `=`, up to the 8 KiB of a first line | 4.2 million steps for 4000 parameters, squared: each searched to the end for `=` | 172,000, linear: the search stops at the `&` |
| `std/ui.vow`, children with keys that the fixed hash put into one slot | 352 million steps for 4000, squared | 640,000, linear: the slot comes from `table.mix` |
| `std/ui.vow`, children with one key | 41 million for 4000, squared: each searched past all that were used | 564,000, linear: only the first child of a key is in the table, as the documentation of `html.key` allowed |
| `html.key_text` | the 64-bit FNV-1a hash of the text: texts can be made to have the same key | SipHash with the secret |
| `json.parse` | linear: 270 steps per member of 25 bytes; numbers that are hard to round about 1700 steps each, a bounded number | the same |
| `text.split` and `text.find` | steps that grow with the length of the text times that of the separator | the same: linear in the text for a separator of the program's; when a stranger chooses both, use a separator of bounded length |
| `html.add` | copies the child into the parent, so a tree as deep as it is large costs the square of its size | the same; a view that nests what strangers send should bound the depth |
| Fields of HTTP | at most 100 fields and 64 KiB, each read once, `http.get` goes through them | the same |

The server reads a message within `http.limits()`: a first line of 8 KiB, fields of 64 KiB together and at most
100 of them, a body of 1 MiB, 10 seconds without a byte and 60 for a message. A connection takes one thread of
`http.serve` from the first byte of a request to the end of its answer; one on which nothing comes takes none. So as many
clients as there are threads that each send a byte every 9 seconds keep the server busy for a minute per message;
nothing here stops that. Put a proxy in front that buffers requests.

## 4. Text: `std/text.vow`

Cycles for each of a million numbers of up to nine digits, one per line, and the peak memory in MB.
The first column of each pair is this library before, the second one now.

| Operation | before | now | Rust | memory before | now | Rust |
|---|---:|---:|---:|---:|---:|---:|
| append a number and a newline | 126 | 104 | 111 | 26 | 9 | 11 |
| the same, then `text.lines` | 333 | 275 | 312 | 84 | 84 | 65 |
| the same, then `text.split` | 404 | 295 | 291 | 84 | 84 | 65 |
| lines, then `text.parse_i64` | 361 | 311 | 334 | 84 | 84 | 65 |
| lines, then `text.sort` | 9696 | 1557 | 3164 | 84 | 130 | 76 |
| lines, then `text.words` | 350 | 302 | 318 | 84 | 84 | 65 |
| lines, then `text.join` | 356 | 299 | 329 | 112 | 95 | 75 |
| `text.find` of a word that is not there | 206 | 111 | 114 | 26 | 9 | 11 |
| append ten single bytes | 78 | 55 | 42 | 26 | 10 | 11 |
| append ten bytes at once | 18 | 10 | 17 | 26 | 10 | 12 |
| print a number (`io.print_i64`) | 87 | 88 | 128 | 0.2 | 0.2 | 2 |

- **`text.sort`** merged linked lists and compared strings byte by byte. Now it sorts numbers: seven bytes of each string
  and how many there were. Only strings that are the same so far are looked at again, for their next seven bytes, so
  no two strings are ever compared. It is stable, and long common beginnings do not make it slow: the time is
  O(n log n) and, for each seven bytes that strings have in common with others, no more than that again.
- **`text.find`** goes over eight places at a time where the first and the last byte of the word do not stand together.
  Its worst case is as before: the length of the text times that of the word.
- **`text.find_byte`** (and so `text.lines`) and **`text.compare`** go over eight bytes at a time.
- **`Str.from_i64`** counts digits by comparing with powers of ten; dividing took a third of its time.

## 5. Memory

A string or vector that is full moves to a block twice as large. While it is the last block
in the heap, and nothing free is large enough, it now grows where it is (`rt.extend` in
`crates/lower/src/rt.rs`). The bound on the heap that the module comment argues for holds as before. With threads
it is not done, since they share the end of the heap.

Peak memory in MB and cycles per element:

| | n | before | now | Rust | cycles before | now | Rust |
|---|---:|---:|---:|---:|---:|---:|---:|
| vector of `i64` | 1,000,000 | 16.0 | 8.0 | 9.6 | 11 | 6 | 5 |
| | 1,600,000 | 30.0 | 14.0 | 14.1 | 12 | 6 | 5 |
| vector of strings | 1,000,000 | 38.5 | 38.5 | 55.2 | 103 | 113 | 161 |
| | 1,600,000 | 62.8 | 62.7 | 87.2 | 115 | 117 | 159 |
| map from `i64` to `i64` | 1,000,000 | 48.0 | 48.0 | 52.9 | 346 | 302 | 685 |
| | 1,600,000 | 94.0 | 94.0 | 52.8 | 403 | 369 | 724 |
| map from strings to `i64` | 1,000,000 | 64.0 | 63.9 | 128.8 | 735 | 702 | 3384 |
| | 1,600,000 | 124.0 | 124.0 | 128.6 | 841 | 817 | 3232 |
| string of numbers | 1,000,000 | 14.0 | 5.6 | 7.5 | 77 | 67 | 81 |
| | 1,600,000 | 26.0 | 9.6 | 11.5 | 81 | 69 | 75 |

A map is at its worst just after it has grown: three blocks of twice the size, and the old ones between them.

### Pages of 2 MB

On Linux the heap asks for pages of 2 MB (`MADV_HUGEPAGE`). When memory is scattered, the kernel looks for one while the program waits, and may find none. So the heap touches the first page of
each 2 MB that it grows by itself, takes the time (`rdtsc`, on ARM64 `cntvct_el0`), and asks `mincore` whether the whole 2 MB are there. One that came as small pages, or two in a row that took
more than 4,194,304 ticks (1 to 2 ms), and it asks no more (`MADV_NOHUGEPAGE`). After 2^35 ticks, 9 to 17 s, it tries once more, when it grows the next time; then one slow page is enough
to stop. No file under `/proc` or `/sys` is read, and a container or a kernel without large pages is like one that has none to give.

A program whose heap grows by little, as by the nodes of a tree, got no large pages on x86-64: it made just as much memory usable as it needed, never 2 MB at once. Now it takes a quarter more than
it needs, at most 64 MB, as on ARM64. That is only address space until it is used. If the system refuses it (`ulimit -d`), the heap asks for what it needs. Trees of 512 MB in nodes of 32 bytes
(8 virtual processors of an AMD EPYC, Linux 6.8, load 4 to 6, the range of several runs in turn):

| | before | now |
|---|---:|---:|
| time on the processor | 665 to 816 ms | 300 to 458 ms |
| cycles in the kernel | 1,270 M | 240 M |
| page faults | 131,079 | 11,505 |
| memory in large pages | 0 | 481 MB |
| instructions of the program | 2,130.9 M | 2,130.8 M |

The search in vain itself was not measured, since no machine with such memory was at hand. `crates/cli/tests/large_pages.rs` runs programs with large pages switched off for the process, and under a tracer that
answers `rdtsc` and `mincore` in the place of the processor and the kernel.

### What a rest adds to a program

A program that waits for a channel, a time, a pipe or several sockets has the code that gives memory back meanwhile ([`threads.md`](threads.md), "While a program waits"). One that does none of that
has none of it. Bytes of the whole file:

| Program | x86-64, before | now | ARM64, before | now | WebAssembly, before | now |
|---|---:|---:|---:|---:|---:|---:|
| prints a line | 1,501 | 1,501 | 1,568 | 1,568 | 155 | 155 |
| a `Vec` of 1,000 numbers | 13,698 | 13,890 | 11,936 | 12,032 | 7,137 | 7,137 |
| `par let` with two branches | 28,286 | 28,414 | 24,404 | 24,548 | 3,628 | 3,628 |
| `time.sleep` once | 9,352 | 12,552 | 7,732 | 10,364 | 3,809 | 3,809 |
| a thread and a channel | 22,014 | 28,094 | 18,920 | 24,004 | 12,960 | 12,960 |

What the second and third have more is the second try for pages of 2 MB. In the last one the optimiser puts nearly all of a rest into `Chan.await`, which has 5,675 bytes on x86-64 and did not stay a function of its own before. The parts, on
ARM64 with `--no-opt`, where each is a function:

| Part | Functions | Bytes |
|---|---|---:|
| when to begin, how long it is quiet, when to stop | `rt.rest_word`, `rt.looking`, `rt.tidying`, `rt.portions`, `rt.worth` | 1,804 |
| small blocks put together | `rt.tidy`, `rt.tidy_own`, `rt.first_batch` | 1,276 |
| pages given back | `rt.portion`, `rt.give`, `rt.give_part`, `rt.give_shared` | 1,136 |

## 6. The optimiser

- **Conditions of several parts** (`mopt.rs`, `range.rs`): `lo <= x && x < hi` is one comparison without sign; branches
  that decide one condition together become a value; a side that several branches lead to is copied. The loop of `wc`
  has no branch left that depends on the text.
- **How often a block runs** (`freq.rs`) decides which values stay in registers. It was a power of eight for each loop
  around the block, less for each rare branch before it. Now what flows into a block is divided among the ways out of it,
  and a loop is left as often as it is entered. Three kinds of ways are rare: a test for one character, a negative
  number, and asking for memory and then looping, which is what making room in a container looks like. (Since 27 December only where that
  is at most 128 blocks: in `regex` the body of the outermost loop was taken for it, and the hottest loop had its values on the stack.) `maps` and `wordcount`
  load a seventh less from memory. A call of a function that does so most of the times that it is called is
  as rare as doing it in place (`Asks::Room`). Where a loop has a kernel of vector instructions the kernel is thought to
  do nearly all of it, and the loop that is left the rest.
- **Values around rare calls** (`ra.rs`, `Save`). A value that was needed after any call could only be in one of the
  registers that calls keep, or in memory. Now it may be in one that calls destroy, if they are rare: it is stored in front
  of each and read again behind it. This is chosen where it costs less than memory: two instructions per call, against
  one per use, half of one where the use can be an operand in memory, and none for arguments, which are moved anyway.
  A pair of instructions that never runs has a price as well, for its size. And since nobody knows how often two loops
  run that have nothing to do with each other, a value may cost at most an eighth of an instruction for each turn of a
  loop that does not need it (`SPARE`): without that the search in `regex`, which calls a function for each place where
  a match may begin, stored what only the making of its table needed. `deque` takes 8% fewer instructions, `sorting` 7%, `gzip` 5% and
  `wordcount` 4%, and that one 5 to 10% fewer cycles.
  `crates/backend/tests/pressure.rs` has random programs with more values than registers around calls of all kinds.
- **Calls inside a recursion** (`middle.rs`, `thin.rs`). A loop inside a recursive function is a function of its own, so
  each step down took two calls; now the small one of the two is inlined into the other. A result that is always one of
  the arguments is not returned, and an argument that is the same constant everywhere is not passed. WebAssembly had this
  before. `json` takes 5% fewer cycles, and `queens` 5% fewer instructions.

What follows came from comparing the machine code of tuned programs with that of clang
([`bench/RESULTS.md`](../../bench/RESULTS.md#tuned-programs-in-every-language-24-december-2026)):

- **A value may have several places** (`split.rs`, x86-64). The allocator keeps a value in one register or in memory for
  as long as it lives. So one that a hot loop needs, and that also lives through code with more values than registers,
  was read from the stack in every turn. After a first allocation the values on the stack get another name inside such a
  loop, or in front of an inner loop that they only live through, and the function is allocated again, at most three
  times. What costs least of all that was tried is used, so no function gets worse by the estimate. The tuned `json`
  takes 4% fewer cycles and `wordcount` 3 to 5%.
- **A state that is only multiplied** (`strength.rs`, all targets), such as the program counter of an interpreter, whose
  instructions are records of 32 bytes: the loop keeps the product, and then the address of the record, so the next
  instruction is one addition away. Only a jump multiplies. The tuned `vm` executes 19% fewer instructions.
- **Pointers hold the address in the process** (`near.rs`, x86-64). The memory starts at 2^29, which was a displacement of
  four bytes in each access. A value that is mostly the base of accesses in loops now contains it, and the displacement
  takes one byte. Where a value is a sum the change is free; elsewhere it costs an instruction, which has to pay for
  itself eight times. In a large loop, which waits for its own code, this matters: the tuned `vm` takes 15% fewer cycles.
  (clang's code for the same program takes 14% more if each displacement has four bytes.) Programs with
  small loops do not get faster by it.
- **A test of bits is a case** (`switches` in `mopt.rs`). `w & 7 == 0` became a test of `w` before the chain of comparisons
  of `w & 7` with 1, 2, 3 could become a jump table, which then began with the second case.
- **Sums under a condition** in loops of vector instructions (`vector/graph.rs`): `if a[i] < x { n + 1 } else { n }` is a sum of
  zeros and ones. The tuned `sieve` counts 32 flags at a time.
- **`i64.ctz`**, the number of zeros below the lowest bit, is one instruction on every target. The kernel computes it on
  literals, two axioms say what it is, and code that looks at eight bytes at a time finds the first one of
  interest with it. The tuned `json` takes 3% fewer cycles than with the multiplication that does the same.

- **Searches in texts** (`std/text.vow`) looked at eight bytes at a time and then once more at each of the eight. Now the
  first mark says where to go on: `text.find` and `text.find_byte` take 40% fewer cycles in long texts.

`crates/backend/tests/states.rs` has random programs of these shapes: interpreters with states, tests of masks, pointers that
move and meet, and more values than registers. Of the 24 plain ports `deque` takes 9% fewer cycles and the others what they
took, natively and as WebAssembly; files are 2% smaller to 2% larger. The compiler executes 2 to 14% more instructions
when the proofs are in the cache, most for `gzip` and `regex`, which take 0.4 and 0.7 seconds.

### x86-64, 25 December 2026

- **Two sides that are alike** (`a64twins.rs`, before only on ARM64): a branch whose sides do the same with other values becomes
  conditional moves and one side. The heap of `path` takes 0.73 of the cycles.
- **One jump for each turn** (`x86opt/place.rs`, `x86opt/tails.rs`). A loop with many `continue`s begins with its end, so that they
  need no second jump; an end of at most three instructions is copied to each way into it; and a loop that is left from its
  middle ends with that test, if at least three of four turns that pass it get to the end (in an interpreter, `vm`, most leave
  through a `switch`, and a jump behind the test cost 16%). These change the order of blocks, and only for x86-64.
- **What a number is that came through a call** (`range/calls.rs`, all targets). The interval of each parameter and result is found from all
  calls of the program, starting with none and growing until nothing changes; an end that moved 8 times is given up. Only what a
  division in a loop, or in a function that a loop calls, depends on is looked at. A remainder in `maps` that went through a call is
  known not to be negative, and dividing it needs no repair of the sign.
- **Sums without a test** (`range.rs`, all targets). A sum that may not fit has a test (LANGUAGE.md 5.13), and a loop with one is no loop of vectors. With them
  the tuned `wc` took 27 times its instructions and the tuned `sieve` four times. Now
  - what widening gave away is taken back by two more walks, so that `x & 65535` in a loop is below 65536, and a state such as `(h * 31 + x) % m` settles in 32 bits;
  - a loop whose sums grow by a bounded number in each round has one test in front (`range/room.rs`): if the first values and the limit of the counter lie
    below a power of two that leaves room for all rounds, the loop without tests runs, and otherwise the one with them. Both give the same;
  - the length of a vector or a string is at most 2^40 (`PrimOp::LoadLen`), so a sum of two fits;
  - a branch that the intervals decide is gone.
- **Short divisions** (`Fun::narrow`). A division by a variable tested when it ran whether both numbers fit in 32 bits. Where
  their intervals say so, the short instruction stands alone.
- **What is only needed behind a loop** is computed there (`split_exits`, all targets) also when it is passed along the way out,
  which had no block to put it in. A sum in four parts took its registers apart in each turn.
- **Four numbers at a time** in straight-line code: [`vectors.md`](vectors.md#straight-line-code).

`tests/turns.rs`, `tests/across.rs` and `tests/fours.rs` in `crates/backend` have random programs of these shapes.

## 7. The benchmarks

[`bench/RESULTS.md`](../../bench/RESULTS.md#the-library-and-scalar-code-23-december-2026) has all 15 programs before and after,
native and as WebAssembly. Those this part was about, in cycles relative to clang -O2 (Wasm: to clang's module):

| App | before | now | Rust | as Wasm before | now |
|---|---:|---:|---:|---:|---:|
| sorting | 1.36 | 0.65 | 0.59 | 1.21 | 0.68 |
| maps | 1.66 | 1.52 | 1.92 | 1.31 | 1.39 |
| wc | 1.18 | 0.81 | 0.90 | 0.57 | 0.53 |
| json | 0.99 | 0.97 | 0.98 | 1.05 | 0.94 |
| queens | 1.01 | 1.04 | 1.10 | 0.99 | 1.05 |
| nbody | 1.09 | 1.12 | 1.00 | 0.47 | 0.46 |

`nbody` is level with clang when clang uses no vector instructions. In `queens` 30 million branches that cannot be predicted take most of the
time in every language.

## 8. What was tried and left out

The library, 25 December 2026:

- **A loop that is inlined next to many values** has its own in memory. The loop of `regex.run` in `std/regex.vow` (load a byte, load from the table,
  note whether a match ends, compare) took 22 instructions for each byte when it was part of `regex.end_from`: the place, the end, the row's table and
  the text were loaded from the stack in every turn, though the loop has ten values and the machine 15 registers. As a function of its own,
  `regex.run_ahead`, it is allocated alone. That it is too long to be inlined (it reads two bytes in a turn) is what keeps it so.
- **Appending digits** loads and stores the length of the text for each one, 5 cycles that the next digit waits for. It is a third of the time of
  writing a float.
- Room for a record of `csv` like the one before: 14% fewer instructions than growing, and 10 to 18% more cycles.
- **`shuffle`** made base64 fastest with AVX2 and 2.5 times slower than plain words without it, so it runs only where it is one instruction (11). Range checks as sums and shifts of `i64x4`, with eight
  bytes in a word, cost one instruction for each word in every mode. The same for hexadecimal digits and UTF-8.
- **Vectors with `--no-simd`** were taken apart byte by byte. `crates/backend/src/simd/scalar.rs` now computes sums, comparisons, bits and choices of `u8`
  lanes eight at once, and calls a function whose words do not depend on each other once for each word, so its values stay in registers.
- **All states of an expression** are worked out when it is compiled. That was done for each run of bytes, though most runs do the same as another one,
  and began each time by following the steps that take no byte, which do not depend on the byte either. With classes of bytes, and those steps once for
  each state, compiling takes 0.2 to 0.6 of the instructions of the version with one automaton.
- A credit for searches in `regex` that is never given back when it is used up: `(?m)^#define\s+\w+` took 2.4 times as long, because lines with matches come
  in blocks. Now searching stops for 16384 bytes.
- **An element of a vector is loaded whole**, also for one field of it. `r.words[0].plain` for each match took 240 instructions, because the element has
  ten vectors of 32 bytes in it. What a loop needs of such an element is now taken out once in front of it (`regex.find_word`), or noted elsewhere when
  the expression is compiled (`last` in `regex.Aheads`).
- A conditional move for the place where a match may begin, in place of a jump: more cycles, because every byte then waits for the one before it.

Sorting:

- Sorting networks for short pieces, partitions that move a gap or a cycle, and other lengths below which insertion
  takes over: within 3% of what is there, or slower.
- A stable sort by the numbers of the places: 1.6 times as slow as the one in place for a million elements, since each
  comparison jumps to two of them, and it takes memory.

Maps:

- Slots of 4 bytes, two in a word: half the memory for the index, but building, misses in large maps and removals take
  1.1 to 1.7 times as long in Vow, and growing needs every hash again. (In a C model with real 32-bit loads it was
  10% faster.)
- The hash compared before the test for a free slot: 5% slower, by branches that are predicted wrong.
- Key and value side by side in one vector: no faster in a C model. Measured again with the secret: 2055 against
  2022 million cycles at the median of 40 runs.
- More of the key in the index, so that a hit does not read the key: not reading it at all takes 10% fewer cycles
  but is wrong, since 31 bits of tag are not enough (of the 500,000 numbers that `maps` looks up, dozens of pairs
  have the same tag, and its output changed); slots of 16 bytes with a copy of the key, in a C model, take 13%
  more (2343 against 2077 at the median of 40), since the index is twice as large. And a copy in the index would not prove that the key in `keys` is
  the one looked for, which is what `table.Place` says.
- Reading the key of every slot that is in use before looking at its tag, so that its load starts earlier: 36%
  slower (2825 against 2077), since most of those slots belong to other keys.

The optimiser and the allocator:

- Not inlining functions with loops into rare places: no clear gain.
- Comparing with a byte in memory directly in `queens`, whose time goes to 30 million branches that nothing predicts.
- An instruction of the tuned `vm` in one word instead of a record of four: 538 against 497 million cycles, as taking the
  word apart takes more than three loads.
- Pointers that hold the address in the process wherever that makes the code shorter: `queens` passes its arrays down a
  recursion, and with half the price for an instruction it took 7% more cycles.
- Keeping the length of a string in a register while a loop appends bytes: the loop would be 1.3 times as fast. It needs
  loads to move across the branch that makes room. The capacity would still be read each time: the byte that is
  written at an unknown index may be part of it, for all that the optimiser knows.
- Asking for huge pages only from 32 MB of heap on, or never: up to 26% and 37% slower than asking always where the system has some (`sieve`, sorting 50 MB). Where it
  has none, asking always takes four times as long as never, and from 32 MB on three times. So `crates/backend/src/large.rs` looks at the first 2 MB that the heap grows by and stops asking
  if they came as small pages (section 5).
- Asking for memory in pieces of 2 MB: no difference. (The heap asks for huge pages already, so what `maps` waits for
  is memory that is in no cache, twice for each lookup, and not the translation of addresses.)
- Straight-line code four numbers at a time in the tuned `nbody`: its operands lie so far apart that putting them together
  costs more than four at once save, so it stays with pairs. (Other code has it since, see section 6.)
- Telling straight-line code that arrays with different addresses do not overlap, by a test in front of a second copy of the
  block. With all of them simply taken to be apart, the most that this could give, the tuned `nbody` took 1.15 times the
  cycles of the tuned C, and without that 1.07.
- A small block that several ways lead to, copied to each of them everywhere in loops and not only at their ends: no
  difference.
- The instructions of BMI2 for shifts by a variable with `--cpu native`: the programs in `bench/` have next to none.
- `nbody` with all positions, speeds and masses in one array, laid out for pairs: as fast as the plain program
  (969 against 963 million cycles).
- Two stores of 8 bytes that are read again as one pair: the processor waits 21 cycles until both are in the cache. The
  cost model does not count this; no program here does it in a loop.
- `std/text.vow` on top of `std/sort.vow`: checking each program with text would take ten times as long.

## 9. Large numbers, collections and `vjq`

Measured on x86-64 with AVX2, in millions of cycles of the program (the least of several runs on a busy machine), against the same
program in Rust. "Before" is the library of 25 December 2026.

| | before | now | Rust |
|---|---:|---:|---:|
| `bigint`: 3,000 bits multiplied | 188 | 107 | 136 |
| 300,000 bits multiplied | 269 | 153 | 127 |
| 6,000 by 3,000 bits divided | 350 | 189 | 287 |
| a power modulo 2,000 bits | 268 | 155 | 163 |
| 9,500 digits printed | 133 | 67 | 82 |
| 9,500 digits read | 67 | 40 | 41 |
| 5,000,000 numbers, `sort.vec` | 1,729 | 1,464 | 1,053 |
| the same, `sort.by_key` | | 1,180 | 1,053 |
| `sorting`, 300,000 records | 368 | 362 | 380 |
| `ordmap`, a million keys | 8,311 | 7,983 | 6,542 |

A digit of `bigint` has 28 bits, so that its proofs are about products that fit into 64 bits. The rows of a product are added four at
a time and the carry goes on only every 32 rows. Rust's crate `num-bigint` has digits of 64 bits and the instruction that
multiplies them to 128, which is why it stays ahead for the longest numbers.

What is still slower than Rust, and why:

- **`sort.vec`**: Rust takes one element out of the vector and moves the others around the gap, one load and one store for each. Here all is
  exchanges, two of each, because the proof that the result has the same elements is a list of exchanges. For numbers `sorted.vec` counts digits
  instead (section 10).
- **`ordmap`**: a node has its keys, values and children in three blocks and Rust has them in one. Each level costs two more reads that
  wait for memory. One block needs an array with places that hold nothing, which a linear type cannot have. With 63 keys in a node there are fewer
  levels, and it is level with Rust (section 10).
- **`deque`** (1,280 against 1,070): the window that slides is level (800 against 810). In the plain queue the lengths of both vectors are in
  memory and change at every step, 6 cycles for each step where Rust has them in registers and needs 3.
- **`vjq`** reads all of a text into numbers on a tape. `bjq` keeps the places of values and looks inside of those that the filter asks for.
  With 30 MB `vjq` takes 1.2 to 1.3 times its cycles for one large value and 1.8 to 2.6 times for a value on each line, half of them for
  `select(.tags | contains(["story"]))`, and a fifth for `sort_by` and `group_by`.

What was tried and left out:

- Four exchanges in each turn when a queue turns its vector around: no difference, since the time goes to the lengths.
- Halves alone in the nodes of `ordmap` with a branch or without: the compiler makes the same code of both. By eights first, the
  processor guesses the way and reads the next line of the cache early; 0.86 of the cycles for look-ups in a million keys, and no more in maps with
  5 to 5,000 keys, of numbers or strings.
- Other limits in `sort.by_key` (parts of 128 to 8,192 elements left to `sort.quick`): within 5% of each other.

## 10. Sorting numbers, long products and trees

Measured as in section 9, on 26 December 2026.

- **`sorted.vec`** (`std/sorted.vow`) takes the order from `std.Ord`. For numbers it splits by 8 bits in place until a part has at most 32,768
  elements, and sorts that by two passes that count digits. It is proved that a pass keeps how often each number is in the vector, and from
  equal counts follows the list of exchanges that `sort.Sorted` asks for. The order is looked at in the end; if it were wrong, a heapsort would follow.
- **`bigint` multiplies long numbers by a number-theoretic transform** (`std/ntt.vow`) modulo the prime 2097135 * 2^40 + 1. The sums of a
  product fit below the prime, so the result is exact and needs no rounding and no second prime. It takes over from Karatsuba when the product has 80,000 to
  220,000 bits, depending on how well the length fits a power of two. A product of more than 11 million bits is parted by Karatsuba first.
- **`heap.pop` looks at two levels at a time** (`heap.fast`). The items two below are read before it is known which of them matter, so that the reads do
  not wait for the comparisons. It makes up to five comparisons for two levels where `heap.down` makes four, and is proved to give the same
  vector, so that all proofs about the order are about `heap.down`.
- **A node of `ordmap` has up to 63 keys**, not 31. A million keys then have one level less, which is three reads that wait for each other. Putting a
  key in moves twice as many elements, with one load and one store for each: the element is handed on in a register, where exchanges
  took two of each.
- **`i128.divided`** divides by two digits of 32 bits (Knuth's algorithm D) and not bit by bit.
- **Numbers of 20 digits**: when the first 18 digits do not decide which `f64` is the nearest, 16 more are looked at before the exact comparison with large
  numbers.

What was tried and left out:

- A `deque` as a ring with an `option.Owned` in each place: 679 against 504 million cycles, and 24 MB against 16.
- The length of the vector that a `deque` turns around, in a register: 1.5% fewer instructions in a queue and 1.5% more in a window.
- Eight decimal digits at once in one word, then `Str.concat` of a prepared text and `Bytes.set`: 727 against 984 instructions for a number of 19 digits, as many
  cycles, and slower for numbers below a million.
- A heap that moves the gap to the bottom first and the item up from there: no faster than `heap.down` one level at a time, and 1.16 times the cycles of
  `heap.fast` two levels at a time.
- Nodes of `ordmap` with 95 keys: as many cycles as with 63 for a million keys, and up to 1.17 times as many for maps of 60 to 1,000. With 127 keys: 0.85 of the cycles
  and 1.22 times the instructions for a million. By sixteens before the halves: 1.07 times the cycles.
- Key and value of a hash table side by side, measured once more in a C model: 1.00, 0.80 and 0.93 of the cycles for 30,000, 250,000 and 1,500,000
  numbers. `m.values[i]` is a place that programs and `std/laws/map.vow` name, so the layout stays.

## 11. Instructions made for one function

`checksum.run`, `sha1.blocks`, `sha2.text256`, `sha2.text512`, `encoding.base64_from` and `encoding.unbase64_from` have bodies in Vow. The checkers, the interpreter and
a processor without special instructions use the body. On other processors something else runs in its place: an operation of `crates/backend/src/crypt`, or for base64 a second function
in Vow that uses `shuffle`. The table is in `crates/lower/src/quick.rs`. The function asks the processor each time it is called:

```text
if processor() & (UPPER | FOLD) == FOLD { the operation } else { the body }
```

`UPPER` is all bits from 31 on. A number below 0 is an error, and those have bits in them: `-38 & 2` is 2.

The value is the same, so a program cannot see which one ran, and a proof about the body holds for both. Nothing checks this: it is trusted ([`TRUST.md`](../TRUST.md)). `crates/cli/tests/quick.rs`
compares the two for every length from 0 to 300 and some up to 70,000, at each start modulo 32, from any state, and a CRC also with a loop over its bits. It compares whole buffers, which are not
empty before. It also has known answers for every target. `crates/backend/tests/crypt.rs` compares the operations with a model in Rust. A new row needs a body with a name of its own to compare with (`checksum.plain`), and has to give the same for every argument that the type allows.

| | x86-64 | ARM64 |
|---|---|---|
| CRC-32, CRC-32C, CRC-64 | PCLMULQDQ, 64 bytes at once | PMULL |
| SHA-1, SHA-256 | SHA | SHA1, SHA2 |
| SHA-512, SHA-384 | AVX2 and BMI2: the schedule of two blocks at once | SHA512 |
| base64 | AVX2 | NEON |

WebAssembly has `shuffle`, and the bodies for the rest. A module for WASI and a component have the same: the backend says so, and no host is asked. The three CRCs are one operation: a CRC-32 is a CRC-64 whose polynomial is multiplied by x^32. From 32 KB on, CRC-32 and CRC-32C take four words at once
without products, which is faster than folding with AVX2 from about 30 KB.

Cycles for each byte on x86-64 (EPYC with AVX2 and SHA, one thread, the least of 60 runs, four times, on a machine with other work; time multiplied by 4.15 GHz), for 64 bytes, 1 KB and 1 MB:

| | before | now | C |
|---|---|---|---|
| CRC-32 | 13.8 / 1.4 / 0.11 | 0.48 / 0.26 / 0.12 | libdeflate 0.40 / 0.26 / 0.25, zlib 5.6 / 0.99 / 0.60 |
| CRC-32C | 6.3 / 1.2 / 0.15 | 0.49 / 0.26 / 0.14 | |
| CRC-64 | 13.0 / 5.7 / 1.7 | 0.38 / 0.25 / 0.25 | |
| SHA-1 | 20.3 / 9.5 / 8.5 | 6.3 / 2.1 / 1.9 | OpenSSL 3.0 17.6 / 2.9 / 1.9 |
| SHA-256 | 7.7 / 2.4 / 2.1 | 5.8 / 2.4 / 2.1 | OpenSSL 18.0 / 3.0 / 2.1 |
| SHA-512 | 20.2 / 10.7 / 9.2 | 16.7 / 6.8 / 5.0 | OpenSSL 23.8 / 4.8 / 3.5 |
| BLAKE3 | 19.7 / 17.1 / 2.3 | 8.7 / 7.3 / 2.2 | its C library 5.4 / 5.8 / 1.0 |
| base64 | 1.7 / 0.90 / 0.76 | 1.3 / 0.51 / 0.36 | OpenSSL 2.2 / 1.5 / 1.5 |
| base64, read | 1.4 / 1.0 / 0.87 | 1.1 / 0.64 / 0.53 | |

The numbers of OpenSSL are those of `openssl speed -evp`, with what its interface costs. `gzip.decompress` takes 0.49 cycles for each byte of a text of 256 KB (0.67 before) and 1.4 for 16 KB (1.6 before).

BLAKE3 has eight blocks in vectors of 32 bytes, as before. A block that is alone (up to 1 KB, and the end of longer data) was computed in all eight lanes. Now its state is four vectors of four numbers.

Left out:

- Hexadecimal digits from a table with `shuffle`: 0.24 cycles in place of 0.41 for 48 KB, and no difference for 64 bytes, 1 KB and 1 MB.
- BLAKE3 with its seven rounds written out: 14.6 cycles for each byte in place of 2.4. The inliner stops, and its small functions are called with vectors in memory.
- The counters of eight chunks of BLAKE3 computed once: 6%. The places of its words from a table of bytes: slower.
- `crc32x` of ARM64 and `crc32` of SSE4.2: folding serves all three CRCs with one operation. An ARM64 processor with `crc32x` and without PMULL (Raspberry Pi 4) runs the body.
- VPCLMULQDQ, and SHA512 of x86-64: no machine here has them.

## 12. Numbers of 32 bits, digits and divisions

**An `f32` outside of vector loops** (`crates/backend/src/single.rs`, x86-64 and ARM64). The library computes `x *. y` with 53 bits and rounds the result to 24. One instruction for 32 bits gives the same
number for `+`, `-`, `*`, `/` and `sqrt` (the proof is at the top of the file). The pass runs late, when the graph is almost done: it looks for values that are an `f32` in any case, and keeps those that an
operation on 32 bits needs in 32 bits, also around a loop. What needs the longer number gets it from one conversion, behind the loop if it can. A sum in which each step waits for the last one,
`acc *. x[i] +. 0.5`, takes 175 ms in place of 595 (the same with `f64`: 179; processor time, the least of 12 runs in turns).

**Digits.** `std.eight_digits` makes eight digits of a number at once in one word: two groups of four, four of two, then eight, with three products and no loop. `text.push_word` appends the word, and what is
too much at the end is cut off. So `$"{n}"` looks at the room in the text once for each eight digits, not for each one. `float.push_digits` and `i128.show` do the same. Reading goes the other way:
`i64.parse` takes eight bytes at a time and tests all of them with one mask. Processor time in ms, the least of several runs:

| | before | now | Rust |
|---|---|---|---|
| 12.6 million numbers of 1 to 19 digits as text | 247 | 112 | 112 (`itoa`) |
| numbers appended to one text | 112 | 62 | 66 (`write!`) |
| a text of numbers read | 157 | 89 | 78 |
| 1.5 million floats as text | 109 | 101 | 132 |
| 2 million products of 128 bits as text | 265 | 135 | 69 |
| `i128.mul_div`, 8 million | 137 | 85 | 73 |

**The length of a text or a vector in a loop** (`crates/backend/src/lengths.rs`). A loop that appends reads the length, writes the next one, and reads that in the next turn. The reads are now values that go around
the loop. Every write stays where it was, so a call, a stop, another thread and whoever has a `ref` find in memory what they found before. A write that might hit the length ends what is known, unless the analysis
of the addresses says that it is another place. A read in front of the loop needs an access to the same place that comes before every stop: behind one, the address may be good only because the program went on. On an EPYC of 2021 or later this alone is worth little: the processor passes what was stored to the next read without a delay. Older ones need 4 to 5 cycles for that in each turn.

**What makes room stays out of the way.** `str_grow` and `vec_grow` are never inlined (`symbols::apart`), and the blocks that call them stand behind the function (`x86opt::rooms_last`). Before, one that had
a single caller was put into the loop and its values took the registers there. The programs of `bench/` are 8 % smaller in total.

**The smallest of several numbers, one of them the last result** (`crates/backend/src/chain.rs`): `new = min(a, min(b, old) + 1)`, as in the table of an edit distance. Each step from `old` to `new` is one that the next
turn waits for. As `min(min(a, b + 1), old + 1)` they are three in place of five. The two differ when one of the new sums wraps around. That is tested, and a block beside the loop then computes it as it was written.
All of this stands where the test for a sum that ends the program was, so what is in front of that comes before it still. The processor guesses both tests. `editdist` takes 148 ms in place of 191. A loop with `max(a, max(b, old) - 3)` takes 112 in place of 193. C may leave the tests out, as a sum that does not fit has no meaning there.

**128 bits by 64.** x86-64 has `div`, which ends the program when the quotient has more than 64 bits. `u64.quotient(high, low, d)` has `where u64.lt(high, d)`, so a caller has proved that it fits.
Its body in Vow (Knuth's algorithm D) is what the proofs, the interpreter, ARM64 and WebAssembly have. For x86-64 the backend puts the instruction in its place (`wide.rs`), which is trusted like the
functions of section 11. The validator knows the instruction and what it has to give. A builtin would have needed a meaning in both checkers. `bigint` and `decimal` gain nothing: their digits have 28 bits.

**The allocator** still parts the life of a value only at calls and around loops. What took registers in the loops of `bench/` was code that seldom runs: what makes room, and the tests above. It now stands outside of the
loops, and its values with it. Parting a life in the middle of a block was not tried.

**Left out.** `saxpy` and `matmul` had been listed with one instruction more than clang for each four numbers. They have the same ones now; clang only does four turns at a time.
