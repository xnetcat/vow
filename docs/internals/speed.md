# Speed of the standard library and of scalar code

This part made the sort, the maps, the text functions, the allocator and the scalar code of the
optimiser faster, by measurement. It says what a program can count on, what the numbers are,
and what was tried and left out. [`../LIBRARY.md`](../LIBRARY.md) and [`../IO.md`](../IO.md) describe the libraries themselves.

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

proc main() -> i64 {
  // Runs with as many points stay in the order in which they came.
  let v = vec.push(Run, vec.push(Run, vec.push(Run, vec.new(Run), Run.run(3, 1)), Run.run(5, 2)), Run.run(3, 3));
  let v = sort.stable(Run, v, more_points);
  io.print_i64(vec.fold(Run, i64, v, 0, fn(n: i64, r: Run) => n * 10 + r.name));
  vec.drop(Run, v);
  let words = text.words("pear apple fig apple");
  let words = text.sort(words);
  let line = text.join(words, " ");
  text.drop_list(words);
  std.print_line(line);
  0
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
  are in order (`sort.longer`). If one pair is not, the heapsort follows, whose proof stayed. So
  what `sort.sorted` returns is as strong as before: the result is ordered, and it is the argument after a
  list of exchanges.
- *Its work is limited.* `sort.quick` gives up after about twice the comparisons that good pivots need
  (`sort.budget`), and the heapsort does the rest. An input made against the pivots is among the tests.
  The smaller part is sorted first, so the stack holds at most log2 n calls.
- Input that is in order takes n comparisons, input in the opposite order 2 n and one pass of exchanges, and many equal
  elements are taken out together.

`sort.stable` keeps the order of equal elements. It merges in place with exchanges only, so the proofs hold
for it as well and it allocates nothing, but it needs O(n log n log n) exchanges. For a million pairs of numbers it takes
1480 cycles per element, `sort.vec` 137 and Rust's stable sort, which takes memory, 170. Where that matters, sort with
`sort.vec` by a number of the place after everything else (`sort.both`).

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

The hash functions are fixed and public: FNV-1a and a mixing step for strings, the mixing step alone for
numbers. **Nothing protects against keys chosen to collide.** Whoever can choose n keys can make each operation take
time proportional to n. Building a map of 50,000 such numbers took 4 seconds, and of 100,000 numbers 16 seconds, where
other keys take milliseconds. The hash has no random seed, because a function has the same result in every run. What helps:

- Limit how many keys one stranger can add, as `std/http.vow` limits the size of a request.
- Sort instead: no input makes `sort.vec` or `text.sort` quadratic, and halving finds a key in the result.

A secret mixed into each key makes collisions harder to guess, but these functions were not made to resist an attacker
who tries, so do not count on that. A map with a keyed hash, whose secret is an argument, would be the real answer; there is none yet.

What such keys cannot do is break anything but time: all that is proved holds for them.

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

## 6. The optimiser

- **Conditions of several parts** (`mopt.rs`, `range.rs`): `lo <= x && x < hi` is one comparison without sign; branches
  that decide one condition together become a value; a side that several branches lead to is copied. The loop of `wc`
  has no branch left that depends on the text.
- **How often a block runs** (`freq.rs`) decides which values stay in registers. It was a power of eight for each loop
  around the block, less for each rare branch before it. Now what flows into a block is divided among the ways out of it,
  and a loop is left as often as it is entered. Three kinds of ways are rare: a test for one character, a negative
  number, and asking for memory and then looping, which is what making room in a container looks like. `maps` and `wordcount`
  load a seventh less from memory.
- **Calls inside a recursion** (`middle.rs`, `thin.rs`). A loop inside a recursive function is a function of its own, so
  each step down took two calls; now the small one of the two is inlined into the other. A result that is always one of
  the arguments is not returned, and an argument that is the same constant everywhere is not passed. WebAssembly had this
  before. `json` takes 5% fewer cycles, and `queens` 5% fewer instructions.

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
- Key and value side by side in one vector: no faster in a C model.

The optimiser and the allocator:

- Not inlining functions with loops into rare places: no clear gain.
- Comparing with a byte in memory directly in `queens`, whose time goes to 30 million branches that nothing predicts.
- Keeping a value in a register in one part of a function and in memory in another. A map operation would save four
  or five loads. It is a large change to the register allocator.
- Keeping the length of a string in a register while a loop appends bytes: the loop would be 1.3 times as fast. It needs
  loads to move across the branch that makes room.
- Asking for memory in pieces of 2 MB: no difference.
- `std/text.vow` on top of `std/sort.vow`: checking each program with text would take ten times as long.
