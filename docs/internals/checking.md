# What a check costs

Every declaration is checked twice: by the kernel (`crates/kernel`), which also fills in what the program leaves out, and by the second checker
(`crates/recheck`), which reads what the kernel made of it. This page says where their time and memory go in large proofs, and what was done
about it.

The steps that both count (`E2038`, `E3010` and their like) are a limit on what one declaration may take. They say little about time. The
numbers below are processor time and memory.

## Where the time went in January 2027

The program is `apps/vcheck/read.vow`, a checker of certificates with its proofs: 2,081 declarations with those of the library. It was
checked without the cache by the version before these changes (`7cc82fa4`), on a shared machine with 12 processors and a load of 5 to 14. `perf` gave the shares.

| checkers | threads | time | memory |
|---|---|---|---|
| kernel | 8 | 52.6 s | 2,484 MB |
| both | 8 | 90.9 s | 3,168 MB |
| kernel | 1 | 44.9 s | 570 MB |

### The kernel

One declaration of 2,081 took half of the time: `tt.Env.infer`, a group of functions with 600 lines, 22 s of 46. Then come `tt.Env.makes`
with 5.4 s and `tt.Tree.says_own` with 2.2 s. The first 20 took 79 %, the first 100 took 92 %.

| What it did | share |
|---|---|
| looked for values that make a goal false, before each search for a proof | 69 % |
| &nbsp;&nbsp;of it: went through the bodies of all functions that the goal reaches, for the numbers in them | 59 % |
| &nbsp;&nbsp;of it: made small values of the types of the variables | 9 % |
| the searches themselves | 18 % |

The search for values may take 10,000 steps, so it was taken for cheap. Two parts of it are not steps. For each goal the kernel
read up to 500 whole functions again, and in this program a function can be the checker itself. And it made the values of a type again
for each variable, and for each value of the variables before it.

### The second checker

No declaration stands out: the first 20 took 60 % of 21 s on one thread. Half of the time was spent on taking and giving back memory.

| What it did | share |
|---|---|
| compared two terms by computing both | 34 % |
| proved facts of `auto` | 14 % |
| gave back at the end what was kept of a declaration | 25 % |
| &nbsp;&nbsp;in the first two: put the arguments of a call into the body of the function | 22 % |

To compute `f(a)` it put `a` into the whole body of `f`. If that is a `match` with 17 arms, in which there are others with 17 arms, it wrote all of
them out, took one and dropped the rest. It did so too where it only wanted to know whether the value is a constructor. And a table
of the free variables of terms held every term that it was ever asked about, so nothing of this was given back before the declaration
was done.

### The memory

What the kernel makes of a program was held as trees. In `read.vow` they had 3.04 million nodes of 112 bytes. Only 0.37 million of them differ:
each proof that `auto` writes has the two sides of its equations in every step, with the functions in them written out.
`tt.Tree.says_own` had 300,000 nodes, of which 4,900 differ. The kernel kept that, the second checker went through it, and with eight
threads each of them read its own copy of what it needed. That is where 2.5 and 3.2 GB came from.

In the bytes that one thread hands to another only applications were written once, and a name got memory of its own in each place.

Two more causes are smaller. `tt.num.le_no` needs 99 MB for 0.1 s: a search for a proof holds up to 600 terms for each case that it is in,
and wrote each out on its own. And the second checker held 160 to 180 MB in the table of free variables for the largest declarations.

## What was changed

Neither checker has another rule than before. Each change below comes to the same answer in another way, and the code says why at each of them.
The steps are the same in the kernel, and the same or fewer in the second checker.

### The kernel

- **What a body mentions is found once** (`Mentioned` in `suggest.rs`): its numbers and its names, each once, in the order in which they stand in it. The
  search for values reads that list in place of the body. It passed over a name that it had seen, and a number that it had seen or had no
  place for, so those that come again never changed anything. A list belongs to one declaration, by its address, and holds the
  declaration, so that no other one can get that address. The name would not do: two sets of globals can have different functions of one name.
- **The small values of a type are made once for a statement** (`Samples` in `suggest.rs`), by the name of the type and the depth. Only types without
  arguments are kept, since the values of `Opt(A)` depend on what `A` is. Asking again takes the steps that making them took, so a search
  ends at the same value as before.
- **A term is written once** (`shared.rs`). The node that `quote` is about to write is looked up, and the one that is there is taken if all of it is the
  same: names, multiplicities, places in the source, and each part by its address. So what is written differs from before in its
  addresses only. The program in the table above gives the same bytes for all 2,081 declarations when they are printed in full.
  The table forgets terms that nothing else holds.

One term can now stand in several places, so nothing may take its address for a place. Three parts did. `bound.rs` asked whether a
call is the last thing that a function does, `needed.rs` whether it had looked at a type before, and `general.rs` put a variable for one of several
equal calls. The first goes by the place in the body now, the second also by the number of variables around the type, and the third works on a copy in which
nothing is shared.

- **An equation that is solved changes the others in place** (`Linear::new` in `crates/arith`). For each one the solver built a new map of those before it, and most of them do
  not have the unknown. They come in the same order, so the steps are the same.

### The second checker

- **Only what decides is computed** (`opened` in `machine.rs`). A call whose body is a chain of `let`, `match` and `Eq.elim` collects its values, goes
  on with the arm that is chosen, and writes out what is left once at the end. To put values in place of variables one after the other or all
  together gives the same term, and which arm is chosen depends on the value of the scrutinee alone.
- **Who asks only which constructor, number or `refl` a term is gets no text of one that is none** (`decided`).
- **The table of free variables forgets terms that nothing else holds** (`forget`). Nobody can ask for such a term again.

### Between threads

A declaration that one thread hands to another, or that the cache keeps, has each term once, of whatever kind (`ser.rs`). Before, that was so for calls only.

## What it takes now

Both versions in turn, without the cache, processor time; the median, and the memory at the most. Seven runs of each, three of `read.vow`. The load was 2 to 13 on 12 processors.

| `vow check` with both checkers, 8 threads | before | now | time | memory |
|---|---|---|---|---|
| `apps/vcheck/read.vow` | 82.6 s, 2,903 MB | 31.3 s, 728 MB | −62 % | −75 % |
| `apps/vcheck/read.vow --no-recheck` | 47.6 s, 2,490 MB | 19.5 s, 615 MB | −59 % | −75 % |
| `apps/vcheck/env.vow` | 14.4 s, 598 MB | 9.2 s, 228 MB | −36 % | −62 % |
| `apps/vcheck/rules.vow` | 11.8 s, 598 MB | 7.7 s, 219 MB | −35 % | −63 % |
| `apps/vcheck/tree.vow` | 2.2 s, 93 MB | 1.1 s, 45 MB | −52 % | −52 % |
| `apps/vjq/main.vow` | 6.1 s, 498 MB | 4.9 s, 285 MB | −20 % | −43 % |
| `std/laws/map.vow` | 8.2 s, 298 MB | 7.2 s, 182 MB | −12 % | −39 % |
| `std/laws/table.vow` | 8.1 s, 277 MB | 7.0 s, 181 MB | −14 % | −35 % |
| `std/laws/intmap.vow` | 8.3 s, 285 MB | 7.0 s, 189 MB | −16 % | −34 % |
| `std/image.vow` | 1.2 s, 149 MB | 1.2 s, 60 MB | −2 % | −60 % |

| `read.vow`, each checker alone on one thread | before | now |
|---|---|---|
| kernel | 43.0 s, 572 MB | 14.6 s, 241 MB |
| second checker | 22.2 s, 708 MB | 10.2 s, 143 MB |

369 modules of the library and examples together took 617 and 647 s before, and 570 and 585 s now. None of them needs more than 2 % more time or memory, by the least of
15 runs on one thread for those that looked slower in single runs.

The declarations of 524 programs and modules, 568,123 with those that several of them share, give the same codes in both checkers. The kernel takes
the same steps, and what it fills in is the same when it is printed in full (compared for 403 of them). The second checker takes more steps for none, fewer for 243,357, and 16 % fewer in all.


## What is left

- **Chains.** For a function that changes a vector 64 times in a row the kernel takes 4 s, and five times as long for twice the changes; its steps
  grow 2.6 to 3 times. Four fifths of it is the solver for arithmetic: each access is a question of its own, each has the facts of all changes before it, and
  each is solved from nothing. It would have to keep what it found for the question before. That changes which steps are counted.
- **The search for values that make a goal false** takes 9 % of the kernel's time for `read.vow`, where it took 69 %. It is made before each search for a proof.
- **The first 20 declarations** of `read.vow` take 63 % of the kernel's time, 10 s of 15.7; `tt.Env.infer` takes 4.7 s, where it took 22.
- **A `rec` group shares one budget** for the pass that finds what is kept (`limits_of` in `crates/kernel/src/kept.rs`), where each of its members has its own for everything else.
- **Chains of declarations over two and three unknown types** are not among the random programs of `crates/recheck/tests/hidden.rs` yet. The generator of the review of #144
  (`review/144/round3/random_hidden.rs` in the branch `review/144-files`) makes them. 20,000 of its programs found nothing here.
- **`fuzz_long`** in `crates/recheck/tests/fuzz.rs`, which CI does not run, fails for one mutant of 100,000: the kernel accepts a changed `lt_irrefl` of `misc.vow`, and the second
  checker refuses it with `E2602`. It did so before these changes, with the same counts in each class.
