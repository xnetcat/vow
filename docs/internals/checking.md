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
