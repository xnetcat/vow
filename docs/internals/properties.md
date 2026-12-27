# How small the values of a failed test get

`vow test` looks for the smallest values for which a test with parameters fails ([`LANGUAGE.md`](../LANGUAGE.md) 10,
[`LIBRARY.md`](../LIBRARY.md) 7). This is how it does that and what comes out. Times on this page were measured on 24 December 2026 unless it says otherwise.

## The search

A generator (`std/gen.vow`) takes its decisions from a list of numbers, the tape. `vow test` keeps the tape and never sees a value.
A tape is better when it is shorter, and of two of one length the one that comes first in the order of numbers. The search
(`crates/cli/src/shrink.rs`) proposes better tapes; the test program makes the value, says which choices it took, and runs the test. So the
idea is that of Hypothesis, and so are the names of the passes:

| Pass | What it is for |
|---|---|
| take out elements of containers, then any few choices | shorter values |
| put a part in the place of a larger one of its kind | a tree for its subtree |
| zero parts, then lower single choices, upwards from 0 in doubling steps | small numbers in few tries; tries that end quickly come first when the failure is that the test never ends |
| lower equal choices together, and two near each other by the same amount | tests that fail for equal numbers, or for a difference |
| take out an element and lower the numbers of the others | numbers that are places in the same container |
| sort elements | one result, wherever the search starts |
| lower a choice and raise a later one by as much | tests that fail for a sum |
| lower a choice and take out a few behind it | generators that choose a length first |
| all numbers up to 255, at the very end | what fails for few numbers, such as multiples of 100 |

The test runs in a process of its own that answers requests (`gen.serve`). When it ends, or has to be stopped, the next try goes to a new one, so
a crash, a test that never ends and one without memory are made smaller like `false` is. While it looks at a test that never ends,
a try has an eightieth of the search time and not the whole limit; the result has to fail with the whole limit.

## The shrinking challenge

[The shrinking challenge](https://github.com/jlink/shrinking-challenge) is a set of problems on which such libraries compare themselves. The
tests are in `crates/cli/tests/properties/challenge.vow`. Below are 100 runs with the seeds 0 to 99, each with up to 200 cases; every one of
the 1300 found a failure. "Tries" are runs of the test during the search. The last two columns are the reports for Hypothesis 5.23.11 in
that repository, also of 100 runs. They were copied and not measured again, and nothing here was compared by time. "-" means that it has no such report for Hypothesis.

| Problem | Smallest values | Of 100 | Tries, mean (range) | Hypothesis | Its tries |
|---|---|---|---|---|---|
| bound5 | `[] [] [] [-1] [-32768]` | 99 | 711 (387 to 1096) | the same | 137 (109 to 253) |
| large union list | `[[0, 1, -1, 2, -2]]` | 100 | 454 (422 to 466) | the same | 341 (213 to 472) |
| reverse | `[0, 1]` | 100 | 31 (26 to 34) | the same | 46 (23 to 91) |
| calculator | `div(0, add(0, 0))` | 100 | 113 (48 to 191) | the same | 341 (100 to 902) |
| length list | `[900]` | 100 | 333 (279 to 421) | the same | 85 (47 to 115) |
| difference, not 0 | `10, 10` | 100 | 255 (56 to 436) | - | |
| difference, not small | `10, 6` | 100 | 286 (59 to 458) | - | |
| difference, not 1 | `10, 9` | 100 | 289 (57 to 465) | - | |
| binheap | a heap of 4 numbers | 88 one form, 12 two others | 190 (170 to 374) | - | |
| coupling | `[1, 0]` | 100 | 85 (26 to 225) | - | |
| deletion | `[0, 0], 0` | 100 | 35 (22 to 535) | - | |
| distinct | `[0, 1, -1]` | 100 | 103 (78 to 110) | - | |
| nested lists | one list of 11 zeros | 100 | 667 (644 to 698) | - | |

For the problems without a report the values are the smallest ones that the challenge names; the 4 numbers of a wrong heap are the least possible, and the
challenge says that most libraries never get there. The searches took 60 to 300 ms each on a very busy machine. bound5 and length list take more tries than with Hypothesis; for
length list the last pass, all small numbers, makes the difference. A test that takes long gets less far in its 20 s for that.

proptest and QuickCheck make a value smaller by its type and not by the choices behind it. The challenge has no report for either, so there is no number to compare
with.

## Programs with a mistake

`crates/cli/tests/properties/wrong.vow`, seed 0:

| Mistake | Values shown | Case | Tries | Search |
|---|---|---|---|---|
| a sort that loses what is there twice | `v = [0, 0]` | 27 | 20 | 15 ms |
| a parser that leaves out empty fields | `line = ","` | 91 | 80 | 184 ms |
| the middle of two numbers, by their sum | `lo = 1, hi = 9223372036854775807` | 56 | 635 | 188 ms |
| a cache for two that drops the wrong one at the third | `ops = [put(0, 0), put(-1, 0), put(1, 0), get(-1)]` | 85 | 417 | 44 ms |
| a binary search that stops one too early | `v = [0]` | 2 | 6 | 17 ms |
| a cut through the middle of a letter | `t = text("é"), n = 1` | 28 | 191 | 62 ms |
| a count of equal neighbours in two bits | `v = [false, false, false, false]` | 37 | 75 | 47 ms |
| leap years without the rule for centuries | `y = year(100)` | 107 | 119 | 24 ms |
| a recursion that is too deep | `n = 1001` | 15 | 281 | 5.2 s |
| a loop that never ends | `v = [7]` | 32 | 27 | 1.2 s |
| a loop that takes all memory | `n = -1001` | 4 | 282 | 1.0 s |

A recursion that is too deep takes a fifth of a second to fill its stack each time, and a loop that never ends takes its whole quarter of a second.
The cache could show `put(1, 0)` before `put(-1, 0)`: to exchange two numbers wherever they are is no pass of the search.

## The library

`library_text.vow` and `library_data.vow` in the same directory have 45 properties for 20 modules of `std/`: what is written can be read back
(`encoding`, `text`, `float`, `json`, `csv`, `gzip`, `url`, `bigint`, `decimal`, `calendar`, `semver`, `uuid`), a table does what a plain list
does (`map`, `intmap`, `ordmap`, `intset`, `deque`, `heap`, `sort`), numbers follow the laws and agree with `i64`, `path` finds its way back, and `regex`
finds what a slow matcher finds that follows the expression. They ran with 3000 to 10000 cases and several seeds; the tests of the repository run 500.

One mistake came out: `url.normal` decoded a host after it had made its letters small, so `http://%4a/` became `http://J/`, which is not the normal form. And the comment
in `std/regex.vow` did not say where it differs from Perl: a repetition of what can match nothing goes on as in Rust, `(b?|a)*` finds all of `ba`.
