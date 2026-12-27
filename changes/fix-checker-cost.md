### Speed

- **Types that double take memory for the different ones.** `let x1 = P.p(x0, x0); let x2 = P.p(x1, x1); ..` with 18 levels took 890 MB and takes 67 MB; so it is with functions of an
  instance. Both checkers keep and check a type once that stands in several places, and the cache writes it once. Each use still pays the steps of the whole type. This holds for data types
  applied to numbers, names, variables and other such types. Others, such as `N(m +% 1)` or one with a function type in it, are written out each time, and the kernel writes at most 1,000,000 parts for a declaration: 18 levels of
  these took 1.5 GB and are now `E2025` at 370 MB.
- **An interface with many laws** took memory with the square of their number: 3 GB for 800 laws, and then `E2038`. It takes 190 MB. A member has the last 32 laws before it, the members it names and what those name. An
  `auto` that needs a law further up has to name it.
- **`derive (eq)` on nested types** took two or three times as much for each level, and `auto` failed from about ten levels on. 20 levels take 0.1 s, also when a constructor has one field.
- A search for a proof about many calls in each other holds at most 4,000,000 bytes of cases. A file of 700 bytes took more than 3 GB.
- The second checker passes over variables that state no fact. That is work for each sum whose result has to fit into an `i64`.

### Fixed

- The second checker refused `e18(0) == 262144`, where each `e` calls the one before it twice, with `E2690`. When a computation nests too deep it now computes numbers before the call that they are for.
  Where the limit is still reached, the message says what to do.
- **The statement of a declaration is compared with its file however long it is.** One with more than 20,000 operators was listed as not compared.
- **What `vow check` says about a file does not depend on the cache.** `auto` tries the lemmas `f_..` about a function `f` of its goal, up to 64 uses, so three new ones can use up the search
  before it comes to the one that it needs. The entry of the time before was still taken then: the program passed on one machine and was `E2034` with an empty cache, for example in CI. An entry now holds what
  was looked for by name, and counts only while the same is found. It was sound before, too: both checkers had checked that proof.
- `auto` tries one of several lemmas that say the same. Copies used up its search.
- An editor went on showing that `a == b` or `Rank.le(a, b)` has no function after `T.eq` or the instance was written in front of it.
- Two long numbers of the form `succ(succ(..))`, or two long lists, are compared without a level of the stack for each part. In a page, where there is little of it, a proof about
  them ended as `E2026` from about 1700 parts on.
