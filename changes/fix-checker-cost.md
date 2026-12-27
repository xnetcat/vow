### Speed

- **Types that double take memory for the different ones.** `let x1 = P.p(x0, x0); let x2 = P.p(x1, x1); ..` with 18 levels took 890 MB and takes 67 MB; so it is with functions of an
  instance. Both checkers keep and check a type once that stands in several places, and the cache writes it once. Each use still pays the steps of the whole type, so what is accepted is the same
  and the steps are a bound for the whole declaration.
- **An interface with many laws** took memory with the square of their number: 3 GB for 800 laws, and then `E2038`. It takes 190 MB. A member has the last 32 laws before it, the members it names and what those name. An
  `auto` that needs a law further up has to name it.
- **`derive (eq)` on nested types** took twice as much for each level. 14 levels are checked as fast as one.
- A search for a proof about many calls in each other holds at most 4,000,000 bytes of cases. A file of 700 bytes took more than 3 GB.
- The second checker passes over variables that state no fact. That is work for each sum whose result has to fit into an `i64`.

### Fixed

- The second checker refused `e18(0) == 262144`, where each `e` calls the one before it twice, with `E2690`. When a computation nests too deep it now computes numbers before the call that they are for.
  Where the limit is still reached, the message says what to do.
- **The statement of a declaration is compared with its file however long it is.** One with more than 20,000 operators was listed as not compared.
