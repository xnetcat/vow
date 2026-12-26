### The standard library

- `std/query.vow`: a query is checked against the text of a schema while the program is compiled, for SQLite or for PostgreSQL. A wrong name, type or number of parameters, or a `null` where none can be, does not compile, and the message points at the place in the query.
- `floor` of a real number is a real number in `std/sqlite.vow`, and `group by 2` counts the columns that `*` stands for.

### The language and its checkers

- `f.says` beside a condition `f` is its message when it is not proved (`std/said.vow`).
- The value of a function without parameters is computed once for a declaration in both checkers, and not once for each use. The checkers keep it for the next declaration, which pays the same steps for it.
- The message of `f.says` has at most 65,536 bytes; without that limit it could take 8 GB. It points at the literal behind a name only when that name is in scope, and marks an escape at the end of a part completely.
- A `match` finds the arm for a constructor at once when its arms are in the order of the type; before, it went through all of them and nobody paid for that. A partial call with more than eight arguments pays for each one that it copies: a file of 44 KB took 2.9 GB.
- A true goal is no longer said to be false, and its proof given up, when the search for a counterexample runs out of steps in its last comparison.
