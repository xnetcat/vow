### The standard library

- `std/query.vow`: a query is checked against the text of a schema while the program is compiled, for SQLite or for PostgreSQL. A wrong name, type or number of parameters, or a `null` where none can be, does not compile, and the message points at the place in the query.
- `floor` of a real number is a real number in `std/sqlite.vow`, and `group by 2` counts the columns that `*` stands for.

### The language and its checkers

- `f.says` beside a condition `f` is its message when it is not proved (`std/said.vow`).
- The value of a function without parameters is computed once for a declaration in both checkers, and not once for each use. The checkers keep it for the next declaration, which pays the same steps for it.
- A true goal is no longer said to be false, and its proof given up, when the search for a counterexample runs out of steps in its last comparison.
