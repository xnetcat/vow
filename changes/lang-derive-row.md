### The standard library

- `std/row.vow`: `derive (row)` makes the columns of a table, the values of a row and a value from a row for `std/sql.vow`, with `@rename`, `@column("primary key")` and `@default`. A condition after `where` is tested when a row is read.
  `User.columns()` is one literal, so a check while the program is compiled can use it.
- `derive (cli)` works for choices with a condition, `type State { off where .., on }`: before, what it made did not compile.
