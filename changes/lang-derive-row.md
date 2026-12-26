### The standard library

- `std/row.vow`: `derive (row)` makes the columns of a table, the values of a row and a value from a row for `std/sql.vow`, with `@rename`, `@column("primary key")` and `@default`. A name that is a
  word of SQL does not compile, and a condition after `where` is tested when a row is read.
  `User.columns()` is one literal, so a check while the program is compiled can use it.
