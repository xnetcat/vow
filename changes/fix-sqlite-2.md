### The standard library

- SQLite has `reindex`: it fills all indexes again from the rows, or those of a table, one, or those with a collation. An index on a date or on a name in quotes that an older version of Vow wrote needs it once:
  `reindex;`. That also does for a table with `unique('email')`, which then need not be made again.
- SQLite has `->` and `->>`, which take a value out of a text that is JSON: `doc ->> '$.a.b[1]'`. `query.sqlite` knows them, too. JSON5 is not read, and the functions such as `json_extract` are not there.
- `query.postgres` knows `= any (?)`, `<> all (?)` and the like with a list as the one parameter, which `query.ints`, `query.reals` and `query.texts` give, and with a select in the brackets. `id in (?, ?)` needed as many
  question marks as there were values.
- SQLite: a search in an index copies one page and not one for each level. It takes about 5 % less time with pages of 4 KB and 22 % less with 64 KB.
- SQLite: `returning` gives a row as the statement wrote it, as in the C library. When a foreign key of the row led back to it, the values were those after the cascade. A subquery in `delete .. returning` sees the table
  without the row; it saw it before.
- SQLite: `update` and `delete` take `indexed by i` and `not indexed` behind the table, as `select` did. A view with `raise(..)`, which only a trigger can have, is refused: in the C library it is an error in the definition or in every use of the view.
