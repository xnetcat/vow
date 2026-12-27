### The standard library

- SQLite has `reindex`: it fills all indexes again from the rows, or those of a table, one, or those with a collation. An index on a date or on a name in quotes that an older version of Vow wrote needs it once:
  `reindex;`.
