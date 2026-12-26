### The standard library

- SQLite: `create`, `alter` and `drop table` damaged a database when the text of a table was longer than a page: the list of unused pages or the number of pages was wrong afterwards. A file with one long table
  whose table was dropped could not be opened by the C library. Neither happens now, and `pragma integrity_check` sees the second kind.
- SQLite: a file with `auto_vacuum` is never written, as the documentation says. The first statement on a new connection did write to it, and damaged it.
