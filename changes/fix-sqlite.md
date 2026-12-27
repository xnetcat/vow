### The standard library

- SQLite: `create`, `alter` and `drop table` damaged a database when the text of a table was longer than a page: the list of unused pages or the number of pages was wrong afterwards. A file with one long table
  whose table was dropped could not be opened by the C library. Neither happens now, and `pragma integrity_check` sees the second kind.
- SQLite: a file with `auto_vacuum` is never written, as the documentation says. The first statement on a new connection did write to it, and damaged it.
- SQLite: `update` works out the new values of a row when its turn comes, as SQLite does, and not all of them first. After `update or replace t set id = id + 1, n = n + 1` a row had the name of one row and
  the number of another. A row that a foreign key changes or takes away during the statement is looked at again.
- SQLite: an index that names a column twice, `on t(b, b)`, hid rows from `where b = ..`, from joins and from `delete`.
- SQLite: the first number for a new row after negative ones is the greatest plus one, as in SQLite. It was 1.
- SQLite: a text in quotes that stands alone in an index, a `primary key` or a `unique` is the name of a column, as in the C library. `create index i on t('abc')` made a file that the C library could not open.
  An index like `on t('email')`, where the column is there, had the text in it and not the column: drop it and create it again. A table with `unique('email')` or `primary key('email')` that an older version made misses
  rows in the same way: create a new table and copy the rows with `insert into .. select`.
- SQLite: `create table`, `create index`, `create view` and `alter table` refuse what the C library does not take. Each of these made a file that it could not open: a type like `varchar(10)` in a column added to a `strict`
  table, `strict strict`, names like `if`, `left`, `cast` and `nothing` where they are none, `default abs(1)` without brackets, expressions in `primary key` and `unique`, `rowid` and `t.a` in an index, `decimal(x)`, a
  foreign key of one column to two, more than 2,000 columns in a table, a key or an index, and more than 500 selects joined by `union`. `alter table` reads what it wrote as a new `create table` before it is done. Files
  that have one of these are still read, and `drop index` now drops an index that cannot be read. `default abc` is the text `abc`, `t window` and `t 'x'` name a table, and `constraint c` may stand alone, as in the C library.
- SQLite: a table that is looked up by `in (..)` is gone through in the order of the values, as in the C library, and not in that of the list. An `update` with a subquery about the same table can see the difference.
- SQLite: `alter table .. rename` finds a name in single quotes, as in `references t('a')` or `on 't'(a)`. It stayed the old one, so that a foreign key was about a column that is not there.
- SQLite: the functions of dates give what the C library gives. `date('2023-02-30')` was null and is `2023-03-02`; the modifier `utc` did nothing; `localtime`, `%k`, `%l` and years before 0 were null;
  `subsec` was ignored; `unixepoch` took any text. `localtime` and `utc` use the zone of `TZ` or `/etc/localtime`, and an error says so when it cannot be read. An index or a check with them is refused, as one with `now` is.
  `now` is one moment for a whole statement. An index on a date that an older version wrote can have other values: `reindex` is not there, so drop it and create it again.
- SQLite: a chain like `a = 1 or a = 2 or ..` with thousands of parts and a join of 64 tables ended the program. The limits are those of the C library now, each with an error: 1000 operators in each other, and 64 tables (it was 60).
- SQLite: a value has at most 1,000,000,000 bytes, and what would be longer is the error `string or blob too big` before memory is taken for it. `replace` in a statement of 70 bytes took 40 GB, and `zeroblob(2000000000)`
  gave half of what was asked for, without an error.
- `sql.quoted` keeps a zero byte in a name, and the databases refuse the query. It left the byte out, so `"a\0b"` named the table `ab`. SQLite also took a text with a zero byte: in `create table` it made a file that no other
  program could open.
