# Databases

| Import | Has |
|---|---|
| `std/sql.vow` | one interface for all SQL databases: queries, rows as types, transactions, migrations, pools |
| `std/query.vow` | queries that are checked against a schema while the program is compiled |
| `std/sqlite.vow` | databases in files of SQLite 3, and in memory |
| `std/postgres.vow` | PostgreSQL over the network |
| `std/redis.vow` | Redis |
| `std/kv.vow` | keys and values in one file, without SQL |

`std/sqlite.vow` and `std/kv.vow` need locks of files. In WebAssembly they give `io.unsupported()`.

All of them are written in Vow; no library of C is loaded. `vow guide sqlite` lists the functions of a module with their types. `std/disk.vow` and `std/peer.vow` are parts that several of them use. The examples are checked by
`crates/cli/tests/guide.rs`, and what each module is tested against is in `crates/cli/tests/db.rs`.

## A database in a file

```vow
import "std/row.vow";
import "std/sqlite.vow";

type User : Own { user(id: i64, name: Str) } derive (free, row)

proc work(ref c: sql.Conn) -> sql.Done {
  sql.script(c, "create table if not exists users(id integer primary key, name text not null)")?;
  sql.exec(c, "insert into users(name) values (?)", sql.bind(sql.none(), sql.of_str("Ada")))?;
  let below = sql.bind(sql.none(), sql.of_int(100));
  let all = sql.all(c, "select name, id from users where id < ?", below, User.columns(), User.of_row, User.free)?;
  for i in 0..vec.len(all) { print_line($"{all[i].id}: {all[i].name}") };
  vec.free_all(all, User.free);
  sql.Done.ok
}

// prints: 1: Ada
proc main() -> i64 {
  let c = sqlite.memory();                   // sqlite.open("shop.db") gives `ok(c)` or `error(e)`
  let r = work(c);
  sql.close(c);
  match r {
    ok => 0,
    error(e) => {
      let s = sql.message(e);
      print_line(Str.clone(s));
      Str.drop(s);
      1
    },
  }
}
```

A value is a `sql.Value`: `null`, `int`, `real`, `text` or `blob`. Values are parameters, `?` or `?1`, and never become part of the text of a
query. A name that a program chooses, such as that of a table, goes through `sql.quoted`. One with a zero byte in it stays as it is, and both databases refuse the query.

A type is a row when it has `T.columns`, `T.to_row` and `T.of_row`. `derive (row)` makes them ([`LIBRARY.md`](LIBRARY.md#stdrowvow)), and the first lines of `std/sql.vow` describe them for those who write them by hand. The columns of a query are found by their names,
in any order. A missing column, a value of another type and an unexpected `null` are errors with the name of the column.

### A table for a type

`T.columns()` can stand in a `create table` of SQLite: `$"create table users({columns})"`. PostgreSQL has other types, so write the table by hand there, with the same names in quotes. `T.to_row` and `T.of_row` are for both.

| Field | SQLite, `T.columns()` | PostgreSQL |
|---|---|---|
| `i64` | `integer` | `bigint`; an `integer` has 4 bytes, and a larger number is an error |
| `f32` | `real` | `real` or `double precision` |
| `f64` | `real` | `double precision`; **a `real` has 4 bytes, and the other digits are lost without an error** |
| `Bool` | `integer` | `boolean` |
| `Str`, a type of choices | `text` | `text` |
| `sql.Blob` | `blob` | `bytea` |
| `sql.Value` | no type: it keeps every value as it is | the type that you need |

A table of SQLite that is `strict` wants a type for each column: write `any` for a `sql.Value` there. In a table that is not, `any` makes a number of the text `007`.

| Function | What it does |
|---|---|
| `sql.exec(c, q, args)` | runs one statement; how many rows it changed |
| `sql.all(c, q, args, columns, of_row, free)` | all rows as values of a type |
| `sql.first(c, q, args, columns, of_row)` | the first row, or none |
| `sql.one(c, q, args)`, `sql.number(c, q, args)` | the one value of a query such as `select count(*) from users` |
| `sql.run(c, q, args)` | the rows as they came, for queries that a user types |
| `sql.insert(c, table, columns, row)` | one row of a type |
| `sql.script(c, text)` | several statements, without parameters |

`sql.all`, `sql.first` and their checked forms run the statement before they read its rows, on SQLite and on PostgreSQL. After `insert`, `update` or `delete` with `returning`, an error of the
kind `mismatch`, about a column or a value of a row, therefore does not mean that nothing was written. Run such a statement in `sql.within`, which undoes it then, and do not repeat it without looking.

## Transactions

`sql.within` runs a function in a transaction. It commits if the function gives `ok`, and undoes everything if it gives an error, also by `?`.

```vow
import "std/sql.vow";

proc moved(ref c: sql.Conn, from: i64, to: i64, sum: i64) -> sql.Result(Unit) {
  let less = sql.bind(sql.bind(sql.none(), sql.of_int(sum)), sql.of_int(from));
  let more = sql.bind(sql.bind(sql.none(), sql.of_int(sum)), sql.of_int(to));
  sql.exec(c, "update accounts set n = n - ? where id = ?", less)?;
  sql.exec(c, "update accounts set n = n + ? where id = ?", more)?;
  sql.Result.ok(Unit.unit)
}

proc move(ref c: sql.Conn, from: i64, to: i64, sum: i64) -> sql.Result(Unit) {
  sql.within(c, proc(ref c) => moved(c, from, to, sum), proc(u) => u)
}
```

`sql.begin(c)` turns a connection into a `sql.Tx`, which has to be used exactly once: a program that forgets `sql.commit` or `sql.rollback` does not compile. If the
error of a commit has the kind `lost`, the connection broke while the answer was on its way, and only a look at the rows says whether the changes were kept.

`sql.migrate(c, steps)` runs the steps that a database has not had yet, each in a transaction. It refuses a step whose text was changed after it ran. Several processes may
call it at the same time: each step is run by one of them, and the others wait.

A pool (`sql.pool_new`) opens connections when they are needed. A function that says `needs sql.Source` takes its connections from the pool that the program gives it
with `provide`. A test gives it `sql.pool_of(sqlite.memory())`.

## Queries that are checked

`std/query.vow` compares a query with a schema while the program is compiled. The schema is the text of the `create table` statements. A name that is not there, a value of
another type, `null` where none can be, and a wrong number of parameters do not compile:

```vow-error
// expect: E2035
import "std/query.vow";

const SHOP: Str = """
create table users(id integer primary key, email text not null, name text);
""";

fn shop() -> query.Schema { query.sqlite(SHOP) }

proc rename(ref c: sql.Conn, id: i64, name: Str) -> sql.Count {
  query.exec(c, shop(), "update users set nme = ? where id = ?", query.int(query.text(query.none(), name), id))
}
```

```text
shop.vow:11:43: error[E2035]: `nme`: the table has no such column; it has id, email, name
   |
11 |   query.exec(c, shop(), "update users set nme = ? where id = ?", query.int(query.text(query.none(), name), id))
   |                                           ^^^
```

With `name` it compiles. `query.all` and `query.first` also compare the columns of the result with the row type:

```vow
import "std/query.vow";
import "std/row.vow";
import "std/sqlite.vow";

const SHOP: Str = """
create table users(id integer primary key, email text not null, name text);
""";

fn shop() -> query.Schema { query.sqlite(SHOP) }

type User : Own { user(id: i64, email: Str) } derive (free, row)

proc work(ref c: sql.Conn) -> sql.Done {
  sql.script(c, SHOP)?;
  query.exec(c, shop(), "insert into users(email) values (?)", query.text(query.none(), "ada@example.com"))?;
  let after = query.int(query.none(), 0);
  let all = query.all(c, shop(), "select id, email from users where id > ?", after, User.columns(), User.of_row, User.free)?;
  for i in 0..vec.len(all) { print_line($"{all[i].id}: {all[i].email}") };
  vec.free_all(all, User.free);
  sql.Done.ok
}

// prints: 1: ada@example.com
proc main() -> i64 {
  let c = sqlite.memory();
  let r = work(c);
  sql.close(c);
  match r {
    ok => 0,
    error(e) => {
      sql.Error.free(e);
      1
    },
  }
}
```

Parameters are given with their types: `query.int`, `query.real`, `query.text`, `query.bool`, `query.blob`. `query.text_or_null` and its like take an option, and what they give does not go into
a column that is `not null`. The schema, the query and the row type have to be known to the compiler: a literal, a `const`, or a function without parameters. Write the schema as
such a function, as `shop` above: it is computed once for all queries of the file.

A type written by hand works as one with `derive (row)`. In `T.columns()` only `integer`, `real`, `text` and `blob` are types, with `not null` directly behind them. A column without a
type, which is a field of type `sql.Value`, takes every value and null. What stands behind the type, such as `primary key` or `check (..)`, does not count. For PostgreSQL a row's
`integer` takes `smallint`, `integer`, `bigint` and `boolean` of the table, `real` takes these numbers, `real` and `double precision`, `blob` takes `bytea`, and `text` takes
`numeric`, dates, times, `uuid` and `json` too.

A list goes to PostgreSQL as one parameter, for `any` and `all`: `select name from users where id = any (?)` with `query.ints(query.none(), ids)`, where `ids` is a `vec.Vec(i64)`. `query.reals` and `query.texts` do
the same. The query stays one text however many values there are, and an empty list is fine: nothing is in it. `id = any (select ..)` works, too. SQLite has no `any`.

`query.postgres(text)` checks for PostgreSQL. Each of the two dialects accepts only the functions and types that its database has. A query that was checked for one is an error of the kind
`unsupported` on a connection to the other, and is not sent.

PostgreSQL gives a parameter the type of what stands beside it, down to the size: with `big = ? + 1` it would be an `integer`, and 5000000000 an error. In a checked query a whole number has 64 bits there: before
the first run of a query with such parameters the client asks the server for their types, and prepares it with `bigint` in place of `integer` and `smallint`. That is one round trip more, once for each such query on a connection.
Beside `real`, `double precision` and `numeric` the parameter has that type. The arguments of `substr`, `substring` and `round` behind the first one are an `integer`. So is a parameter with which one begins, and a larger number is an error there. Deeper in such an argument a parameter has the type that the server finds, which can be an `integer` or a `smallint`, too. An index on an `integer` or `smallint` column is
used as before. One on an expression, such as `(n + 1)`, is not used for `n + ? = ?`, which has 64 bits: write `n + cast(? as integer) = ?`.

The sum of `bigint` values is a `numeric`, as with columns. So the sum of `n * ?`, `coalesce(n, ?)`, `case .. then ? else n end` or `n % ?` is one, when `n` is an `integer` or `smallint` and the parameter a whole number. A row type
with an `integer` for it does not compile; write `cast(sum(n * ?) as bigint)`.

In PostgreSQL a parameter has one type for the whole statement, which the server finds from its first use. `? between a and b` and `? in (a, b)` with columns that are not texts, or that are `char(n)`,
need `cast(? as bigint)` or the like. In `sql.run` and its like nothing is said to the server: write `cast(? as bigint)` there when the number may be larger than its neighbour. Values of `json` and `jsonb` are not compared, sorted or grouped in a checked query; `cast(data as text)` is.

The compiler computes `query.verdict`, a function of the texts, and both of its checkers do. No database runs for it.

A select in brackets can stand in place of a table, with a name behind it: `from (select ..) as x`. `filter (where ..)` stands behind `count` and its like, and `is [not] distinct from` compares with null as
a value. For SQLite the check also knows `insert or ignore`, `insert or replace`, `replace into`, `update .. from`, `glob`, `escape`, `is` with any value, and `collate nocase`, `binary` and `rtrim`. Both have `->` and `->>`; for SQLite nobody knows the type of what `->>` gives, so read it with `cast(doc ->> 'n' as integer)`. For PostgreSQL
it knows `::type`, `is true` and `is false`, `interval '1 day'` with `+`, `-` and `*`, `update .. from`, `delete .. using`, and `for update` or `for share` with `of t`, `nowait` and `skip locked`.

**It refuses** correct queries too. The message names the word or the sign that the check does not know. `sql.run`, `sql.all` and their like take every query, and errors come when it runs.

| Refused | In its place |
|---|---|
| `union`, `with`, window functions | two queries, or a select in brackets |
| `id = any (array[..])`, `id = any (?)` for SQLite | `id in (..)` |
| `join .. using (id)` | `join .. on a.id = b.id` |
| in PostgreSQL `group by lower(name)` | `group by 1`, the number of the column of the result |
| `having` without `group by` | `select x.n from (select count(*) as n from t) as x where x.n > 5` |
| `distinct on (..)` | `min` or `max` with `group by` |
| `like '..' escape ?`, `limit 1 + 1` | a letter in quotes; a number or a parameter |
| a function that it does not know, such as `group_concat`, `json_extract`, `date_trunc`, `extract`, `to_char`, `string_agg`, `greatest`, `gen_random_uuid` | the same in Vow, on the rows |
| in PostgreSQL `~`, `similar to`, `@>`, `collate`, arrays | `like` |
| in PostgreSQL `current_date - 7`, `now() - created_at` | `current_date - interval '7 days'`; the difference in Vow |
| in PostgreSQL `cast('1' as integer)` | `1` |
| a text and a number in one `case`, `coalesce` or comparison | `cast(.. as text)` |
| in a schema `alter table`, two tables of one name, two columns of one name | the table as it is in the end |
| in a schema for SQLite computed columns, `on conflict` at a column, `without rowid` | `std/sqlite.vow` does not have them |

**It does not see**

- whether the database has these tables. Make them from the same text, with `sql.script` or a step of `sql.migrate`;
- whether rows keep to `check`, unique columns and foreign keys, whether a sum goes over 64 bits, and whether a text is a date or a uuid in PostgreSQL. These stay errors when the program runs;
- in a schema for SQLite, the type of a default in brackets that is neither a literal nor one call of a known function: `default (1 + 2)`, `default (strftime('%s', 'now'))` and a function that the check does not know, such as `randomblob`, are taken for values of the column's type. `default ('bad')` at an `integer` column is seen: the column can hold every type then;
- in SQLite, `null` out of numbers that are not: `9e999 - 9e999` and `0 * 9e999` are null there, and so is `w - w` when `w` is infinite. The check takes a difference, a sum and a product of `not null` columns for `not null`.
  If a column can hold an infinite number, `coalesce(w - v, 0.0)` or a `check` on the column helps; otherwise the program gets the error `NOT NULL constraint failed` or a `mismatch` when it runs;
- in PostgreSQL, whether a type with a name of your own is an array: `||` between it and a text is accepted;
- what other programs wrote into a table of SQLite that is not `strict`: such a column takes values of any type. `sql.read_int` gives an error for a text in an `integer` column (`n: a whole number is expected and a text is there`).

**Compile time.** `vow check` without a cache, with both checkers, on one core of a busy x86-64 machine. A table has 7 columns and 250 bytes of text. A program that only
imports `std/sql.vow` takes 0.7 s.

| Schema | Queries | Time | Memory |
|---|---|---|---|
| 3 tables | 1 of 200 bytes | 1.2 s | 49 MB |
| 3 tables | 21 of 200 bytes | 1.4 s | 48 MB |
| 100 tables | 1 of 200 bytes | 1.7 s | 65 MB |
| 100 tables | 20 of 2,000 bytes | 3.4 s | 66 MB |
| 400 tables | 1 of 200 bytes | 3.5 s | 124 MB |

What a declaration may take is limited (`LANGUAGE.md` 3.8), and each one with a query pays for the schema. The limit is at 420 such tables, 107,000 bytes of text. A query over it is `E2038`. Give a large database one
schema for each group of tables that queries join, and put many queries into functions of their own.

## SQLite

The files are those of SQLite 3, in both directions, with a rollback journal or a write-ahead log. SQL has joins, subqueries, common table expressions, `union`, groups,
`returning`, `on conflict`, foreign keys, `check`, views, `alter table`, `reindex`, savepoints, and indexes on expressions or on some of the rows.

- **Not supported**, each with an error that says so: triggers, window functions, `right join` and `full join`, tables `without rowid`, virtual tables such as full text search, temporary tables, columns that are
  worked out from others (`generated always as`), `on conflict` at a column or a key of `create table` (say it in the statement), the functions for JSON (`->` and `->>` are there, on JSON and not on JSON5), `vacuum`, `analyze`, `explain`, `attach`, files with `auto_vacuum`, which
  can only be read, and text in UTF-16.
- **Limits** are those of the C library: 1,000,000,000 bytes in a value, 1000 operators in each other (`a or b or c` has two), 64 tables in a join, 500 selects joined by `union` and its like, and 2000 columns in a table, a key, an index or a result. Brackets and subqueries can stand in each other about 50 times.
- **Time zones.** `localtime` and `utc` use the zone that the variable `TZ` or the file `/etc/localtime` names. When that cannot be read it is an error, where the C library takes UTC. Windows has no such file: set `TZ` to a rule there, such as `CET-1CEST,M3.5.0,M10.5.0/3`. An index or a `check` cannot use them.
- **Other than in the C library:** foreign keys are checked unless `pragma foreign_keys = off`, and a missing parameter is an error. `begin exclusive` is `begin immediate`:
  others can read until the commit.
  When several rows of `update .. from` match, SQLite does not say which one counts, and it can be another one here.
  `indexed by i` and `not indexed` are read and change nothing: the plan chooses the index, and a name that is not there is no error.
- **Other results:** the last digits of a sum of real numbers; `sum` is an error when the whole numbers go over 64 bits, also when a real one follows; `1 or abs(-9223372036854775808)` is 1 and
  no error; `substr` with positions near the greatest number; `like` and `glob` on text that is not UTF-8, and on blobs where the C library was built to leave these out, as in Debian and Ubuntu; `printf('%.0f', 1.6)` is 2 (1 in
  SQLite 3.45.1), and digits behind the 17th that `!` asks for; the numbers of new rows after the greatest one was used; the order of rows without `order by`, and what depends on it: which of `1` and `1.0`
  or `a` and `A` stands for a group. `insert or fail` and `insert or rollback` are errors, and so is a function that this module
  does not have, such as `degrees` and `timediff`.
- **Errors of SQLite 3.45.1 that are not here:** `1 in (select a from t)` is null when `t` has a null and no 1, also with an index on `a desc` (0 there), and `pragma integrity_check` does not
  complain about a `not null` column with a default that `alter table` added. `insert or replace` and `update or replace` in a table that refers to itself do not accept a row whose partner is missing, and a statement
  that failed because of two foreign keys, one of them deferred, does not make a later `commit` fail.
- **Deferred foreign keys** (`deferrable initially deferred`) are checked when the transaction commits. While a row still misses its partner, `create`, `drop` and `alter table` are refused.
- **A table that this module cannot read, or cannot change** because it has a trigger or an index with an unknown function: a row that such a table refers to cannot be deleted, nor get another
  key, and its table cannot be dropped, when nobody can know what else would have to change. The error is `unsupported` and names the reason. `pragma foreign_keys = off` allows it.
- **A foreign key between columns of different types.** A row refers to another one when its value, made what it would be in the column there, is the same. `delete` and `update` find the rows by this
  rule, too. SQLite 3.45.1 finds others then: a text `2.0` that refers to the number 2 makes `on delete cascade` an error, and with a number in a column without a type that refers to a text the row stays without its partner.
- **Several processes.** They can use one file, also together with programs that use the C library. One writes at a time. In the mode `wal` readers wait for each other too, because
  the shared memory of SQLite is not used. `pragma busy_timeout = 5000` says how many milliseconds to wait. For the same reason a program with the C library that has a file in the mode
  `wal` open keeps this module out, for reading too: the answer is `busy` until it closes the file. With a rollback journal both take turns,
  also when that program leaves its journal there (`truncate` and `persist`).
- **Files beside the database** (`-journal`, `-wal`) have the mode of the database, whatever the umask of the process is. When root writes a database of another user, they belong to
  that user, as with the C library. A symbolic link is followed first, so they stand beside the
  file that it leads to. A link that has the name of one of them is not followed: that is an error, as with the C library.
- **Memory.** A transaction keeps the pages that it changed in memory until it commits, about three times their size: an update of 100,000 pages of 4096 bytes took 1.2 GB. Divide a larger one.
- **Speed.** Slower than the C library, most of all when writing. Instructions on a table of 200,000 rows, as a multiple of what the shell of SQLite 3.45.1 needs: sorting 0.5,
  groups 1.4, lookups by key 2.9, sums 4.3, `create index` 4.2, joins 7.4, inserting 8.4, deleting 9.7, updating 13.

## PostgreSQL

```vow
import "std/postgres.vow";

proc users(ref address: Str) -> sql.Count {
  let c = postgres.open(address)?;           // postgres://ada:secret@db.example.com/shop
  let n = sql.number(c, "select count(*) from users where joined > ?", sql.bind(sql.none(), sql.of_str("2026-01-31")));
  sql.close(c);
  n
}
```

Everything of `std/sql.vow` works on such a connection. `postgres.connect` gives one that also has `postgres.copy_in` and `postgres.copy_out` for many rows at once,
and `postgres.listen`, `postgres.notify` and `postgres.wait`. A statement given to `postgres.copy_in` or `postgres.copy_out` that is no such `copy` runs, and is an error afterwards.

- `?` becomes `$1`; `??` is the operator `?` of Postgres.
- A statement is prepared once for each connection, under a name such as `vow_7`, and at most 250 are kept. When the server refuses a prepared statement before it runs, because a table has changed, it is
  prepared anew and sent again; in a transaction the error is the program's. A statement that has begun to run is never sent twice. When the program has a statement of that name itself, the next name is
  taken, and in a transaction one statement fails with 42P05 first.
- While a statement is sent, `wait` begins anew only with bytes that the server takes, however few. More than 64 MB from the server before it has read a message is an error.
- Whole numbers, `bool`, real numbers and `bytea` have types of their own. All other types come as the text that Postgres prints, so `numeric` keeps its digits.
- `connect_timeout` in the address is the time to connect, in seconds, and 10 when nothing is said. A query may take as long as it wants, unless the options of `postgres.connect` have a `wait`.
- A user or a password with one of the characters `@ : / ? # [ ] %` is written with `%40` and so on in an address. An error never shows a part of the address that can belong to it.
- **Limits:** 1 GB for a statement or a parameter, as in the server, 600,000 rounds of SCRAM, and 65,536 notifications that nobody has asked for with `postgres.wait`. More is an error.
- TLS is used unless the server is on this machine; `sslmode` in the address says otherwise. The certificate is always checked. A password is proved with SCRAM-SHA-256, in the form of SASLprep (RFC 4013) that
  the server and `psql` use: `²` is `2` there. It is sent as it is only over TLS. MD5 is refused.
- **Not supported:** Unix sockets, cancelling a query, channel binding, and sending several queries at once.

## Redis

```vow
import "std/redis.vow";

proc visit(ref c: redis.Conn, ref who: Str) -> redis.Got {
  redis.add(c, "visits", 1)?;
  redis.set(c, "last", who, 60000)?;         // for a minute
  redis.get(c, "last")
}
```

`redis.ask(c, command)` sends any command. `redis.all` sends many at once, and `redis.together` runs them as one transaction: it sends `multi`,
waits until the server takes it, and sends the commands and `exec`, so it waits twice for the network. After the error `said` none of them has run, unless its text says so. After `lost` the connection is over, and
nobody knows whether they have run: the answer to `exec` may have been on its way. The program does not send `multi`, `exec` or `discard` between them. When it has sent `multi` itself before, `redis.together` sends
nothing, and that transaction stays open. Between a `multi` and an `exec` of the program, `subscribe` and its like, `hello`, `reset` and `quit` are refused before they are sent.
`redis.subscribe` and `redis.wait` receive
messages. A connection that the server has subscribed to a channel takes only commands about subscriptions, as Redis has it, until it has left the last one; after `hello 3` it takes all. A command that has no answer or several, such as `monitor` or `subscribe a b`, is refused before it
is sent. Connecting takes at most 10 seconds, unless the options of `redis.connect` say otherwise. 65,536 messages wait at most for `redis.wait`. Clusters and sentinels are not supported. This client was tested against a server that the tests script, and not against Redis itself.

## Keys and values in a file

```vow
import "std/kv.vow";

proc visit(ref db: kv.Db) -> kv.Done {
  kv.put(db, "user/1", "Ada")?;                                    // on the disk when it answers `ok`
  kv.write(db, kv.unset(kv.set(kv.batch(), "user/2", "Bob"), "user/1"))   // both or none
}
```

`kv.open("shop.kv")` opens a store. `kv.prefix(db, "user/", 100)` gives keys and values in order. All keys are in memory, about 100 bytes and the key for each; values stay in
the file. One program has a store open at a time, and its threads share it with `kv.share`.

## What a crash leaves

What `std/sqlite.vow` and `std/kv.vow` reported as done is there after a power failure. `kv.write_later` is the exception: it reports before the disk has the change. The next `kv.write`, also an empty
one, or `kv.sync` makes it certain. This rests on the system and the disk doing what `fsync` promises. On macOS it is `F_FULLFSYNC`.

- A new file also needs its directory synced. A file system that has no such operation says so, and that counts as done. A directory that the program may write and not read is an error,
  because nothing can be said about the file then.
- Every commit is synced: `pragma synchronous` has the value `full` and takes no other.

The tests stop the disk of `std/disk.vow` after each single change of a file, drop some of what was not synced, open the file again and compare. They do the same when only the program ended there and
another one was at the file when the power failed.
