# Databases

| Import | Has |
|---|---|
| `std/sql.vow` | one interface for all SQL databases: queries, rows as types, transactions, migrations, pools |
| `std/sqlite.vow` | databases in files of SQLite 3, and in memory |
| `std/postgres.vow` | PostgreSQL over the network |
| `std/query.vow` | queries that are checked against a schema when the program is compiled |
| `std/redis.vow` | Redis |
| `std/kv.vow` | keys and values in one file, without SQL |

All of them are written in Vow; no library of C is loaded. `vow guide sqlite` lists the functions of a module with their types. `std/disk.vow` and `std/wire.vow` are parts that several of them use. The examples are checked by
`crates/cli/tests/guide.rs`, and what each module is tested against is in `crates/cli/tests/db.rs`.

## A database in a file

```vow
import "std/sqlite.vow";

type User : Own { user(id: i64, name: Str) } derive (free)

fn User.columns() -> Str { "id integer not null, name text not null" }

proc User.of_row(ref r: sql.Rows, row: i64) -> sql.As(User) {
  let id = sql.field(r, row, 0, sql.read_int)?;
  let name = sql.field(r, row, 1, sql.read_str)?;
  sql.As.ok(User.user(id, name))
}

proc work(ref c: sql.Conn) -> sql.Done {
  sql.script(c, "create table if not exists users(id integer primary key, name text not null)")?;
  sql.exec(c, "insert into users(name) values (?)", sql.bind(sql.none(), sql.of_str("Ada")))?;
  let below = sql.bind(sql.none(), sql.of_int(100));
  let all = sql.all(c, "select name, id from users where id < ?", below, User.columns(), User.of_row, User.free)?;
  for i in 0..vec.len(all) { print_line($"{all[i].id}: {all[i].name}") };
  vec.free_all(all, User.free);
  sql.Done.ok
}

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

It prints `1: Ada`. A value is a `sql.Value`: `null`, `int`, `real`, `text` or `blob`. Values are parameters, `?` or `?1`, and never become part of the text of a
query. A name that a program chooses, such as that of a table, goes through `sql.quoted`.

A type is a row when it has `T.columns`, `T.to_row` and `T.of_row`, as the first lines of `std/sql.vow` describe. The columns of a query are found by their names,
in any order. A missing column, a value of another type and an unexpected `null` are errors with the name of the column.

| Function | What it does |
|---|---|
| `sql.exec(c, q, args)` | runs one statement; how many rows it changed |
| `sql.all(c, q, args, columns, of_row, free)` | all rows as values of a type |
| `sql.first(c, q, args, columns, of_row)` | the first row, or none |
| `sql.one(c, q, args)`, `sql.number(c, q, args)` | the one value of a query such as `select count(*) from users` |
| `sql.run(c, q, args)` | the rows as they came, for queries that a user types |
| `sql.insert(c, table, columns, row)` | one row of a type |
| `sql.script(c, text)` | several statements, without parameters |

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

`sql.migrate(c, steps)` runs the steps that a database has not had yet, each in a transaction. It refuses a step whose text was changed after it ran.

A pool (`sql.pool_new`) opens connections when they are needed. A function that says `needs sql.Source` takes its connections from the pool that the program gives it
with `provide`. A test gives it `sql.pool_of(sqlite.memory())`.

## Queries that are checked

`std/query.vow` takes the text of the `create table` statements beside the query. A name that is not there, a value of another type, `null` where it cannot be, and a
wrong number of parameters or values do not compile.

```vow-error
// expect: E2035
import "std/query.vow";

const SHOP: Str = """
create table users(id integer primary key, email text not null, name text);
""";

proc rename(ref c: sql.Conn, id: i64, name: Str) -> sql.Count {
  query.exec(c, SHOP, "update users set nme = ? where id = ?", query.int(query.text(query.none(), name), id))
}
```

The message has the line `goal: query.no_column(17, 20)`: the characters 17 to 20 of the query name no column. The reasons are listed under `query.Verdict`. With `name`
it compiles:

```vow
import "std/query.vow";

const SHOP: Str = """
create table users(id integer primary key, email text not null, name text);
""";

proc rename(ref c: sql.Conn, id: i64, name: Str) -> sql.Count {
  query.exec(c, SHOP, "update users set name = ? where id = ?", query.int(query.text(query.none(), name), id))
}
```

`query.all` and `query.first` also compare the columns of the result with those of the row type. `query.text_or_null` and its like are for parameters that may be `null`.

The compiler computes `query.verdict`, an ordinary function, and both of its checkers do. No macro and no database is involved. One query takes about 0.2 s of
compile time. What the check does not see:

- whether the database has these tables: make them from the same text, with `sql.script` or a step of `sql.migrate`;
- `check`, unique values and foreign keys, and whether `on conflict` names something unique;
- the rule of Postgres that a column beside `count(*)` must stand in `group by`;
- `union`, `with`, window functions, `alter table` in the schema, and functions outside of the list in `query.function`. It refuses these; use `sql.all`.

It was compared with SQLite 3.45.1 on random queries: SQLite prepared every query that it accepted, and every value had the type that it said.

## SQLite

The files are those of SQLite 3, in both directions, with a rollback journal or a write-ahead log. SQL has joins, subqueries, common table expressions, `union`, groups,
`returning`, `on conflict`, foreign keys, `check`, views, `alter table`, savepoints, and indexes on expressions or on some of the rows.

- **Not supported**, each with an error that says so: triggers, window functions, `right join`, tables `without rowid`, virtual tables such as full text search, and
  text in UTF-16.
- **Other than in the C library:** foreign keys are checked unless `pragma foreign_keys = off`, and a missing parameter is an error.
  A subquery in `update` sees the table as it was before the statement, where the C library shows it rows that are changed already. When several rows of
  `update .. from` match, SQLite does not say which one counts, and it can be another one here.
- **Several processes.** They can use one file, also together with programs that use the C library. One writes at a time. In the mode `wal` readers wait for each other too, because
  the shared memory of SQLite is not used. `pragma busy_timeout = 5000` says how many milliseconds to wait.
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
and `postgres.listen`, `postgres.notify` and `postgres.wait`.

- `?` becomes `$1`; `??` is the operator `?` of Postgres.
- Whole numbers, `bool`, real numbers and `bytea` have types of their own. All other types come as the text that Postgres prints, so `numeric` keeps its digits.
- TLS is used unless the server is on this machine; `sslmode` in the address says otherwise. The certificate is always checked. A password is proved with SCRAM-SHA-256, and sent as
  it is only over TLS. MD5 is refused.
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

`redis.ask(c, command)` sends any command. `redis.all` sends many at once, and `redis.together` runs them as one transaction. `redis.subscribe` and `redis.wait` receive
messages. Clusters and sentinels are not supported. This client was tested against a server that the tests script, and not against Redis itself.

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

`std/sqlite.vow` and `std/kv.vow` keep every change that they reported as done. The tests stop the disk of `std/fake.vow` after each single change of a file, drop some of what
was not synced, open the file again and compare. What stays after a crash rests on the system and the disk doing what `fsync` promises.
