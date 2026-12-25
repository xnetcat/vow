### The standard library

- `std/sqlite.vow`: databases in files of SQLite 3, written in Vow. Joins, subqueries, `with recursive`, groups, indexes, foreign keys, `on conflict`, the rollback journal and the write-ahead log. Triggers and window functions are missing.
- `std/query.vow`: a query is checked against the text of a schema while the program is compiled. A wrong name, type, number of parameters or a `null` where none can be does not compile, and the message says where.
- `std/sql.vow`: one interface for databases: parameters, rows as types, transactions that must be ended, migrations and a pool.
- `std/postgres.vow`: PostgreSQL with TLS, SCRAM-SHA-256, prepared statements, `copy` and notifications.
- `std/redis.vow`: Redis with pipelines, transactions and messages.
- `std/kv.vow`: keys and values in one file. A write that was reported is there after a crash.
- `fs.resize`, `fs.lock` and `fs.find_lock` in `std/fs.vow`.

### The language and its checkers

- `Str.byte` of a literal at a position in it computes in proofs, so a total function can read a text while the program is compiled.
