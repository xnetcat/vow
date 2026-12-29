### What has to be changed in a program from 0.3

- Checked queries for PostgreSQL: a whole-number parameter has 64 bits also beside an `integer` or `smallint` column, so the sum of such a value is a `numeric`, as that of a `bigint` is: `sum(n * ?)`, `sum(coalesce(n, ?))`,
  `sum(case .. then ? else n end)`, `sum(n % ?)`. A row type with an `integer` for it does not compile. The message names the cast: `cast(sum(n * ?) as bigint)`. Columns that are `bigint`, `numeric`, `real` or `double precision` are not concerned.
- `postgres.copy_in` with a statement that asks for no lines, and `postgres.copy_out` with one that gives none, are errors. Before, the lines were dropped without a word.
- `redis.together` refuses `multi`, `exec`, `discard`, `watch`, `hello`, `reset`, `quit` and the commands for subscriptions among its commands. While a `multi` of the program is open, `subscribe` and its like, `hello`, `reset` and
  `quit` are refused.
- `sql.Ask` has one more constructor, `checked`. A driver of your own for `sql.conn` does the same for it as for `query`, when its database asks each value for its type.

### The library

- PostgreSQL: a statement that has begun to run is not sent again. After the error `0A000` or `26000` a prepared statement was sent a second time, also when the error came from a procedure that had
  committed. Now that happens only when the server refused the statement before it ran.
- `redis.together` sends the commands when the server has taken `multi`. Before, a server that refused `multi` ran each of them by itself. After an error the connection is out of the transaction that `redis.together` began, or closed. One that the
  program began itself stays open, and nothing is sent.
- `postgres.copy_in`, long parameters and many Redis commands at once no longer wait for ever when the server sends much before it has read everything. The time limit `wait` begins anew only with bytes that the server takes, and it can send at most 64 MB
  meanwhile.
- PostgreSQL: passwords with letters outside of ASCII are prepared for SCRAM as `libpq` and the server do it (SASLprep): `pa²ss` was refused. The tables for that
  add 90 KB to a program with `std/postgres.vow` (1.5 MB); other programs do not have them.
- PostgreSQL: a prepared statement that is given up is closed on the server, and there are at most 250, also in a transaction. Those that a program makes itself with `prepare` stay.
- Checked queries for PostgreSQL: `substring(t, ?)` with a whole number gave null or another part, because the server took the number for a pattern. It gives the part of the text now, as `substr(t, ?)` does.
- Checked queries for PostgreSQL take every `i64` for a whole number: `big = ? + 1`, `coalesce(small, ?)` and `id * ?` failed with "out of range" for one that does not fit into 32 bits. The first run of such a query on a connection asks the server for the types
  of the parameters, which is one round trip more.
- Redis: a `subscribe` that the server refuses leaves the connection as it was. Attributes of RESP3 are read and left out; they ended the connection.
- PostgreSQL: a carriage return ends a comment `--`, as it does on the server, also in checked queries.
- PostgreSQL: a driver call for a checked query with fewer or more values than the statement has parameters was an answer without rows, though nothing had run. It is the error of the server now.
