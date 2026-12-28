### What has to be changed in a program from 0.3

- Checked queries for PostgreSQL: `sum(qty * ?)` over a column that is no `bigint` is a `numeric` now, because the parameter is a `bigint`. A row type with `integer` for it does not compile: write
  `cast(sum(qty * ?) as bigint)`.
- `postgres.copy_in` with a statement that asks for no lines, and `postgres.copy_out` with one that gives none, are errors. Before, the lines were dropped without a word.
- `redis.together` refuses `multi`, `exec`, `discard`, `watch`, `hello`, `reset`, `quit` and the commands for subscriptions among its commands.

### The library

- PostgreSQL: a statement that has begun to run is not sent again. After the error `0A000` or `26000` a prepared statement was sent a second time, also when the error came from a procedure that had
  committed. Now that happens only when the server refused the statement before it ran.
- `redis.together` sends the commands when the server has taken `multi`. Before, a server that refused `multi` ran each of them by itself. After an error the connection is out of the transaction, or closed.
- `postgres.copy_in`, long parameters and many Redis commands at once no longer wait for ever when the server sends much before it has read everything.
- PostgreSQL: passwords with letters outside of ASCII are prepared for SCRAM as `libpq` and the server do it (SASLprep): `pa²ss` was refused. The tables for that
  add 90 KB to a program with `std/postgres.vow` (1.5 MB); other programs do not have them.
- PostgreSQL: a prepared statement that is given up is closed on the server, and there are at most 250, also in a transaction. Those that a program makes itself with `prepare` stay.
- Checked queries for PostgreSQL take every `i64` for a whole number: `big = ? + 1`, `coalesce(small, ?)` and `id * ?` failed with "out of range" for one that does not fit into 32 bits. `? between a and b`, `? + ?`
  and `? is null` with whole numbers are accepted.
- Redis: a `subscribe` that the server refuses leaves the connection as it was. Attributes of RESP3 are read and left out; they ended the connection.
- PostgreSQL: a carriage return ends a comment `--`, as it does on the server, also in checked queries.
