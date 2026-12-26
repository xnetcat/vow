### The standard library

- SQLite with a write-ahead log: what Vow commits is no longer lost, and the database no longer gives an I/O error, when another program that uses the C library was killed right before and the
  system has not yet taken away all of its locks. Vow waits for them now, as `pragma busy_timeout` says. The time between the two locks
  is very short, so this was rare.
