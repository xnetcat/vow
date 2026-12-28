### The standard library

- New is `std/dir.vow`: an open directory, and files, directories and names below it. A path below it cannot lead out of it, no link on the way is followed, also not one that
  another process puts there in the meantime (in Node outside of Linux and in `node:wasi` such a process still can, see "Below an open directory" in `docs/IO.md`).
  `dir.place`, `dir.keep_new` and `dir.rename_new` give a name only if it is free. `std/archive.vow` writes with it, and `varc` packs with it, too.
- `vdiff` and the file manager of `examples/tui` no longer replace a file that another program made just before, where the file system has a rename that replaces nothing.
- `site.open`: a link in the directory of a page that leads out of it is an error.
- `std/sqlite.vow` and `std/kv.vow`: the files that root makes beside a database of another user (journal, log, lock) belong to that user, as with SQLite. A link beside a database is
  never followed. A store that makes its next copy takes away what has the name of that copy and writes into no file that it did not make. New are `fs.owner` and `fs.owner_of_handle`.
- `std/kv.vow`: each copy of a store has the mode of the store. Every second one had the mode 0644 less the umask, so that a store with the mode 0600 could be read by everybody after it.
- `mcp.tools`: a server that never ends its list is the error `io.too_long()`, and a tool that wants more than 100 arguments in headers is left out.
- `tls.read` ends with an error when the other side sends nothing but empty records.
- `std/redis.vow`: the values in all lists of an answer count together, 67,108,864 at most, as its documents said. `std/postgres.vow` keeps the first error of a statement and not all
  that a server sends.

### What has to be changed in a program from 0.2.0, 0.2.1 or 0.2.2

- `archive.Draft` has a field more, `dir`. A program that takes one apart with `let draft(h, at, to) = d;` writes `let draft(h, dir, at, to) = d;`, and `at` and `to` are names in that directory
  and no paths.
- A page whose files are links to places outside of its directory does not open with `site.open` any more. Copy them, or open the directory in which they are.
