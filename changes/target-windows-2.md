### The standard library

- Programs for Windows start other programs. `std/process.vow` has pipes, statuses, waiting with a limit, and signals there. Each argument arrives as it was given. An argument for a `.bat` or
  `.cmd` file that `cmd.exe` could take for an order is an error, and the file does not start.
- `std/sqlite.vow`, `std/kv.vow` and `fs.lock` work on Windows. The locks are on the same bytes as those of SQLite there.
- `std/sqlite.vow` works beside a program with the C library that leaves its journal there (`journal_mode` `truncate` or `persist`), on every system. On Windows it
  gave the error 16 before, and it took such a journal for one of a program that was killed.
- `std/term.vow`, `std/tui.vow` and all of `std/prompt.vow` work at a console of Windows, which gets its settings back at the end of the program and after a panic.
- `std/pty.vow` works on Windows from version 1809 on.
- `fs.from_system` writes a path from an argument or a variable as the library writes paths: `src\main.vow` on Windows becomes `src/main.vow`.

### The compiler and the tools

- `vow` keeps a cache on Windows without `VOW_CACHE_KEY`. Its key is in `%LOCALAPPDATA%\vow-key`, and only its user has rights there.
