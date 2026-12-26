# Input and output inside of the compiler

[`../IO.md`](../IO.md) is about using it.

The intermediate language has one operation for all calls of the system, `Sys { op, args }`, and one table that says what each `op` is:
`crates/ir/src/sys.rs`. A row gives the Linux number and what each operand is: a number, an address that the system reads or writes
(with the operand that is its length, or the size of the structure), or a path. From the row follow the check of the operands
(`check.rs`), the test that every range lies in the memory before the system sees it, what the optimiser takes for read or written, and
whether output that is held back is written first (every row that is not `quiet`). The result is an `i64`: a value, or minus the error
number.

To add an operation, write

1. a row in the table,
2. its behaviour in the interpreter's world, `crates/backend/src/world.rs`,
3. its number in `web/vow.js`, if it makes sense there,
4. a row in `crates/lower/src/sys.rs` for the builtin,
5. the declaration in the module that owns it.

The random tests of the back end take it from the table.

The interpreter's world is in memory: files, streams, clocks, random bytes from a seed, and connections whose other side is a script.
`World::fail_at` makes one operation fail, and `World::limit_transfers` makes every transfer short. `with_faults` in
`crates/cli/tests/outside/mod.rs` runs a program once for each operation and each error, and demands that it leaves no block and no handle
behind. Use it for every new module.

## Programs and terminals

Five operations are more than one call of the system: starting a program, `Screen` (the size of a terminal), `Pty` (a new one), `Hold` and `Release`. Their code is in `crates/backend/src/x86proc.rs` and `a64proc.rs`.

- **Starting a program** gets one block of bytes with everything in it: the file, the arguments, the environment, the directory. The back end checks that the block ends where it says and that every
  offset lies in it, and makes the tables of pointers itself. The new process does nothing but system calls before `execve`. An error there comes back through a pipe that closes by itself when the program
  runs, so the caller knows which of the two happened. Handles of the parent are closed in the child, and its signals are the usual ones.
- **`Hold`** changes how a terminal reads and starts a small process that waits at a pipe whose other end only this program has. The pipe closes when the program is gone, in whatever way. The
  process then writes the text it was given, sets the terminal back and ends. `Release` closes the pipe and waits for that. The process is in a session of its own, so no signal for the terminal's
  programs reaches it.
- A pipe that the runtime opens for itself never gets the numbers 0 to 2, which would make it a standard stream of the next program.
