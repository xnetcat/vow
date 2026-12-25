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
