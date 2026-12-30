### The language and the library

- A `const` can be a list of lists, a value with lists in it, or an `Array`: `const ROWS: vec.Table(vec.Vec(i64), _) = [[1], [2, 3]];`, `const DAYS: Array(i64, _) = [31, 28, 31];`. `_` is counted in the
  types of the inner lists, too, and `auto` proves an index into one of a `vec.Table(vec.Table(i64, _), _)`.
- A call that leaves out a type finds it also where it gives a refinement and the type under it is expected: `vec.table_one(3)` where a `vec.Vec(u8)` is.
- `std/vec.vow` has new functions that lists are made of. A program that declares `vec.table_2`, `vec.table_3`, `vec.table_4`, `vec.table_8`, `vec.table_64`, `vec.table_and`, `vec.table_array` or `vec.table_array_from` has to rename it, and so has one that declares `hpack.Field` or `hpack.STATIC`.

### The compiler and the tools

- The constants of a native program are no longer copied when it starts, but for the first 16 KiB: their pages in the file become pages of the memory, on Linux and macOS and for both processors. On Windows they are
  copied. They cannot be written, on any of the three.
- A constant of 100,000 numbers can be compiled. `vow check` takes about 2 KB of memory for each `i64` in a list, where it took 23 KB, and gave up on 100,000 numbers.
- A field `x: Half(100)` of a type `type Half(n: i64) = i64 where 0 <= self && self * 2 in 0..n` takes one byte.
