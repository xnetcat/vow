### What has to be changed in a program from 0.3

- `c.long` and `c.ulong` have 32 bits in C on Windows. A program for Linux or macOS does not change.
- `fs.turned` and `fs.with_slashes`, helpers of `std/fs.vow`, are gone: `winpath.turned` is the first one, and `winpath.slashes(p)` gives what the second one did.

### Targets

- A program on Windows can call C and be called back, with everything that [`docs/FFI.md`](../docs/FFI.md) describes for Linux and macOS, and with threads. A library is a DLL: `"c"` is `ucrtbase.dll`, any other name `NAME.dll`,
  and `link NAME windows "FILE"` in `vow.pkg` names another file. If a DLL or a function in it is missing, the program says which and ends with status 127. The error `E4070` is gone.
- Libraries for C on Windows: `vow build --emit obj|lib|shared --target windows-x86_64` writes `NAME.obj`, `NAME.lib`, or `NAME.dll` with the import library `NAME.dll.lib`. Visual Studio, clang, Rust and Python use them, several in one process, from any thread, and a DLL can be
  loaded and let go of again and again.
- A number that does not fit into a `long` of 32 bits ends the program with status 133 where it goes to C. The text of the program and its proofs are the same on all systems.

### The standard library

- `std/winpath.vow` reads names of files as Windows writes them (`C:\a`, `\\server\share\a`), on every system. `fs.is_absolute`, `fs.normal`, `fs.resolve`, `fs.name`, `fs.parent` and `fs.relative` do it by the system on which the program runs. `std/path.vow` is as it was.
- `fs.open` and others on Windows find `\\server\share` itself. It was taken for a name that ends in `.`.
- `term.can_suspend()` says whether `term.suspend` can stop the program. On Windows it is `false`, and `term.suspend` gives the terminal back as it is, without closing and opening it.
- New names: `winpath.slash`, `winpath.turned`, `winpath.past`, `winpath.slashes`, `winpath.disk_end`, `winpath.rooted`, `winpath.names`, `winpath.no_disk`, `winpath.is_absolute`, `winpath.normal`, `winpath.under`, `winpath.join`, `winpath.resolve`, `winpath.name`, `winpath.parent`, `winpath.lower`, `winpath.relative`; `path.way`; `fs.is_absolute`, `fs.normal`, `fs.resolve`, `fs.name`, `fs.parent`, `fs.relative`; `term.can_suspend`.
