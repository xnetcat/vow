# Version 2, part D: packages, tests and formatting

Reference text for `LANGUAGE.md` and guide text for `AGENT_GUIDE.md`, to be folded in.

## Guide

```sh
vow new app                      # vow.pkg, vow.lock, app.vow, main.vow, tests.vow
cd app
vow add json --path ../json      # or: --git https://host/json.git --rev <40 hex digits>
vow fetch                        # after editing vow.pkg by hand, or on a new machine
vow test                         # every proc test.NAME() -> Bool of the package
vow test tests.vow --filter parse --json
vow run main.vow
vow fmt *.vow                    # --check: list what would change, status 1
```

A test is a `proc` without parameters returning `Bool`; `true` passes. Put tests in files
of their own, which import what they test:

```vow
fn double(x: i64) -> i64 { x + x }

proc test.double_of_two() -> Bool { double(2) == 4 }

proc test.double_wraps() -> Bool { double(9223372036854775807) == -2 }

proc main() -> i64 { 0 }
```

The example `examples/workspace/` is an application with two packages.

## Reference

### Packages

A package is a directory with a `vow.pkg`. A file belongs to the package whose directory
is the nearest one above it with a `vow.pkg`; a file with none is in no package and works
as before.

`vow.pkg` is line based: words separated by spaces or tabs, strings in double quotes
without escapes, `//` comments. In this order:

```text
package NAME
version MAJOR.MINOR.PATCH
dep NAME path "RELATIVE/DIRECTORY"
dep NAME git "URL" rev COMMIT
```

with the `dep` lines sorted by name. `NAME` is `[a-z][a-z0-9_]*`, at most 64 characters,
and not a keyword, `std`, `test`, `main`, a standard library module or a first segment of a
standard library name. `COMMIT` is the full 40 hex digit hash. `URL` is `https://`,
`ssh://` or `file:///`, without password, token, query or fragment.

`import "pkg:NAME/dir/file.vow";` names a file of the direct dependency `NAME` of the
importing file's package (`E4024` otherwise). The part after `NAME/` has no `.` or `..`.
A relative import of a file in a package must stay in that package (`E4026`), whether
through `..`, a symbolic link or a nested package.

Every name declared in an imported file of package `P` is `P` or starts with `P.`
(`E4027`); in the program's own package, imported files may also declare `main` and
`test.*`. The root file given on the command line is not restricted. Packages may not
contain `builtin` declarations (`E1012`). A dependency's `axiom`s are assumptions like the
program's own: `vow check` lists them with the package they come from (and its
`extern proc`s), and `build`, `run` and `test` add the bounds checks. A program has one
version of each package: the same name from two places is `E4016`, with both routes.

### The lock and the cache

`vow.lock`, written by `vow fetch` and `vow add`, lists every dependency, direct or not:
its source, version and dependencies, and for a git dependency the SHA-256 of its
contents. A build needs no lock for a package without dependencies. Otherwise a lock that
does not match the manifests is `E4018`. A build never uses the network: it reads git
dependencies from the cache `$VOW_PKG_DIR` (default `$XDG_CACHE_HOME/vow/pkg`, else
`~/.cache/vow/pkg`), hashes them every time (`E4021`, which lists the files), and compiles
exactly the bytes it hashed. Path dependencies are read as they are and are not hashed.

**What is hashed:** every regular file below the package directory except anything named
`.git` or `.vow-cache` and subdirectories with their own `vow.pkg`. A symbolic link or
special file is refused. Submodules are not fetched. The input is `vow-package-1\n`, the
number of files, then for each file in ascending byte order of its `/`-separated relative
path: path length, path, content length, content (numbers are 8 bytes, little endian).

`vow fetch` runs the system `git` without a shell, into a bare repository that is never
checked out (no hooks, filters or line-ending conversion). A git package's repository root
is the package; its dependencies must be git packages, and one fetched from a remote may
not depend on a `file:` address. Git's own configuration (credential helpers, proxies,
`insteadOf`) applies.

### `vow test`

`vow test [FILE...] [--filter TEXT] [--json] [--timeout S] [--memory MIB] [--jobs N]
[--no-cache] [--no-recheck] [--no-opt]`. Without files: every `.vow` file of the current
package that declares `test.*`, excluding nested packages and hidden directories. The tests
of a file are the `proc test.NAME() -> Bool` it declares itself, not those it imports;
anything else it declares as a function under `test.` is `E4028`. Each file is checked on
its own, each test is its own linux-x86_64 executable and process (`main` is not part of
it), with standard input empty, 30 s, 2048 MiB of address space and at most four at a time
by default; 64 KiB of each output stream is kept. A test fails when it returns `false`,
times out, overflows the stack, runs out of memory, trips a bounds check or ends in any
other way. Exit status 1 when a test fails or a file does not check.

`--json`: `{"ok", "passed", "failed", "filtered", "tests": [{"file", "name", "ok",
"reason", "stdout", "stderr", "millis"}], "errors": [{"file", "diagnostics"}]}`.

### `vow fmt`

`vow fmt FILE... [--check]`. One layout: two spaces; a construct is on one line when it
fits in 100 columns, except that a block with statements and a `match` with several arms
are broken; a list that does not fit is indented and filled, with a trailing comma where
the grammar allows one; comments stay; at most one empty line in a row, kept only between
declarations, statements, arms, constructors and around comments. Only space, line breaks
and trailing commas change. The result must parse to the same trees with the same
comments, or nothing is written.
