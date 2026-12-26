### Language and tools

- `windows-x86_64` is a native target. `vow build --target windows-x86_64` makes a program for Windows 10 (version 1809) and later on every machine, without
  other tools: files, directories, the console in UTF-8, arguments, clocks, random numbers, threads, sockets, TLS with the roots of the system
  and Ctrl-C work as on Linux (`docs/internals/windows.md`). It cannot call C yet (`E4070`), and cannot start other programs or read single keys from the console: `std/process.vow`,
  `std/pty.vow` and `std/term.vow` give the error 38 there. A program that reaches `fs.lock`, so also `std/sqlite.vow` and `std/kv.vow`, is refused for Windows (`E3900`).
- `vow` itself runs on Windows. `irm https://raw.githubusercontent.com/xnetcat/vow/main/install.ps1 | iex` installs it, and `vow run` and `vow test` make
  programs for Windows there. The default name of an executable for Windows ends in `.exe`.
  With `$env:VOW_TOOLS = 1` the 17 tools of `apps/` come with it.
  It keeps no `.vow-cache` there unless `VOW_CACHE_KEY` has a key (`docs/TRUST.md`).
  `--window` is refused for Windows: the windows of `std/ui` exist on macOS and Linux only.

### The standard library

- `path.is_local`, and with it `archive.name`, refuses a name with a `\` or with a disk in front (`C:/a`, `c:a`), on every system. Such a name in an archive
  led out of the directory on Windows. A program that packs or unpacks files that are called so on Linux leaves them out now.

### The compiler and the tools

- `vow fetch` and `vow add` refuse a package with a file that is called `vow.pkg` in other capitals. On Windows and macOS it passed there and failed in `vow check`.
