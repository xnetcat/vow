### Language and tools

- `windows-x86_64` is a native target. `vow build --target windows-x86_64` makes a program for Windows 10 (version 1809) and later on every machine, without
  other tools: files, directories, the console in UTF-8, arguments, clocks, random numbers, threads, sockets, TLS with the roots of the system
  and Ctrl-C work as on Linux (`docs/internals/windows.md`). It cannot call C yet (`E4070`).
- `vow` itself runs on Windows. `irm https://raw.githubusercontent.com/xnetcat/vow/main/install.ps1 | iex` installs it, and `vow run` and `vow test` make
  programs for Windows there. The default name of an executable for Windows ends in `.exe`.
  `--window` is refused for Windows: the windows of `std/ui` exist on macOS and Linux only.
