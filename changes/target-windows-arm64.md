### Targets

- `vow build --target windows-arm64` makes a program for Windows 11 on ARM64, on every machine and without other tools: files, the console, other programs, sockets, TLS, threads, vectors and calls of C, as `windows-x86_64` has them. `vow` on such a machine builds for it without `--target`.
- `--emit obj|lib|shared` makes libraries for C there, too: `NAME.obj`, `NAME.lib`, or `NAME.dll` with `NAME.dll.lib`.
- Releases have `vow` and the tools of `apps/` for Windows on ARM64. `install.ps1` takes them where a release has them, and before that those for x86-64. `vow update` of a `vow` for x86-64 stays with x86-64; to change, run `install.ps1` again.
