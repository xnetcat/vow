### Security

- `vow check`, `vow doc`, `vow lint`, `vow test` and `vow mcp` printed lines of a file outside of the project when its `vow.pkg`, its `vow.lock`, the
  `vow.pkg` of a dependency or an imported file was a symbolic link to it. A manifest and a lock are now read only from the directory of
  their package, an import only from a file whose name ends in `.vow`, and `vow mcp` reads nothing outside of its directory, a `vow.pkg` above it
  included. What is read is the file that was judged, also when a link takes its place meanwhile.
- `vow check`, `lint`, `fmt` and every other command that takes a file printed lines of any file to which that file was a symbolic link, and `vow fmt` and
  `vow lint --fix` rewrote it. A link is now followed only to a file whose name ends in `.vow`, and nothing is written through one that leads out of the project.
- `vow doc`, `vow build` and `vow profile` without `-o` wrote to where a link of the project led. They ask for `-o` now.
- `vow doc` and `vow doc --check` ran every example in the comments as a program with all rights of the user. One that reaches files, the network, the
  environment, other programs or C, or that rests on an `axiom` of the project, is now checked and not run; the output says how many and why, and `--run-examples` runs them.
  `docs/TRUST.md` lists which commands run what is in a project.
- Control characters in the names, sources and test output of a project reached the terminal as they were. They are now shown as signs, such as `␛`.
- A `vow.lock` that recorded the hash of another package made a build take that package from the cache of fetched packages, though address and commit were those of
  `vow.pkg`. A build now proves from the commit that the files are its own. Packages that an earlier version fetched have to be fetched once more: `vow fetch`.
- A small git repository could make `vow fetch` take all memory, and a server could send without end, or nothing at all. All are given up early.
- `vow fetch` took a package with two paths that differ only in their capitals, which no build on Windows or macOS could use. It is refused everywhere.
- `install.ps1` stopped with "used by another process" when Windows or a virus scanner still had the new `vow.exe` open. It now tries again for five seconds;
  the old version stays when that is not enough.
