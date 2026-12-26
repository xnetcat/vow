### Security

- `vow check`, `vow doc`, `vow lint`, `vow test` and `vow mcp` printed lines of a file outside of the project when its `vow.pkg`, its `vow.lock`, the
  `vow.pkg` of a dependency or an imported file was a symbolic link to it. A manifest and a lock are now read only from the directory of
  their package, an import only from a file whose name ends in `.vow`, and `vow mcp` reads nothing outside of its directory, a `vow.pkg` above it
  included. What is read is the file that was judged, also when a link takes its place meanwhile.
- `vow doc` and `vow doc --check` ran every example in the comments as a program with all rights of the user. One that reaches files, the network, the
  environment, other programs or C, or that rests on an `axiom` of the project, is now checked and not run; the output says how many and why, and `--run-examples` runs them.
  `docs/TRUST.md` lists which commands run what is in a project.
- Control characters in the names, sources and test output of a project reached the terminal as they were. They are now shown as signs, such as `␛`.
- A `vow.lock` that recorded the hash of another package made a build take that package from the cache of fetched packages, though address and commit were those of
  `vow.pkg`. A build now proves from the commit that the files are its own. Packages that an earlier version fetched have to be fetched once more: `vow fetch`.
- A small git repository could make `vow fetch` take all memory, and a server could send without end. Both are given up early.
