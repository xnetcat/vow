### Added

- `vow check --waits` also lists a bell, a socket that is watched, a signal, and a file that has another end, where a thread that waits for them may have a lock. What it does not
  list is said in the documentation: writing, and waiting for another process.

### Changed

- `process.start_once` of `std/process.vow` gives an `io.Value` and no longer the description of the program, in which there were addresses. `process.start` and the others are what they were.
- `vow lint` and the editor give up a file that takes too much work, and say so: `left_out` in the output of `--json`. The command has the status 1 then, and `"ok": false`.
- The tools in `apps/` have the version of `vow`.

### Fixed

- `vow lint` and `vow lsp` needed memory with the square of the length of a function, and an editor lost its server.
- `vow lint --fix` took out an import that another file needed, which imports the fixed one. Where it cannot know who imports a file, it says that a fix changed a name.
- `vow lint --fix`, and the fixes in an editor, took out values that can end the program: a sum that nobody uses and that does not fit, also in a `fn` that is called. They
  stay now, and the finding says why.
- The hint of `E2002` names what does the same for values with one owner, such as `chan.send` for `chan.put`.
- The value of an option that looks like an option, such as `--filter "--watch"`, is a value; the tool `test` of `vow mcp` refuses a `filter` that begins with `-`.
- `vow fetch` counted what a package does not have, such as a submodule, for the limit of 20,000 files. After it gave a server up, an `ssh` could stay for as long as that server said nothing.
- On Windows, `vow` said of a file that an editor replaced at that very moment that it is a link to a file whose name does not end in `.vow`. It reads the new file now.
- `vow lint` looked for files that import one, and kept the texts of all the files beside it, however many there were. It gives up after 32 MiB, and then makes no fix that such a file could notice,
  unless `--rule` names the rule.
- `vow lint --no-cache` stopped with "the fixes do not check together" for a program that takes minutes to check.
