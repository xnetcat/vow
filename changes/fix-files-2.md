### The compiler and the tools

- `vow fmt`, `vow lint --fix`, `vow add` and `vow fetch` keep who may read a file. Before, a file with an access list lost it and its group could read it afterwards, a file of a second group went to the first group of the user,
  and extended attributes were gone. The new file has the owner, the group, the access list, the attributes and the permissions of the old one before anything is in it; if it cannot have one of them, the old file is written over in
  its place, or stays as it is with an error. On Windows nothing changes.
- These commands leave a file alone that somebody changed while they worked on it, and leave no temporary file when `ulimit -f` stops a write. A `vow.pkg` or `vow.lock` that is a link stays one; a `vow.lock` that is a link to nothing is an error.
- `vdiff --apply`: a line between the names and the first hunk, a damaged hunk after a whole one, a file without hunks, a patch of git that was cut off and a hunk without a file are errors. Before, the hunks were left out and the status was 0. Blank lines
  before the first hunk are passed over. A patch that was cut off right behind the lines about a mode, or behind `new file mode`, cannot be told from a whole one, and is applied, as by `git apply`.
- `vdiff --apply` changes all files or none, also when one of them cannot be removed or replaced: what was changed is put back, and directories and temporary files go away. What somebody else wrote in the meantime stays. A patch with a file `n` and a file `n/m` is refused.
- `vbat` shows a file without marks when numbers in a damaged pack or index are too large, where it ended with an error. A damaged pack in a directory with many files no longer takes hundreds of megabytes. There are no marks for
  an object over 16 MiB (64 MiB before), for one that takes more than 512 MiB to make out of others, and for more than 300,000 lines: a pack of 60 KB took 2 GB.
- `vsed -i`, `vreplace`, `vtoml set`, `vproto -o` and `vdiff --apply` say `File too large` and remove their temporary file when `ulimit -f` stops them. The system ended them before, and the file stayed.

### The standard library

- `dir.write` and `dir.keep` give the new file the permissions, the group and the access list of the file that it replaces, before anything is in it. A file with the mode 0600 had 0644 or 0664 afterwards.
  What `std/archive.vow` unpacks has the permissions of its entry, as before.
- Unfinished files of `std/dir.vow` and `std/archive.vow` have a random number in their name, and nothing there makes, writes or moves a file with such a name (`.vow-*.part`, `.vow-*.new`): it is `io.invalid()`. Before, `dir.write` could
  say `ok` for a file with the content of another program that used such a name.

### What has to be changed in a program from 0.2.0, 0.2.1 or 0.2.2

- A package that writes with `std/archive.vow`, or with `dir.write` or `dir.draft`, and has an `allow` line in its `vow.pkg` needs the word `random` there.
