# vgrep

`vgrep [-n] [-i] [-l | -c | --json] [-A N] [-B N] [-C N] EXPRESSION [PATH...]` prints what `rg --sort path` prints with these options, with
the same exit status: 0 if a line matches, 1 if none does, 2 after an error. It leaves out hidden files, binary files and what
`.gitignore`, `.ignore`, `.rgignore` and `.git/info/exclude` name, and searches on all processors.

What is different from ripgrep:

- `\w`, `\d`, `\s`, `\b` and `-i` are for ASCII; in ripgrep for all of Unicode.
- Files in UTF-16 are taken for binary files. A file with a zero byte anywhere is one; ripgrep prints the matches that it finds before it
  comes to the zero.
- A file is read as a whole, so it has to fit into the memory, and nothing is printed from a pipe before it ends.
- The files always come in the order of their names, and the output of all files is held back until it is their turn.
- `core.excludesFile` of git is not read. A rule with a path in a `.gitignore` above the directory where the search
  begins holds there, as in git; in ripgrep 14.1 it does not.
