### Tools

- **`vsed`** is `sed` with the options of GNU sed 4.9: `-n`, `-E`, `-i`, `-s`, `-z`, `y`, `w`, branches, and the addresses `0,/x/`, `first~step` and `+N`.
- **`vawk`** runs programs in the language of POSIX awk and prints what gawk prints, with `gensub`, `nextfile`, `length(array)` and expressions as `RS` of gawk. It starts no other programs, so `system` and pipes are refused.
- **`vdiff`** prints what GNU diff prints, side by side, too, marks changed words, and applies patches to several files, either whole or not at all.
- **`vbat`** shows files with line numbers, colours for 102 languages, and marks for lines that the index of git does not have. It reads `.git` itself.
- **`vmd`** shows Markdown in a terminal, or writes it as HTML that is safe for a text from anybody.
- **`vhash`** makes and checks BLAKE3, SHA-256, SHA-384 and SHA-512 sums, in the lines of `b3sum`, `sha256sum` and `cksum -a`.
- **`vdu`** says how much space directories take, as `du` does. **`vloc`** counts blank lines, comments and code of 102 languages, as `cloc` does.
- **`vreplace`** replaces an expression in files. A file has its old content or its new one, whenever it is interrupted, and with `--sync` also when the power goes.
- **`vproto`** writes Vow for the messages and enums of `.proto` files: a type for each, and procs that write and read its bytes.
- **`vps`** shows the processes of a Linux machine as `ps` does, with the options of all three kinds.
- **`vtoml`** reads values of TOML files, changes them with all remarks and the layout kept, and writes files in one layout.

### Library

- `fs.set_mode` and `fs.set_owner` change the permissions and the owner of an open file.
