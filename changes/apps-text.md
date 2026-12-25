### Tools

- **`vsed`** is `sed` with the options of GNU sed 4.9: `-n`, `-E`, `-i`, `-s`, `-z`, `y`, `w`, branches, and the addresses `0,/x/`, `first~step` and `+N`.
- **`vawk`** is the awk of POSIX, with `printf`, `getline`, pipes and user functions, and takes regular expressions as intervals of bytes do.
- **`vdiff`** prints what GNU diff prints, side by side, too, marks changed words, and applies patches to several files, either whole or not at all.
- **`vbat`** shows files with line numbers, colours for 102 languages, and marks for lines that the index of git does not have. It reads `.git` itself.
- **`vmd`** shows Markdown in a terminal, or writes it as HTML that is safe for a text from anybody.
- **`vhash`** makes and checks BLAKE3, SHA-2, SHA-1, MD5 and CRC sums in the forms of `b3sum`, `sha256sum` and `cksum`.
- **`vdu`** says how much space directories take, as `du` does. **`vloc`** counts blank lines, comments and code of 102 languages, as `cloc` does.
- **`vreplace`** replaces an expression in files. A file has its old content or its new one, whenever it is interrupted.
- **`vtoml`** reads values of TOML files, changes them with all remarks and the layout kept, and writes files in one layout.

### Library

- **`blake3`** makes BLAKE3 sums, of a text at once or of its parts.
