# vloc

`vloc [OPTION]... [FILE | DIRECTORY]...` counts blank lines, comments and code in files, by language. Without a name it is the current directory.

```console
$ vloc apps/vwc apps/vdu
-------------------------------------------------------------------------------
Language                     files          blank        comment           code
-------------------------------------------------------------------------------
Text                             2              3              0           1894
Vow                              3             84             72           1128
Markdown                         2             18              0             75
Python                           2              9              2             59
-------------------------------------------------------------------------------
SUM:                             9            114             74           3156
-------------------------------------------------------------------------------
$ vloc --by-file --csv --include-lang=Vow apps/vwc
language,filename,blank,comment,code
Vow,apps/vwc/main.vow,30,26,377
Vow,apps/vwc/count.vow,19,28,187
SUM,,49,54,564
```

The table, `--csv`, `--json`, `--md` and `--by-file` look like those of `cloc` 1.98, without its line about itself. A line with code and a comment is
code; a blank line in a comment is blank; a line `#!` is code. It knows 102 languages (`--languages` prints them with their files), by the end or the whole of
a name, or by the `#!` line.

- `-i` and `-e` take or leave out languages, `-g '*.c'` files. `--sort` is by `code`, `files`, `blank`, `comment`, `lines` or `name`.
- What `.gitignore`, `.ignore` and `.rgignore` name is left out (`-I` takes it), and so are names with a dot in front (`-H` takes them), files with zero bytes, empty files, and links
  (`-L` follows them).

What is different from `cloc`:

- In C and C++ a comment `// ..` with a `\` at the end goes on in the next line, which cloc counts as code.
- Texts in quotes are read as the language has them, over several lines, too. `"/* no"` begins no comment, `# x` in a `"""` text of Python is none, and
  in Rust, Swift, Kotlin, Haskell and others a comment can be inside of another one.
- Files with the same content all count, as with `cloc --skip-uniqueness`. Directories like `node_modules` are not left out by their name, but by `.gitignore`.
- A language is known by names only: `.h` is always C or C++, and `.m`, `.v` or `.pl` could be something else. cloc looks into some files for that.
- Here documents of the shell, regular expressions in JavaScript and the code in a Jupyter notebook are not known: a `#` that begins a line of the first is a comment.
- `--diff`, archives, and definitions of other languages are missing.

## Speed

Measured on 26 December 2026. `python3 apps/bench.py --runs 2 --size 4 vloc` prints these tables: medians of two runs on a virtual machine with much other work on it, so the
instructions say more than the times. The two differ in the Python files, where cloc counts every text in `"""` as a comment.

### A directory with 4,000 files

| | | time | instructions | cycles | kernel | memory | output |
|---|---|--:|--:|--:|--:|--:|---|
| by language | vloc | 385 ms | 408 M | 202 M | 266 M | 7 MB | **not the same** |
|  | cloc | 15,955 ms | 15,903 M | 13,648 M | 1,770 M | 33 MB | 912 bytes |
