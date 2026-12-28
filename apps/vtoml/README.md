# vtoml

`vtoml` reads and changes TOML files from the command line. A change leaves all other bytes of the file as they are, remarks too.

```console
$ vtoml get Cargo.toml package.version
0.1.0
$ vtoml get Cargo.toml dependencies.serde
{"version":"1.0","features":["derive"]}
$ vtoml set -s Cargo.toml package.version 0.2.0
$ vtoml set Cargo.toml dependencies.serde.default-features false
$ vtoml del Cargo.toml dependencies.rand
$ vtoml fmt -c *.toml      # names the files that have another layout
$ vtoml check *.toml
vtoml: config.toml: line 2, column 5: a value is expected here
```

- A path is written as in TOML, `dependencies."a.b"`, and a number is a place in a list. The place behind the last one adds to a list, also to one of `[[tables]]`.
- The value for `set` is written as in TOML (`3`, `[1, 2]`, `{ a = 1 }`, `"text"`), or it is a text with `-s`. What it is not sure to be is refused: `vtoml set f a hello` is a mistake.
- A name that is not there yet comes behind the last one of its table, and a table that is not there at the end of the file.
- `-p` prints the new file and does not write it. `-` is the input, and then the result goes to the output.
- `get` prints JSON for all but texts and dates; with `-j` for those, too.

After each change the new text is read again and compared with the old one. If anything but the path says something else, the file stays as it is. The new file is
written beside the old one, down to the disk, with its owner and its rights ([more](../README.md#files-that-a-tool-writes-again)), and gets its name in one step. If somebody has changed the old one since it was read, that stays, and the status
is 1. Two `set` at the same time can still lose one of the values, in the moment between that look and the new name: there is no lock. What is no regular file, such as a pipe, is refused before it is read.

TOML 1.1 is read. A table in braces that has lines keeps them, and `set` and `del` leave them. What `set` adds comes behind the last value in the braces, on its line.
The value for `set` can use what 1.1 added, and then a reader of 1.0 cannot read the file.

`fmt` writes `name = value` with one blank, no blanks at the beginning and the end of lines, one empty line at most, and one before each table. A list, or a table in braces, keeps its lines, moved in by two blanks;
names lose quotes that they do not need. Texts, numbers and dates stay as they are written.
The lines end as the first one does, with CRLF or LF, except in a text of many lines.

What is missing:

- `del` takes out no names that are only the beginning of others in braces (`a` in `{ a.b = 1 }`), and `set` puts no value over a table. Both are said.
- The remarks of what is taken out stay.
- There are no options for the layout, no sorting, and no patterns in paths.
- `get` is compared with Python's `tomllib`, which reads TOML 1.0, in 92 cases. Changes are not compared with another tool, but with the same change to what `tomllib` reads, on 3,000 random files.

## Speed

Measured on 26 December 2026. `python3 apps/bench.py --runs 2 --size 4 vtoml` prints these tables: medians of two runs on a virtual machine with much other work on it, so the
instructions say more than the times. Python has no writer for TOML in its library, so the two others have nothing beside them.

### A lock file with 1,600 packages

| | | time | instructions | cycles | kernel | memory | output |
|---|---|--:|--:|--:|--:|--:|---|
| one value | vtoml | 197 ms | 33 M | 22 M | 19 M | 4 MB | the same |
|  | tomllib | 605 ms | 545 M | 415 M | 75 M | 13 MB | 7 bytes |
| one change | vtoml | 189 ms | 124 M | 72 M | 27 M | 7 MB | 239,705 bytes |
| the layout | vtoml | 99 ms | 119 M | 69 M | 24 M | 6 MB | 242,909 bytes |
