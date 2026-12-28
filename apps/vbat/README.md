# vbat

`vbat [OPTION]... [FILE]...` shows files on a terminal with line numbers, colours, and marks for what is not yet in the index of git. In a pipe it is `cat`.

```console
$ vbat hello.c
───────┬──────────────────────────────────────────
       │ File: hello.c
───────┼──────────────────────────────────────────
   1   │ int main() {
   2 ~ │     return 0;
   3   │ }
   4 + │ // new
───────┴──────────────────────────────────────────
$ vbat -d src/*.c            # only what has changed, and two lines around it
$ vbat -r 10:20 -H 15 a.py   # ten lines, and one of them on another background
$ git diff | vbat -l diff
```

`+` is a new line, `~` one that differs, and `_` and `‾` stand where lines are gone below or above. The options, the styles (`--style numbers,grid,..`) and the layout are
those of `bat` 0.24: `python3 apps/cases.py vbat --check` compares 174 runs without colours byte for byte.

- `-A` shows blanks, tabs, line ends and control characters as pictures, and bytes that are no UTF-8 as `\xE9`.
- The languages are those of [vloc](../vloc/README.md), 102 of them, known by the name of the file, the `#!` line, or `-l`. Comments, texts, numbers, words of the
  language, names before `(` and names with a capital have a colour; there are no themes.
- The marks come from the files in `.git`: the index, objects by themselves and in packs, worktrees and shared clones. No program is started, and nothing is written. If something in there cannot be read, is no
  regular file or is too large, there are no marks: an index over 256 MiB, an object over 16 MiB, more than 512 MiB made on the way to it (git keeps files as changes of other files), or more than 300,000 lines
  in the file or in the index.

What is different from `bat`:

- There is no pager, and `--paging` is accepted and does nothing. The width is `COLUMNS` or 80, unless `--terminal-width` says it.
- With decorations, a file and the input are read as a whole before the first line is shown. As `cat`, it writes what it has.
- A file with a zero in its first 1024 bytes is binary; `bat` looks only at the first line. UTF-16 is binary, too.
- Control characters in a name are shown as `?`.
- Where several shortest differences exist, a mark can stand at another one of the same lines. Filters and line ends that git converts (`core.autocrlf`) are not known: such a file has marks everywhere.
- The output counts as a terminal if it is a character device, so `/dev/null` does, too.
- `--map-syntax`, `--theme`, `--italic-text`, `--ignored-suffix`, configuration files and the cache of syntaxes are missing.

## Speed

Measured on 26 December 2026. `python3 apps/bench.py --runs 2 --size 4 vbat` prints these tables: medians of two runs on a virtual machine with much other work on it, so the
instructions say more than the times. The colours are other ones than those of bat, which knows far more about each language and takes most of its time for that, without colours, too.

### A C file of 0.8 MB

| | | time | instructions | cycles | kernel | memory | output |
|---|---|--:|--:|--:|--:|--:|---|
| colours and decorations | vbat | 101 ms | 440 M | 209 M | 18 M | 2 MB | **not the same** |
|  | bat | 5,458 ms | 11,170 M | 6,602 M | 314 M | 16 MB | 5,713,750 bytes |
| only the numbers | vbat | 123 ms | 247 M | 116 M | 14 M | 1 MB | the same |
|  | bat | 3,745 ms | 10,673 M | 6,218 M | 258 M | 12 MB | 1,029,425 bytes |
| as it is | vbat | 9 ms | 4 M | 3 M | 9 M | 1 MB | the same |
|  | bat | 64 ms | 23 M | 25 M | 66 M | 8 MB | 803,736 bytes |
