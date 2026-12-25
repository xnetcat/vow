# vbat

`vbat [OPTION]... [FILE]...` shows files on a terminal with line numbers, colours, and marks for what is not yet in the index of git. In a pipe it is `cat`.

```console
$ vbat hello.c
───────┬──────────────────────────────────────────
       │ File: hello.c
───────┼──────────────────────────────────────────
   1   │ int main() {
   2 ~ │     return 0;
   3 + │     // new
   4   │ }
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
- The marks come from the files in `.git`: the index, objects by themselves and in packs, worktrees and shared clones. No program is started, and nothing is written. If something in there cannot be read, there are
  no marks.

What is different from `bat`:

- There is no pager, and `--paging` is accepted and does nothing. The width is `COLUMNS` or 80, unless `--terminal-width` says it.
- With decorations, a file and the input are read as a whole before the first line is shown. As `cat`, it writes what it has.
- A file with a zero in its first 1024 bytes is binary; `bat` looks only at the first line. UTF-16 is binary, too.
- Control characters in a name are shown as `?`.
- Where several shortest differences exist, a mark can stand at another one of the same lines. Filters and line ends that git converts (`core.autocrlf`) are not known: such a file has marks everywhere.
- `--map-syntax`, `--theme`, `--italic-text`, `--ignored-suffix`, configuration files and the cache of syntaxes are missing.
