# vreplace

`vreplace [OPTION]... FIND REPLACEMENT [FILE | DIRECTORY]...` replaces each match of an expression in files, or, without one, from the input to the
output. It is made after `sd`.

```console
$ vreplace -p '(\w+)=(\d+)' '$2:$1' settings
--- a/settings
+++ b/settings
@@ -1,2 +1,2 @@
 # the port
-port=80
+80:port
$ vreplace -c old_name new_name src
src/main.vow:3
src/print.vow:1
$ echo 'one two' | vreplace '\s+' '\n'
one
two
```

- `-p` prints a diff and changes nothing; with `-c` or `-l` it prints only the numbers or the names.
- `-F` takes both texts as they are, `-i` and `-w` are those of grep, `-n N` replaces the first N matches of each file.
- In a directory it goes through all files on all processors. It leaves out links, files with zero bytes, names with a dot in front (`-H` takes them) and
  what `.gitignore` names (`-I` takes it); `-g '*.c'` takes only some.

The expression sees the whole text: `^` and `$` stand for the ends of each line, `.` for everything but a line end, and `\n` can be written. `$1`, `${1}` and `${name}` are groups,
and `$$` is a dollar. A replacement with a group that the expression does not have is refused, and so is `$1x`, which could be `${1}x`.

## Files

The new contents of all files are written beside them first, down to the disk, and only then take their places, each in one step. So:

- If it is interrupted or the disk is full, each file has its old content or its new one. A file `.vreplaceXXXXXX` can be left beside it.
- A file that somebody changed after it was read stays as it is, and the status is 1. Between the last look and the new name there is a moment in which a change would be
  lost.
- Permissions stay. A file behind a link, one with several names, and one of another owner is written over, because a new file would be another one; the
  new content is on the disk beside it until that is done.
- A file whose content would be the same is not touched.

What is different from `sd`:

- `-f` is missing; the flags are written in the expression: `(?s)`, `(?i)`. `\w`, `\d`, `\s` and `-i` are for ASCII.
- `-p` is a diff, and not the whole new text.
- With `-c` the input is not printed, but only the number.
- Files are read into memory, as in `sd`. What stands in a link that leads nowhere is an error.

## Speed

`python3 apps/bench.py --runs 2 --size 4 vreplace` prints these tables: medians of two runs on a virtual machine with much other work on it, so the
instructions say more than the times. In place, vreplace waits for each file until it is on the disk, which `sed -i` and `perl -i` do not. The kernel counts and the times of the pipe come from huge pages: on this machine, whose memory is in small pieces, the kernel spends 0.8 to 17 billion cycles on finding them for one run, and 0.3 billion if they are switched off.

### A text of 80,000 lines

| | | time | instructions | cycles | kernel | memory | output |
|---|---|--:|--:|--:|--:|--:|---|
| `mutex_unlock x`<br>a word that is nowhere | vreplace | 12,554 ms | 5 M | 12 M | 3,249 M | 14 MB | the same |
|  | sed | 392 ms | 117 M | 59 M | 30 M | 2 MB | 5,980,074 bytes |
|  | perl | 427 ms | 17 M | 17 M | 47 M | 11 MB | the same |
| `mutex_lock spin_lock`<br>a word in each line | vreplace | 3,927 ms | 82 M | 54 M | 1,021 M | 20 MB | the same |
|  | sed | 1,758 ms | 303 M | 171 M | 38 M | 2 MB | 5,900,074 bytes |
|  | perl | 515 ms | 69 M | 38 M | 67 M | 17 MB | the same |
| `(\w+)=(\d+) $2:$1`<br>groups | vreplace | 3,067 ms | 325 M | 161 M | 856 M | 24 MB | the same |
|  | sed | 11,916 ms | 7,528 M | 3,311 M | 172 M | 2 MB | 5,980,074 bytes |
|  | perl | 5,202 ms | 1,347 M | 751 M | 223 M | 29 MB | the same |
| ` here$ `<br>ends of lines | vreplace | 5,275 ms | 116 M | 68 M | 1,751 M | 19 MB | the same |
|  | sed | 712 ms | 458 M | 203 M | 36 M | 2 MB | 5,580,074 bytes |
|  | perl | 703 ms | 152 M | 82 M | 67 M | 16 MB | the same |

### A word in a directory with 4,000 files

| | | time | instructions | cycles | kernel | memory | output |
|---|---|--:|--:|--:|--:|--:|---|
| in place | vreplace | 38,961 ms | 80 M | 321 M | 3,491 M | 12 MB | the same |
|  | grep and sed | 929 ms | 75 M | 90 M | 408 M | 2 MB | 0 bytes |
|  | grep and perl | 8,754 ms | 1,285 M | 1,038 M | 2,520 M | 6 MB | the same |
