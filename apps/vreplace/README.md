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

The new contents of all files are written beside them first, and only then take their places, each in one step. So:

- If it is interrupted or the disk is full, each file has its old content or its new one, but for one that has to be written over (below), which can be cut off, with its whole new content beside it. A file `.vreplaceXXXXXX` can be left beside it.
- If the machine itself stops, by a loss of power, what was written last may not be on the disk yet. The system can then have the new name of a file without its
  content, as after `sed -i`. With `--sync`, vreplace waits until each new content is on the disk before any file takes its place, and each file has its old content or
  its new one then, too.
- A file that somebody changed after it was read stays as it is, and the status is 1. Between the last look and the new name there is a moment in which a change would be
  lost.
- In a directory, each directory is opened in the one above it, and no link is followed. Files with rules are read through links, as `vgrep` reads them. A
  file whose directory is another one when the new content is to take its place stays as it is, with the status 1.
- At most 24 directories of a tree stay open, whatever its depth, so the limit of open files (`ulimit -n`, often 256 on macOS) does not limit the tree. It has to
  be at least 8. Below about 130, `vreplace` does one thing at a time. A directory that was closed is opened again through `..` of the one below it, and has to be
  the same: else it is `changed since it was read`, with the status 1.
- The new file gets the permissions, the owner, the group, the access list and the extended attributes of the old one. Where it cannot have them, for example because the file belongs
  to somebody else, the old file is written over, or stays as it is with the status 1 ([more](../README.md#files-that-a-tool-writes-again)).
- What a link leads to is changed, and the link stays. If its directory takes no new file, the file is written over, with the new content on the disk beside the link until that is done.
- A file with several names becomes a new file under the name that vreplace was given, or that it found. Under the other names the old one stays, as with `sed -i`; if it is written over, they have the new content, too.
- A file whose content would be the same is not touched.

What is different from `sd`:

- `-f` is missing; the flags are written in the expression: `(?s)`, `(?i)`. `\w`, `\d`, `\s` and `-i` are for ASCII.
- `-p` is a diff, and not the whole new text.
- With `-c` the input is not printed, but only the number.
- Files are read into memory, as in `sd`. What stands in a link that leads nowhere is an error.

## Speed

Measured on 26 December 2026. `python3 apps/bench.py --runs 3 --size 4 vreplace` prints these tables: medians of three runs on a virtual machine with much other work on it, so the
instructions say more than the times. In place, vreplace writes all new contents before the first file gets one; with `--sync` it also waits for the disk at each file, which `sed -i` and `perl -i` do not.
A pause of the disk shows in these times.

### A text of 80,000 lines

| | | time | instructions | cycles | kernel | memory | output |
|---|---|--:|--:|--:|--:|--:|---|
| `mutex_unlock x`<br>a word that is nowhere | vreplace | 270 ms | 5 M | 12 M | 141 M | 14 MB | the same |
|  | sed | 110 ms | 117 M | 56 M | 30 M | 2 MB | 5,980,074 bytes |
|  | perl | 70 ms | 17 M | 15 M | 42 M | 11 MB | the same |
| `mutex_lock spin_lock`<br>a word in each line | vreplace | 506 ms | 83 M | 50 M | 174 M | 20 MB | the same |
|  | sed | 456 ms | 303 M | 170 M | 38 M | 2 MB | 5,900,074 bytes |
|  | perl | 93 ms | 69 M | 42 M | 69 M | 16 MB | the same |
| `(\w+)=(\d+) $2:$1`<br>groups | vreplace | 684 ms | 333 M | 173 M | 237 M | 24 MB | the same |
|  | sed | 4,691 ms | 7,528 M | 3,268 M | 161 M | 2 MB | 5,980,074 bytes |
|  | perl | 1,325 ms | 1,347 M | 754 M | 173 M | 29 MB | the same |
| ` here$ `<br>ends of lines | vreplace | 1,642 ms | 123 M | 64 M | 666 M | 20 MB | the same |
|  | sed | 120 ms | 458 M | 208 M | 35 M | 2 MB | 5,580,074 bytes |
|  | perl | 390 ms | 152 M | 85 M | 73 M | 16 MB | the same |

### A word in a directory with 4,000 files

| | | time | instructions | cycles | kernel | memory | output |
|---|---|--:|--:|--:|--:|--:|---|
| in place | vreplace | 4,491 ms | 112 M | 198 M | 1,962 M | 11 MB | the same |
|  | vreplace --sync | 18,518 ms | 84 M | 344 M | 3,415 M | 12 MB | 0 bytes |
|  | grep and sed | 3,877 ms | 667 M | 568 M | 2,210 M | 2 MB | the same |
|  | grep and perl | 4,175 ms | 1,170 M | 886 M | 1,926 M | 6 MB | the same |
