# vdiff

`vdiff [OPTION]... OLD NEW` compares two files or two directories and prints what GNU diff 3.10 prints, byte for byte: the normal form, `-u`, `-c`, `-y`,
`-e`, `-q` and `-s`, directories with `-r -N -x -X`, everything that ignores blanks, case or lines (`-i -E -Z -b -w -B -I`), and colors. It also picks the
same lines among several shortest answers. `--words` marks the words that changed, and `--apply` changes files as a patch says.

```console
$ vdiff --words old new
--- old	2026-12-25 20:31:52.270257151 +0100
+++ new	2026-12-25 20:31:52.270257151 +0100
@@ -1,3 +1,3 @@
the [-quick-]{+slow+} brown fox{+ jumps+}
same
x = [-f-]{+g+}(a, b)
$ vdiff -ru before after > change.patch
$ cd before && vdiff --apply --strip 1 ../change.patch
patching file a.c
patching file sub/b.c
```

`--apply [PATCH]` reads a patch in the unified format, from its standard input if no file is named. It looks for a hunk near its line and with up to two lines
of context less (`--fuzz N`), as `patch` does and with the same messages. `--reverse` takes a patch back, `--check` only says whether it fits, and
`--strip N` leaves out the first N directories of the names; without it, `a/` and `b/` of git go.

All files are changed, or none. The new texts are written beside the files and to the disk before the first one gets its name. If one hunk does not fit, no file is changed. If a file cannot take its place or cannot be removed, those before it get
their old text back, and the directories that were made go away. For that a patch for more than one file makes a copy of each file that it changes. A file that somebody else wrote to after it got its new text is not put back: it stays, and so does the copy, whose name `vdiff` says. If all is applied and only such a copy cannot be removed, the status is 0, and `vdiff` names it, too. A line that is no part of the patch and stands before the hunks of a file, a file without hunks, a hunk without a file and a patch of git that was cut off are errors (one that ends behind the lines about a mode is a whole patch, as for `git apply`); blank lines before the first hunk are not.
A patch cannot have a file `n` and a file `n/m`, not even if it removes the first.

What an error does not do, a kill can. If it is stopped
between two files, each file has its old text or its new one; one that has to be written over can be cut off, with its whole new text beside it. A new file is empty for a moment: if it is stopped then, an empty file stays. The owner and the rights stay ([more](../README.md#files-that-a-tool-writes-again)). A name that is absolute, leads out of the directory with `..`, is a link or goes
through one, or is no regular file is refused. `vdiff` reaches each directory of a name from the one where it was started, without following a link, and keeps
24 of them open until the patch is applied or taken back, fewer where the limit of open files (`ulimit -n`, which has to be at least 8) is low; one beyond these is reached again, and has to be the same one. A link that somebody puts at such a name meanwhile is not followed. `vdiff -r`, which writes
nothing, follows links below the two directories as GNU diff does. Parts for the same file under two spellings, `f` and `./f`, are done one after the other.
A file that somebody changes after it was read stays as it is.
Of the patches of git it does empty files that come or go, and changes of the permissions, too.

What is different from GNU diff and patch:

- Missing: `-n`, `-l`, `-D` and the formats of groups and lines, `-S`, `--from-file`, `--to-file`, `--no-dereference`, `--ignore-file-name-case`,
  `--horizon-lines`, `--label` with directories, `--speed-large-files`, `--palette`, and `-3` for `-U3`.
- After about 2,000 changes in one part the search takes the best place that it has found; GNU diff does so after 4,096 or more. In such a part the two can
  choose different lines.
- `--apply` reads only the unified format. It writes no `.rej` and no `.orig`, since a patch that does not fit changes nothing. It cannot rename or copy files, nor make links or
  read binary patches of git: it says so and stops.
- In a file with several names, only the one in the patch gets the new text, as with `patch`.
- A patch that is applied already is refused only if it does not fit.
- `--words` splits at every character that is no letter, digit or `_`; `git diff --word-diff` splits at blanks.

## Speed

Measured on 26 December 2026. `python3 apps/bench.py --runs 3 --size 25 vdiff` prints this table: medians of three runs on a virtual machine with much other work on it, so the
instructions say more than the times. The time of vdiff in the kernel is that for memory: it asks for pages of 2 MB, and this machine has few of them free.

### A file of 25 MB with 500,000 lines

| | | time | instructions | cycles | kernel | memory | output |
|---|---|--:|--:|--:|--:|--:|---|
| one line in 200 changed | vdiff | 2,833 ms | 612 M | 1,146 M | 1,329 M | 91 MB | the same |
|  | diff | 3,220 ms | 431 M | 1,156 M | 477 M | 79 MB | 216,105 bytes |
| the same, `-u` | vdiff | 3,410 ms | 617 M | 1,152 M | 2,629 M | 92 MB | the same |
|  | diff | 2,012 ms | 434 M | 1,198 M | 482 M | 79 MB | 822,057 bytes |
| the same, `-w` | vdiff | 4,267 ms | 2,180 M | 1,901 M | 4,560 M | 128 MB | the same |
|  | diff | 1,700 ms | 587 M | 1,518 M | 465 M | 79 MB | 216,105 bytes |
| the same, `-y` | vdiff | 2,041 ms | 1,479 M | 1,476 M | 2,024 M | 92 MB | the same |
|  | diff | 1,987 ms | 1,477 M | 1,866 M | 497 M | 79 MB | 39,868,995 bytes |
| the same, `-q` | vdiff | 281 ms | 0 M | 1 M | 376 M | 38 MB | the same |
|  | diff | 35 ms | 1 M | 2 M | 10 M | 2 MB | 193 bytes |
| one line in 50 replaced by another one of the file | vdiff | 2,494 ms | 1,653 M | 1,559 M | 2,652 M | 92 MB | the same |
|  | diff | 2,368 ms | 2,039 M | 2,546 M | 514 M | 78 MB | 999,847 bytes |
| the same file twice | vdiff | 1,464 ms | 9 M | 15 M | 1,113 M | 38 MB | the same |
|  | diff | 6 ms | 1 M | 2 M | 9 M | 2 MB | 0 bytes |

