# vfd

`vfd [OPTION...] [PATTERN] [DIRECTORY...]` finds files and directories by their names. It prints what fd 9.0 prints: 220 command lines are compared with it byte for byte.

```console
$ vfd zone                        # names with "zone" in them, as an expression; without a capital letter in it, `Zone` too
$ vfd -e c -e h . src             # endings, in one directory
$ vfd -g '*.{jpg,png}' -S +1M     # a glob, and at least a million bytes
$ vfd -t d -d 2                   # directories, at most two deep
$ vfd -0 -t f | xargs -0 wc -l
```

| | |
|---|---|
| pattern | an expression of [`std/regex.vow`](../../docs/LIBRARY.md#stdregexvow), `-g` a glob, `-F` a text; `--and`, `-p` for the whole path, `-s`, `-i` |
| what fits | `-t f d l s p b c x e`, `-e`, `-S`, `--changed-within`, `--changed-before`, `-d`, `--min-depth`, `--exact-depth`, `-E` |
| where | `-H`, `-I`, `-u`, `--no-ignore-vcs`, `--no-ignore-parent`, `--ignore-file`, `-L`, `--prune`, `--one-file-system`, `--base-directory`; `.gitignore`, `.ignore`, `.fdignore` and `~/.config/fd/ignore` are read |
| output | `-0`, `-a`, `-c`, `-1`, `--max-results`, `-q`, `--path-separator`, `--strip-cwd-prefix`, `--show-errors` |

What is different from fd:

- The paths always come in the order of their names, one directory of the command line after the other. fd sorts only what it finds in the first 0.1 seconds.
- `-x`, `-X` and `-l` are not there, because a Vow program cannot start another one yet: use `-0` and `xargs -0`. `--owner`, `--threads` and the options that take another one back, such
  as `--no-hidden`, are not there either.
- Dates are in UTC. `\w`, `\d` and small and capital letters are those of ASCII.
- `-t x` takes files that anybody may run; fd asks whether this user may.
- Colours are those of `LS_COLORS`, or those of GNU `ls` without it; fd has its own set for that.
- A name that is not UTF-8 is compared and printed byte for byte.
- An expression with `(?x)`, `(?U)` or `\pL` is refused.
- A glob whose braces stand for more than a million characters, such as `{a,b}` 20 times, is refused, or counts nothing in a `.gitignore`.
- Rules are read from files of at most 16 MB. A `.gitignore` that is a pipe or a device has none; fd waits for it.
- Errors are said in other words.

## Speed

Measured on 26 December 2026. `python3 apps/bench.py --runs 5 vfd` makes the files and prints this table: medians of 5 runs on 8 threads of a virtual machine with other work on it. `find` has no rules of `.gitignore`
and prints the directory itself, too, so its output is not the same.

### A directory with 100,000 files

| | | time | instructions | cycles | kernel | memory | output |
|---|---|--:|--:|--:|--:|--:|---|
| `.`<br>everything | vfd | 488 ms | 459 M | 477 M | 728 M | 27 MB | the same size, in another order |
|  | fd | 939 ms | 1,464 M | 1,409 M | 1,361 M | 12 MB | 12,573,758 bytes |
|  | find | 520 ms | 155 M | 134 M | 653 M | 2 MB | **not the same** |
| `^zone.*[0-9]$\|sched`<br>an expression | vfd | 357 ms | 482 M | 420 M | 632 M | 3 MB | the same size, in another order |
|  | fd | 809 ms | 1,429 M | 1,313 M | 1,261 M | 7 MB | 112,180 bytes |
| `-e h .`<br>an ending | vfd | 615 ms | 444 M | 437 M | 696 M | 18 MB | the same size, in another order |
|  | fd | 703 ms | 1,495 M | 1,375 M | 1,289 M | 10 MB | 6,231,695 bytes |
|  | find | 749 ms | 422 M | 339 M | 705 M | 2 MB | **not the same** |
| `-g *_lock*.c`<br>a glob | vfd | 520 ms | 457 M | 383 M | 607 M | 2 MB | the same size, in another order |
|  | fd | 1,225 ms | 1,404 M | 1,208 M | 1,227 M | 7 MB | 23,358 bytes |
|  | find | 505 ms | 418 M | 320 M | 698 M | 2 MB | **not the same** |
| `-t d .`<br>directories | vfd | 532 ms | 393 M | 377 M | 639 M | 7 MB | the same size, in another order |
|  | fd | 1,340 ms | 1,407 M | 1,256 M | 1,259 M | 8 MB | 830,205 bytes |
|  | find | 370 ms | 110 M | 110 M | 672 M | 2 MB | **not the same** |
| `-HI .`<br>without the rules of `.gitignore` | vfd | 653 ms | 367 M | 407 M | 706 M | 26 MB | the same size, in another order |
|  | fd | 1,099 ms | 332 M | 377 M | 737 M | 12 MB | 13,633,238 bytes |
|  | find | 604 ms | 155 M | 142 M | 669 M | 2 MB | **not the same** |
| `-S +20k .`<br>large files | vfd | 2,124 ms | 450 M | 552 M | 2,420 M | 4 MB | the same size, in another order |
|  | fd | 2,655 ms | 1,511 M | 1,619 M | 4,331 M | 8 MB | 334,051 bytes |
|  | find | 1,562 ms | 123 M | 186 M | 1,671 M | 2 MB | **not the same** |
