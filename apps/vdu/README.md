# vdu

`vdu [OPTION]... [FILE]...` says how much room each directory takes with all that is in it. Without a file it is the directory you are in.

```console
$ vdu -h --sort apps/vsed apps/vwc apps/walk
60K	apps/vwc
68K	apps/walk
184K	apps/vsed
$ vdu -abh --exclude='*.txt' apps/vwc
2.6K	apps/vwc/README.md
2.2K	apps/vwc/bench.py
8.9K	apps/vwc/count.vow
17K	apps/vwc/main.vow
88	apps/vwc/vow.lock
100	apps/vwc/vow.pkg
31K	apps/vwc
```

The options are those of `du` of GNU coreutils 9.4: `-a`, `-s`, `-d`, `-c`, `-S`; `-h`, `--si`, `-b`, `--apparent-size`, `-B`, `-k`, `-m`, `--inodes`;
`-t` for a limit, `--time` with `--time-style`; `-l`, `-L`, `-D`, `-x`, `--exclude`, `-X`, `--files0-from` and `-0`. The numbers and the status are the same.
A file with several names counts once, and links in a circle end.

What is different:

- Directories are read in the order of their names, so two runs print the same lines in the same order. `du` takes the order of the disk.
- `--sort` prints the smallest first. No `sort -h` behind it is needed, and names with line ends stay whole.
- `--time-style` has `long-iso`, `full-iso` without parts of a second, and `iso`; `+FORMAT` and the variable `TIME_STYLE` are missing. So are
  `DU_BLOCK_SIZE` and `BLOCK_SIZE`.
- `-d` with a number below 0 is refused. `du` takes it for 0.
- Directories inside of each other are read by a recursive function: a path longer than 4,096 bytes is an error of that directory, as the system has it.

## Speed

Measured on 26 December 2026. `python3 apps/bench.py --runs 3 --size 25 vdu` prints these tables: medians of three runs on a virtual machine with much other work on it, so the
instructions say more than the times. vdu takes more instructions than du, in the kernel, too: it asks for each file by its whole path, and `du` by its name in a directory that is open.

### A directory with 25,000 files

| | | time | instructions | cycles | kernel | memory | output |
|---|---|--:|--:|--:|--:|--:|---|
| `-s`<br>the sum | vdu | 499 ms | 75 M | 72 M | 579 M | 0 MB | the same |
|  | du | 331 ms | 25 M | 37 M | 383 M | 2 MB | 92 bytes |
| a line for each directory | vdu | 415 ms | 76 M | 76 M | 578 M | 0 MB | the same size, in another order |
|  | du | 260 ms | 27 M | 43 M | 392 M | 2 MB | 209,398 bytes |
| `-a`<br>a line for each file | vdu | 423 ms | 83 M | 83 M | 582 M | 0 MB | the same size, in another order |
|  | du | 351 ms | 58 M | 70 M | 435 M | 2 MB | 3,402,236 bytes |
| `-h -d2`<br>two levels, for people | vdu | 324 ms | 75 M | 73 M | 581 M | 0 MB | the same size, in another order |
|  | du | 1,420 ms | 25 M | 40 M | 401 M | 2 MB | 6,298 bytes |
| `--exclude=\*.h -s`<br>a pattern | vdu | 289 ms | 405 M | 237 M | 405 M | 0 MB | the same |
|  | du | 1,201 ms | 842 M | 478 M | 330 M | 2 MB | 91 bytes |
