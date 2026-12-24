# vgrep and vjq against ripgrep, grep and jq

`run.py` builds [the two tools](../../examples/tools/README.md), generates the JSON (`generate.py`, the same in every run) and prints the tables below:

```sh
cargo build --release -p vow-cli && python3 bench/tools/run.py             # Linux with perf, GNU time, rg, grep and jq
```

Measured on 24 December 2026 on a virtual machine with 12 threads of an AMD EPYC (Zen 1), with ripgrep 14.1.0, GNU grep 3.11 and jq
1.7.1-3ubuntu0.24.04.4. Every command ran once to fill the cache and then five times, by turns with the others, and the medians are shown. "Cycles" are those of
all threads in the program, "kernel" those in the system for it, and "memory" is the most that was in use. "Output" says whether it is the same, byte
by byte, as that of the program without a remark. It writes to `/dev/null`, but `grep`, which stops at the first match there, to a file.

**The times are only a hint.** Other work kept 25 to 40 threads busy on the machine, and the same command took up to three times as
long from one run to the next. The cycles are steady within a few percent.

What we lose:

- `rg` without `--sort`, which prints the files in any order, took less time than vgrep in 8 of 10 searches of the directory, by 2% to 45%. Against
  `rg --sort=path`, with the same output, vgrep took less in 7 of 10. In cycles vgrep takes 0.5 to 0.9 of `rg` in every row.
- In one large file `rg` takes fewer cycles where the word is on many lines (`return`), has two letters (`0x`), or where there is no word to look
  for; and in seven of nine searches more cycles go into vgrep and the kernel together, since vgrep reads the whole file into memory.
- `grep -r`, with one thread, takes fewer cycles than vgrep for a word that is nowhere, for the names of the files with a word, and for one that has a
  word and classes.
- jq reads one value after the other, so for JSON on lines it needs 3 MB of memory where vjq holds the whole file (100 to 155 MB).

### vgrep: the headers of Linux 6.8 (16,278 files, 70 MB)

| | | time | cycles | kernel | memory | output |
|---|---|--:|--:|--:|--:|---|
| `kmalloc`<br>one word | vgrep | 443 ms | 135 M | 865 M | 4 MB | the same |
|  | rg --sort=path | 603 ms | 255 M | 965 M | 6 MB | 42,377 bytes |
|  | rg | 505 ms | 260 M | 1,230 M | 10 MB | the same, in another order |
|  | grep -rE | 498 ms | 173 M | 814 M | 3 MB | the same, in another order |
| `zzzzqqqq`<br>a word that is nowhere | vgrep | 545 ms | 141 M | 943 M | 4 MB | the same |
|  | rg --sort=path | 460 ms | 251 M | 935 M | 6 MB | 0 bytes |
|  | rg | 526 ms | 258 M | 1,249 M | 10 MB | the same |
|  | grep -rE | 375 ms | 86 M | 812 M | 3 MB | the same |
| `-l mutex_lock`<br>names of files only | vgrep | 619 ms | 154 M | 947 M | 4 MB | the same |
|  | rg --sort=path | 549 ms | 265 M | 963 M | 6 MB | 2,417 bytes |
|  | rg | 341 ms | 241 M | 1,149 M | 10 MB | the same, in another order |
|  | grep -rE | 434 ms | 105 M | 806 M | 3 MB | the same, in another order |
| `-c return`<br>a frequent word, counted | vgrep | 563 ms | 233 M | 951 M | 4 MB | the same |
|  | rg --sort=path | 789 ms | 295 M | 1,154 M | 6 MB | 278,594 bytes |
|  | rg | 459 ms | 299 M | 1,361 M | 10 MB | the same, in another order |
| `(?i)spinlock`<br>small and capital letters | vgrep | 268 ms | 181 M | 877 M | 4 MB | the same |
|  | rg --sort=path | 417 ms | 298 M | 975 M | 7 MB | 236,294 bytes |
|  | rg | 217 ms | 289 M | 1,114 M | 10 MB | the same, in another order |
|  | grep -rE | 452 ms | 424 M | 827 M | 3 MB | the same, in another order |
| `[a-z]+_lock\(`<br>a word behind letters | vgrep | 300 ms | 132 M | 880 M | 4 MB | the same |
|  | rg --sort=path | 485 ms | 277 M | 1,001 M | 6 MB | 108,987 bytes |
|  | rg | 592 ms | 253 M | 1,075 M | 10 MB | the same, in another order |
|  | grep -rE | 465 ms | 147 M | 779 M | 3 MB | the same, in another order |
| `EXPORT_SYMBOL\|MODULE_LICENSE\|late_initcall`<br>one of three words | vgrep | 427 ms | 186 M | 855 M | 4 MB | the same |
|  | rg --sort=path | 443 ms | 273 M | 957 M | 6 MB | 16,419 bytes |
|  | rg | 418 ms | 286 M | 1,083 M | 10 MB | the same, in another order |
|  | grep -rE | 623 ms | 463 M | 813 M | 3 MB | the same, in another order |
| `struct\s+\w+_operations\s*\{`<br>words and classes | vgrep | 404 ms | 186 M | 888 M | 4 MB | the same |
|  | rg --sort=path | 506 ms | 316 M | 951 M | 7 MB | 4,412 bytes |
|  | rg | 351 ms | 317 M | 1,092 M | 11 MB | the same, in another order |
|  | grep -rE | 415 ms | 166 M | 793 M | 3 MB | the same, in another order |
| `0x[0-9a-f]{8}\b`<br>only two letters to look for | vgrep | 693 ms | 320 M | 968 M | 7 MB | the same |
|  | rg --sort=path | 575 ms | 353 M | 1,031 M | 6 MB | 2,336,534 bytes |
|  | rg | 628 ms | 361 M | 1,182 M | 10 MB | the same, in another order |
|  | grep -rE | 705 ms | 572 M | 849 M | 3 MB | the same, in another order |
| `[A-Z][a-z]+ [A-Z][a-z]+ <`<br>no word at all | vgrep | 587 ms | 215 M | 868 M | 4 MB | the same |
|  | rg --sort=path | 879 ms | 325 M | 1,119 M | 6 MB | 365,028 bytes |
|  | rg | 527 ms | 320 M | 1,310 M | 10 MB | the same, in another order |
|  | grep -rE | 570 ms | 327 M | 818 M | 3 MB | the same, in another order |

### vgrep: one file of 57 MB

| | | time | cycles | kernel | memory | output |
|---|---|--:|--:|--:|--:|---|
| `kmalloc` | vgrep | 235 ms | 18 M | 89 M | 55 MB | the same |
|  | rg | 307 ms | 25 M | 65 M | 60 MB | 15,034 bytes |
| `zzzzqqqq` | vgrep | 45 ms | 9 M | 79 M | 55 MB | the same |
|  | rg | 43 ms | 24 M | 61 M | 60 MB | 0 bytes |
| `-c return` | vgrep | 237 ms | 58 M | 83 M | 55 MB | the same |
|  | rg | 71 ms | 36 M | 67 M | 60 MB | 6 bytes |
| `(?i)spinlock` | vgrep | 138 ms | 21 M | 85 M | 55 MB | the same |
|  | rg | 77 ms | 43 M | 67 M | 60 MB | 88,059 bytes |
| `[a-z]+_lock\(` | vgrep | 210 ms | 19 M | 82 M | 55 MB | the same |
|  | rg | 75 ms | 28 M | 62 M | 60 MB | 47,482 bytes |
| `EXPORT_SYMBOL\|MODULE_LICENSE\|late_initcall` | vgrep | 64 ms | 30 M | 86 M | 55 MB | the same |
|  | rg | 151 ms | 35 M | 64 M | 60 MB | 5,494 bytes |
| `struct\s+\w+_operations\s*\{` | vgrep | 110 ms | 26 M | 82 M | 55 MB | the same |
|  | rg | 165 ms | 72 M | 68 M | 61 MB | 1,471 bytes |
| `0x[0-9a-f]{8}\b` | vgrep | 310 ms | 167 M | 93 M | 57 MB | the same |
|  | rg | 125 ms | 97 M | 65 M | 60 MB | 945,404 bytes |
| `[A-Z][a-z]+ [A-Z][a-z]+ <` | vgrep | 94 ms | 68 M | 86 M | 55 MB | the same |
|  | rg | 87 ms | 35 M | 65 M | 60 MB | 149,376 bytes |

### vjq: 100 MB of JSON

| | | time | cycles | kernel | memory | output |
|---|---|--:|--:|--:|--:|---|
| lines: `-c .`<br>read and written | vjq | 1,372 ms | 1,856 M | 387 M | 155 MB | the same |
|  | jq | 7,614 ms | 14,560 M | 665 M | 3 MB | 100,000,074 bytes |
| lines: `-r .actor.login`<br>one member | vjq | 908 ms | 1,100 M | 198 M | 98 MB | the same |
|  | jq | 4,290 ms | 6,378 M | 377 M | 3 MB | 1,905,949 bytes |
| lines: `-c select(.score > 50) \| {id, title}`<br>some records | vjq | 905 ms | 1,296 M | 229 M | 98 MB | the same |
|  | jq | 3,364 ms | 6,974 M | 382 M | 3 MB | 3,189,471 bytes |
| lines: `-r select(.tags \| contains(["story"])) \| .title \| ascii_upcase`<br>a test on a list | vjq | 1,108 ms | 1,214 M | 190 M | 97 MB | the same |
|  | jq | 6,254 ms | 7,140 M | 404 M | 4 MB | 206,460 bytes |
| list: `.`<br>read and written, pretty-printed | vjq | 1,056 ms | 2,149 M | 312 M | 406 MB | the same |
|  | jq | 8,617 ms | 15,181 M | 2,808 M | 589 MB | 100,000,446 bytes |
| list: `map(select(.public)) \| length`<br>counted | vjq | 1,074 ms | 1,556 M | 218 M | 213 MB | the same |
|  | jq | 5,967 ms | 10,261 M | 2,484 M | 553 MB | 7 bytes |
| list: `-c group_by(.type) \| map({type: .[0].type, stars: map(.stats.stars) \| add})`<br>grouped and added | vjq | 1,420 ms | 2,797 M | 238 M | 215 MB | the same |
|  | jq | 8,237 ms | 14,956 M | 2,719 M | 565 MB | 207 bytes |
| list: `-c sort_by(.created_at) \| .[-3:] \| map(.id)`<br>sorted by a text | vjq | 1,030 ms | 2,530 M | 241 M | 213 MB | the same |
|  | jq | 7,663 ms | 15,190 M | 2,624 M | 567 MB | 29 bytes |
