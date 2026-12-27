# vawk

`vawk [OPTION]... 'PROGRAM' [FILE | NAME=VALUE]...` runs programs in the language of POSIX awk and prints what gawk 5.2 prints: patterns and ranges,
fields and records with their variables, arrays, functions of your own, `printf`, `getline`, files by name, and of gawk `nextfile`, `gensub`, `systime`, `strtonum`,
`and`, `or`, `xor`, `lshift`, `rshift`, `compl`, `length(array)`, `**` and regular expressions as `RS`. The options are `-F -v -f -b`.

```sh
vawk '{ n[$1] += $2 } END { for (k in n) print k, n[k] }' sales
vawk -F, -v OFS='\t' '$3 > 100 { $1 = $1; print }' table.csv
vawk '/BEGIN/, /END/ { gsub(/colour/, "color"); print FILENAME ":" FNR ": " $0 }' *.txt
```

A program is checked before it runs. A mistake is shown with its line and place:

```
$ vawk 'BEGIN { x["a"] = 1; print x }'
vawk: line 1: this is the name of an array
  BEGIN { x["a"] = 1; print x }
                            ^
```

What is different from gawk:

- Commands are refused (`system`, `print | "sort"`, `"date" | getline`): a program in Vow cannot start another one.
- `for (k in a)` goes through the keys in the order in which they were put in. gawk has an order of its own.
- `rand` gives other numbers than gawk; the same ones each time without `srand`, as there.
- `NF` is a whole number: after `NF = "2x"` it is 2, and in gawk the text.
- Missing of gawk: `switch`, `BEGINFILE` and `ENDFILE`, `FPAT`, `FIELDWIDTHS`, `IGNORECASE`, `RT`, `@include`, `asort`, `strftime`, arrays in arrays, `|&` and `/inet`.
- A pattern that can match nothing does not split a character: `gsub(/x*/, "-")` counts two places in `é`, where gawk counts three.
- What waits to be written goes out before the program waits for its input, so `tail -f log | vawk ..` shows each line at once.
- All results that are not numbers print as `+nan`; gawk prints some as `-nan`.
- Errors have words of their own. The status is the same: 1 for a program that cannot be read, 2 for one that fails. gawk finds a division by a constant 0 while it reads,
  vawk when it runs.
- A `\` before a letter without a meaning goes without a warning: `"\."` is `"."`, as in gawk, so a regular expression in a text needs `"\\."`.
- A call with more values than the function has parameters is refused; gawk warns.

## Speed

Measured on 26 December 2026. `python3 apps/bench.py --runs 3 --size 25 vawk` prints this table: medians of three runs on a virtual machine with other work on it, so the instructions
say more than the times. mawk counts bytes where vawk and gawk count characters.

### A file of 20 MB with 500,000 lines

| | | time | instructions | cycles | kernel | memory | output |
|---|---|--:|--:|--:|--:|--:|---|
| `'{ print $1 }'` | vawk | 105 ms | 430 M | 205 M | 31 M | 1 MB | the same |
|  | gawk | 318 ms | 1,006 M | 669 M | 70 M | 4 MB | 2,354,693 bytes |
|  | mawk | 288 ms | 912 M | 593 M | 49 M | 2 MB | the same |
| `'{ n += NF } END { print n }'` | vawk | 175 ms | 677 M | 434 M | 37 M | 1 MB | the same |
|  | gawk | 348 ms | 1,386 M | 901 M | 80 M | 4 MB | 8 bytes |
|  | mawk | 198 ms | 790 M | 506 M | 50 M | 2 MB | the same |
| `'/error/'` | vawk | 103 ms | 441 M | 247 M | 34 M | 1 MB | the same |
|  | gawk | 278 ms | 882 M | 614 M | 78 M | 4 MB | 3,318,748 bytes |
|  | mawk | 124 ms | 283 M | 187 M | 44 M | 2 MB | the same |
| `'{ s += length($0) } END { print s }'` | vawk | 114 ms | 417 M | 196 M | 32 M | 1 MB | the same |
|  | gawk | 275 ms | 1,236 M | 686 M | 68 M | 4 MB | 9 bytes |
|  | mawk | 73 ms | 169 M | 97 M | 36 M | 2 MB | the same |
| `'{ n[$1]++ } END { print length(n) }'` | vawk | 190 ms | 560 M | 276 M | 35 M | 1 MB | the same |
|  | gawk | 339 ms | 944 M | 634 M | 83 M | 4 MB | 3 bytes |
|  | mawk | 309 ms | 868 M | 603 M | 69 M | 2 MB | the same |
| `'{ for (i = 1; i <= NF; i++) n[$i]++ } END { print length(n) }'` | vawk | 1,117 ms | 5,261 M | 2,535 M | 99 M | 1 MB | the same |
|  | gawk | 1,352 ms | 5,218 M | 3,430 M | 147 M | 4 MB | 3 bytes |
|  | mawk | 779 ms | 3,325 M | 1,920 M | 81 M | 2 MB | the same |
| `'{ gsub(/colour/, "color") } 1'` | vawk | 263 ms | 974 M | 553 M | 47 M | 2 MB | the same |
|  | gawk | 473 ms | 1,819 M | 1,183 M | 98 M | 4 MB | 19,956,270 bytes |
|  | mawk | 210 ms | 588 M | 339 M | 50 M | 2 MB | the same |
| `'$3 == "the" { print $1, $2 }'` | vawk | 194 ms | 610 M | 365 M | 40 M | 1 MB | the same |
|  | gawk | 458 ms | 1,082 M | 747 M | 75 M | 4 MB | 74,611 bytes |
|  | mawk | 380 ms | 889 M | 592 M | 51 M | 2 MB | the same |
| `'{ $2 = "x" } 1'` | vawk | 411 ms | 1,736 M | 995 M | 57 M | 2 MB | the same |
|  | gawk | 975 ms | 2,320 M | 1,530 M | 120 M | 4 MB | 18,669,803 bytes |
|  | mawk | 556 ms | 1,377 M | 907 M | 70 M | 2 MB | the same |
| `'{ printf "%s:%d\n", $1, NR }'` | vawk | 493 ms | 1,493 M | 813 M | 61 M | 1 MB | the same |
|  | gawk | 906 ms | 2,609 M | 1,733 M | 120 M | 4 MB | 5,743,588 bytes |
|  | mawk | 515 ms | 1,455 M | 943 M | 68 M | 2 MB | the same |
| `-F: '{ print $2 }'` | vawk | 249 ms | 598 M | 329 M | 40 M | 1 MB | the same |
|  | gawk | 899 ms | 5,084 M | 2,377 M | 114 M | 4 MB | 500,000 bytes |
|  | mawk | 137 ms | 350 M | 195 M | 43 M | 2 MB | the same |
| `'{ print toupper(substr($0, 1, 10)) }'` | vawk | 440 ms | 1,347 M | 601 M | 49 M | 1 MB | the same |
|  | gawk | 793 ms | 3,402 M | 1,850 M | 112 M | 4 MB | 5,417,980 bytes |
|  | mawk | 184 ms | 468 M | 246 M | 46 M | 2 MB | the same |

### Without a file

| | | time | instructions | cycles | kernel | memory | output |
|---|---|--:|--:|--:|--:|--:|---|
| `'BEGIN { for (i = 0; i < 3000000; i++) s += i * 2; print s }'` | vawk | 322 ms | 1,734 M | 745 M | 25 M | 1 MB | the same |
|  | gawk | 562 ms | 1,847 M | 1,102 M | 42 M | 4 MB | 14 bytes |
|  | mawk | 302 ms | 1,141 M | 492 M | 22 M | 2 MB | the same |
| `'function f(n) { return n < 2 ? n : f(n - 1) + f(n - 2) } BEGIN { print f(27) }'` | vawk | 127 ms | 469 M | 198 M | 14 M | 1 MB | the same |
|  | gawk | 158 ms | 667 M | 378 M | 23 M | 4 MB | 7 bytes |
|  | mawk | 105 ms | 293 M | 131 M | 13 M | 2 MB | the same |
