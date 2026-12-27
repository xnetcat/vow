# vsort

`vsort [OPTION...] [FILE...]` prints the lines of files in order, with the options of GNU sort 9.4: `-n`, `-g`, `-h`, `-M`, `-V`, `-r`, `-f`, `-d`, `-i`, `-b`,
`-k`, `-t`, `-u`, `-s`, `-c`, `-C`, `-m`, `-o`, `-z`, `-S` and `-T`.

```sh
vsort -t, -k3,3nr -k1,1 table.csv        # by the third field, the largest number first, and then by the first one
du -h --max-depth 1 | vsort -hr          # 1.5G before 200M before 4K
vsort -u -S 500M large.txt -o large.txt  # with 500 MB of memory at most; the output may be one of the inputs
```

It sorts on all processors. The text stays in the memory, with 24 bytes, for a while 48, for each line. When that is more than `-S` allows, or half of the memory
that is free without `-S`, the text is sorted in parts that wait in files in the directory of `-T`, in `TMPDIR` or in `/tmp`. The files have no names, so nothing of them
is left behind when `vsort` is stopped.

What is different from `sort`:

- The order is always that of the bytes, as `sort` has it with `LC_ALL=C`. `-M` knows the English names of the months.
- `-g` reads numbers as an `f64`. GNU sort has 80 bits on x86-64: it tells numbers apart that differ after the 16th digit, and `1e310` from `inf`. Hexadecimal numbers
  are 0 here.
- With `-o` and an input of the same name, both have to be the same file still when the input is opened; otherwise that is an error.
- `-m` sorts the files, although they are in order already.
- `-R`, `--files0-from`, `--parallel`, `--batch-size`, `--compress-program`, `--debug`, `--sort=WORD` and `--check=WORD` are missing.
- Errors are said in other words, on the standard error.

`cases.txt` has 288 command lines with what `sort` 9.4 printed for them, and random texts with random options, 8,000 of them, gave the same output but for the
numbers of `-g` above.

## Speed

Measured on 26 December 2026. The files are made by `bench.py`; `python3 apps/bench.py --size 50 vsort` prints this table: medians of 5 runs on 8 threads of a virtual machine that was busy with
other work, about 30 programs at a time. `sort` runs with `LC_ALL=C`. `sort` was faster in six of the seven rows, because of the column "kernel", which is what the
system did for the program: `vsort` asks for memory in pages of 2 MB, and the memory of this machine was so scattered that the system searched for them in vain.

With such pages switched off for the process (`prctl(PR_SET_THP_DISABLE)`), and files of 50 MB, medians of 3 runs by turns (2 for the addresses):

| | | time | cycles | kernel |
|---|---|--:|--:|--:|
| words | vsort | 13,832 ms | 2,425 M | 10,305 M |
| | vsort without large pages | 2,390 ms | 2,454 M | 1,317 M |
| | sort | 9,460 ms | 5,298 M | 1,233 M |
| addresses | vsort | 23,068 ms | 2,147 M | 15,679 M |
| | vsort without large pages | 5,130 ms | 2,290 M | 1,448 M |
| | sort | 6,188 ms | 4,346 M | 1,155 M |

### Files of 100 MB, and of 25 MB for the numbers

| | | time | instructions | cycles | kernel | memory | output |
|---|---|--:|--:|--:|--:|--:|---|
| `no option`<br>words | vsort | 17,425 ms | 3,181 M | 5,117 M | 17,682 M | 208 MB | the same |
|  | sort | 11,352 ms | 4,916 M | 11,712 M | 2,464 M | 438 MB | 100,083,628 bytes |
| `no option`<br>addresses that begin with the same bytes | vsort | 13,475 ms | 3,376 M | 4,758 M | 13,545 M | 206 MB | the same |
|  | sort | 7,181 ms | 4,237 M | 10,235 M | 2,250 M | 406 MB | 100,531,295 bytes |
| `-n`<br>numbers | vsort | 10,013 ms | 3,497 M | 3,781 M | 12,115 M | 125 MB | the same |
|  | sort | 8,454 ms | 16,266 M | 13,101 M | 1,920 M | 322 MB | 25,140,367 bytes |
| `-t, -k2,2`<br>a table, by a text in it | vsort | 34,377 ms | 20,001 M | 18,322 M | 35,124 M | 231 MB | the same |
|  | sort | 17,322 ms | 11,253 M | 19,857 M | 3,074 M | 472 MB | 100,302,139 bytes |
| `-t, -k3,3nr -k2,2`<br>a table, by a number in it and then by a text, backwards | vsort | 45,446 ms | 38,409 M | 28,644 M | 28,882 M | 228 MB | the same |
|  | sort | 18,694 ms | 22,811 M | 26,643 M | 3,444 M | 472 MB | 100,302,139 bytes |
| `-u`<br>many equal lines, each once | vsort | 56,973 ms | 25,839 M | 41,007 M | 56,463 M | 368 MB | the same |
|  | sort | 24,944 ms | 12,129 M | 25,571 M | 4,969 M | 887 MB | 455,700 bytes |
| `-S 25000K`<br>words, with a quarter of the text in the memory | vsort | 10,172 ms | 4,966 M | 4,500 M | 2,980 M | 34 MB | the same |
|  | sort | 11,316 ms | 6,419 M | 7,434 M | 2,386 M | 28 MB | 100,083,628 bytes |
