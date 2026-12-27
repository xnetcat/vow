# vwc

`vwc [-l] [-w] [-m] [-c] [-L] [--files0-from F] [--total WHEN] [FILE...]` prints what `wc` of GNU coreutils 9.4 prints in a UTF-8 locale. It counts
several files at the same time, and a file from 8 MB on in pieces on all processors.

What is different from `wc`:

- `-L` counts one column for every character beyond ASCII; `wc` counts two for Chinese ones and none for accents that stand alone.
- Characters that Unicode has not assigned count as part of a word.
- The locale is always UTF-8. In the locale `C`, `wc -m` counts bytes.
- A name with a line feed is printed in quotes, as `wc` does it. If there is a `'` in it before the line feed, `wc` puts two more quotes in front, which mean nothing.
- Errors are said in other words, on the standard error.

## Speed

Measured on 26 December 2026. The files are made by `apps/walk/generate.py`; `python3 apps/bench.py --size 50 vwc` prints these tables. Medians of three runs on 8 threads of a virtual machine with
other work on it, so the instructions say more than the times.

### A file of 109 MB

| | | time | instructions | cycles | kernel | memory | output |
|---|---|--:|--:|--:|--:|--:|---|
| ASCII: `-l`<br>lines | vwc | 132 ms | 78 M | 26 M | 117 M | 1 MB | the same |
|  | wc | 60 ms | 17 M | 10 M | 117 M | 2 MB | 97 bytes |
| ASCII<br>lines, words, bytes | vwc | 126 ms | 350 M | 115 M | 121 M | 1 MB | the same |
|  | wc | 974 ms | 3,695 M | 1,851 M | 187 M | 2 MB | 119 bytes |
| ASCII: `-m`<br>characters | vwc | 127 ms | 350 M | 115 M | 133 M | 1 MB | the same |
|  | wc | 2,479 ms | 3,695 M | 1,863 M | 221 M | 2 MB | 99 bytes |
| ASCII: `-L`<br>the longest line | vwc | 452 ms | 530 M | 359 M | 141 M | 0 MB | the same |
|  | wc | 1,898 ms | 3,695 M | 1,842 M | 203 M | 2 MB | 92 bytes |
| Greek<br>lines, words, bytes | vwc | 288 ms | 722 M | 264 M | 150 M | 1 MB | the same |
|  | wc | 5,097 ms | 7,570 M | 3,844 M | 302 M | 2 MB | 119 bytes |
| Greek: `-m`<br>characters | vwc | 332 ms | 722 M | 264 M | 148 M | 1 MB | the same |
|  | wc | 3,335 ms | 7,570 M | 3,827 M | 298 M | 2 MB | 99 bytes |
| Greek: `-L`<br>the longest line | vwc | 492 ms | 2,349 M | 1,166 M | 153 M | 0 MB | the same |
|  | wc | 2,524 ms | 8,069 M | 4,108 M | 284 M | 2 MB | 92 bytes |

### A directory with 8,000 files, as `find -type f -print0` lists them

| | | time | instructions | cycles | kernel | memory | output |
|---|---|--:|--:|--:|--:|--:|---|
| lines, words, bytes | vwc | 388 ms | 174 M | 109 M | 551 M | 6 MB | the same |
|  | wc | 1,027 ms | 1,221 M | 695 M | 471 M | 2 MB | 1,088,178 bytes |
