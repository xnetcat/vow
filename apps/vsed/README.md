# vsed

`vsed [OPTION]... [SCRIPT] [FILE]...` does what GNU sed 4.9 does in a UTF-8 or C locale, and prints the same bytes: all commands and addresses of GNU
sed but `e`, the flags `g`, `p`, `w`, `I`, `M` and numbers, `\U \L \u \l \E`, and the options `-n -e -f -E -r -i -s -u -z -l --posix --sandbox
--follow-symlinks`. Error messages say the same, with the same place.

```sh
vsed -i.old 's/colour/color/g' *.txt     # the old files stay as *.txt.old
vsed -n '/^BEGIN/,/^END/p' log
vsed ':a;N;$!ba;s/\n\n*/\n/g' text
```

`-i` makes the new file beside the old one and renames it in the directory that it opened for reading ([more](../README.md#files-that-a-tool-writes-again)).

`-i` writes a new file beside the old one, writes it to the disk and gives it the name in one step, so a stop at any time leaves the old text or the new one, unless the old file has to be written over. The new
file has the permissions, the owner, the group, the access list and the extended attributes of the old one. Where it cannot have them, the old file is written over or stays as it is
([more](../README.md#files-that-a-tool-writes-again)). After an error while the script runs, a full disk for example, the file stays as it was.

What is different from GNU sed:

- The command `e` and the flag `e` are refused: `vsed` starts no other program. `--debug` is missing.
- A pattern that can match nothing does not split a character: `echo é | sed 's/x*/-/g'` prints `-é-`, where GNU sed puts a `-` between the two bytes of `é`.
- `[:digit:]` without the outer brackets is a list of characters, as POSIX has it. GNU sed ends with an error.
- `\x5e` is the character `^`; GNU sed makes an anchor of it at the beginning of an expression.
- After an error in the script no file of `w` has been made or emptied.
- `-i` goes on with the other files after one that is no regular file. The status is 4 all the same. After an error in the script or of a write, no further file is
  changed.
- The backup of `-i.old` is a copy with the owner, the rights and the attributes of the file, and a new time; GNU sed renames the old file. So the file is there under its name all the
  time. A file that you cannot copy like that, because it belongs to somebody else, stays as it is with `-i.old`; `-i` writes it over if you may.
- `-i` keeps setuid, setgid and extended attributes; GNU sed loses them. A file of somebody else stays theirs; GNU sed makes it yours.
- A file that somebody changes or replaces while `-i` works on it stays as it is then, and the status is 4. GNU sed puts its new file in its place.
- When nobody reads the output any more, the status is 4, and nothing is said.
- A group in a repetition with numbers whose last round matches nothing: `echo aab | sed 's/\(a*\)\{1,2\}/[\1]/'` prints `[aa]b` and vsed `[]b`. With `\{0,3\}`
  both print `[]b`. In such a repetition GNU sed also finds `\B`, `\<` and `\>` in wrong places.
- With `-z`, the flag `M` does nothing; in GNU sed `.` no longer matches a line feed then.
- Bytes that are no UTF-8 next to `\b`, `\<` or `\>` can count differently.

## Speed

Measured on 26 December 2026. `python3 apps/bench.py --runs 3 --size 25 vsed` prints this table: medians of three runs on a virtual machine with other work on it, so the instructions
say more than the times.

### A file of 20 MB with 500,000 lines

| | | time | instructions | cycles | kernel | memory | output |
|---|---|--:|--:|--:|--:|--:|---|
| `'s/colour/color/g'` | vsed | 72 ms | 100 M | 53 M | 31 M | 1 MB | the same |
|  | sed | 339 ms | 720 M | 401 M | 72 M | 2 MB | 19,956,270 bytes |
| `'s/[0-9]\{4\}-[0-9]*/DATE/'` | vsed | 113 ms | 471 M | 219 M | 32 M | 1 MB | the same |
|  | sed | 326 ms | 1,103 M | 553 M | 75 M | 2 MB | 19,827,856 bytes |
| `-E 's/(foo)_(bar)/\2 \1/g'` | vsed | 76 ms | 297 M | 131 M | 32 M | 1 MB | the same |
|  | sed | 607 ms | 903 M | 527 M | 81 M | 2 MB | 20,027,950 bytes |
| `-E 's/\b[a-z]/\U&/g'` | vsed | 1,242 ms | 2,877 M | 1,554 M | 75 M | 2 MB | the same |
|  | sed | 10,621 ms | 30,004 M | 14,261 M | 534 M | 2 MB | 20,027,950 bytes |
| `'s/ .*//'` | vsed | 608 ms | 1,103 M | 692 M | 49 M | 1 MB | the same |
|  | sed | 1,659 ms | 4,920 M | 2,173 M | 125 M | 2 MB | 2,354,693 bytes |
| `'s/e/E/g'` | vsed | 384 ms | 943 M | 542 M | 45 M | 1 MB | the same |
|  | sed | 1,255 ms | 2,578 M | 1,478 M | 114 M | 2 MB | 20,027,950 bytes |
| `-n '/error/p'` | vsed | 73 ms | 107 M | 61 M | 28 M | 1 MB | the same |
|  | sed | 393 ms | 539 M | 359 M | 60 M | 2 MB | 3,318,748 bytes |
| `-n '/error/Ip'` | vsed | 227 ms | 499 M | 233 M | 36 M | 1 MB | the same |
|  | sed | 432 ms | 1,549 M | 820 M | 79 M | 2 MB | 6,072,281 bytes |
| `'/error/d'` | vsed | 77 ms | 108 M | 62 M | 26 M | 1 MB | the same |
|  | sed | 401 ms | 656 M | 423 M | 72 M | 2 MB | 16,709,202 bytes |
| `-n '$='` | vsed | 20 ms | 14 M | 5 M | 24 M | 1 MB | the same |
|  | sed | 65 ms | 211 M | 122 M | 48 M | 2 MB | 7 bytes |
| `'p'` | vsed | 131 ms | 449 M | 257 M | 35 M | 1 MB | the same |
|  | sed | 143 ms | 495 M | 262 M | 69 M | 2 MB | 40,055,900 bytes |
| `'y/abc/xyz/'` | vsed | 2,085 ms | 3,953 M | 2,002 M | 100 M | 1 MB | the same |
|  | sed | 2,279 ms | 6,069 M | 2,735 M | 161 M | 2 MB | 20,027,950 bytes |
| `'N;s/\n/ /'` | vsed | 601 ms | 644 M | 470 M | 46 M | 1 MB | the same |
|  | sed | 855 ms | 770 M | 462 M | 78 M | 2 MB | 20,027,950 bytes |
| `'G'` | vsed | 406 ms | 422 M | 257 M | 39 M | 1 MB | the same |
|  | sed | 703 ms | 401 M | 222 M | 68 M | 2 MB | 20,527,950 bytes |
| `'100,200000d;/foo/,/warn/s/the/THE/'` | vsed | 587 ms | 812 M | 580 M | 48 M | 1 MB | the same |
|  | sed | 578 ms | 657 M | 422 M | 73 M | 2 MB | 12,025,833 bytes |
