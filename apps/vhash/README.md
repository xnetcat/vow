# vhash

`vhash [OPTION]... [FILE]...` prints a checksum for each file, and `vhash -c LIST` says whether files still have the ones in a list. The algorithm is
BLAKE3, or with `-a` SHA-256, SHA-384 or SHA-512. Several files are read at the same time, on all processors, and printed in their order.

```console
$ vhash *.vow > SUMS
$ vhash -c SUMS
main.vow: OK
print.vow: FAILED
vhash: WARNING: 1 computed checksum did NOT match
$ vhash -a sha256 --tag main.vow
SHA256 (main.vow) = 5891b5b522d5df086d0ff0b110fbd9d21bb4fc7163af34d08286a2e846f6be03
```

The lines are those of `b3sum`, `sha256sum` and `cksum -a`, so each reads the lists of the others; a name with a backslash or a line end is written with
escapes. `-c` also reads `SUM NAME` with one blank, as from BSD, and
`SHA256(NAME)= SUM`, as from OpenSSL. For checking there are `--ignore-missing`, `--quiet`, `--status`, `--strict` and `-w`. The output and the status are those of `cksum` of GNU
coreutils 9.4.

What is different:

- Without `-a`, the algorithm is BLAKE3, and lines have no tag unless `--tag` is given. `cksum -a` writes the tag unless `--untagged` is given.
- `-c` without `-a` takes the algorithm from the tag of a line, or from the length of the sum: 64 digits are BLAKE3, 96 SHA-384, 128 SHA-512. A list of
  `sha256sum` needs `-a sha256`.
- `-z` works with `-c`, too. `-l N` gives N bytes of BLAKE3, as `b3sum -l` does.
- MD5, SHA-1, SHA-224, BLAKE2, SM3 and CRC are missing, and so are `--raw`, `--base64`, and keys of BLAKE3.
- One file is hashed on one processor.

## Speed

Measured on 26 December 2026. `python3 apps/bench.py --runs 3 --size 25 vhash` prints these tables: medians of three runs on a virtual machine with much other work on it, so the
instructions say more than the times. SHA-2 is slower than in cksum, which uses the instructions of the processor for it.

### One file of 100 MB

| | | time | instructions | cycles | kernel | memory | output |
|---|---|--:|--:|--:|--:|--:|---|
| BLAKE3 | vhash | 501 ms | 612 M | 313 M | 91 M | 0 MB | the same size, in another order |
|  | cksum, SHA-256 | 261 ms | 267 M | 210 M | 99 M | 4 MB | 153 bytes |
| SHA256 | vhash | 2,150 ms | 6,981 M | 2,233 M | 159 M | 0 MB | the same |
|  | cksum | 129 ms | 267 M | 209 M | 94 M | 4 MB | 153 bytes |
| SHA512 | vhash | 1,048 ms | 3,859 M | 1,449 M | 125 M | 0 MB | the same |
|  | cksum | 436 ms | 1,880 M | 600 M | 114 M | 4 MB | 217 bytes |

### 1,000 files of 100 kB

| | | time | instructions | cycles | kernel | memory | output |
|---|---|--:|--:|--:|--:|--:|---|
| BLAKE3 | vhash | 563 ms | 711 M | 402 M | 189 M | 2 MB | the same size, in another order |
|  | cksum, SHA-256 | 180 ms | 294 M | 228 M | 147 M | 4 MB | 162,890 bytes |
| SHA256 | vhash | 2,539 ms | 6,992 M | 2,297 M | 380 M | 2 MB | the same |
|  | cksum | 432 ms | 294 M | 234 M | 165 M | 4 MB | 162,890 bytes |
| SHA512 | vhash | 1,526 ms | 3,871 M | 1,515 M | 299 M | 2 MB | the same |
|  | cksum | 369 ms | 1,932 M | 606 M | 165 M | 4 MB | 226,890 bytes |
