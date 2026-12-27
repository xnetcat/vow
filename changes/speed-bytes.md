### The library

- **`gzip`, `zlib`, zip files and PNG pack smaller and mostly faster at the levels `usual` and `best`.** Text of words takes 6.5% fewer bytes than before and
  about half the time, JSON 12% fewer bytes, but a fifth more time. The packer plans the cheapest way through each 4 KB instead of taking the first long match. `Level.fast`
  is as it was.
- What packs worse at `usual` and `best`: texts under 10 KB take 1.3 to 2 times as long as before, and pictures of flat areas and zeros twice as long. Of
  short artificial texts 1.7% come out more than 0.5% larger, by 86 bytes at most. Data that begins again after a while can take 121 bytes more than `best`
  took: 2,653 instead of 2,532 for 300,000 bytes with a period of 4000.
- Unpacking them takes about 7% fewer instructions.
- `encoding.unhex` takes less than half the time it took, `encoding.unbase64` a quarter less, and `encoding.base64` a sixth less. What they refuse, and the
  place they name, is as before. With `--no-simd` the three take two to four times as many instructions as before.
- `sha1.of` takes about 60% and SHA-384 and SHA-512 (`sha2.of`) about 75% of the time they took.
- `checksum.crc64` is seven times as fast from 1024 bytes on, so unpacking an `.xz` file takes a tenth fewer instructions.
