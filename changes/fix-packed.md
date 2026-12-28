### Repaired

- `lz4.unpack_block` with a limit above 2^36 refused every block of more than about 1,000 bytes as too long. `brotli.decompress` with a limit near the largest `i64` ended the program. Both take every
  number now, so that 9223372036854775807 means no limit.
- An LZ4 frame may have an empty block that is not packed. It was refused.
- `zstd.decompress` refuses a Huffman weight above 11. The weights 64 and more were read as if 64 or 128 had been taken away.
- `png.read` looks only at the bits of the transparent colour that the depth of the picture uses, as the format asks. In grey pictures of 1, 2 and 4 bits the others made it see no transparent pixel.
- `jpeg.read` gives the picture that libjpeg gives in three rare cases where it gave another one or none: a file that is not progressive and ends a block with a symbol of progressive files, a JFIF
  file whose components are named `R`, `G` and `B` or that Adobe's mark calls RGB, and a file with one component and factors above 1. It passes over a restart behind the last block, the marker `TEM`,
  the height given a second time, and tables for arithmetic coding in a file without it.
- `jpeg.read` refuses more damaged files: with restarts out of order, with data left behind the last block or before a restart (more than seven bytes, not counting zeros at the end), with a code word of ones only, and with a new number in
  a later scan that has no place.
- A file of `std/kv.vow` whose head has a number near 2^63, which no store comes to, is no store. A program that opened one ended when it was copied.
