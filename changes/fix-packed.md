### Repaired

- `lz4.unpack_block` with a limit above 2^36 refused every block of more than about 1,000 bytes as too long. `brotli.decompress` with a limit near the largest `i64` ended the program. Both take every
  number now, so that 9223372036854775807 means no limit.
- An LZ4 frame may have an empty block that is not packed. It was refused.
- `zstd.decompress` refuses a Huffman weight above 11. The weights 64 and more were read as if 64 or 128 had been taken away.
- `png.read` looks only at the bits of the transparent colour that the depth of the picture uses, as the format asks. In grey pictures of 1, 2 and 4 bits the others made it see no transparent pixel.
