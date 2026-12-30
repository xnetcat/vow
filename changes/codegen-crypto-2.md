### The standard library

- `checksum.crc32`, `crc32c` and `crc64` multiply without carries on processors that can. CRC-32 takes 0.48 cycles for each byte of 64 bytes (13.8 before) and 0.26 of 1 KB (1.4 before),
  CRC-64 0.25 of 1 MB (1.7 before). `gzip.decompress` takes 26 % fewer cycles for 256 KB of text.
- `sha1.of` takes 1.9 cycles for each byte (8.5 before) on processors with instructions for SHA-1, and SHA-512 and SHA-384 5.0 (9.2 before) on x86-64 with AVX2. On ARM64 they use the instructions of ARMv8 and ARMv8.2.
- `blake3.hash` takes 7.3 cycles for each byte of 1 KB (17 before) and 8.7 of 64 bytes (20 before).
- Base64 is written in 0.36 cycles for each byte (0.76 before) and read in 0.53 (0.87 before) with AVX2. ARM64 and WebAssembly use `shuffle` for it, too.
- A component (`vow build --target component`) may use SHA-256, HMAC and Ed25519. It was refused, as if the question what the processor has were one for the host.
- A program with only `sha2` is 9 KB larger on x86-64, one with `encoding` 2 KB. One with `blake3` is 9 KB smaller.
- New names: `blake3.Rows`, `blake3.columns`, `blake3.four_at`, `blake3.one`, `blake3.placed`, `blake3.rounds_of_one`, `blake3.turned`, `checksum.plain`, `checksum.plain64`,
  `checksum.run`, `checksum.shorter`, `checksum.words`, `encoding.base64_32`, `encoding.base64_plain`, `encoding.base64_shuffled`, `encoding.looked_up`, `encoding.numbers`,
  `encoding.table`, `encoding.unbase64_24`, `encoding.unbase64_plain`, `encoding.unbase64_shuffled`, `sha1.blocks`, `sha1.plain`, `sha2.block256`, `sha2.block512`, `sha2.blocks`,
  `sha2.pack256`, `sha2.pack512`, `sha2.plain`, `sha2.text256`, `sha2.text512`, `sha2.unpack256`, `sha2.unpack512` and `sha2.wipe`. `hard.digest_once`, `hard.digest_text_once` and
  `hard.sha256` are gone: `sha2.text256` does the same.
