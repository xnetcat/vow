### The library

- `gzip` packs and unpacks data that comes in pieces: `gzip.packing(format, level)` and `gzip.unpacking(format)` are streams with the
  functions `feed`, `end`, `next` and `free`; `std/stream.vow` runs any such stream between two open files. `gzip.checked` gives a file
  with the proof that it unpacks to the text. The module was written anew as `std/inflate.vow` and `std/deflate.vow`.
- `std/checksum.vow`: CRC-32, CRC-32C, CRC-64, Adler-32, xxHash with 32 and 64 bits. `std/blake3.vow`: BLAKE3 with keys, derived keys and
  hashes of any length.
- `std/lz4.vow` and `std/snappy.vow`: bare blocks, frames, and streams of frames.
- `std/zstd.vow`: reads every zstd frame that needs no dictionary, packs at two levels, and has streams for both.
- `std/brotli.vow` unpacks brotli, which web servers send, at once or as a stream. Its words come from the brotli library, under the MIT licence:
  `std/LICENSE-brotli`, which is in the release archives and has to go with programs that import the module.
- `std/xz.vow` unpacks xz files, also a piece at a time, and makes all checks but SHA-256, which it refuses.
- `std/tar.vow` and `std/zip.vow` read and write archives a piece at a time, also with more than 4 GB. `std/archive.vow` has the names: a path that leads out
  of the directory cannot be written, because its type asks for the proof that it does not. `examples/tools/varc` packs and unpacks directories.
  A file that is unpacked, or a new archive, replaces an old one only when it is complete. Whether the bytes of a file are right is known by then for zip only.
- `std/image.vow`: pictures in memory, to crop, turn, resize with four filters and blend, and colours in other spaces. `std/png.vow` reads all kinds of PNG
  files, up to a number of pixels that the caller gives, and writes the smallest kind that keeps the picture.
- `std/jpeg.vow` reads baseline and progressive JPEG files and writes baseline ones, with codes made for each picture.
- `std/gif.vow` reads GIF files, single pictures and animations, one picture after the other on one canvas.

### Repaired

- The last arm `gzip => gzip.number(x)` of a match names a constructor when `gzip.number` is a function: the language server took `gzip` for a
  name of the whole value, so renaming it changed the program. In the compiler, a function `gzip.f` that calls itself in such an arm was refused with E1102,
  and with E2053 in `gzip with { .. }` for a variable `gzip`.
- `vow fetch` can write a `vow.lock` again that has a package with a name that the library took later, such as `snappy`. It refused to read it.
