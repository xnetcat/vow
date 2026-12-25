### Speed

- **`encoding`**: base64 and hexadecimal digits are written and read 32 bytes at a time, in 0.3 to 0.5 of the cycles,
  and UTF-8 beyond ASCII is checked in a tenth. Without AVX2 base64 takes 0.6 of the cycles, and with `--no-simd` as many as before.
- **`regex`** reads the text once and looks for the first bytes of a match with vectors. The programs in `bench/apps/regex` take 0.4 of the
  cycles, two thirds of what Rust's crate takes. Compiling an expression takes 0.2 to 0.6 of the
  instructions.
- **`--no-simd`** works on eight bytes at once where a loop over vectors of bytes allows it.
- **Numbers**: `std.push_i64` and `$"{n}"` write into the text they append to, and `json.parse` reads numbers in place: a list of whole numbers
  takes 0.6 of the cycles to read and to write.
- **`csv`** looks for the ends of fields 16 bytes at a time.
