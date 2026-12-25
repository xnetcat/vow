Write `rle.vow` with two procs, for run-length encoding of text:

- `proc encode(ref s: Str) -> Str` writes each run of the same byte as a digit from 1 to 9 and the byte: "aaab" becomes "3a1b". A run of more
  than nine is written in several parts, first the full ones: twelve times "x" is "9x3x".
- `proc decode(ref s: Str) -> Str` is the way back. For a text that is not made of such pairs (an odd number of bytes, or something other than
  a digit from 1 to 9 in front) it gives "".

The file has no `main`; other files import it.
