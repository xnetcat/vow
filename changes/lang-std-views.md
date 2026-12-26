### The library

- `net.parse_v4` reads an address in one pass, with 62 % fewer instructions. `net.parse_v6` and the size of an HTTP chunk look at parts of the text where
  they made copies, with 40 % and 45 % fewer. `net.part_v4` and `text.part_hex` read an address and a hexadecimal number from a `text.Part`.

### The compiler and the tools

- In an editor a measure with braces, as in `decreases if n < 0 { 0 } else { n }`, belongs to the signature of its function. It was cut at the first `{`,
  and in a `rec` group no fields were offered for the result of such a function that comes later.
