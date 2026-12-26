### The library

- `net.parse_v4` reads an address in one pass, with 61 % fewer instructions. `net.parse_v6` and the size of an HTTP chunk look at parts of the text where
  they made copies, with 40 % and 45 % fewer. `net.part_v4` and `text.part_hex` read an address and a hexadecimal number from a `text.Part`.

### Repaired

- `net.parse_v4` took `-0` for a number: `1.2.3.-0` was an address, and so was `::ffff:1.2.3.-0`.
