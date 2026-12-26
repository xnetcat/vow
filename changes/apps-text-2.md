### Tools

- **`vproto`** writes Vow for the messages and enums of `.proto` files: a type for each, and procs that write and read its bytes.
- **`vps`** shows the processes of a Linux machine as `ps` does, with the options of all three kinds.

### Fixed

- `derive` took a field for a part of a type whose name begins like it: `type Order : Own { order(shop: i64, line: shop.Line) } derive (clone)` did not check. `gen` did the same with a type `Order.kind` in `Order`.
- A type with more than about 1,000 constructors can be stored: in a vector, an array or a recursive type it was `E3012`.
- `vdiff --apply` never takes the place of a file that came into being while it ran.
