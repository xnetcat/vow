### Tools

- **`vproto`** writes Vow for the messages and enums of `.proto` files: a type for each, and procs that write and read its bytes.
- **`vps`** shows the processes of a Linux machine as `ps` does, with the options of all three kinds.

### Fixed

- `derive` took a field for a part of a type whose name begins like it: `type Order : Own { order(shop: i64, line: shop.Line) } derive (clone)` did not check. `gen` did the same with a type `Order.kind` in `Order`.
- A type with more than about 1,000 constructors can be stored: in a vector, an array or a recursive type it was `E3012`.
- `vdiff --apply` makes a new file only where there is none when it gets to it. A file that came into being since the patch was read stays as it is, the message says where the new content is,
  and the status is 2. `vdiff` first makes an empty file under the name and then puts the content in its place: what another program puts there between these two steps is replaced. If the
  second step fails, `vdiff` removes the empty file, if that is still the one that it made; another one stays, and a message says so.
