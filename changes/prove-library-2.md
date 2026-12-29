### The standard library

- `std/laws/deque.vow` proves that a queue keeps the order of its values, for programs that prove something about their own: `deque.items(d)` is the
  sequence, and there is a law for each function that changes or reads it.
- `std/laws/map.vow` and `std/laws/intmap.vow` say what `change` does: `look_change`, `get_change`, `change_put`, and `.._other` for the other keys.
- `std/laws/ordmap.vow` proves that `ordmap` keeps its keys in order, that `get` finds what `set`, `update` and `insert` put in, and what `len`, `first` and `last`
  give. `std/laws/ordcut.vow` has the laws for `remove`, `pop_first` and `pop_last`.
- `std/laws/encoding.vow` proves that the characters of a text in UTF-8 come back, `std/laws/protobuf.vow` that a varint does. `std/laws/text.vow` has
  what both need: what a text holds after something was appended.
- `std/laws/bigmul.vow` proves products of `bigint` of up to 200 by 1000 digits of 28 bits, and `std/laws/bigdiv.vow` division by a number below 2^28 in size.
