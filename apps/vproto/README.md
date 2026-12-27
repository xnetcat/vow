# vproto

`vproto [OPTION].. FILE.proto..` reads Protocol Buffers files and prints Vow for them: a type for each message and enum, and procs that write and read
its bytes. It is what `protoc` does for other languages, and needs no `protoc`.

`shop.proto`:

```proto
syntax = "proto3";
package shop;

enum State { OPEN = 0; PAID = 1; }

message Order {
  string buyer = 1;
  State state = 2;
  repeated Line lines = 3;
  optional string note = 4;
  message Line { string what = 1; int32 count = 2; }
}
```

`vproto shop.proto -o shop.vow` writes, among others:

```text
type shop.State { OPEN, PAID, other(number: i64) } derive (eq, show)

type shop.Order : Own {
  message(
    buyer: Str,
    state: shop.State,
    lines: vec.Vec(shop.Order.Line),
    note: option.Owned(Str),
  ),
} derive (free)
```

A program that writes an order and reads it again:

```vow
import "shop.vow";
import "std/json.vow";
import "std/option.vow";
import "std/vec.vow";

proc main() -> i64 {
  let ink = shop.Order.Line.message("ink", 3);
  let lines = vec.push(vec.new(shop.Order.Line), ink);
  let x = shop.Order.message("Ada", shop.State.PAID, lines, option.Owned.none());
  let bytes = shop.Order.write(x);
  shop.Order.free(x);
  let r = shop.Order.read(bytes);
  Str.drop(bytes);
  match r {
    ok(y) => {
      let paid = shop.State.show(y.state);
      let line = $"{y.buyer}, {paid}, {vec.len(y.lines)} line";
      std.print_line(line);
      Str.drop(paid);
      shop.Order.free(y);
      0
    },
    error(why) => {
      std.print_line(why);
      1
    },
  }
}
```

```text
Ada, PAID, 1 line
```

| For a message `shop.Order` there is | |
|---|---|
| `shop.Order.message(..)`, `shop.Order.empty()` | one with all its fields, one without any |
| `shop.Order.write(x)`, `shop.Order.push(out, x)` | its bytes, alone or behind a text |
| `shop.Order.read(s)` | `ok(x)`, or `error(why)`, which says where: `.lines.what: this is not UTF-8` |
| `shop.Order.free(x)` | |

| In the `.proto` file | In Vow |
|---|---|
| numbers of all widths | `i64`; a `uint64` or `fixed64` from 2^63 on is negative |
| `float`, `double`, `bool` | `f64`, `f64`, `Bool` |
| `string`, `bytes` | `Str`; a `string` has to be UTF-8 when it is read |
| `enum E` | a type with the names of its values and `other(number)` for a number without a name; `E.number(x)`, `E.of(n)` |
| `optional`, a field of proto2 | `option.Option(T)`, and `option.Owned(T)` for what has to be freed |
| a message | `option.Owned(M)` |
| `repeated`, `map<K, V>` | `vec.Vec(T)`; the vector of a map has messages with `key` and `value` |
| `oneof kind {..}` | a type `M.kind` with a case for each field, and `none` |

Options:

- `-I DIR` looks for imported files there, too. The files of Google (`google/protobuf/timestamp.proto` and the like) are inside of `vproto`.
- `-o FILE` writes to a file, in one step. What a link leads to is changed, and the link stays. If its directory takes no new file, the file is written over, with the new content on the disk beside the link until that is done;
  if that fails half way, the message says where the new content is. `vow fmt FILE` breaks its long lines.
- `--name NAME` puts NAME in the place of the package of the first file.
- `--derive clone,eq,show` gives the types more functions than `free`. The words are `clone`, `eq`, `cmp`, `hash`, `show`, `json` and `gen`.

Bytes are read as `protoc` reads them: fields in any order, lists packed or not, a message that comes in two parts, 100 messages inside of each other at most.

What is different or missing:

- Fields that the file does not have are left out when a message is read. `protoc` keeps them, and writes them again.
- A message that has itself in it is written as one would expect (`option.Owned(M)`, `vec.Vec(M)`). In a circle of several messages, one of them has the bytes of the other in a `Str`, and so
  has a `oneof` with its own message in it; a remark beside the type says which, and `M.read` reads them. Only then it is known whether all `required` fields are in them.
- A map is a vector: its entries stay in the order of the bytes, and two with the same key both stay.
- A name gets a `_` at its end if Vow or the written code has a meaning for it at that place, or if it ends with `_` already: a field `match` is `match_`, a field `Str` is `Str_`, and `type_` is
  `type__`. The names that `vproto` makes up end with one `_`, as `M.part1_` does.
- A NaN is read as a NaN, but its sign and its other bits are lost: a `float` with the bits `ffc00000` is written as `7fc00000`. `protoc` keeps them.
- A `required` enum of proto2 counts as there when its number has no name, and is `other(99)`. `protoc` reports the field as missing.
- An entry of a `map` without a value is refused if the value is a message with `required` fields. `protoc --decode` takes it, and `protoc --encode` reports the fields as missing.
- There is no code for a `service`, and the `default` of a field in proto2 is not used: a field that is missing is `none`.
- Groups and extensions are refused. So are editions.

What is accepted gives code that `vow check` accepts, and `vow build` a program that reads, writes and frees all its messages. What is more than this is refused with a message, and
nothing is written:

| | at most | with `--derive` |
|---|--:|--:|
| fields of a message, fields of a `oneof` | 1,000 | 100 |
| values of an enum | 10,000 | 100, but with `eq` and `show` alone 10,000 |
| messages that have each other in them, one in the next | 1,000 | 1,000 |
| slots of 8 bytes for the value of a message | see below | 400 |

### Large messages

Vow stores a value whole, with the messages in it, in at most 1,000 slots of 8 bytes. A number, a `Str` and a vector take one, an enum two, and an option one more than what is in it.

- A message with more than 400 slots has its fields in parts, by their numbers. `x.part1.at.it.name` is the field `name` of the first part, and a remark beside the type says with
  which number each part begins. `M.message(protobuf.away(M.part1_.message(..)), ..)` makes one. There can be 200 parts. The procs `read`, `write`, `empty` and `free` are the same as for others.
  A `oneof` whose numbers lie between those of other parts is written with the part that has its lowest number.
- If all fields of a `oneof` take more than 1,000 slots together, its messages are behind pointers, too: `some_case(m) => m.at.it.name`.

## Speed

Measured on 26 December 2026. `python3 apps/bench.py vproto` prints these tables: medians of five runs on a virtual machine with eight processors and other work on it. It is protoc 3.21.12; its C++ is built with `g++ -O2`.

### Writing the code

| | | time | instructions | cycles | kernel | memory | output |
|---|---|--:|--:|--:|--:|--:|---|
| 500 messages with 12 fields each | vproto | 65 ms | 230 M | 101 M | 63 M | 7 MB | the same |
|  | protoc --cpp_out | 1,722 ms | 8,592 M | 4,973 M | 637 M | 128 MB | 0 bytes |

### The code

| | | time | instructions | cycles | kernel | memory | output |
|---|---|--:|--:|--:|--:|--:|---|
| 50 MB: 320,000 orders are read and counted | vproto | 582 ms | 2,995 M | 1,434 M | 559 M | 255 MB | the same |
|  | protoc, C++ | 688 ms | 3,418 M | 1,456 M | 927 M | 316 MB | 7 bytes |
| they are read and written again | vproto | 845 ms | 4,393 M | 2,140 M | 595 M | 256 MB | the same |
|  | protoc, C++ | 975 ms | 4,128 M | 2,119 M | 1,057 M | 316 MB | 50,000,064 bytes |

For the 500 messages `vproto` writes 4.7 MB of Vow and `protoc` 29 MB of C++, which has more in it, such as reflection.

The code reads with 0.88 times the instructions of the C++, and reads and writes with 1.06 times.
