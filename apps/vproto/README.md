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
| `shop.Order.read(s)` | `ok(x)`, or `error(why)`, which says where: `.lines[2].what: this is not UTF-8` |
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
- `-o FILE` writes to a file, in one step. `vow fmt FILE` breaks its long lines.
- `--name NAME` puts NAME in the place of the package of the first file.
- `--derive clone,eq,show` gives the types more functions than `free`.

Bytes are read as `protoc` reads them: fields in any order, lists packed or not, a message that comes in two parts, 100 messages inside of each other at most.

What is different or missing:

- Fields that the file does not have are left out when a message is read. `protoc` keeps them, and writes them again.
- A message that has itself in it is written as one would expect (`option.Owned(M)`, `vec.Vec(M)`). In a circle of several messages, one of them has the bytes of the other in a `Str`; a
  remark beside the type says which, and `M.read` reads them.
- A map is a vector: its entries stay in the order of the bytes, and two with the same key both stay.
- Names that Vow has a meaning for get a `_`: a field `match` is `match_`, and a field `Str` is `Str_`.
- There is no code for a `service`, and the `default` of a field in proto2 is not used: a field that is missing is `none`.
- Groups and extensions are refused. So are editions.

## Speed

`python3 apps/bench.py vproto` prints these tables: medians of five runs on a virtual machine with eight processors and much other work on it, so the
instructions say more than the times. It is protoc 3.21.12; its C++ is built with `g++ -O2`.

### Writing the code

| | | time | instructions | cycles | kernel | memory | output |
|---|---|--:|--:|--:|--:|--:|---|
| 500 messages with 12 fields each | vproto | 123 ms | 178 M | 81 M | 58 M | 8 MB | the same |
|  | protoc --cpp_out | 4,620 ms | 8,591 M | 5,267 M | 669 M | 128 MB | 0 bytes |

### The code

| | | time | instructions | cycles | kernel | memory | output |
|---|---|--:|--:|--:|--:|--:|---|
| 50 MB: 320,000 orders are read and counted | vproto | 4,975 ms | 2,993 M | 1,355 M | 2,029 M | 254 MB | the same |
|  | protoc, C++ | 3,747 ms | 3,418 M | 1,466 M | 943 M | 316 MB | 7 bytes |
| they are read and written again | vproto | 9,104 ms | 4,390 M | 2,364 M | 3,777 M | 254 MB | the same |
|  | protoc, C++ | 2,576 ms | 4,128 M | 1,969 M | 1,004 M | 316 MB | 50,000,064 bytes |

For the 500 messages `vproto` writes 4.5 MB of Vow and `protoc` 29 MB of C++, which has more in it, such as reflection. `protoc
--descriptor_set_out`, which only reads the file, takes 83 ms.

The code reads with 0.88 times the instructions of the C++, and reads and writes with 1.06 times. It takes longer on this machine because of the
kernel: a program in Vow asks for pages of 2 MB, and with memory in small pieces the kernel moves pages until it has some.
