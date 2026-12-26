"""vproto against protoc: how long a file takes, and how fast the code is that they write, that of protoc in C++."""
import os
import random
import shutil
import subprocess
import sys

SHOP = """syntax = "proto3";
package shop;
enum State { OPEN = 0; PAID = 1; SENT = 2; }
message Line { string what = 1; int32 count = 2; double price = 3; repeated int32 sizes = 4; }
message Order { int64 id = 1; string buyer = 2; State state = 3; repeated Line lines = 4; optional string note = 5; fixed64 time = 6; }
message Book { repeated Order orders = 1; }
"""

VOW = """import "shop.vow";
import "std/env.vow";
import "std/fs.vow";
import "std/json.vow";
import "std/text.vow";
import "std/vec.vow";
proc main() -> i64 {
  let ok(list) = env.args() else { error(_) => 2 };
  let args = text.to_vec(list);
  if vec.len(args) < 2 {
    vec.free_all(args, Str.drop);
    2
  } else {
    let read = fs.read(args[0]);
    let back = args[1] == "write";
    vec.free_all(args, Str.drop);
    let ok(s) = read else { error(_) => 2 };
    let x = shop.Book.read(s);
    Str.drop(s);
    let ok(x) = x else {
      error(why) => {
        Str.drop(why);
        1
      },
    };
    if back {
      let out = shop.Book.write(x);
      io.print_str(out);
      Str.drop(out);
    } else {
      io.print_i64(vec.len(x.orders));
    }
    shop.Book.free(x);
    0
  }
}
"""

CXX = """#include "shop.pb.h"
#include <cstdio>
#include <cstring>
#include <fstream>
#include <iterator>
int main(int, char** args) {
  std::ifstream file(args[1], std::ios::binary | std::ios::ate);
  std::string s(file.tellg(), 0);
  file.seekg(0);
  file.read(&s[0], s.size());
  shop::Book x;
  if (!x.ParseFromString(s)) return 1;
  std::string().swap(s);
  if (!strcmp(args[2], "write")) {
    std::string out = x.SerializeAsString();
    fwrite(out.data(), 1, out.size(), stdout);
  } else {
    printf("%d\\n", x.orders_size());
  }
}
"""


def varint(n):
    n &= (1 << 64) - 1
    out = b""
    while n > 127:
        out += bytes([n & 127 | 128])
        n >>= 7
    return out + bytes([n])


def field(number, value):
    if isinstance(value, bytes):
        return varint(number * 8 + 2) + varint(len(value)) + value
    return varint(number * 8) + varint(value) if value else b""


def book(size):
    def make(path):
        r, wrote = random.Random(1), 0
        words = ["paper", "ink", "żółty ołówek", "a rather long name of a thing that is sold", "x"]
        with open(path, "wb") as f:
            while wrote < size:
                order = field(1, r.randrange(1 << 40)) + field(2, r.choice(words).encode()) + field(3, r.randrange(3))
                for _ in range(r.randrange(1, 6)):
                    sizes = b"".join(varint(r.randrange(1 << r.randrange(1, 20))) for _ in range(r.randrange(1, 9)))
                    price = b"\x19" + r.randbytes(6) + b"\xf0\x3f"
                    order += field(4, field(1, r.choice(words).encode()) + field(2, r.randrange(1, 1000)) + price + field(4, sizes))
                if r.random() < 0.3:
                    order += field(5, b"")
                order += b"\x31" + r.randbytes(7) + b"\x01"
                wrote += f.write(field(1, order))

    return make


def large(count):
    """Messages with twelve fields each; most have another one in them."""
    kinds = ["string", "int32", "repeated int64", "bytes", "double", "map<string, int32>", "bool", "optional string", "repeated string", "sint64", "E"]

    def make(path):
        with open(path, "w") as f:
            f.write('syntax = "proto3";\npackage large;\nenum E { A = 0; B = 1; }\n')
            for i in range(count):
                fields = "".join(f"  {kind} field_{k} = {k + 1};\n" for k, kind in enumerate(kinds))
                last = f"  M{i // 50} last = 12;\n" if i >= 50 else ""
                f.write(f"message M{i} {{\n{fields}{last}}}\n")

    return make


def tables(b):
    source = b.data("large.proto", large(max(1, b.size * 5)))
    out = os.path.join(b.work, "written")
    os.makedirs(out, exist_ok=True)
    rows = [("500 messages with 12 fields each", {
        "vproto": [b.tool("vproto"), source, "-o", os.path.join(out, "large.vow")],
        "protoc --cpp_out": ["protoc", "-I", b.work, "--cpp_out", out, source],
    })]
    yield "Writing the code", rows

    def write(name, text):
        with open(os.path.join(out, name), "w") as f:
            f.write(text)

    write("shop.proto", SHOP)
    write("main.vow", VOW)
    write("main.cc", CXX)
    run = lambda *c: subprocess.run(c, check=True, cwd=out, stdout=subprocess.DEVNULL)
    run(b.tool("vproto"), "shop.proto", "-o", "shop.vow")
    run(b.vow, "build", "main.vow", "-o", "ours")
    if shutil.which("protoc") and shutil.which("g++"):
        run("protoc", "--cpp_out=.", "shop.proto")
        run("g++", "-O2", "main.cc", "shop.pb.cc", "-lprotobuf", "-o", "theirs")
    else:
        print("no protoc or no g++: only our code is measured", file=sys.stderr)
    data = b.data("book", book(b.bytes(50_000_000)))
    yield "The code", [
        (what, {"vproto": [os.path.join(out, "ours"), data, word], "protoc, C++": [os.path.join(out, "theirs"), data, word]})
        for what, word in [("50 MB: 320,000 orders are read and counted", "read"), ("they are read and written again", "write")]
    ]
