# Strings

A literal `"..."` (`\n \t \r \0 \\ \" \xHH \u{e9}`) is a new owned `Str`; where the parameter is `ref` it costs nothing.
Build by consuming: `let s = Str.concat(s, t)`, `std.push_i64(s, n)`, `std.push_newline(s)`, `Str.push(s, byte)`,
`text.push_byte(s, b)`. There is no interpolation and no `+` for strings. `std.print_line(s)` prints and **frees**
`s`; `io.print_str(ref s)` prints without a newline; `io.print_i64(n)` prints a number and a newline.

```vow
import "std/text.vow";

proc main() -> i64 {
  let line = "name = ada, 36";
  let some(eq) = text.find_byte(line, '=', 0) else { none => { Str.drop(line); 1 } };
  let tail = text.slice(line, eq + 1, Str.len(line));    // indexes are clamped
  let rest = text.trim(tail);
  Str.drop(tail);
  std.print_line(Str.concat("value: ", rest));
  let parts = text.split(rest, ", ");                    // a text.List
  let v = text.to_vec(parts);
  io.print_i64(vec.len(Str, v));
  let joined = loop (i: i64 = 0, out: Str = "", ghost lo: Eq(Bool, 0 <= i, true)) -> Str {
    if i < vec.len(Str, v) {
      let out = Str.concat(out, vec.at(Str, v, i));
      continue(i + 1, text.push_byte(out, '|'))
    } else { break(out) }
  };
  std.print_line(joined);
  vec.free_all(Str, v, fn(s: Str) => Str.drop(s));
  Str.drop(rest);
  Str.drop(line);
  0
}
// prints: value: ada, 36
// prints: 2
// prints: ada|36|
```

A byte is `Str.byte(s, i)` (0..255) for `0 <= i < Str.len(s)`; `'x'` literals compare with it.
