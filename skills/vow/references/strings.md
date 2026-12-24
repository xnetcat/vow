# Strings

A literal `"..."` (`\n \t \r \0 \\ \" \xHH \u{e9}`) is a new owned `Str`; where the parameter is `ref` it costs nothing.
A new one from values: `$"{a}, {n}"`, one buffer however many parts. In a loop build by consuming: `let s = Str.concat(s, t)`,
`std.push_i64(s, n)`, `Str.push(s, byte)`, `text.push_byte(s, b)`; there is no `+` for strings. `print_line(x)` prints any value that a
text can have and only looks at it, `print(x)` the same without a line feed; `std.print_line(s)` prints and **frees** `s`.

```vow
import "std/text.vow";

proc main() -> i64 {
  let line = "name = ada, 36";
  let some(eq) = text.find_byte(line, '=', 0) else { none => { Str.drop(line); 1 } };
  let tail = text.slice(line, eq + 1, Str.len(line));    // indexes are clamped
  let rest = text.trim(tail);
  Str.drop(tail);
  print_line($"value: {rest}");
  let parts = text.split(rest, ", ");                    // a text.List
  let v = text.to_vec(parts);
  print_line(vec.len(v));
  let joined = loop (i: i64 = 0, out: Str = "") -> Str where 0 <= i {
    if i < vec.len(v) {
      let out = Str.concat(out, v[i]);
      continue(i + 1, text.push_byte(out, '|'))
    } else { break(out) }
  };
  std.print_line(joined);
  vec.free_all(v, Str.drop);
  Str.drop(rest);
  Str.drop(line);
  0
}
// prints: value: ada, 36
// prints: 2
// prints: ada|36|
```

A byte is `s[i]` (0..255) for `0 <= i < Str.len(s)`; `'x'` literals compare with it.
