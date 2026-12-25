# Strings

`$"{a}, {n}"` makes a new `Str`. `print_line(x)` prints a value and only looks at it; `std.print_line(s)` prints and **frees** `s`. In a loop build by giving and taking:
`Str.concat(s, t)`, `std.push_i64(s, n)`, `text.push_byte(s, b)`.

```vow
import "std/text.vow";

proc main() -> i64 {
  let line = "name = ada, 36";
  let some(eq) = text.find_byte(line, '=', 0) else { none => { Str.drop(line); 1 } };
  let tail = text.slice(line, eq + 1, Str.len(line));    // indexes outside are cut
  let rest = text.trim(tail);
  Str.drop(tail);
  print_line($"value: {rest}");
  let v = text.to_vec(text.split(rest, ", "));           // `split` gives a text.List
  let joined = loop (i: i64 = 0, out: Str = "") -> Str where 0 <= i {
    if i < vec.len(v) { continue(i + 1, text.push_byte(Str.concat(out, v[i]), '|')) } else { break(out) }
  };
  print_line($"{vec.len(v)}: {joined}");
  vec.free_all(v, Str.drop);
  Str.drop(joined);
  Str.drop(rest);
  Str.drop(line);
  0
}
// prints: value: ada, 36
// prints: 2: ada|36|
```

Literals have `\n \t \r \0 \\ \" \xHH \u{e9}`; in `$"..."` a brace is `{{`. `s[i]` is a byte, 0 to 255.
