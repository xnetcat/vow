# Write this, not that

| Write | Not | |
|---|---|---|
| `proc f(n: i64) -> i64 { loop (i: i64 = 0) -> i64 { break(i + n) } }` | `fn f(n: i64) -> i64 { loop (i: i64 = 0) -> i64 { break(i + n) } }` | a `fn` has no `for` and no `loop` and calls no `proc`; whatever does is a `proc`, and so are its callers |
| `let n = n + 1;` | `n = n + 1;` | no assignment: a new `n` hides the old one |
| `loop (i: i64 = 0) -> i64 { if i < n { continue(i + 1) } else { break(i) } }` | `while i < n { }` | there is no `while`. Prefer `for i in 0..n { .. }` to count and `for x in v { .. }` for elements |
| `if n < 0 { 0 } else { n }` | `if n < 0 { return 0; } n` | the last expression is the value; there is no `return` |
| `i64.div(n, 2) + i64.rem(n, 2)` | `n / 2 + n % 2` | both cut toward zero: -19 by 10 is -1, the rest -9. The divisor is proved not to be 0 |
| `s == "a"` | `s == 'a'` | `==` is for two values of one type: `i64`, `Bool`, `Str`, or yours with `derive (eq)` or `std.Equal`; `'a'` is a number |
| `if b { 1 } else { 0 }` | `if b == 1 { 1 } else { 0 }` | a truth value is no number; `!b` is "not" |
| `x *. 2.0 <. 1.0` | `x * 2.0 < 1.0` | operators on `f64` end with a dot |
| `Str.len(s)` | `s.len()` | no methods |
| `Str.len(s)` | `Str.len(ref s)` | only the declaration says `ref` |
| `let t = $"{n}"; let k = Str.len(t); Str.drop(t);` | `let k = Str.len($"{n}");` | what is lent has a name, and is freed afterwards |
| `$"{s}: {n}"` | `s + ": " + n` | `print_line(x)` prints any number, text or type with `derive (show)` |
| `Colour.red` | `red` | in an expression with the type in front, |
| `match c { red => 1, green => 2 }` | `match c { Colour.red => 1, Colour.green => 2 }` | in a pattern without it |
| `option.Option.none()` | `option.Option.none` | `()` where the type has parameters, |
| `Colour.green` | `Colour.green()` | and none where it has not |
| `vec.new(i64)` | `vec.new()` | a type is written where no argument and no annotation says it |
| `vec.push(v, 1)` | `vec.push(i64, v)` | leave out all types or none |
| `let first = v[0]; first.qty` | `let item(name, qty) = v[0]; Str.drop(name); qty` | an owned element is looked at in place, or cloned |
| `vec.drain(v, close_item)` | `vec.free_all(v, close_item)` | `free_all` takes a `fn`, `drain` a `proc` |
| `fn(x: i64) => x + 1` | `(x: i64) => x + 1` | `proc(x: i64) => e` when `e` has effects |
| `i < Str.len(s) - 1` | `i + 1 < Str.len(s)` | in a condition `i + 1` wraps: it does not give `i < Str.len(s)` |
| `let j = end_of(s, i); if i < j { continue(j) } else { break(i) }` | `let k = length_of(s, i); continue(i + k)` | a helper returns the new place, not how far it is: one test, and no sum to prove |

More: `struct P { x: i64 }` is `type P { p(x: i64) }`, and a changed field is a new value, `q with { y = 5 }`. `fn f<T>(x: T)` is `fn f(ghost T: Own, x: T) -> T`.
`try` is `let s = fs.read(path)?;`. A tuple is a type that you declare. An argument may name its parameter, `area(3, height = 4)`, and stays at its place. There are no default values: `Options.new() with { width = 80 }`.
`const LIMIT: i64 = 64;` is a constant, `const PRIMES: vec.Table(i64, _) = [2, 3, 5];` a table that is lent like any `vec.Vec(i64)`; it may be an `Array(i64, _)` or have lists in it: `const ROWS: vec.Table(vec.Vec(i64), _) = [[1], [2, 3]];`. What is owned in a constant is only lent: `vec.clone` and `Str.clone` copy it. A pattern does not compare with a constant (E0128): write the value. `x as f64` is `f64.from_i64(x)`.
