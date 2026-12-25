# Data types, match, errors as values

```vow
import "std/text.vow";

type Point { point(x: i64, y: i64) }
type Shape { dot, line(a: Point, b: Point), circle(at: Point, r: i64) }
type Age { ok(years: i64), not_a_number, out_of_range(limit: i64) } derive (show)   // an error is a constructor

fn size(s: Shape) -> i64 {
  match s {
    line(point(0, y), b) => y + b.x,         // patterns in patterns, numbers, strings, `_`
    circle(_, r) => r,
    _ => 0,
  }
}

fn parse_age(ref s: Str) -> Age {
  let some(n) = text.parse_i64(s) else { none => Age.not_a_number };   // leaves the function
  if 0 <= n && n <= 150 { Age.ok(n) } else { Age.out_of_range(150) }
}

fn next_year(ref s: Str) -> Age {
  let n = parse_age(s)?;                     // what `ok` holds; any other constructor is the result
  Age.ok(n + 1)
}

proc main() {
  print_line(size(Shape.line(Point.point(0, 2), Point.point(1, 0))));
  print_line(next_year("42"));
  print_line(next_year("old"));
}
// prints: 3
// prints: ok(43)
// prints: not_a_number
```

- Every constructor needs an arm, or a last arm `_`, or `other => ..`, which gives the rest a name. A name alone in a pattern is otherwise a constructor,
  not a variable; inside another pattern it is a variable, and the constructor `not_a_number()`. `_` may not stand for a constructor with an owned field (E2081); `other` may, and is used up like any owned value.
- `x.name` reads a field of a type with one constructor, and `x with { f = e }` is `x` with another `f`. In `e`, `x.f` is the old value.
- A type that contains itself is `: Own`: `type Tree : Own { leaf, node(l: Tree, v: i64, r: Tree) }`.
- A generic type is `type Box(T: Own) : Own { box(x: T) }`, a function on it `fn unbox(ghost T: Own, b: Box(T)) -> T`. `T: Own` stands for any type, `T: Type` for those that
  may be copied.
- `e?` needs a constructor `ok` or `some` in `e`, and the others in the result type of the function (E2061). It frees what is owned. For what has no `free`, such as an
  open file, write `let .. else` (E2062). In a loop it is a `break`.

```vow
type Log : Own { log(title: Str, size: i64) } derive (free)
type Event : Own { note(text: Str), count(n: i64), stop } derive (free)

fn apply(l: Log, e: Event) -> Log {
  let size = match ref e { note(t) => Str.len(t), _ => 0 };      // `match ref` only looks: `e` stays whole
  match e {
    count(n) => l with { size = l.size + n },
    other => { Event.free(other); l with { size = l.size + size } },   // all the others
  }
}
```

**Do not write `free`, `clone`, `eq`, `show` or JSON by hand.** `derive` after a type writes `T.free`, `T.clone`, `T.eq`, `T.cmp`, `T.hash`, `T.show`, `T.to_json` and `T.from_json`:

```vow
import "std/map.vow";
import "std/json.vow";

type Tag { red, green, other(n: i64) } derive (eq, cmp, show, json)

type Note : Own {
  note(title: Str, tags: vec.Vec(Tag), by: map.Map(Str), stars: i64) where ok: 0 <= stars,
} derive (free, clone, eq, show, json)

proc main() {
  let n = Note.note("a \"b\"", vec.push(vec.new(Tag), Tag.other(3)), map.new(Str), 5);
  print_line(n);
  let s = json.write(n, Note.to_json);
  print_line(s);
  match json.read(s, Note.from_json) {             // `0 <= stars` is tested here
    ok(m) => { print_line(Note.eq(m, n)); Note.free(m) },
    error(why) => std.print_line(why),             // such as `.tags[0]: ..`; prints and frees
  };
  Str.drop(s);
  Note.free(n);
}
// prints: note("a \"b\"", [other(3)], {}, 5)
// prints: {"title":"a \"b\"","tags":[{"other":{"n":3}}],"by":{},"stars":5}
// prints: true
```

`hash` needs `std/hash.vow`, `json` needs `std/json.vow`. E1041 names a field whose type lacks the function: add the word to the `derive` of that type. A generic type
takes one function for each parameter: `Pair.free(p, Note.free, Str.drop)`. An array in JSON: `json.read(s, proc(ref v) => json.read_vec(v, Note.from_json, Note.free))` and
`json.to_str(json.of_vec(notes, Note.to_json))`.

**Types that contain each other** take the later one as a parameter; **procs that call each other** go in one group:

```vow
type Stmt(E: Own) : Own { print(e: E), twice(e: E) } derive (free)
type Expr : Own { num(n: i64), add(a: Expr, b: Expr), after(s: Stmt(Expr), e: Expr) } derive (free)
rec {
  proc eval(ref e: Expr) -> i64 { match e { num(n) => n, add(a, b) => eval(a) + eval(b), after(s, e) => { run(s); eval(e) } } }
  proc run(ref s: Stmt(Expr)) { match s { print(e) => print_line(eval(e)), twice(e) => { eval(e); eval(e); } } }
}
```

A type may contain itself through a vector, a `list.List` or an `option.Owned`, not through a `map.Map` (E2010). `examples/script.vow` is a parser and an interpreter.
