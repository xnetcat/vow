# Data types, `match`, errors as values

```vow
import "std/text.vow";

type Point { point(x: i64, y: i64) }
type Shape { dot, line(a: Point, b: Point), circle(at: Point, r: i64) }
// Errors are data. There are no exceptions.
type Age { ok(years: i64), not_a_number, out_of_range(limit: i64) }

fn size(s: Shape) -> i64 {
  match s {                                  // nested patterns, numbers, strings, `_`
    line(point(0, y), b) => y + b.x,         // `b.x`: a field of a one-constructor type
    circle(_, r) => r,
    _ => 0,
  }
}

fn parse_age(ref s: Str) -> Age {
  // `let C(..) = e else { arm per other constructor };` is the early return; `e?` (below) the short one.
  let some(n) = text.parse_i64(s) else { none => Age.not_a_number };
  if 0 <= n && n <= 150 { Age.ok(n) } else { Age.out_of_range(150) }
}

fn show(a: Age) -> Str {
  match a {
    ok(n) => $"age {n}",
    not_a_number => "not a number",          // inside another pattern: `some(nil())`
    out_of_range(m) => $"limit is {m}",
  }
}

proc main() {
  let point(x, y) = Point.point(1, 2);
  print_line(size(Shape.line(Point.point(0, y), Point.point(x, 0))));
  print_line(show(parse_age("42")));         // a literal may be passed to `ref`
  print_line(show(parse_age("old")));
}
// prints: 3
// prints: age 42
// prints: not a number
```

- An expression names a constructor in full (`Shape.dot`, `Age.ok(3)`); a pattern names it bare (E0110 otherwise). A
  constructor without fields has no `()`, except inside another pattern.
- Arms are separated by `,` (optional after `}`). Every constructor needs an arm, or a last arm `_`. A name alone in a
  pattern is a constructor, not a catch-all variable. `_` may not stand for a constructor with a linear field, which it would
  lose (E2081): write those arms out.
- A recursive type must be `: Own`: `type Tree : Own { leaf, node(l: Tree, v: i64, r: Tree) }`.
- Generic types and functions take the type as an argument: `type Box(T: Own) : Own { box(x: T) }`, `fn unbox(ghost T:
  Own, b: Box(T)) -> T`, called `unbox(b)` or `unbox(Str, b)`. `T: Type` is for copyable types only, `T: Own` for any.
- A `match` or `if` whose type is not known from context may need `let n: i64 = ..`.
- **`let s = fs.read(path)?;`** is what `ok` or `some` holds. Any other constructor leaves the function, whose result type must have the same
  one with the same fields (E2061), and everything owned is freed first, as `derive (free)` would. What has no such function, an open
  `io.Handle` say, is E2062: write that `let .. else`. A `?` in a branch whose value is used after it is E1058; in a loop it is a `break`.

**Types that contain each other, procs that call each other.** The first type takes the later one as a parameter; the procs go in one group:

```vow
type Stmt(E: Own) : Own { print(e: E), twice(e: E) } derive (free)
type Expr : Own { num(n: i64), add(a: Expr, b: Expr), after(s: Stmt(Expr), e: Expr) } derive (free)

rec {
  proc eval(ref e: Expr) -> i64 {
    match e { num(n) => n, add(a, b) => eval(a) + eval(b), after(s, e) => { run(s); eval(e) } }
  }
  proc run(ref s: Stmt(Expr)) {
    match s { print(e) => print_line(eval(e)), twice(e) => { eval(e); eval(e); } }
  }
}
```

- A type may contain itself through a vector, a `list.List`, an `option.Owned` or a type of yours that only *contains* its parameter. With
  a function over the parameter or a proof about a value of it in between (`map.Map` has some), it is E2010.
- Only procs go in a group (E1044). A tail call to *another* member may grow the stack; one to the same proc does not.
  `examples/script.vow` is a parser and an interpreter written this way.

**Do not write `free`, `clone`, `eq`, `show` or JSON by hand.** `derive` after a type writes them, for its fields by name:

```vow
import "std/map.vow";
import "std/hash.vow";
import "std/json.vow";

type Tag { red, green, other(n: i64) } derive (eq, cmp, hash, show, json)

type Note : Own {
  note(title: Str, tags: vec.Vec(Tag), by: map.Map(Str), stars: i64) where ok: 0 <= stars,
} derive (free, clone, eq, show, json)

type Pair(A: Own, B: Own) : Own { pair(a: A, b: B) } derive (free, show)

proc main() {
  let n = Note.note("a \"b\"", vec.push(vec.new(Tag), Tag.other(3)), map.new(Str), 5);
  print_line(n);
  let s = json.write(n, Note.to_json);
  match json.read(s, Note.from_json) {             // checks the proofs too: `0 <= stars` is tested
    ok(m) => { print_line(Note.eq(m, n)); Note.free(m) },
    error(why) => std.print_line(why),                   // such as `.tags[0]: ..`; prints and frees
  };
  Str.drop(s);
  let p = Pair.pair(n, "x");                  // one function for each type parameter, after the values
  print_line(Pair.show(p, Note.show, std.show_str));
  Pair.free(p, Note.free, Str.drop);
}
// prints: note("a \"b\"", [other(3)], {}, 5)
// prints: true
// prints: pair(note("a \"b\"", [other(3)], {}, 5), "x")
```

`cmp` gives -1, 0 or 1; `hash` needs `std/hash.vow` and `json` needs `std/json.vow`. A type of one constructor is a JSON object, of
several `{"other": {"n": 3}}` or `"red"`; an array is read by `json.read(s, proc(ref v) => json.read_vec(v, Note.from_json, Note.free))`
and made by `json.to_str(json.of_vec(notes, Note.to_json))`. E1041 names the field and the function that is missing: add the word to that
type's `derive`, or write the function under that name. `vow expand FILE` prints what was written. `T.eq_true(a, b, h)` turns a true
`T.eq(a, b)` into `Eq(T, a, b)` when the fields are numbers, truth values and such types.
