# Writing Vow: a guide for agents

All that is needed to write Vow programs; the full reference is [`LANGUAGE.md`](LANGUAGE.md). Every `vow` block passes `vow
check`, and its `// prints:` lines are its exact output; a `vow-error` block fails with the code on its first line. Tests see to it.

## The loop

```sh
vow run prog.vow -- ARG...     # check, build natively, run; exit status is main's result mod 256
vow check prog.vow [--json]    # check only; --json: diagnostics[i].code .line .col .message .notes
vow build prog.vow -o prog     # for this machine; or --target wasm, or web (a page, below), ...
vow test                       # every `proc test.NAME(..) -> Bool` of the package
vow fmt prog.vow               # the one layout; --light: also the short forms below, where the program stays the same
vow expand prog.vow            # the short forms and `derive`s of the file in full
vow query prog.vow --at 7:3    # type, goal and scope at a place; --symbols: what a file declares
```

Exit status: 0 ok, 1 diagnostics, 2 usage or IO error (`vow run`: 125 does not check, 126 cannot start). Write a little,
check, fix the **first** diagnostic first. For a term you do not know write `?`: E2001 shows its type and what is in scope.
`vow guide E2035` prints a program with that error and its repair, `vow guide proofs` one part of this text.

**Ask instead of reading.** `vow query FILE --at LINE:COL` gives the `type` of the term there, its `goal`, the signature
and comment of a name, where it is `declared`, and the `scope`, also when the rest of the file is broken. `vow query
FILE --symbols` lists all declarations without their bodies, with those that `derive` writes; FILE can be an import,
such as `std/vec.vow`. `--json` makes one object of it ([example](LANGUAGE.md#vow-lsp-and-vow-query)).

## A program

```vow
import "std/vec.vow";                       // imports come first; `std.*` needs none

type Item : Own { item(name: Str, qty: i64) }  // `: Own`, because a field is linear

fn qty_of(ref x: Item) -> i64 { x.qty }     // `fn`: total and pure; `ref`: borrowed

fn drop_item(x: Item) -> Unit { match x { item(name, qty) => Str.drop(name) } }

proc total(ref v: vec.Vec(Item)) -> i64 {   // `proc`: may loop, recurse freely, do IO
  loop (i: i64 = 0, sum: i64 = 0) -> i64 where 0 <= i {
    if i < vec.len(v) {
      continue(i + 1, sum + qty_of(v[i]))   // index proved, not checked
    } else {
      break(sum)
    }
  }
}

proc main() {                               // exit status 0; `proc main() -> i64 { .. }` gives another
  let v = vec.push(vec.new(Item), Item.item("pear", 3));   // shadowing is normal
  let v = vec.push(v, Item.item("fig", 4));
  print_line(total(v));
  vec.free_all(v, drop_item);               // every owned value is used up once
}
// prints: 7
```

- Declarations are checked **in order**: define before use. A `fn` or `proc` may call itself; procs that call each
  other go in one `rec { .. }` (below); two `fn`s cannot.
- `fn` cannot call a `proc` or contain a `loop` (E1010, E2014). `proc` calls may be nested in expressions.
- No overloading, no methods, no traits. A `proc` without `-> T` gives `Unit`; a `fn` always has a result type.
- A block is `{ stmt* expr }`. Statements: `let x = e;`, `let x: T = e;`, `e;`. A block ending in a statement has value
  `Unit.unit`. `if`, `match`, `loop` as statements need no `;`.
- There is **no mutation** (no assignment) and no `return`, `while`, `for`: state goes in loop variables.

## What need not be written

- **The first arguments, when the others say them**: types and sizes. `vec.push(v, x)` is `vec.push(Item, v, x)`, because the type of
  `v` says `Item`. Leave out all that follow or none. Where nothing says them they are written: `vec.new(Item)`, or
  `let v: vec.Vec(Item) = vec.new();`. E2070 says which one is missing and shows the call in full.
- **The proofs at the end**: `auto` finds them. A call that gives a proof gives all its arguments. A pattern may leave them out, too.
- **`Array.get`, `vec.at`, `Str.byte`** and the like: `a[i]`, with the same proofs. Writing is `Array.set(a, i, x)`.
- **`Eq(Bool, c, true)`**: where a type stands, the condition `c` means it: `ghost ok: 0 <= i`. In front of the body,
  `where 0 <= i, i < n` are such `ghost` parameters without a name, `where ok: 0 <= i` is one with a name. `where` also stands after
  `loop (..) -> R` and, with one condition, after a constructor's fields. That `c` is false is `!c`.
- **Parameter types of a lambda** that is passed to a function: `vec.fold(v, 0, fn(sum, ref x) => sum + x)`; `ref` stays.
- **Texts**: `$"{name}: {n + 1}\n"` is a new `Str` of the values, which are only lent: `Str`, `i64`, `Bool`, `f64` (with `std/float.vow`) and
  types with `derive (show)`; `{{` is a brace. `print(x)` and `print_line(x)` write any such value and free what they made.

A name used in a type is a parameter itself, also when calls leave it out: `fn first(ghost n: i64, ref a: Array(i64, n)) -> i64`.

## Types and operators

`i64` (the only integer; arithmetic **wraps silently**), `f64`, `Bool`, `Unit` (value `Unit.unit`), `Str` (owned byte string),
`Array(T, n)`, `Bytes(n)`, your data types, `vec.Vec(T)` and the other containers. There are no tuples: declare a type.

Operators, from the loosest: `||`; `&&` (both short-circuit); `==` `!=` `<` `<=` `>` `>=`, on `i64` only, and `==.` `!=.` `<.` `<=.` `>.` `>=.`
for `f64` (`a < b < c` is an error); `+` `-` `+.` `-.`; `*` `*.` `/.`; `!a` `-a`.

- **No `/` or `%`**: `i64.div(a, b)` and `i64.rem(a, b)` (toward zero), with `b != 0` proved: a literal divisor or a
  surrounding `if b != 0` is enough.
- No `==` on `Str` or `Bool`: `Str.eq(a, b)`, or `match` on the string. `'a'` is the byte 97.
- Bits: `i64.and/or/xor(a, b)`, `i64.shl/shr_u/shr_s(a, b)`.
- Floats: literals need digits on both sides (`1.0`, `2.5e-3`); convert with `f64.from_i64(n)`, `f64.to_i64(x)`.
  `float.print(x)` needs `import "std/float.vow";`, `math.sin` and the like `std/math.vow`; `f64.sqrt` is built in.

## Data types, `match`, errors as values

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

## Ownership in one page

`Str`, `Array`, `Bytes`, `vec.Vec`, maps, `io.Handle`, channel ends and every `: Own` type are **linear**: one owner,
**used up exactly once on every path**. There is no garbage collector and no implicit drop.

| To | Do |
|---|---|
| use up | pass to a parameter without `ref`, return it, store it in a constructor, `match` it, make it a loop variable's initial value or a `continue`/`break` argument |
| free | `Str.drop(s)`, `Array.drop(a)`, `Bytes.drop(b)`, `vec.free_all(v, drop)`, `map.free(m, drop)`; a data value: `match` it and free the parts |
| only look | pass to a `ref` parameter: `Str.len(s)`, `print_line(s)`, `a[i]`, `$"{s}"`, your own `ref` params |
| copy | `Str.clone(s)` |
| update | the function takes it and gives it back: `let v = vec.push(v, x);` |

- After a value is used up, its name is dead (E2501, E2502). Read first, consume last.
- A `ref` argument is a variable, a field of one (`x.name`), an element `v[i]` of one, or a string literal. Another
  expression may stand there if its value needs no freeing (`i64`); a new `Str` must be bound with `let` first.
- A `ref` parameter can only be read or matched (the arms' bindings are then borrowed too):
  never returned, stored or bound (E2505). Return `Str.clone(x)`.
- `v[i]` of a linear type is lent or matched in place, not `let`-bound (E2050); `vec.remove` takes it out.
- All arms of an `if`/`match` consume the same outer variables (E2504).
- A loop body may read an outer linear variable, not consume it (E2508): carry it as a loop variable, `break` with it.
- A lambda may borrow a linear variable as an argument of a call or in `let f = ..`, never consume it (E2509, E2520).
- One call cannot borrow and consume the same variable: `Str.concat(s, s)` is E2507.

```vow-error
// expect: E2503
proc main() { let s = $"{6 * 7}"; print_line(s); }
```

## Proofs: what `auto` does for you

A *fact* is a condition, `i < n` (in full `Eq(Bool, i < n, true)`; messages print one with `false` as `not (i < n)`), or an equation `Eq(i64, a, b)`.
Operations that could fail demand facts: an index `0 <= i` and `i < n`, a divisor `b != 0`. **Do not write them**: facts that are
the last parameters of a function may be left out of the call, and `auto` proves each.

`auto` knows: the conditions of the `if`s around it (every part of an `&&`; in an `else` the negations of an `||`), `ghost`
fact parameters, loop invariants, lemmas bound by `ghost let`, ghost fields of values whose fields you read, `let`
definitions, what `x` is in the arms of `match x`, and laws like `0 <= Str.len(s)` or `f_nonneg` lemmas of `f`. It decides
all that follows about `+ - *` (modulo 2^64), division by literals and positive divisors, `min` and `max` written as `if`,
bit masks and shifts.

It does **not** use induction, open recursive functions, or know of the result of a `proc` or loop more than its type.

### When it fails, four patterns

```vow-error
// expect: E2035
fn next(ref s: Str, i: i64) -> i64 {
  if 0 <= i && i + 1 < Str.len(s) { s[i] } else { 0 }
}
```

```text
prog.vow:3:39: error[E2035]: the arithmetic solver could not prove `hi`, argument 4 of `Str.byte`
  = goal: i < Str.len(s)
  = fact: 0 <= i && i + 1 < Str.len(s)
  = fact: Str.len_nonneg: 0 <= Str.len(s)
  = the goal is false, and the facts hold, when i = 9223372036854775807, Str.len(s) = 0
```

Read the goal, the facts and the counterexample. Then:

1. **Arithmetic wraps.** `i + 1 < len` does not give `i < len` (above). Test the difference (`i < Str.len(s) - 1`), or
   bound the variable first (`i <= 1000000 && ..`). The same for `x < x + 1`, sums of sizes, `h * w`.
2. **A fact is missing: test it.** `if 0 <= i && i < n { a[i] } else { .. }`. The test stays in the
   program; this is the normal way to treat outside input.
3. **Or demand it from the caller**, who does not have to write a proof:
   `fn get(n: i64, ref a: Array(i64, n), i: i64) -> i64 where 0 <= i, i < n { a[i] }`.
   For a value: a condition in its type (below).
4. **A fact about a function's result: bind the lemma.** `ghost let _ = lemma(..);` puts it in
   scope. E.g. `vec.set` in a loop: `ghost let kept = vec.len_set(v, i, x);`.

A counterexample that looks impossible means `auto` lacks a fact, not that the code is wrong.

### Specifications in types

What a function guarantees goes into its result type as conditions (ghost fields). The caller learns it by
reading the value's fields; no test is repeated.

```vow
type Clamped(n: i64) { c(i: i64) where ok: 0 <= i && i < n }

// The result type is the theorem: 0 <= i < n.
fn clamp(n: i64, x: i64) -> Clamped(n) where 0 < n {
  if x < 0 { Clamped.c(0) } else { Clamped.c(if x < n { x } else { n - 1 }) }
}

proc main() {
  let a = Array.new(4, 9);
  let k = clamp(4, 100);
  print_line(a[k.i]);                        // proved by the field, no test
  Array.drop(a);
}
// prints: 9
```

The result type says the type parameter `n` of `Clamped.c(0)`. A lemma is a `fn` whose result is a fact.

### Total recursion

A `fn` that calls itself on a smaller part of a data value needs nothing. Otherwise it needs `decreases <i64 measure>`: at
each recursive call `auto` must prove the measure falls and stays `>= 0` (E2037). A `proc` needs none; only a proc can walk a
tree with a `vec.Vec` of nodes. A `decreases` function does not unfold in proofs; the kernel gives the lemma `f.unfold(args)
: Eq(R, f(args), body)`. A recursive proof is induction. A lemma named `f_nonneg`, `f_lo`, `f_hi` or `f_is` with `f`'s
parameters is used by `auto` without being asked, and for `f(m.g(..))` one named `f_g` with `g`'s parameters: `vec.len_push`,
`Str.len_push`. `Str.len("abc")` is the number 3.

```vow
fn half(n: i64) -> i64 decreases n { if n <= 1 { 0 } else { half(n - 2) + 1 } }

// `0 <= half(n)` alone is not inductive (`half(n - 2) + 1` could wrap): state both bounds.
fn half_lo(n: i64) -> 0 <= half(n) && (n < 0 || half(n) <= n) decreases n {
  ghost let _ = half.unfold(n);              // `half(n)` is its body
  if n <= 1 { auto } else {
    ghost let _ = half_lo(n - 2);            // the induction hypothesis
    auto
  }
}

// `auto` finds `half_lo` by its name; the caller says nothing.
fn pick(n: i64, ref a: Array(i64, n), x: i64) -> i64 {
  let k = half(x);
  if k < n { a[k] } else { -1 }
}
```

## Loops and invariants

```text
loop (x: A = init, ..) -> R where fact, .. { body }
```

Each way through the body ends in `continue(new values)` or `break(result)`. Loops are only in `proc`s and do not grow
the stack. A loop keeps **no facts between rounds except those after `where`** (they are ghost variables, `ghost h: 0 <= i`).
Each is proved at entry and at every `continue`, which does not mention them. After
the loop nothing is known but the type `R`: put a conclusion in a result type.

**Recursion and the stack.** Two kinds of recursion are loops as well: a call of the function itself in tail position, and
one directly under a constructor, `cons(x, f(rest))` (or `let r = f(rest); cons(x, r)`). Name what other calls give before
it: `let y = g(x); cons(y, f(rest))`. Any other recursion takes stack for its depth: a few hundred thousand calls natively,
about ten thousand in WebAssembly. That is plenty for a tree, but not for one as deep as the input is long. There, pass along
what is built: `f(rest, vec.push(out, x))` for `vec.push(f(rest), x)`, `f(rest, sum + x)` for `x + f(rest)`; or write a `loop`.

The usual invariants: `0 <= i` for an index going up; `i <= n` to know the end; `0 <= lo`, `lo <= hi`, `hi <= n` for
two ends; `Eq(i64, vec.len(v), n)` when a vector is rebuilt.

```vow
type Found(n: i64) { at(i: i64) where ok: 0 <= i && i < n, missing }

// Binary search. From 0 <= lo < hi <= n, `auto` proves the midpoint is in range.
proc search(n: i64, ref a: Array(i64, n), key: i64) -> Found(n) where 0 <= n {
  loop (lo: i64 = 0, hi: i64 = n) -> Found(n) where 0 <= lo, lo <= hi, hi <= n {
    if lo < hi {
      let mid = lo + i64.div(hi - lo, 2);    // not (lo + hi) / 2, which can wrap
      let x = a[mid];
      if x == key { break(Found.at(mid)) }
      else if x < key { continue(mid + 1, hi) }
      else { continue(lo, mid) }
    } else {
      break(Found.missing())
    }
  }
}

proc main() {
  let a = Array.set(Array.new(4, 3), 3, 8);
  print_line(match search(a, 8) { at(i) => i, missing => -1 });
  Array.drop(a);
}
// prints: 3
```

## Strings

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

## Containers

| Type | When | Notes |
|---|---|---|
| `Array(T, n)` | size known | `n` is in the type; `T` copyable; `Array.new(T, n, fill)`, `get`, `set` (consumes, returns) |
| `Bytes(n)` | byte buffers | like `Array`, one byte each; `I32s`, `I16s`, `F32s` are narrower number arrays |
| `simd.u8x16`, `simd32.f64x4`, .. | many numbers at once | `std/simd.vow`: `simd.u8x16.load(n, a, i)` needs `i <= n - 16`; `eq`, `bits`, .. ([`VECTORS.md`](VECTORS.md)) |
| `vec.Vec(T)` | growable, any `T` | `std/vec.vow`; `push`, `pop`, `at`, `swap`, `set` (copyable `T`) |
| `map.Map(V)` | keys `Str` | `std/map.vow`; `intmap.Map(V)` (`std/intmap.vow`) for `i64` keys |
| `ordmap.Map(K, V, le)` | any keys, in order | `std/ordmap.vow`; the comparison `le` is part of the type, as in `heap.Heap(T, le)` |
| `set.Set`, `deque.Deque(T)` | words seen; queues | `std/set.vow`, `std/intset.vow`, `std/deque.vow` |
| `list.List(T)` | induction, proofs | linked list; a vector is better otherwise |

```vow
import "std/map.vow";
import "std/sort.vow";

fn bigger(a: i64, b: i64) -> Bool { b <= a }             // descending
fn gone(x: i64) -> Unit { Unit.unit }

proc main() {
  let m = map.new(i64);
  let k = "apple";
  let m = map.set(m, k, 5);
  let m = map.update(m, k, 0, fn(n) => n + 1);   // start value 0 when absent
  print_line(map.get(m, k, -1));                      // -1 when absent
  Str.drop(k);
  map.free(m, gone);
  let v = vec.push(vec.push(vec.new(i64), 3), 9);
  let v = sort.vec(v, bigger);                        // le(x, y): x may come first
  let v = if 0 < vec.len(v) { vec.set(v, 0, 100) } else { v };
  vec.each(v, proc(i, ref x) => print_line(x));
  vec.drop(v);                                        // `drop`: elements need no freeing
}
// prints: 6
// prints: 100
// prints: 3
```

`sort.vec(T, v, le)` sorts; `sort.stable` keeps equal elements in order; `sort.sorted` also
proves that the result is ordered; `sort.str_le(a, b)` compares strings. A map with `Own` values:
`map.insert`, `map.remove`, `map.change`, and for a value in place
`match map.find(V, m, k) { absent => .., at(i, lo, khi, vhi, same) => vec.at(V, m.values, i, lo, vhi) }`.

**Functions as arguments** (`fn`, `proc` or lambda `fn(x: i64) => e`, `proc(ref x: Str) => e`).
A parameter is written `f: (x: i64) -> i64`, or `run: proc(x: i64) -> Unit` for one with effects.
They cannot be stored, returned or chosen at run time, and a lambda only borrows linear values.

**Functions that are kept** (`std/fun.vow`): `fun.Proc(A, R)` is a linear value, for tables of handlers, callbacks, middleware.
It owns one value, its environment, and takes one argument (use a data type for several).

```vow
import "std/vec.vow";
import "std/fun.vow";

fn nothing(e: Unit) -> Unit { e }

// fun.new(Env, A, R, env, call, free): linear things go into `env`, copyable ones may be captured.
proc times(k: i64) -> fun.Proc(i64, i64) { fun.new(Unit.unit, proc(ref e: Unit, a: i64) => a * k, nothing) }
proc prefix(s: Str) -> fun.Proc(Str, Str) {
  fun.new(s, proc(ref s: Str, a: Str) => { let r = $"{s}{a}"; Str.drop(a); r }, Str.drop)
}

proc main() {
  let v = vec.push(vec.push(vec.new(fun.Proc(i64, i64)), times(2)), times(10));
  vec.each(v, proc(i, ref f) => print_line(fun.call(f, 7)));
  vec.drain(v, proc(f) => fun.drop(f));   // a proc frees them
  let p = prefix("hello ");
  print_line(fun.call(p, "you"));
  fun.drop(p);
}
// prints: 14
// prints: 70
// prints: hello you
```

`fun.Once(A, R)` (`fun.once`, `fun.run`, `fun.drop_once`) is called at most once, and its body owns the environment. A
type may contain itself through these and through `chan.Sender`: `type State : Own { state(next: fun.Once(i64, State)), done }`.

## Input and output: a command line tool

Printing is built in; every `io.*` that is not printing needs
`import "std/io.vow";` (`std/fs.vow` brings it). Everything outside is a `proc`; every failure is a value: `io.Text` (`ok(s)`/`error(code)`),
`io.Done` (`ok`/`error(code)`), `io.Open` (`ok(h)`/`error(code)`). A handle is linear: close it
with `io.close` (E2503 if forgotten). `io.message(code)` gives the text of an error.

```vow
// `vow run count.vow -- FILE WORD`: how many lines of FILE contain WORD.
import "std/fs.vow";
import "std/env.vow";

proc count(ref path: Str, ref word: Str) -> io.Value {
  let h = fs.open(path)?;                                         // an error is the result of `count`
  loop (r: io.Reader = io.reader(h), n: i64 = 0) -> io.Value {     // the reader owns the handle
    match io.read_line(r) {                                       // and every step gives it back
      line(r, s) => {
        let found = text.contains(s, word);
        Str.drop(s);
        continue(r, if found { n + 1 } else { n })
      }
      end(r) => { io.close_reader(r); break(io.Value.ok(n)) }
      error(r, code) => { io.close_reader(r); break(io.Value.error(code)) }
    }
  }
}

proc main() -> i64 {
  let ok(args) = env.args() else { error(code) => code };    // a text.List, without the program name
  if text.length(args) != 2 {
    text.drop_list(args);
    io.eprint_line("usage: count FILE WORD");
    2
  } else {
    let path = text.nth(args, 0, "");
    let word = text.nth(args, 1, "");
    text.drop_list(args);
    let r = count(path, word);
    Str.drop(path);
    Str.drop(word);
    match r {
      ok(n) => { print_line(n); 0 }
      error(code) => { io.eprint_line(io.message(code)); 1 }
    }
  }
}
```

Standard input: `io.stdin()` gives a handle; `io.read_stdin()` gives it all as `io.Text`. Whole files: `fs.read(path)`,
`fs.write(path, s)`. Output to a pipe is buffered and written at exit, before anything that waits, and by `io.flush()`.

## An HTTP server

A connection is a loop of requests; each request comes with an `http.Waiting` that must be answered exactly once.
State lives in the loop variables. This server answers one client at a time and counts requests.

```vow
// `vow run server.vow -- 8080`
import "std/http.vow";
import "std/env.vow";

type Step : Own { step(c: http.Conn, hits: i64) }

proc answer(w: http.Waiting, q: http.Request, hits: i64) -> Step {
  let path = http.path(q.target);                            // and `q.method`, `q.headers`, `q.body`
  let n = if Str.eq(path, "/hit") { hits + 1 } else { hits };
  let r = match path {
    "/hit" => http.text(200, $"{n}\n"),
    "/hello" => match http.query(q.target, "name") {
      some(name) => http.text(200, http.put("hello ", name)),   // `Str.concat` that frees `name`
      none => http.text(400, "no name\n"),
    }
    _ => http.text(404, "not found\n"),
  };
  Str.drop(path);
  http.drop_request(q);
  Step.step(http.respond(w, r), n)
}

proc connection(h: io.Handle, hits: i64) -> i64 {
  loop (c: http.Conn = http.open(h, http.limits()), n: i64 = hits) -> i64 {
    match http.next(c) {
      closed(why) => break(n),
      request(w, q) => match answer(w, q, n) { step(c, n) => continue(c, n) }
    }
  }
}

proc serve(l: net.Listener) -> i64 {
  loop (l: net.Listener = l, hits: i64 = 0) -> i64 {
    match net.accept(l) {
      ok(h) => continue(l, connection(h, hits)),
      error(code) => { net.close_listener(l); break(code) }
    }
  }
}

proc main() -> i64 {
  let ok(args) = env.args() else { error(code) => code };
  let port = text.nth(args, 0, "");
  text.drop_list(args);
  let n = option.or(text.parse_i64(port), 0);
  Str.drop(port);
  if n <= 0 { io.eprint_line("usage: server PORT"); 2 } else {
    match net.listen(net.local(n)) {                 // 127.0.0.1; `net.any(n)`: every address
      ok(l) => serve(l),
      error(code) => { io.eprint_line(io.message(code)); 1 }
    }
  }
}
```

`http.serve(l, threads, http.limits(), answer)` uses several threads, with `answer(w, q) -> http.Step` returning
`http.Step.go(http.respond(w, r))` or `stop(..)`. State that requests share goes into a cell (see Threads), with a
handle for each thread: `http.serve_with(C, S, l, threads, limits, c, make, answer, free)` gives each thread the state
`make(c)`, and `answer(s, w, q)` returns `http.Turn.go(S, s, http.respond(w, r))`, as in `examples/http_server.vow`.
JSON: `http.json(200, json.write(x, T.to_json))` answers with a value (Data types), `json.read(q.body, T.from_json)` takes one.
A page: `http.html(200, text)`. `http.add(headers, name, value)` adds a header, it does not replace one.
Client: `http.fetch(url, http.limits())`.

HTTPS: `http.fetch` takes `https://` addresses and checks the certificate; `tls.message(code)` instead of
`io.message(code)` has the texts of its errors. A server: `match tls.identity(chain_file, key_file) { ok(id) =>
http.serve_secure(l, id, threads, http.limits(), answer), error(code) => .. }`. More in `docs/TLS.md`.

## A page in the browser

A page is `init`, `update` and `view` over a linear state; the three exports are always the same.
Build with `vow build page.vow --target web -o site` and serve the directory.

```vow
import "std/ui.vow";

type Model : Own { model(count: i64) }
type Msg { add(n: i64), reset }          // messages are copyable: no strings

fn view(ref s: Model) -> html.Node(Msg) {
  let plus = html.on(Msg, html.label("button", "One more"), "click", Msg.add(1));
  let e = html.add(Msg, html.el("main"), html.number(Msg, html.el("p"), s.count));
  html.add(e, plus)
}

proc free(s: Model) { match s { model(count) => Unit.unit } }

proc init(ref data: Str, ref url: Str) -> ui.Step(Model, Msg) { ui.done(Model.model(0)) }

proc update(s: Model, m: Msg, ref input: ui.Input) -> ui.Step(Model, Msg) {
  match s {
    model(count) => match m {
      add(n) => ui.done(Model.model(count + n)),   // input.text: what was typed
      reset => ui.done(Model.model(0)),
    }
  }
}

export proc page.start(data: Str, url: Str) -> ui.Page(Model, Msg) { ui.start(data, url, init) }
export proc page.step(p: ui.Page(Model, Msg), event: Str) -> ui.Page(Model, Msg) {
  ui.step(p, event, update, view)
}
export proc page.stop(p: ui.Page(Model, Msg)) { ui.stop(p, free) }

proc main() {                     // `vow run` shows the first view
  let s = Model.model(2);
  let e = view(s);
  print_line(html.render(e));
  html.free(e);
  free(s);
}
// prints: <main><p>2</p><button>One more</button></main>
```

Effects (requests, timers, storage, addresses) are added to the step: `ui.fetch`, `ui.after`, `ui.go`, `ui.store`;
JSON is `std/json.vow`; a server for the page is `std/site.vow`. All of it: [`WEB.md`](WEB.md).

## Threads

`par let a = f(x), b = g(y);` runs the calls at the same time and waits; it means the two `let`s in order (proc calls inside the arguments come first). A branch may not use an
earlier result, not even a proof through `auto`, and what one borrows no other consumes. `spawn f(owned, args);` starts a `proc` that returns `Unit` and does not wait. Threads talk
over channels (`std/chan.vow`) or use one value in turn (`std/shared.vow`); `std/par.vow` has folds, maps and sorting. Deadlock is possible: never use a cell inside a `shared.use`
of the same cell, and take several in one order. `vow test FILE --schedules 1000` tries many orders of the threads, or all, and shows a deadlock or a wrong result step by step.

**Many calls that wait, limits of time, stopping** (`std/task.vow`, [`THREADS.md`](THREADS.md) 7): `task.all(n, limit, proc(i) => ..)` returns when all have, with the results in
order, and may borrow; also `task.all_ok`, `race`, `first_ok`, `each`, `jobs`, `retry`. A `task.Stop` ends waits: `task.new_for(ns)`, passed as `ref s`, to `task.recv`, `task.sleep`,
`net.dial_until`, `http.fetch_until`; ask `task.stopped(s)` in long loops; free it with `task.drop`. `http.serve_until` with `task.on_signals(s)` ends cleanly at Ctrl-C.

In WebAssembly threads are workers. There `par let` alone runs in order unless built with `--threads`; `spawn` and channels need no flag. From JavaScript call
`await app.main()` and `await app.call("name", ..)`: an export that waits for a thread must not run on the page's own. A page needs two headers (`std/site.vow`
sends them); in it `spawn` the work and let `work.receive` (`std/work.vow`) bring the results to `update`: `chan.recv` or `chan.send` there is E3060.

```vow
import "std/shared.vow";

proc square(n: i64, sum: shared.Cell(i64), done: chan.Sender(i64)) {
  // The function gets the value and `n * n`, and returns the new value and a result. It could borrow, but consume nothing from outside.
  let before = shared.use(sum, n * n, proc(s, x) => shared.Did.did(s + x, s));
  shared.drop(sum, proc(s) => Unit.unit);
  chan.put(done, n);                  // `chan.put`: copyable values; else `chan.send`
  chan.close(done)
}

proc main() {
  let sum = shared.new(0);
  let ends(done, all) = chan.new(i64, 4);
  spawn square(3, shared.clone(sum), chan.clone_sender(done));
  spawn square(4, shared.clone(sum), done);
  let n = loop (n: i64 = 0) -> i64 { match chan.recv(all) { got(x) => continue(n + x), closed => break(n) } };
  chan.drop(all);                     // `closed`: every sender is closed
  print_line(shared.read(sum, n, proc(ref s, n) => s * 10 + n));
  shared.drop(sum, proc(s) => Unit.unit);
}
// prints: 257
```

## Tests and packages

A test is a `proc test.NAME(..) -> Bool` (`true` passes). `vow test FILE...` runs those of each file (without files: of the
current package), each in its own process; one that passed and can only pass again is `(unchanged)` (`--rerun` runs it). With parameters it has
to hold for all values: 200 are made, and the smallest that fails is shown, with a line to run it again. Prefer that where you can.

```vow
import "std/fake.vow";
import "std/gen.vow";
type Even { even(n: i64) where even: i64.rem(n, 2) == 0 } derive (show, gen)   // a linear type: `free` too
proc test.half(e: Even) -> Bool where 0 <= e.n { 2 * i64.div(e.n, 2) == e.n }

proc save(ref path: Str, ref s: Str) -> io.Done needs fs.Files {
  fs.Files.write(path, s)?;
  fs.Files.append("log", path)
}
proc test.full_disk() -> Bool {
  let f = fake.files.new();
  fake.files.fail(f, "a", io.no_space());
  let r = provide fs.Files = fake.files(f) { save("a", "text") };
  fake.files.drop(f);
  match r { ok => false, error(code) => code == io.no_space() }
}
```

**Services.** `needs S` after the result type says what a proc asks of the world: `fs.Files`, `time.Clock`, `random.Random`, `env.Env`, `log.Logger`,
`http.Web`, or your own `service S { op(x: i64) -> i64 = real }`. Its callers need `S` too (E1050), up to a `provide`, or to `main`, which gets the
real operations. `std/fake.vow` has fakes (`http.Web`: `std/fake_http.vow`); `provide S { op(x) => e } { .. }` writes one in place.

```sh
vow new app                        # vow.pkg, app.vow, main.vow, tests.vow
vow add geom --path ../geom        # or --git https://host/geom.git --rev <40 hex digits>
vow fetch                          # after editing vow.pkg by hand
vow effects main.vow               # what it and each package reach: files, network, clock, ..
```

`allow output clock` after `version` in `vow.pkg` refuses a program that reaches more; after a `dep` it limits that package.
`import "other.vow";` is relative to the importing file; `import "pkg:NAME/file.vow";` names a dependency. All names share
one flat namespace (write `geom.area`), so in a package `app` every name of an imported file starts with `app.` (E4027):
`fn app.parse(..)`. `extern proc p(a: i64, ref s: Str) -> Unit = "module" "name";` imports a host function (WebAssembly only); the host
can call `export fn`/`export proc`, and a module of these alone needs no `main`.

`vow build prog.vow --target wasm --loader` writes `prog.wasm` and beside it `vow.js`, which runs it in Node, Bun, Deno or a page:
`const app = await loadVow(readFile("prog.wasm")); await app.main(); app.exports.f(1);` ([`WEB.md`](WEB.md#a-module-for-javascript)).

## The library

`std/builtins.vow` and `std/std.vow` are always there; import the rest as `std/NAME.vow`.
`..` are proofs; `T`, `V`, `A`, `n` are types and sizes, which a call leaves out when its other arguments say them.

```text
always     Str.len(ref s) -> i64  Str.byte(ref s, i, ..) -> i64  Str.eq(ref a, ref b) -> Bool  Str.concat(a, ref b) -> Str
           Str.clone(ref s) -> Str  Str.from_i64(n) -> Str  Str.push(s, byte, ..) -> Str  Array.new(T, n, fill, ..)
           Array.get(T, n, ref a, i, ..) -> T  Array.set(T, n, a, i, v, ..)  std.print_line(s)  std.push_i64(s, n) -> Str
           std.push_newline(s) -> Str  std.min(a, b)  std.max(a, b)  std.abs(a)
text       split(ref s, ref sep) -> text.List  words(ref s) / lines(ref s) -> text.List  nth(ref l, i, other) -> Str
 (strings) length(ref l) -> i64  drop_list(l)  to_vec(l) -> vec.Vec(Str)  join(ref l, ref sep) -> Str
           find(ref s, ref what, from) -> option.Option(i64)  contains(ref s, ref what) -> Bool
           find_byte(ref s, b, from) -> option.Option(i64)  slice(ref s, from, to) -> Str  trim(ref s) -> Str
           parse_i64(ref s) -> option.Option(i64)  starts_with, ends_with, compare
vec        new(T)  len(T, v)  at(T, v, i, ..)  push(T, v, x)  pop(T, v, ..)  set(T, v, i, x, ..)  swap(T, v, i, x, ..)
           exchange(T, v, i, j, ..)  remove(T, v, i, ..)  fold(T, A, v, start, fn(acc: A, ref x: T) => ..)  drop(T, v)
           truncate(T, v, n, drop)  each(T, v, proc(i: i64, ref x: T) => ..)  free_all(T, v, fn(x: T) => ..)
           pop gives taken(v, x); remove gives removed(v, x); update gives sized(v, len)
map        new(V) len(V, m) has(V, m, k) get(V, m, k, other) set(V, m, k, v) update(V, m, k, start, f)
           insert(V, m, k, v) remove(V, m, k) free(V, m, fn(v: V) => ..)
           each(V, m, proc(ref k: Str, ref v: V) => ..) fold(V, A, m, start, fn(a: A, ref k: Str, ref v: V) => ..)
intmap     the same with `i64` keys
sort       vec(T, v, le) stable(T, v, le) array(T, n, a, le) sorted(T, v, le) str_le(a, b) both(T, first, second, ref a, ref b)
list       push(T, l, x) pop(T, l) len(T, l) reverse(T, l) map(T, U, l, f) fold(T, A, l, start, f)
           each(T, l, run) free_all(T, l, drop) to_vec(T, l) of_vec(T, v)
option     Option(T): none, some(value); or(T, o, other)  is_some(T, o); Owned(T: Own) for linear T
io         stdin() stdout() reader(h) read_line(r) read_stdin() read_all(h) write_all(h, ref s)
           writer(h) put_line(w, s) finish(w) eprint_line(s) close(h) message(code) flush()
fs         read(path) write(path, ref s) append_text(path, ref s) open(path) create(path) exists(path)
           list(path) create_dir_all(path) remove(path) rename(from, to) join(dir, name) metadata(path)
env, time  env.args() env.var(name)  time.now() time.monotonic() time.sleep(ns) time.after(at, ns) rfc3339(ns)
random     from(seed) next(rng) below(n, rng, ..)  seed()  fill(n, b)
net        local(port) any(port) listen(a) accept(l) dial(host, port, wait_ns) set_timeouts(h, r, w)
           close_listener(l) udp(a) lookup(name, port) share_listener(l) finish_writing(h)
http       limits() open(h, limits) next(c) respond(w, r) text(status, body) add(headers, name, value)
           path(target) query(target, name) drop_headers(hs) drop_request(q) fetch(url, limits) serve(..)
json       parse(s) to_str(v) int/num/bool/str(v, name, other) items(T, v, name, read) object() put_str
hash       add(h, x)  of_bool  of_float  of_vec(T, v, f)  .. (for `derive (hash)`)
html, ui   el label attr text show number add each on render (WEB.md)
chan       new(T, room) send(T, ref s, x) recv(T, ref r) put clone_sender(T, ref s) close(T, s) drop(T, r)
par        fold(C, T, ref c, lo, hi, grain, start, fn(ref c: C, i: i64) => .., fn(a: T, b: T) => ..)
           fold_vec(A, T, ref v, grain, start, fn(i: i64, ref x: A) => .., join)  each, map, tabulate, sort
float,math float.print to_str to_fixed parse;  math.exp log pow sin cos atan2 pi
```

These have a table of their functions and an example each in [`LIBRARY.md`](LIBRARY.md): `deque`, `heap`, `set`, `intset`,
`ordmap` (containers); `encoding` (hex, base64), `url`, `regex`, `search` (words), `csv`, `toml`, `md` (Markdown), `diff`, `gzip`; `bigint`,
`decimal`, `calendar` (numbers and dates); `args` (command lines with `--help`), `log`, `path`, `uuid`, `semver` (programs);
`gen` (values for tests, when `derive (gen)` does not make the right ones), `model` (goes through every state of a protocol:
`model.check` says whether something holds in all, `model.reaches` whether one is reached, with a shortest way there).

**Axioms and laws.** The check report names `axioms used` (your own assumptions: aim for none, a false one proves
anything) and `library laws used` (trusted facts about builtins such as `Array.get_set_same`, `Bytes.get_hi`,
`vec.len_push`; fine to use, `auto` often takes them itself). Every declaration is re-checked by a second checker; an
`E26xx` other than `E2690` and `E2691` is a compiler bug.

## Diagnostics and what to change

| Code | What happened | Change |
|---|---|---|
| E0100, E0102 | grammar; `a < b < c` | two comparisons: `a < b && b < c` |
| E1001 | unknown name | declare it earlier, or `import` its file; `Type.ctor`; a module function needs its import |
| E1010, E2014 | proc call in a `fn`, type or ghost position | make the caller a `proc`; pass `fn` not `proc` to `free_all` and `update` |
| E1041 | `derive` misses a function for a field | add the word to the `derive` of that field's type, or write `T.eq` before |
| E1050 | a call needs a service that nothing gives | `needs S` after the caller's result type, or `provide S` around the call |
| E2001 | a hole `?` | write a term of the `goal` type |
| E2002 | type mismatch | compare `expected`/`actual`: missing type argument, or `Type` vs `Own` (`chan.put` vs `send`) |
| E2011, E2037 | recursion not shown to end | recurse on a part, add `decreases`, or use a `proc` |
| E2012 | ghost variable at run time | only in proofs; return `auto` instead of a hypothesis |
| E2021 | type of `match`/`if` unknown | annotate the `let` |
| E2035 | `auto` failed | the four patterns above |
| E2038 | proof too big for the kernel | split the function; `decreases 0` stops unfolding |
| E2061, E2062 | `?`: the result type has no such constructor; a value that nothing frees | the `let .. else` in the notes |
| E2050 | linear element `let`-bound or returned | lend it, match it in place, or `vec.swap`/`vec.remove` it |
| E2070 | a type or size left out that nothing says | write all arguments, as the hint shows, or the type of the `let` |
| E2501, E2502 | used after consuming | borrow first, consume last, use the returned value |
| E2503 | never consumed | drop, return or pass it on |
| E2504 | consumed on one branch only | consume on every branch |
| E2505 | consumed a `ref` | `Str.clone`, or take by value |
| E2508 | loop consumed an outer value | make it a loop variable |
| E2509 | lambda consumes or keeps a linear value | pass it as an argument of the function |
| E3005 | recursive data not linear | `: Own` |
| E3009 | type not known at run time | instantiate at a known type |
| E3060 | a page's own thread would wait for a channel | `spawn` a proc that waits, and get its results with `work.receive` |

## What Vow cannot do

- **Not caught by the checker:** overflow that only makes a number wrong (state a bound and prove it), an endless loop or
  recursion in a `proc`, too deep non-tail recursion (the program stops with `stack overflow`), deadlock (`std/model.vow` finds
  one in a model). Proofs prove what you state, and every index, divisor and free.
- No mutation, exceptions, early `return`, tuples, traits/interfaces, overloading, methods, stored pure functions
  (`fun.Proc` stores procs; `derive` stands in for some traits), `fn`s that call each other (procs can, in `rec { .. }`),
  universe polymorphism.
- Only `i64` and `f64` numbers (none unsigned; `std/bigint.vow` and `std/decimal.vow` are slower); strings are bytes; keys of
  hash maps are `Str` or `i64`, those of `std/ordmap.vow` anything.
- Native code is for Linux (x86-64, ARM64) and macOS (ARM64); `extern` works only in WebAssembly; sockets only natively; TLS
  is 1.3 only, and its cryptography has had no outside audit.
