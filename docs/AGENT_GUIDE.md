# Writing Vow: a guide for agents

What is needed to write Vow programs. Tests check every program here: a `vow` block passes `vow check` and prints its `// prints:` lines, a
`vow-error` block fails with the code on its first line. The full reference is [`LANGUAGE.md`](LANGUAGE.md).

## The loop

```sh
vow check prog.vow             # proofs and ownership; --json for diagnostics as data
vow run prog.vow -- ARG...     # check, build and run; the exit status is what main returns
vow build prog.vow -o prog     # for this machine; --target wasm, or web for a page
vow test                       # every `proc test.NAME(..) -> Bool` of the package, or of the files given
vow fmt prog.vow               # the one layout
vow guide vec                  # the functions of a library module with their types; vec.push: one of them
vow guide E2035                # what an error means, with a program that has it and its repair
vow query prog.vow --at 7:3    # type, goal and scope at a place
```

Write a function, check, correct the **first** error, check again. Where you do not know a term write `?`: E2001 answers with the type that is wanted and
what is in scope. Exit status: 0 ok, 1 errors in the program, 2 wrong use of the command (`vow run`: 125 does not check, 126 cannot start).

`vow query FILE --symbols` lists all declarations of a file, also of a library module with its laws and helpers. `vow fmt --light FILE` writes the short
forms of this guide wherever they mean the same, and `vow expand FILE` shows what they and `derive` stand for ([example](LANGUAGE.md#vow-lsp-and-vow-query)).

## A program

```vow
import "std/vec.vow";                       // imports come first; `Str`, `Array`, `i64`, `std.*` need none

type Item : Own { item(name: Str, qty: i64) } derive (free)   // `: Own`, because a field is owned

fn double(ref x: Item) -> i64 { x.qty * 2 } // `fn`: pure, always ends; `ref`: lent, not given away

proc total(ref v: vec.Vec(Item)) -> i64 {   // `proc`: may loop and do input and output
  for x in v with sum: i64 = 0 { sum + double(x) }   // the body gives the next `sum`, the loop the last one
}

proc main() {                               // or `proc main() -> i64`, for another exit status than 0
  let v = vec.push(vec.new(Item), Item.item("pear", 3));
  let v = vec.push(v, Item.item("fig", 4)); // `v` is a new variable; the old one is used up
  print_line($"total: {total(v)}");
  vec.free_all(v, Item.free);               // what is owned is used up exactly once
}
// prints: total: 14
```

- Declare before use. Procs that call each other go in one `rec { .. }`, and so do `fn`s, each with `decreases`. A `fn` contains no loop and calls no `proc`.
- A block is statements and then its value: `{ let x = 1; x + 1 }`. One that ends with `;` gives `Unit.unit`.
- `if`, `match`, `for` and `loop` as statements need no `;`. A `proc` without `-> T` gives `Unit`.
- An import adds no name in front: `import "lib.vow";` makes its `f` callable as `f`. In a package `app` every name of an imported file starts with
  `app.`, as in `fn app.parse(..)`.

## Write this, not that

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

## What need not be written

- **Types and sizes that the other arguments say**: `vec.push(v, x)` is short for `vec.push(Item, v, x)`. E2070 says which one is missing.
- **Proofs**: they are the last parameters, and `auto` finds them. Patterns leave them out, too.
- **`vec.at`, `Array.get`, `Str.byte`** are `v[i]`, `a[i]`, `s[i]`.
- **`Eq(Bool, c, true)`** is written `c` where a type stands. `where 0 <= i, i < n` after a result type, after `loop (..) -> R` or after the fields of a
  constructor demands these facts; `where ok: 0 <= i` gives the fact a name.
- **Types of the parameters of a lambda** in a call: `vec.fold(v, 0, fn(sum, ref x) => sum + x)`. The `ref` stays.

A name that is used in a type is a parameter itself, which calls leave out: `fn first(ghost n: i64, ref a: Array(i64, n)) -> i64 where 0 < n { a[0] }`.

## Types and operators

Arithmetic is on `i64`: a result of `+` `-` `*` that does not fit **stops the program**; `+%` `-%` `*%` wrap, and so does `+` in a condition. `u8` to `i32` and `usize` are ranges of it (`std/u8.vow`: `u8.check`, `u8.wrap`); `u64` and `i128` have the operators too, and stop. The others are `f64`, `Bool`, `Unit`, `Str` (owned bytes), `Array(T, n)`, `Bytes(n)`,
your own types, `vec.Vec(T)` and the other containers.

Operators from the loosest: `||`, `&&`, comparisons (`a < b < c` is an error), `+ -`, `*`, `!a -a`. For `f64` they are `+. -. *. /. <. <=. ==.` and so on.

- For your own types: `instance std.Ord(D) by derive` gives `<=`, `sort.vec(v)`, `ordmap.new(D, i64)` and `heap.new(D)`, `instance std.Add(D) { fn add(a, b) { .. } }` gives `+` (also `std.Equal`, `std.Sub`, `std.Mul`, `std.Show`); `fn f(..) where T: std.Ord` compares a `T` ([`LANGUAGE.md`](LANGUAGE.md#514-interfaces-and-instances)).
- Numbers: `std.min(a, b)`, `std.max(a, b)`, `std.abs(n)`. Bits: `i64.and(a, b)`, `i64.or`, `i64.xor`, `i64.shl`, `i64.shr_u`, `i64.shr_s`. `vow guide i64` has them all.
- `'a'` is the number 97, so `s[i] == 'a'` compares a byte. `n in 1..=12` and `c in 'a'..='z'` test a range, `c in "+-*/"` one of several bytes.
- Floats: `1.0`, `2.5e-3`; `f64.from_i64(n)`, `f64.to_i64(x)`, `f64.sqrt(x)`; `float.parse` and `float.to_fixed` are in `std/float.vow`, `math.sin` in `std/math.vow`.

## Data types, match, errors as values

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

## Ownership in one page

`Str`, `Array`, `Bytes`, vectors, maps, files, channels and every type `: Own` have one owner and are **used up exactly once on every path**. Nothing is freed by itself.

| To | Do |
|---|---|
| use up | pass to a parameter without `ref`, return, store in a constructor, take apart with `match` or `let p(x, y) = v;`, make it a loop variable or a `continue`/`break` argument |
| free | `Str.drop(s)`, `Array.drop(a)`, `T.free(x)`, `vec.free_all(v, T.free)`, `vec.drop(v)` for numbers, `map.free(m, T.free)` |
| only look | pass to a `ref` parameter, `a[i]`, `x.field`, `$"{s}"`, `print_line(s)` |
| copy | `Str.clone(s)`, `T.clone(x)` |
| change | give it to the function and take the result: `let v = vec.push(v, x);` |

- Look first, use up last (E2501, E2502). `Str.concat(s, s)` lends and uses up at once: E2507.
- All arms of an `if` or `match` use up the same outer variables (E2504).
- A loop body cannot use up an outer variable (E2508), except in the value of a `break(..)`, after which it does not run again. Make it a variable of the loop.
- What a call reads of a value that it also uses up is read first: `vec.set(v, i, 2 * v[i])`.
- What a function got as `ref` it can read, lend and match, not store or free (E2505). `-> ref Str` returns a part of it, `Str.clone(x)` a copy.
- A `ref` argument is a variable, a field, an element or a literal (E2506): a new `Str` needs a name first.
- `let x = v[i];` names an owned element, for as long as `v` is not used up (E2510); `vec.remove` takes it out.
- A lambda may lend an outer variable, not use it up (E2509).

```vow-error
// expect: E2503
proc main() { let s = $"{6 * 7}"; print_line(s); }
```

## Proofs: what `auto` does for you

An index demands `0 <= i` and `i < n`, a divisor `b != 0`. `auto` proves such facts from

- the conditions of the `if`s around: every part of an `&&`, and in an `else` the negations of an `||`,
- the bounds of a `for`, `where` of the function and of the loop, and conditions in the types of values whose fields you read,
- `let` definitions, the arm of a `match`, and laws like `0 <= Str.len(s)`.

It decides what follows about `+ - *` (modulo 2^64), division by literals and positive numbers, `min`, `max`, masks and shifts. It also
proves equations of any type, opens recursive functions, looks at the cases of `if` and `match`, and does induction. Of the result of a `proc` or a loop it knows only its type.

### When it fails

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

The last line is the case that was forgotten. Then, in this order:

1. **A huge number in it: a sum wraps.** Compare a difference, `i < Str.len(s) - 1`, or bound the number first, `i <= 1000000 && ..`. For two indexes `i + j < n` write
   `0 <= j && j < n - i`.
2. **Test the missing fact**: `if 0 <= i && i < n { a[i] } else { .. }`. This is right for everything that comes from outside, and for the result of a loop.
3. **Demand it from the caller**, who writes nothing for it: `fn get(n: i64, ref a: Array(i64, n), i: i64) -> i64 where 0 <= i, i < n { a[i] }`.
4. **In a loop, state it** after `where`. A `for` knows its bounds without it, a `loop` knows nothing else.
5. **Bind a lemma** about a function: `ghost let _ = vec.len_set(v, i, x);`.

An impossible case means that `auto` lacks a fact, not that the code is wrong.

### Facts in types

What a function promises goes into its result type, and whoever has the value has the fact. A number with a fact is used like any number:

```vow
import "std/option.vow";

type Below(n: i64) = i64 where self in 0..n
type Month = i64 where self in 1..=12

fn clamp(n: i64, x: i64) -> Below(n) where 0 < n { if x < 0 { 0 } else if x < n { x } else { n - 1 } }   // each proved to be below `n`
fn nearest(n: i64, ref a: Array(i64, n), x: i64) -> i64 where 0 < n { a[clamp(n, x)] }
fn month_or_1(n: i64) -> Month { match Month.check(n) { some(m) => m, none => 1 } }   // `check` tests what comes from outside
```

With several constructors or fields the facts stand after the fields: `type Found(n: i64) { at(i: i64) where ok: 0 <= i && i < n, missing }`.

### Recursion

A `fn` that calls itself on a part of a data value needs nothing. Otherwise it needs a measure that falls and stays at least 0, `decreases n` (E2011, E2037). A `proc` needs
none.

A lemma is a `fn` whose result is a fact. **Write it with `{ auto }` first**: that opens the function and proves by induction.

```vow
fn half(n: i64) -> i64 decreases n { if n <= 1 { 0 } else { half(n - 2) + 1 } }

fn half_lo(n: i64) -> 0 <= half(n) && half(n) <= n where 0 <= n { auto }

fn pick(n: i64, ref a: Array(i64, n), x: i64) -> i64 where 0 <= x {
  let k = half(x);
  if k < n { a[k] } else { -1 }              // `0 <= k` from `half_lo`
}
```

- `auto` finds a lemma about `f` that is named `f_..` and declared before its use. Any other needs `ghost let _ = lemma(x);`.
- State both bounds, as here. With `0 <= half(n)` alone the sum `half(n - 2) + 1` may not fit.
- With an accumulator, state the lemma for every value of it and not for the first one.
- When it fails, read the end of the message. "Is false when" is a counterexample; "cannot exclude" may be a missing fact. Paste a lemma that "`auto` proves".
- In a proof write `match f(x) { .. }`: each arm knows what `f(x)` is.

Never write an `axiom` to get through: a false one proves everything. The report of `vow check` names those that are used.

## Loops and invariants

**Write a `for`** to go through numbers or elements. It stands in a `proc`; in a `fn` use `vec.fold` or recursion.

```vow
import "std/vec.vow";

proc index_of(ref v: vec.Vec(i64), x: i64) -> i64 {
  for i in 0..vec.len(v) with at: i64 = -1 { if v[i] == x { break(i) } else { at } }   // `v[i]` needs no test
}

proc double(v: vec.Vec(i64)) -> vec.Vec(i64) {
  let n = vec.len(v);
  for i in 0..n with w: vec.Vec(i64) = v where vec.len(w) == n { vec.set(w, i, 2 * w[i]) }
}
```

`0..n` ends before `n`, `0..=n` with it; both ends are computed once. The body gives the value after `with` for the next round, or `continue(w)` does, and `break(w)`
ends the loop with it. Without `with` they are `continue()` and `break()`. An owned element `x` of `for x in v` is lent.

**Write a `loop`** for the rest: another step than 1, an end that moves, several values that change, or going on until something happens.

```text
loop (x: A = init, ..) -> R where fact, .. { body }
```

Each way through the body ends with `continue(new values)` or `break(result)`. **A loop forgets every fact about its variables but those after `where`**, and in a `for` the bounds.
They are proved at the start and at every `continue`. After the loop only the type `R` is known: test the result, or put the fact into a result type.

The usual ones are `0 <= i` for an index that goes up, `i <= n` to know the end, `0 <= lo, lo <= hi, hi <= n` for two ends, and `1 <= k, k <= n - i` for the length of a piece at `i`.

```vow
type Found(n: i64) { at(i: i64) where ok: 0 <= i && i < n, missing }

proc search(n: i64, ref a: Array(i64, n), key: i64) -> Found(n) where 0 <= n {
  loop (lo: i64 = 0, hi: i64 = n) -> Found(n) where 0 <= lo, lo <= hi, hi <= n {
    if lo < hi {
      let mid = lo + i64.div(hi - lo, 2);    // not (lo + hi) / 2: that sum may not fit
      let x = a[mid];
      if x == key { break(Found.at(mid)) }
      else if x < key { continue(mid + 1, hi) }
      else { continue(lo, mid) }
    } else { break(Found.missing()) }
  }
}
```

A piece of a text, with a loop in a loop. The inner result is tested, since only its type is known:

```vow
import "std/text.vow";

// "aaabb" is "3a2b".
proc runs(ref s: Str) -> Str {
  loop (i: i64 = 0, out: Str = "") -> Str where 0 <= i {
    if i < Str.len(s) {
      let c = s[i];
      let k = for k in 1..Str.len(s) - i with n: i64 = 1 { if s[i + k] == c { k + 1 } else { break(n) } };
      let out = text.push_byte(std.push_i64(out, k), c);
      if 1 <= k && k <= Str.len(s) - i { continue(i + k, out) } else { break(out) }
    } else { break(out) }
  }
}
proc main() { std.print_line(runs("aaabb")); }
// prints: 3a2b
```

**The stack.** A loop, a call in tail position and one directly under a constructor, `cons(x, f(rest))`, take none. Any other recursion takes stack for its depth: a few hundred
thousand calls natively, about ten thousand in WebAssembly. For something as deep as the input is long write a loop, or pass along what is built.

## Strings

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
  let joined = for x in v with out: Str = "" { text.push_byte(Str.concat(out, x), '|') };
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

Literals have `\n \t \r \0 \\ \" \xHH \u{e9}`; in `$"..."` a brace is `{{`. `r"\d+"` has no escapes, `"""` begins a text of several lines. `s[i]` is a byte, 0 to 255.

## Containers

| Type | For | Module |
|---|---|---|
| `Array(T, n)` | a size that is known; numbers and other copyable `T` | built in: `Array.new(n, x)`, `Array.set(a, i, x)`, `a[i]`, `Array.drop(a)` |
| `vec.Vec(T)` | anything that grows | `std/vec.vow` |
| `map.Map(V)`, `intmap.Map(V)` | values by a `Str` or an `i64` | `std/map.vow`, `std/intmap.vow` |
| `set.Set`, `intset.Set` | what was seen | `std/set.vow`, `std/intset.vow` |
| `ordmap.Map(K, V)`, `heap.Heap(T)` | any key in order; the next one of many. `ordmap.new()`, `ordmap.set(m, k, x)`, `ordmap.get(m, k, 0)`. The order is that of the type of the keys (`std.Ord`); `ordmap.Map(K, V, le)` and `ordmap.new(le)` have another one | `std/ordmap.vow`, `std/heap.vow` |
| `deque.Deque(T)`, `list.List(T)` | queues; lists for proofs | `std/deque.vow`, `std/list.vow` |
| `Bytes(n)`, `I32s`, `I16s`, `F32s`, `simd.u8x16` | bytes, narrow numbers, many at once | built in, `std/simd.vow` ([`VECTORS.md`](VECTORS.md)) |

```vow
import "std/map.vow";
import "std/sort.vow";
import "std/text.vow";

type Word : Own { word(text: Str, n: i64) } derive (free)

// The most frequent first, and equal ones by name.
fn before(ref a: Word, ref b: Word) -> Bool {
  if a.n == b.n { sort.str_le(a.text, b.text) } else { b.n < a.n }
}

proc main() {
  let words = text.to_vec(text.words("pear fig pear plum fig pear"));
  let m = vec.fold(words, map.new(i64), fn(m, ref w) => map.update(m, w, 0, fn(n) => n + 1));
  print_line(map.get(m, "pear", 0));                     // 0 when it is not there
  let v = map.fold(m, vec.new(Word), fn(v, ref k, n) => vec.push(v, Word.word(Str.clone(k), n)));
  let v = sort.vec(v, before);                           // `sort.vec(v)` takes the order of the type; `sort.stable` keeps equal ones in place
  vec.each(v, proc(i, ref w) => print_line($"{i + 1}. {w.text} {w.n}"));
  vec.free_all(v, Word.free);
  map.free(m, fn(n) => Unit.unit);
  vec.free_all(words, Str.drop);
}
// prints: 3
// prints: 1. pear 3
// prints: 2. fig 2
// prints: 3. plum 1
```

**Owned values in a map.** `map.look(m, key, other, fn(ref v) => ..)` reads one without taking it out, when the result may be copied. `map.insert` and `map.remove` give back what was there:

```vow
import "std/map.vow";

// The value at `key`, copied.
fn copy_of(ref m: map.Map(Str), ref key: Str) -> option.Owned(Str) {
  match map.find(m, key) { absent => option.Owned.none(), at(i) => option.Owned.some(Str.clone(m.values[i])) }
}

fn put(m: map.Map(Str), ref key: Str, value: Str) -> map.Map(Str) {
  match map.insert(m, Str.clone(key), value) { fresh(m) => m, replaced(m, old) => { Str.drop(old); m } }
}
```

**Functions as arguments** are a `fn`, a `proc` or a lambda. The parameter is written `f: (x: i64) -> i64`, or `run: proc(x: i64) -> Unit`. To store, return or choose them there is
`std/fun.vow`: a `fun.Proc(A, R)` owns one value, its environment, and takes one argument.

```vow
import "std/vec.vow";
import "std/fun.vow";

// What is owned goes into the environment; what is copied, such as a number, the body may use from outside.
proc prefix(s: Str) -> fun.Proc(Str, Str) {
  fun.new(s, proc(ref s: Str, a: Str) => { let r = $"{s}{a}"; Str.drop(a); r }, Str.drop)
}

proc main() {
  let v = vec.push(vec.push(vec.new(fun.Proc(Str, Str)), prefix("hello ")), prefix("bye "));
  vec.each(v, proc(i, ref f) => std.print_line(fun.call(f, "you")));
  vec.drain(v, proc(f) => fun.drop(f));
}
// prints: hello you
// prints: bye you
```

A `fun.Once(A, R)` (`fun.once`, `fun.run`, `fun.drop_once`) is called at most once and may use its environment up.

## Input and output: a command line tool

Every failure is a value: `io.Text` (`ok(s)`), `io.Value` (`ok(n)`), `io.Done` (`ok`), `io.Open` (`ok(h)`), each with `error(code)`. `io.message(code)` is the text of an error.

```vow
// `vow run count.vow -- FILE WORD`: how many lines of FILE contain WORD.
import "std/fs.vow";
import "std/env.vow";

proc count(ref path: Str, ref word: Str) -> io.Value {
  let h = fs.open(path)?;                                         // an error is the result of `count`
  loop (r: io.Reader = io.reader(h), n: i64 = 0) -> io.Value {     // the reader owns the file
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
  let ok(args) = env.args() else { error(code) => code };    // a text.List, without the program's name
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

A whole file is `fs.read(path)` and `fs.write(path, s)`, the whole standard input `io.read_stdin()`, and line by line `match io.stdin() { ok(h) => .. io.reader(h) .. }`. To write
much, use `io.writer(h)`, `io.put_line(w, s)` and `io.finish(w)`. For flags and `--help` there is `std/args.vow`.

## An HTTP server

Each request comes with an `http.Waiting`, which only an answer uses up. State that requests share is in a cell (see Threads).

```vow
// `vow run server.vow -- 8080`
import "std/http.vow";
import "std/env.vow";
import "std/shared.vow";

fn Hits() -> Own { shared.Cell(i64) }

proc answer(hits: Hits(), w: http.Waiting, q: http.Request) -> http.Turn(Hits()) {
  let path = http.path(q.target);                            // and `q.method`, `q.headers`, `q.body`
  let r = match path {
    "/hit" => {
      let n = shared.use(hits, 1, proc(n, k) => shared.Did.did(n + k, n + k));
      http.text(200, $"{n}\n")
    }
    "/hello" => match http.query(q.target, "name") {
      some(name) => http.text(200, http.put("hello ", name)),
      none => http.text(400, "no name\n"),
    }
    _ => http.text(404, "not found\n"),
  };
  Str.drop(path);
  http.drop_request(q);
  http.Turn.go(Hits(), hits, http.respond(w, r))
}

proc leave(hits: Hits()) { shared.drop(hits, proc(n) => Unit.unit) }

proc serve(l: net.Listener) -> io.Done {
  let hits = shared.new(0);
  let r = http.serve_with(Hits(), Hits(), l, 4, http.limits(), hits, proc(ref h: Hits()) => shared.clone(h), answer, leave);
  leave(hits);
  r
}

proc main() -> i64 {
  let ok(args) = env.args() else { error(code) => code };
  let port = text.nth(args, 0, "");
  text.drop_list(args);
  let n = option.or(text.parse_i64(port), -1);
  Str.drop(port);
  let ok(l) = net.listen(net.local(n)) else { error(code) => { io.eprint_line("usage: server PORT"); 2 } };
  match serve(l) { ok => 0, error(code) => { io.eprint_line(io.message(code)); 1 } }
}
```

- Without shared state: `http.serve(l, threads, http.limits(), answer)`, where `answer(w, q)` returns `http.Step.go(http.respond(w, r))`.
- JSON: `http.json(200, json.write(x, T.to_json))` and `json.read(q.body, T.from_json)`. HTML: `http.html(200, s)`.
- `net.local(port)` is 127.0.0.1, `net.any(port)` every address.
- A client: `http.fetch(url, http.limits())` gives `ok(r)`, with `r.status` and `r.body`, or `error(code)`, whose text is `tls.message(code)`. It takes `https://`, too.
- HTTPS as a server: `http.serve_secure` with `tls.identity(chain_file, key_file)` ([`TLS.md`](TLS.md)).

## A page in the browser

A page is `init`, `update` and `view` over a state of your own. The three exports are always the same. Build it with `vow build page.vow --target web -o site` and serve the directory.

```vow
import "std/ui.vow";

type Model : Own { model(count: i64) }
type Msg { add(n: i64), reset }          // messages are copied: no strings

fn view(ref s: Model) -> html.Node(Msg) {
  let e = html.add(html.el(Msg, "main"), html.number(html.el(Msg, "p"), s.count));
  html.add(e, html.on(html.label(Msg, "button", "One more"), "click", Msg.add(1)))
}

proc init(ref data: Str, ref url: Str) -> ui.Step(Model, Msg) { ui.done(Model.model(0)) }

proc update(s: Model, m: Msg, ref input: ui.Input) -> ui.Step(Model, Msg) {
  ui.done(s with { count = match m { add(n) => s.count + n, reset => 0 } })   // `input.text`: what was typed
}

proc free(s: Model) { match s { model(count) => Unit.unit } }

export proc page.start(data: Str, url: Str) -> ui.Page(Model, Msg) { ui.start(data, url, init) }
export proc page.step(p: ui.Page(Model, Msg), event: Str) -> ui.Page(Model, Msg) { ui.step(p, event, update, view) }
export proc page.stop(p: ui.Page(Model, Msg)) { ui.stop(p, free) }

proc main() {                     // `vow run` shows a view
  let s = Model.model(2);
  let e = view(s);
  print_line(html.render(e));
  html.free(e);
  free(s);
}
// prints: <main><p>2</p><button>One more</button></main>
```

To test `update`, call it with `let input = ui.Input.input("", 0, 0, 0);`, free that with `match input { input(text, n, x, y) => Str.drop(text) }`, take the result apart with `match step { step(s, effects) => .. }` and free the effects with
`vec.free_all(effects, fn(e) => ui.free_effect(e))`. Requests, timers, storage and addresses are effects that are added to a step: `ui.fetch`, `ui.after`, `ui.store`, `ui.go`. The server's side
is `std/site.vow`. All of it is in [`WEB.md`](WEB.md).

## Threads

- **`par let a = f(x), b = g(y);`** runs the calls at the same time and waits for all. It means the two `let`s in order. A branch may not use an earlier result.
- **`spawn f(owned, args);`** starts a `proc` that returns `Unit`. Threads talk over channels (`std/chan.vow`) or use one value in turn (`std/shared.vow`).
- **`std/par.vow`** has folds, maps and sorting over many threads.
- **`std/task.vow`** has many calls that wait: `task.all(n, limit, proc(i) => ..)` gives the results in order, and there are `task.race`, `task.retry` and `task.each`. A `task.Stop`
  ends waits: `task.new_for(ns)`, lent to `task.sleep`, `task.recv`, `net.dial_until`, `http.fetch_until`, and freed with `task.drop`.

Deadlock is possible: never use a cell inside of a `shared.use` of the same cell, and take several in one order. `std/order.vow` has pools, pipelines, servers and locks that cannot (`order.pool`, `order.serve`, `order.run`). `vow test FILE --schedules 1000` tries many orders of the threads.

```vow
import "std/shared.vow";
import "std/chan.vow";

proc square(n: i64, sum: shared.Cell(i64), done: chan.Sender(i64)) {
  // The proc gets the value and `n * n`, and returns the new value and a result.
  let before = shared.use(sum, n * n, proc(s, x) => shared.Did.did(s + x, s));
  shared.drop(sum, proc(s) => Unit.unit);
  chan.put(done, n);                  // `chan.put`: values that are copied; else `chan.send`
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

In WebAssembly threads are workers. A page needs two headers, which `std/site.vow` sends. Its own thread may not wait: `chan.recv` in `update` is E3060, and `work.receive` of
`std/work.vow` brings the results instead. `par let` runs in order there unless the program is built with `--threads`. More in [`THREADS.md`](THREADS.md).

## Tests and packages

A test is a `proc test.NAME(..) -> Bool`. `vow test FILE..` runs those of each file, without a file those of the package. With parameters it has to hold for all values: 200 are
made, and the smallest that fails is shown. Imports of the file to test are relative to the importing file: `import "../lib.vow";`.

```vow
import "std/fake.vow";
import "std/gen.vow";
type Even { even(n: i64) where even: i64.rem(n, 2) == 0 } derive (show, gen)   // an owned type: `free` too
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

**Services.** `needs S` after the result type says what a proc asks of the world: `fs.Files`, `time.Clock`, `random.Random`, `env.Env`, `log.Logger`, `http.Web`, or your own
`service S { op(x: i64) -> i64 = real }`. Its callers need `S` too (E1050), up to a `provide` or to `main`, which gets the real one. `std/fake.vow` has fakes: `fake.clock.new(0)`,
`fake.clock.move(c, ns)`, `provide time.Clock = fake.clock(c) { .. }`. `provide S { op(x) => e } { .. }` writes one in place.

```sh
vow new app                        # vow.pkg, app.vow, main.vow, tests.vow
vow add geom --path ../geom        # or --git https://host/geom.git --rev <40 hex digits>
vow effects main.vow               # what it and each package reach: files, network, clock, ..
```

`import "pkg:geom/area.vow";` names a dependency. A line `allow output clock` in `vow.pkg` refuses a program that reaches more. For JavaScript there are `export fn`, and `extern proc p(a: i64, ref s: Str) -> Unit = "module" "name";`
for a function of the host ([`WEB.md`](WEB.md#a-module-for-javascript)).

## C

A package with the line `ffi` in its `vow.pkg` calls C, and a dependency that does needs `ffi` at the end of its `dep` line ([`FFI.md`](FFI.md)):
`extern "C" proc p.abs(n: c.int) -> c.int = "c" "abs";`

- The caller proves that a number fits: `c.int` takes -2147483648 to 2147483647. Nothing proves what C does, so test what it gives with `if`.
- `extern "C" type p.Db;` is a handle of C: it has one owner and is freed once.
- `vow build FILE --emit obj|lib|shared` makes a library of the `export`s, with a header. The names in C start with that of the source file. The `where` of an `export` is
  tested when the host calls it.

## The library

The library is in the compiler; there are no files of it to look for. `vow guide std/vec.vow` prints the functions of a module as here, `vow guide vec.push` one of them. A call leaves out
the `ghost` types and the proofs.

```text
// Always there
fn Str.len(ref s: Str) -> i64
fn Str.eq(ref a: Str, ref b: Str) -> Bool
fn Str.concat(a: Str, ref b: Str) -> Str  // joins; `a` is used up
fn Str.clone(ref s: Str) -> Str
fn Str.drop(s: Str) -> Unit
fn std.append(out: Str, s: Str) -> Str  // joins and frees both
fn std.push_i64(s: Str, n: i64) -> Str  // appends a number
proc std.print_line(s: Str) -> Unit  // prints and frees; `print_line(x)` only looks
// `import "std/text.vow";`
fn text.trim(ref s: Str) -> Str
fn text.slice(ref s: Str, from: i64, to: i64) -> Str  // cut to the length
proc text.split(ref s: Str, ref separator: Str) -> text.List
proc text.lines(ref s: Str) -> text.List
proc text.words(ref s: Str) -> text.List
proc text.to_vec(l: text.List) -> vec.Vec(Str)
proc text.join(ref l: text.List, ref separator: Str) -> Str
proc text.length(ref l: text.List) -> i64
proc text.nth(ref l: text.List, i: i64, other: Str) -> Str
proc text.drop_list(l: text.List)
fn text.find(ref s: Str, ref what: Str, from: i64) -> option.Option(i64)
fn text.find_byte(ref s: Str, b: i64, from: i64) -> option.Option(i64)
fn text.contains(ref s: Str, ref what: Str) -> Bool
fn text.starts_with(ref s: Str, ref what: Str) -> Bool
fn text.ends_with(ref s: Str, ref what: Str) -> Bool
fn text.parse_i64(ref s: Str) -> option.Option(i64)
fn text.push_byte(s: Str, b: i64) -> Str
fn text.lower_byte(b: i64) -> i64
// `import "std/vec.vow";`
fn vec.new(ghost T: Own) -> vec.Vec(T)
fn vec.len(ghost T: Own, ref v: vec.Vec(T)) -> i64
fn vec.push(ghost T: Own, v: vec.Vec(T), x: T) -> vec.Vec(T)
fn vec.at(ghost T: Own, ref v: vec.Vec(T), i: i64) -> ref T where 0 <= i, i < vec.len(v)  // write `v[i]`
fn vec.set(ghost T: Type, v: vec.Vec(T), i: i64, x: T) -> vec.Vec(T) where 0 <= i, i < vec.len(v)
fn vec.pop(ghost T: Own, v: vec.Vec(T)) -> vec.Taken(T) where 0 < vec.len(v)
type vec.Taken(T: Own) : Own { taken(rest: vec.Vec(T), value: T) }
fn vec.remove(ghost T: Own, v: vec.Vec(T), i: i64) -> vec.Removed(T, vec.len(v) - 1) where lo: 0 <= i, i < vec.len(v)  // `removed(rest, value)`
fn vec.exchange(ghost T: Own, v: vec.Vec(T), i: i64, j: i64) -> vec.Vec(T) where 0 <= i, i < vec.len(v), 0 <= j, j < vec.len(v)
fn vec.fold(ghost T: Own, ghost A: Own, ref v: vec.Vec(T), start: A, f: (acc: A, ref x: T) -> A) -> A
proc vec.each(ghost T: Own, ref v: vec.Vec(T), run: proc(i: i64, ref x: T))
fn vec.free_all(ghost T: Own, v: vec.Vec(T), drop: (x: T) -> Unit) -> Unit decreases vec.len(v)
proc vec.drain(ghost T: Own, v: vec.Vec(T), run: proc(x: T))
fn vec.drop(ghost T: Type, v: vec.Vec(T)) -> Unit
// `import "std/map.vow";`, and `std/intmap.vow` with `key: i64`
fn map.new(ghost V: Own) -> map.Map(V)
fn map.len(ghost V: Own, ref m: map.Map(V)) -> i64
fn map.has(ghost V: Own, ref m: map.Map(V), ref key: Str) -> Bool
fn map.get(ghost V: Type, ref m: map.Map(V), ref key: Str, other: V) -> V
fn map.look(ghost V: Own, ghost A: Type, ref m: map.Map(V), ref key: Str, other: A, f: (ref value: V) -> A) -> A
fn map.set(ghost V: Type, m: map.Map(V), ref key: Str, value: V) -> map.Map(V)
fn map.update(ghost V: Type, m: map.Map(V), ref key: Str, start: V, f: (value: V) -> V) -> map.Map(V)
fn map.insert(ghost V: Own, m: map.Map(V), key: Str, value: V) -> table.Inserted(Str, V)  // `fresh(m)`, `replaced(m, old)`
fn map.remove(ghost V: Own, m: map.Map(V), ref key: Str) -> table.Removed(Str, V)  // `missing(m)`, `removed(m, key, value)`
fn map.fold(ghost V: Own, ghost A: Own, ref m: map.Map(V), start: A, f: (acc: A, ref key: Str, ref value: V) -> A) -> A
proc map.each(ghost V: Own, ref m: map.Map(V), run: proc(ref key: Str, ref value: V))
fn map.free(ghost V: Own, m: map.Map(V), drop: (value: V) -> Unit) -> Unit
// `import "std/sort.vow";`, `std/option.vow`
fn sort.vec(ghost T: Own, v: vec.Vec(T), le: sort.Compare(T) by std.Ord.le) -> vec.Vec(T)  // `sort.vec(v)`, or `sort.vec(v, le)`
fn sort.stable(ghost T: Own, v: vec.Vec(T), le: sort.Compare(T) by std.Ord.le) -> vec.Vec(T)
fn sort.str_le(ref a: Str, ref b: Str) -> Bool
type option.Option(T: Type) { none, some(value: T) }
fn option.or(ghost T: Type, o: option.Option(T), other: T) -> T
type option.Owned(T: Own) : Own { none, some(value: T) }
// `import "std/fs.vow";`, `std/io.vow`, `std/env.vow`
proc fs.read(ref path: Str) -> io.Text
proc fs.write(ref path: Str, ref s: Str) -> io.Done
proc fs.open(ref path: Str) -> io.Open
proc fs.exists(ref path: Str) -> Bool
proc fs.list(ref path: Str) -> fs.Names
type fs.Names : Own { ok(names: text.List), error(code: i64) }
proc env.args() -> fs.Names
proc env.var(ref name: Str) -> env.Var
type env.Var : Own { value(s: Str), missing, error(code: i64) }
proc io.read_stdin() -> io.Text
proc io.stdin() -> io.Open
proc io.reader(h: io.Handle) -> io.Reader
proc io.read_line(r: io.Reader) -> io.Line
type io.Line : Own { line(r: io.Reader, s: Str), end(r: io.Reader), error(r: io.Reader, code: i64) }
proc io.close_reader(r: io.Reader) -> io.Done
proc io.eprint_line(s: Str)  // to standard error, and frees `s`
fn io.message(code: i64) -> Str
type io.Text : Own { ok(s: Str), error(code: i64) }
type io.Done { ok, error(code: i64) }
type io.Value { ok(value: i64), error(code: i64) }
// `import "std/json.vow";`; by hand with `json.parse`, `json.int(v, "age", 0)` and the others of `vow guide json`
proc json.write(ghost T: Own, ref x: T, to: proc(ref x: T) -> json.Value) -> Str  // `json.write(x, T.to_json)`
proc json.read(ghost T: Own, ref s: Str, from: proc(ref v: json.Value) -> json.As(T)) -> json.As(T)  // `json.read(s, T.from_json)`
type json.As(T: Own) : Own { ok(value: T), error(why: Str) }
```

| Module | For |
|---|---|
| `list`, `set`, `intset`, `deque`, `heap`, `ordmap`, `fun` | containers and stored functions |
| `float`, `math`, `bigint`, `decimal`, `calendar`, `time`, `random` | numbers, dates, clocks |
| `encoding` (hex, base64), `url`, `regex`, `search`, `csv`, `toml`, `md`, `diff`, `gzip`, `semver`, `uuid`, `path` | text and formats |
| `net`, `http`, `tls`, `html`, `ui`, `site`, `work` | the network and pages |
| `chan`, `shared`, `par`, `task` | threads |
| `args` (command lines with `--help`), `log` | programs |
| `sqlite`, `postgres`, `redis`, `kv`, `query` | databases; a query of `query` that does not fit the schema does not compile |
| `gen`, `fake`, `fake_http`, `model` | tests; `model` goes through every state of a protocol |

[`LIBRARY.md`](LIBRARY.md) has an example of each, [`COOKBOOK.md`](COOKBOOK.md) thirty whole programs.

## Diagnostics and what to change

The first error counts; later ones often follow from it. When its message is not enough, `vow guide CODE` has a program with that error and its repair: for E0100, E0102, E1001, E1010,
E2001, E2002, E2011, E2012, E2014, E2035, E2037, E2050, E2070, E2501 to E2506, E2508 to E2510 and E2553. The others that come up:

| Code | What happened | Change |
|---|---|---|
| E1041 | `derive` lacks a function for a field | the same word in the `derive` of that field's type |
| E1050 | a service that nothing gives | `needs S` after the result type, or `provide S = ..` around the call |
| E2015 | a `proc` where a `fn` is wanted | `vec.drain` for `vec.free_all`, `vec.each` for `vec.fold`, or declare a `fn` |
| E2021 | the type of a `match` or `if` is not known | `let x: T = ..` |
| E2029 | `ref` on a type that is copied | leave the `ref` out |
| E2038, E2691 | a function too large to check | split it |
| E2061, E2062 | `?` without a place for the error, or before something that has no `free` | the `let .. else` of the message |
| E2081 | `_` stands for a constructor with an owned field | write those arms out, or `other => ..` and use `other` up |
| E3060 | a page's own thread would wait | `spawn`, and `work.receive` |

## What Vow cannot do

- **Not caught:** a condition whose sum wraps (`start + nights <= 365` holds for the largest `start`: bound each number first), a loop or `proc` that never ends, recursion that is too deep (the program stops with `stack overflow`), deadlock.
- **Not there:** assignment, exceptions, `return`, tuples, two functions with one name, methods.
- **Strings** are bytes. Keys of hash maps are `Str` or `i64`; `std/ordmap.vow` takes any.
- **Targets:** Linux and macOS, each on x86-64 and ARM64, Windows on x86-64, and WebAssembly. Sockets and `extern "C"` only natively, `extern` without `"C"` only in WebAssembly.
- **TLS** is 1.3 only, and nobody outside has audited its cryptography.
