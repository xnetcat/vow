# The errors that come up most

For each code a program that has the error, and the same program repaired. `vow guide E2035` prints one of these parts. All codes, each with one line,
are in the [reference](LANGUAGE.md#11-diagnostics).

## E0100: something the grammar does not allow

The parser says what it expected at that place. Often it is syntax of another language: Vow has no `return`, no
`while`, no assignment, and `if` always has an `else` when its value is used.

```vow-error
// expect: E0100
fn largest(a: i64, b: i64) -> i64 {
  if a < b { return b; }
  a
}
```

The last expression of a block is its value, and `if` is an expression:

```vow
fn largest(a: i64, b: i64) -> i64 { if a < b { b } else { a } }
```

## E0102: a chain of comparisons

`a < b < c` would compare a `Bool` with a number.

```vow-error
// expect: E0102
fn is_digit(b: i64) -> Bool { '0' <= b <= '9' }
```

```vow
fn is_digit(b: i64) -> Bool { '0' <= b && b <= '9' }
```

## E1001: an unknown name

Declarations are read in order, so a function is declared before it is used. A name of the library needs its import, except those of `Str`, `Array`,
`Bytes`, `i64`, `f64` and `std`. An import adds no name in front: what `lib.vow` calls `f` is `f`, not `lib.f`.

```vow-error
// expect: E1001
fn area(side: i64) -> i64 { square(side) }
fn square(n: i64) -> i64 { n * n }
```

```vow
fn square(n: i64) -> i64 { n * n }
fn area(side: i64) -> i64 { square(side) }
```

In an expression a constructor has its type in front, in a pattern it has not:

```vow-error
// expect: E1001
type Shape { dot, square(side: i64) }
fn unit() -> Shape { square(1) }
```

```vow
type Shape { dot, square(side: i64) }
fn unit() -> Shape { Shape.square(1) }
fn side(s: Shape) -> i64 { match s { dot => 0, square(n) => n } }
```

## E1003: a name that is taken

A name is declared once in a program, and the names of the library are taken in every program, also those of a module that it does not import.

```vow-error
// expect: E1003
fn heap.len(n: i64) -> i64 { n }
```

Import `std/heap.vow` and use what is there, or choose another name. Only the names that the library has are taken, and not all that begin with `heap.`:

```vow
fn my_heap.len(n: i64) -> i64 { n }
fn heap.weight(n: i64) -> i64 { my_heap.len(n) }
```

## E1010: a loop, or a call of a proc, where only pure code may be

A `fn` always ends and has no effects, which is why it may stand in types and proofs. It has no loops and calls no
`proc`.

```vow-error
// expect: E1010
fn sum_to(n: i64) -> i64 {
  loop (i: i64 = 0, sum: i64 = 0) -> i64 { if i < n { continue(i + 1, sum + i) } else { break(sum) } }
}
```

If nobody needs the function in a type or a proof, it is a `proc`:

```vow
proc sum_to(n: i64) -> i64 {
  loop (i: i64 = 0, sum: i64 = 0) -> i64 { if i < n { continue(i + 1, sum + i) } else { break(sum) } }
}
```

## E2001: a hole

`?` stands for a part that is still missing. The message is the answer to a question: the type that is wanted there, and
everything that is in scope.

```vow-error
// expect: E2001
fn area(width: i64, height: i64) -> i64 { width * ? }
```

```vow
fn area(width: i64, height: i64) -> i64 { width * height }
```

## E2002: the types do not match

The notes give the type that was expected and the one that was found, and for an argument the parameter it is for. Nothing
is converted by itself.

```vow-error
// expect: E2002
fn label(n: i64) -> Str { Str.concat("no. ", n) }
```

`$"{n}"` makes a string of a value, `f64.from_i64(n)` a float:

```vow
fn label(n: i64) -> Str { $"no. {n}" }
```

In a call of a generic function, look at what is left out: all the first arguments that the others say, as in `vec.push(v, 1)`, or
none, as in `vec.push(i64, v, 1)`. A constructor of a type with parameters has brackets also when it has no fields, since the parameters are left out in them:

```vow-error
// expect: E2002
import "std/option.vow";

fn nothing() -> option.Option(i64) { option.Option.none }
```

```vow
import "std/option.vow";

fn nothing() -> option.Option(i64) { option.Option.none() }
```

`==` compares two values of one type. `'a'` is a number, the byte of the letter, and `"a"` a string:

```vow-error
// expect: E2002
fn is_a(ref s: Str) -> Bool { s == 'a' }
```

```vow
fn is_a(ref s: Str) -> Bool { s == "a" }
```

A type of your own needs `derive (eq)` for it; `E1100` says so.

## E2011: a recursion that is not seen to end

A `fn` that calls itself does so on a part of what it got, or has a measure that gets smaller.

```vow-error
// expect: E2011
fn sum_to(n: i64) -> i64 { if n <= 0 { 0 } else { n + sum_to(n - 1) } }
```

`decreases` names the measure, here `n` itself. The solver proves that it gets smaller and stays at least 0:

```vow
fn sum_to(n: i64) -> i64 decreases n { if n <= 0 { 0 } else { n + sum_to(n - 1) } }
```

## E2012: a ghost at run time

What is marked `ghost`, proofs among it, is gone when the program runs. It can be used in types and proofs, not to
compute with.

```vow-error
// expect: E2012
fn spare(ghost size: i64, used: i64) -> i64 { size - used }
```

```vow
fn spare(size: i64, used: i64) -> i64 { size - used }
```

## E2014: a fn that mentions a proc

As E1010, for a `proc` that is passed on. In the library `vec.drain` takes a `proc` where `vec.free_all` takes a `fn`, and `vec.each` where `vec.fold` does.

```vow-error
// expect: E2014
proc shown(n: i64) -> i64 { print_line(n); n }

fn apply(f: (n: i64) -> i64, n: i64) -> i64 { f(n) }
fn start() -> i64 { apply(shown, 1) }
```

```vow
proc shown(n: i64) -> i64 { print_line(n); n }

proc apply(f: proc(n: i64) -> i64, n: i64) -> i64 { f(n) }
proc start() -> i64 { apply(shown, 1) }
```

## E2035: auto could not prove a fact

The solver did not find a proof. It says what was to be proved, which facts it had, and mostly numbers for which the
facts hold and the goal does not. These numbers are the case that was forgotten.

```vow-error
// expect: E2035
fn first(ref s: Str) -> i64 { s[0] }
```

Either the case is treated,

```vow
fn first(ref s: Str) -> i64 { if 0 < Str.len(s) { s[0] } else { -1 } }
```

or the caller has to rule it out:

```vow
fn first(ref s: Str) -> i64 where 0 < Str.len(s) { s[0] }
```

In a loop the missing fact is mostly one about a loop variable. `for i in 0..n` knows `0 <= i` and `i < n`. Any other is an invariant, and a `loop` knows only these: `loop (i: i64 = 0) -> R where 0 <= i`.

When the numbers are huge, a sum left the range of an `i64` and came out negative. Here `i + 2` does, for the last numbers there are:

```vow-error
// expect: E2035
import "std/vec.vow";

fn every_second(ref v: vec.Vec(i64), i: i64, sum: i64) -> i64 where 0 <= i decreases vec.len(v) - i {
  if i < vec.len(v) { every_second(v, i + 2, sum + v[i]) } else { sum }
}
```

In a `proc` the program ends at a sum that does not fit, so `auto` knows behind `i + 2` that it did. A `fn` may be called in a proof, where nothing runs, and does not know it.
Compare first and add afterwards, `i < n - 2` and not `i + 2 < n`:

```vow
import "std/vec.vow";

fn every_second(ref v: vec.Vec(i64), i: i64, sum: i64) -> i64 where 0 <= i decreases vec.len(v) - i {
  if i < vec.len(v) {
    let sum = sum + v[i];
    if i < vec.len(v) - 2 { every_second(v, i + 2, sum) } else { sum }
  } else {
    sum
  }
}
```

## E2037: a measure that is not seen to get smaller

`decreases` was there, but in some call the measure does not get smaller, or may fall below 0 where it still recurses.

```vow-error
// expect: E2037
fn halvings(n: i64) -> i64 decreases n { if n == 0 { 0 } else { 1 + halvings(i64.div(n, 2)) } }
```

For a negative `n` the measure is negative. The condition has to leave these numbers out:

```vow
fn halvings(n: i64) -> i64 decreases n { if n <= 0 { 0 } else { 1 + halvings(i64.div(n, 2)) } }
```

## E2050: a part that still belongs to the whole

`v` owns its elements, and `p` its fields. One of them cannot be taken out by looking at it, or two would own it.

```vow-error
// expect: E2050
type Person : Own { person(name: Str, age: i64) }

fn name(ref p: Person) -> Str { p.name }
```

Say that the result is a part of `p` (`-> ref`), copy it, or take the whole apart:

```vow
type Person : Own { person(name: Str, age: i64) }

fn see_name(ref p: Person) -> ref Str { p.name }
fn name(ref p: Person) -> Str { Str.clone(p.name) }
fn into_name(p: Person) -> Str { let person(name, age) = p; name }
```

## E2070: nothing says a type that was left out

A call leaves out types and sizes when its other arguments, or the type that is wanted there, say them. An empty vector alone
does not say what will be in it, and the lines after it are not asked.

```vow-error
// expect: E2070
import "std/vec.vow";

fn threes() -> vec.Vec(i64) {
  let v = vec.new();
  vec.push(v, 3)
}
```

```vow
import "std/vec.vow";

fn threes() -> vec.Vec(i64) {
  let v = vec.new(i64);
  vec.push(v, 3)
}
```

## E2501: lent after it was used up

A call that takes an argument without `ref` uses it up. After that the name means nothing.

```vow-error
// expect: E2501
fn greeting(name: Str) -> i64 {
  let s = $"Hello {name}";
  Str.drop(name);
  Str.drop(s);
  Str.len(s)
}
```

Look first, use up last:

```vow
fn greeting(name: Str) -> i64 {
  let s = $"Hello {name}";
  Str.drop(name);
  let n = Str.len(s);
  Str.drop(s);
  n
}
```

## E2502: used up twice

```vow-error
// expect: E2502
fn twice(s: Str) -> Str { std.append(s, s) }
```

Make a copy, or lend one of the two if the function allows it, as `Str.concat` does with its second argument:

```vow
fn twice(s: Str) -> Str {
  let copy = Str.clone(s);
  std.append(s, copy)
}
```

## E2503: never used up

What owns memory has to be freed, returned or passed on, on every way through the program. Nothing is freed by itself.

```vow-error
// expect: E2503
proc main() {
  let s = $"{6 * 7}";
  print_line(s);
}
```

```vow
// prints: 42
proc main() {
  let s = $"{6 * 7}";
  print_line(s);
  Str.drop(s);
}
```

## E2504: used up on one way only

```vow-error
// expect: E2504
fn keep(s: Str, long: Bool) -> i64 {
  if long { let n = Str.len(s); Str.drop(s); n } else { 0 }
}
```

```vow
fn keep(s: Str, long: Bool) -> i64 {
  if long { let n = Str.len(s); Str.drop(s); n } else { Str.drop(s); 0 }
}
```

## E2505: a borrowed value was given away

A `ref` parameter still belongs to the caller. It can be read, named and lent further, not stored or freed, and
returned only by a function `-> ref T`, which says so to its callers.

```vow-error
// expect: E2505
fn with_point(ref s: Str) -> Str { Str.push(s, '.') }
```

```vow
fn with_point(ref s: Str) -> Str { Str.push(Str.clone(s), '.') }
fn add_point(s: Str) -> Str { Str.push(s, '.') }
```

## E2506: nothing to borrow from

A `ref` argument is lent by somebody who still has it afterwards. The result of a call belongs to nobody yet: it would be
lost.

```vow-error
// expect: E2506
fn digits(n: i64) -> i64 { Str.len($"{n}") }
```

Give it a name, lend that, and free it:

```vow
fn digits(n: i64) -> i64 {
  let s = $"{n}";
  let size = Str.len(s);
  Str.drop(s);
  size
}
```

## E2508: a loop used up what is outside of it

The body runs many times, and the value is there once.

```vow-error
// expect: E2508
proc dots(n: i64) {
  let dot = ".";
  for i in 0..n { std.print(dot) }
}
```

`std.print` frees what it prints. `print(dot)` only looks at it, and `Str.drop(dot)` comes after the loop. What each round changes is a variable of the
loop:

```vow
proc dots(n: i64) -> Str {
  for i in 0..n with out: Str = "" { Str.push(out, '.') }
}
```

Only the value of a `break(..)` may use up something from outside, because the body does not run again after it.

## E2509: a function value that uses up an owned value

A function value may borrow what stands around it, as an argument of a call or under a name. It may be called many times or
never, so it cannot consume something that has to be used up once.

```vow-error
// expect: E2509
import "std/vec.vow";

fn listed(ref v: vec.Vec(i64), title: Str) -> Str {
  vec.fold(v, "", fn(text, x) => std.push_i64(Str.concat(title, text), x))
}
```

What each call changes goes in as an argument and comes back as the result, from its start:

```vow
import "std/vec.vow";

fn listed(ref v: vec.Vec(i64), title: Str) -> Str {
  vec.fold(v, title, fn(text, x) => std.push_i64(text, x))
}
```

The same code stands at a call that gives a type with a function in it to generic code. `keep` sees only `T`. Here `k` gives back the function
that borrows `m`, and `use` would call it after `m` was freed:

```vow-error
// expect: E2509
fn keep(ghost T: Type, k: (f: (n: i64) -> i64) -> T, use: (x: T) -> i64) -> i64 {
  let m = Str.from_i64(1);
  let r = k(fn(n) => Str.len(m) + n);
  Str.drop(m);
  use(r)
}

fn two() -> i64 { keep((n: i64) -> i64, fn(f) => f, fn(f) => f(1)) }
```

The message names the call in `keep` because of which a `T` may have no function in it. Let the function that is given call the other one,
and return what comes out:

```vow
fn keep(ghost T: Type, k: (f: (n: i64) -> i64) -> T, use: (x: T) -> i64) -> i64 {
  let m = Str.from_i64(1);
  let r = k(fn(n) => Str.len(m) + n);
  Str.drop(m);
  use(r)
}

fn two() -> i64 { keep(i64, fn(f) => f(1), fn(x) => x) }
```

## E2510: a part used after the whole was used up

`x` names the text inside of `p`. When `p` is taken apart or freed, `x` would show memory that is not there any more. The same holds
for the result of a function `-> ref T`, which is a part of its arguments.

```vow-error
// expect: E2510
type Person : Own { person(name: Str, age: i64) }

fn free(p: Person) -> Unit { let person(name, age) = p; Str.drop(name) }
fn size(p: Person) -> i64 {
  let x = p.name;
  free(p);
  Str.len(x)
}
```

Use it first:

```vow
type Person : Own { person(name: Str, age: i64) }

fn free(p: Person) -> Unit { let person(name, age) = p; Str.drop(name) }
fn size(p: Person) -> i64 {
  let x = p.name;
  let n = Str.len(x);
  free(p);
  n
}
```

## E2553: a view of something else

The arrow `-> ref(a) Str` promises that the result is a part of `a`, and callers may free `b` right after the call.

```vow-error
// expect: E2553
fn longer(ref a: Str, ref b: Str) -> ref(a) Str { if Str.len(a) < Str.len(b) { b } else { a } }
```

Name all of which it may be a part. `-> ref Str` means all `ref` parameters:

```vow
fn longer(ref a: Str, ref b: Str) -> ref Str { if Str.len(a) < Str.len(b) { b } else { a } }
```
