# A tour in ten steps

Ten small programs, each with one new idea. Change them and see what the compiler says.

## 1. Values

```vow
// Whole numbers, texts, and names for them.
proc main() {
  let width = 12;
  let height = 30;
  let area = width * height;
  print_line(area);

  // The same name again is a new value. The old one has not changed.
  let width = width + 1;
  print_line(width);

  // `if` has a value, like everything else.
  let size = if area > 100 { "large" } else { "small" };

  // Values in a text: whatever stands in `{..}`.
  print_line($"{size}: {width} by {height}");
  Str.drop(size);
}
// prints: 360
// prints: 13
// prints: large: 13 by 30
```

`let` names a value. There is no assignment: instead of `width += 1` you make a new value, which may have the old name.

- Whole numbers are `i64`, with 64 bits. A program that computes one more than the largest ends there and says in which line. `+%`, `-%` and `*%`
  wrap around instead: one more than the largest is the smallest.
- Numbers with a point are `f64` and have operators of their own: `1.5 +. 2.0`, `*.`, `<.`.
- Texts are `Str`. With `$` in front, values can stand in them.
- `Str.drop(size)` frees the text; step 4 is about that.

## 2. Functions

```vow
// A `fn` calculates and does nothing else: it always ends, and gives the same
// result for the same arguments.
fn square(n: i64) -> i64 { n * n }

fn larger(a: i64, b: i64) -> i64 { if a < b { b } else { a } }

// A `proc` may do things: print, read a file, wait.
proc report(ref name: Str, n: i64) {
  print_line($"{name} is {n}");
}

proc main() {
  report("the square of 7", square(7));
  report("the larger one", larger(square(3), 10));
}
// prints: the square of 7 is 49
// prints: the larger one is 10
```

Every parameter has a type, and the type of the result stands after `->`. The last expression is the result; there is no `return`.

A `fn` only computes. A `proc` may also print, read, wait or go on for ever. A `fn` cannot call a `proc`.

## 3. Types and match

```vow
// A shape is one of three things, each with its own numbers.
type Shape { dot, square(side: i64), rect(width: i64, height: i64) }

// Leave out one of the arms, and the program is not accepted.
fn area(s: Shape) -> i64 {
  match s {
    dot => 0,
    square(a) => a * a,
    rect(w, h) => w * h,
  }
}

proc main() {
  print_line(area(Shape.dot));
  print_line(area(Shape.square(5)));
  print_line(area(Shape.rect(3, 4)));
}
// prints: 0
// prints: 25
// prints: 12
```

A `type` lists the forms a value can have. `match` asks which one it is and takes its numbers out. It needs an arm for each form, so when you add a fourth shape,
the compiler shows each place that does not handle it.

There is no `null`. Where something can be missing, its type has a form for that, such as `none`.

## 4. Who frees the memory

```vow
// A text has one owner. This function takes one and gives another back.
fn shout(s: Str) -> Str { Str.concat(s, "!") }

// With `ref` it only borrows the text.
fn is_long(ref s: Str) -> Bool { Str.len(s) > 10 }

proc main() {
  let s = "good morning";
  // Given away. `s` is now the text that came back.
  let s = shout(s);
  // Lent, so it is still there afterwards.
  if is_long(s) { print_line("a long one") }
  print_line(s);
  // Freed: from here on there is no `s`.
  Str.drop(s);
}
// prints: a long one
// prints: good morning!
```

A text, array, list or open file has one *owner*: the variable or the value it is in. The owner uses it up once: passes it to a function, puts it into another value,
or frees it with a function such as `Str.drop`. Numbers and small types like `Shape` can be used as often as you like.

A parameter with `ref` borrows: the function looks at the value, and the caller still owns it afterwards.

A program that uses up a value twice, or not at all, is not accepted:

```vow-error
// expect: E2502
proc main() {
  let s = $"{6 * 7}";
  Str.drop(s);
  Str.drop(s);
}
```

The message says `consumed`, which means used up.

## 5. A proof that fails

`s[i]` reads one byte of a text, so there has to be a byte at `i`. The compiler looks for a proof by itself. Here there is none:

```vow-error
// expect: E2035
// The first byte of a text.
fn first(ref s: Str) -> i64 { s[0] }

proc main() {
  print_line(first("abc"));
}
```

The message has `goal: 0 < Str.len(s)`, which had to be proved, and says when it is false: when `Str.len(s) = 0`. Two repairs:

```vow
// Look first, and say what happens otherwise.
fn first_or(ref s: Str, other: i64) -> i64 {
  if 0 < Str.len(s) { s[0] } else { other }
}

// Or demand it: whoever calls this has to know that the text is not empty.
fn first(ref s: Str) -> i64 where 0 < Str.len(s) { s[0] }

proc main() {
  print_line(first_or("", -1));
  // The compiler sees that "abc" is not empty.
  print_line(first("abc"));
}
// prints: -1
// prints: 97
```

What stands after `where` has to be true wherever `first` is called. The compiler proves it at each call; the finished program does not test it. (97 is the letter `a`:
`s[i]` is a number.)

## 6. Loops

```vow
// How often a byte is in a text.
proc count(ref s: Str, byte: i64) -> i64 {
  // `i` and `n` get new values each time round. What is after `where` has to
  // hold each time: without it `s[i]` below is not accepted.
  loop (i: i64 = 0, n: i64 = 0) -> i64 where 0 <= i {
    if i < Str.len(s) {
      continue(i + 1, if s[i] == byte { n + 1 } else { n })
    } else {
      break(n)
    }
  }
}

proc main() {
  print_line(count("banana", 'a'));
}
// prints: 3
```

A loop has variables that get new values in each round: `continue(..)` goes on with these, in the order in which they are declared, and `break(..)` ends the loop with a
result.

Of these variables the compiler knows only what stands after `where`. It proves it at the start and at each `continue`.

Most loops go through numbers or elements. These have a shorter form, `for`, which knows its bounds and so needs no `where`. The body of `count` above can be
`for b in s with n: i64 = 0 { if b == byte { n + 1 } else { n } }`: `b` is each byte in turn, and the body gives the next `n`. For numbers it is `for i in 0..10 { print(i) }`.

## 7. Errors

```vow
import "std/text.vow";

// What can go wrong is a value like any other. Nothing is thrown.
type Age { ok(years: i64), none, too_large }

fn read_age(ref s: Str) -> Age {
  let n = text.parse_i64(s)?;  // go on with the number, or leave with `none`
  if n <= 150 { Age.ok(n) } else { Age.too_large }
}

fn gap(ref a: Str, ref b: Str) -> Age { Age.ok(read_age(a)? - read_age(b)?) }

proc show(a: Age) {
  match a {
    ok(n) => print_line(n),
    none => print_line("that is not a number"),
    too_large => print_line("nobody is that old"),
  }
}

proc main() {
  show(gap("36", "34"));
  show(gap("36", "old"));
  show(gap("1000", "34"));
}
// prints: 2
// prints: that is not a number
// prints: nobody is that old
```

There are no exceptions. The type of the result has `ok` for success and a form for each way to fail, and you reach the number by saying what happens in the others.

`?` passes a failure on to the caller. The type of your result needs a form with the same name; if one is missing, the compiler says which.

## 8. Files

```vow
import "std/fs.vow";

// Writes a file, adds to it, reads it. Each step may fail; `?` passes that on.
proc notes(ref path: Str) -> io.Text {
  fs.write(path, "tea\n")?;
  fs.append_text(path, "bread\n")?;
  fs.read(path)
}

// What `main` gives back is the exit status of the program: 0 is success.
proc main() -> i64 {
  let path = "notes-of-the-tour.txt";
  let status = match notes(path) {
    ok(s) => { print(s); Str.drop(s); 0 }
    error(code) => { io.eprint_line(io.message(code)); 1 }
  };
  fs.remove(path);
  Str.drop(path);
  status
}
// prints: tea
// prints: bread
```

Each call gives what you asked for or an error, here a number that `io.message` turns into words. An open file has an owner, so forgetting to close it is an error of the
compiler.

## 9. Threads

```vow
// The sum of the numbers from `lo` up to `hi`.
proc sum(lo: i64, hi: i64) -> i64 {
  loop (i: i64 = lo, s: i64 = 0) -> i64 {
    if i < hi { continue(i + 1, s + i) } else { break(s) }
  }
}

proc main() {
  // Both calls run at the same time, and the next line waits for both.
  par let a = sum(0, 5000000), b = sum(5000000, 10000000);
  print_line(a + b);
}
// prints: 49999995000000
```

`par let` runs its calls at the same time and waits for all. Two threads cannot change the same thing, because it has one owner.

## 10. A page in the browser

```vow
import "std/ui.vow";

type Cups : Own { cups(n: i64) } derive (free)
type Msg { more }

// What the page looks like, all of it. The library changes what is different.
fn view(ref c: Cups) -> html.Node(Msg) {
  let button = html.on(Msg, html.label("button", "More"), "click", Msg.more);
  let count = html.number(Msg, html.el("p"), c.n);
  html.add(html.add(Msg, html.el("main"), count), button)
}

proc init(ref data: Str, ref url: Str) -> ui.Step(Cups, Msg) {
  ui.done(Cups.cups(0))
}

proc update(c: Cups, m: Msg, ref input: ui.Input) -> ui.Step(Cups, Msg) {
  match c { cups(n) => ui.done(Cups.cups(n + 1)) }
}

export proc page.start(data: Str, url: Str) -> ui.Page(Cups, Msg) { ui.start(data, url, init) }
export proc page.step(p: ui.Page(Cups, Msg), event: Str) -> ui.Page(Cups, Msg) {
  ui.step(p, event, update, view)
}
export proc page.stop(p: ui.Page(Cups, Msg)) { ui.stop(p, Cups.free) }
```

A page has a *state*, here a number of cups. `view` says what the page looks like for a state, and `update` which state comes after a click, as in Elm or a React reducer. The
three functions at the end are the same in every page. `: Own` says that the type has one owner, like a text; `derive (free)` writes `Cups.free`.

Save it as `cups.vow`, build the files for a web server, and open `http://localhost:8000`:

```sh
vow build cups.vow --target web -o cups --title "Cups"
python3 -m http.server --directory cups
```

## Where to go on

- [How to prove things](PROOFS.md), for when the compiler does not accept something.
- [Tests](TESTING.md).
- [Cookbook](COOKBOOK.md): short programs for common tasks.
- [Coming from another language](FROM.md).
