# A tour in ten steps

Ten small programs. Each has one idea more than the one before. Change them and look at what the compiler says; nothing can break.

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

`let` gives a value a name. There is no way to change a value later, such as `width += 1`; you make a new one, which may have the old name.

- Whole numbers are of the type `i64`. They have 64 bits, so there is a largest one, about nine quintillion. One more than that is the
  smallest one: the numbers go round in a circle. Remember this, it comes back in [How to prove things](PROOFS.md).
- Numbers with a point are of the type `f64` and have operators of their own: `1.5 +. 2.0`, `*.`, `<.`.
- A text is of the type `Str`. With `$` before it, values can stand in it.
- `Str.drop(size)` frees the memory of the text. [Who frees the memory](#4-who-frees-the-memory) is about that.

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

Every parameter has a type, and after `->` stands the type of the result. There is no `return`: the last expression is the result.

There are two kinds of functions. A `fn` only calculates. A `proc` may also do things, and only a `proc` may call another one. So the first word tells
you whether a call can print, wait, or go on for ever.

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

A `type` lists the forms that a value can have. `match` asks which one it is, and takes its numbers out. It must have an answer for
each form, so if you add a fourth shape, the compiler shows you every place that does not know it yet.

There is no `null` and no `None` that can turn up anywhere. Where something can be missing, its type has a form for that, and `match` makes
you deal with it.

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

JavaScript and Python look from time to time which values nobody uses any more, and free them. In Vow each text, array, list or file has exactly
one *owner* at any time: the variable, or the value, that it is in. The owner has to use it up, once: give it to a function, put it into another value, or
free it with a function such as `Str.drop`. Numbers and small types like `Shape` need none of this and can be used as often as you like.

A parameter with `ref` borrows: the function may look at the value, and the caller still owns it afterwards.

Use a value that is gone, or forget one that is still there, and the program is not accepted:

```vow-error
// expect: E2502
proc main() {
  let s = $"{6 * 7}";
  Str.drop(s);
  Str.drop(s);
}
```

*Consumed* in the message means used up. So memory is always freed, once, at a place that you can see, and nothing has to run beside your program
to look for it.

## 5. A proof that fails

`s[i]` reads one byte of a text. For that there has to be a byte at `i`, and the compiler wants to be sure of it. It looks for a proof
by itself, and mostly it finds one without a word from you. Here it does not:

```vow-error
// expect: E2035
// The first byte of a text.
fn first(ref s: Str) -> i64 { s[0] }

proc main() {
  print_line(first("abc"));
}
```

And it is right. `goal` is what it had to prove, `0 < Str.len(s)`: the text is longer than nothing. Below that it says when this is false: when
`Str.len(s) = 0`. An empty text has no first byte. Nobody calls `first` with one here, but somebody could.

There are two repairs:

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

What stands after `where` has to be true wherever `first` is called. It is not a test when the program runs: the compiler proves it at each call,
and does not accept a call where it cannot. (97 is the letter `a`. A text is a row of bytes, and `s[i]` is a number.)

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

Values do not change, so a loop has variables that get new values each time round: `continue(..)` goes round again with these, in the
order in which they are declared, and `break(..)` ends the loop with a result.

The compiler does not guess what stays true from one round to the next. You say it, after `where`: `i` is never below zero. It checks
that this is so at the beginning, and that it is still so after each `continue`.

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

There are no exceptions. A function that can fail says so in the type of its result, with `ok` for the good end and a form for each other one. You
cannot reach the number without saying what happens in the other cases.

Mostly that is: pass the failure on to whoever called. This is what `?` does. In `read_age` it passes on `none`, which is what `text.parse_i64` gives
when there is no number; in `gap` it passes on `none` or `too_large`. The type of your result needs a form with the same name for each
failure that can come. If one is missing, the compiler says which.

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

Files work the same way as the ages before: each call gives either what you asked for or an error, here with a number that `io.message` turns into
words. An open file has one owner, too, so a file that you forget to close is an error of the compiler.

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

`par let` runs its calls at the same time, on two processors if there are two. In most languages the danger begins here: two threads change the same thing, and the result
depends on who was first. In Vow this cannot happen, because a thing that can change has one owner, and two threads would be two.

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

A page has a *state*, here a number of cups. `view` says what the page looks like for a state, and `update` which state comes after a click. If you know
React or Elm, you know this. The three functions at the end are the same in every page. `: Own` says that a value of this type has one owner, like a text.

Save it as `cups.vow`, make the files for a web server, and look at `http://localhost:8000`:

```sh
vow build cups.vow --target web -o cups --title "Cups"
python3 -m http.server --directory cups
```

More about pages is in [A page](WEB.md).

## And now

- [How to prove things](PROOFS.md): what to do when the compiler does not believe you.
- [Tests](TESTING.md): for what you do not prove.
- [Coming from another language](FROM.md): what you know, and what it is here.
