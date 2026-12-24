# How to prove things

A proof in Vow is not mathematics on paper. The compiler asks a question, mostly *how do you know that this place exists?*, and wants an
answer that it can check. Nearly always it finds the answer itself. This page is about the other times.

What is proved is a **fact**: a condition that is true whenever the program comes to that place, such as `0 <= i`. A function lists after `where` the
facts that it needs, and at each call the compiler looks for a proof of each. The part of it that does this is called `auto`; you will see the name in messages.

## Look first

This reads one byte of a text. There may be none at `i`:

```vow-error
// expect: E2035
// The byte at the place `i` of a text.
fn at(ref s: Str, i: i64) -> i64 { s[i] }
```

Read the message from `goal` on: it has what had to be proved, what was known about it (`fact`, nothing here), and numbers for which it is false. `i` could be
-1. If such numbers surprise you, believe them. They are nearly always a case that you had not thought of.

The simplest repair is to look, and to say what happens otherwise:

```vow
// The byte at the place `i` of a text, or -1 when there is none.
fn at(ref s: Str, i: i64) -> i64 {
  if 0 <= i && i < Str.len(s) { s[i] } else { -1 }
}

proc main() {
  print_line(at("abc", 1));
  print_line(at("abc", 7));
}
// prints: 98
// prints: -1
```

Inside of an `if` its condition is a fact. That is the most important sentence on this page, and enough for most programs.

## Or ask the caller

Sometimes there is nothing sensible to do otherwise. What is the average of no numbers at all? Then let whoever calls the function see to it:

```vow
// The average of `n` numbers that are `total` together.
fn average(n: i64, total: i64) -> i64 where 0 < n { i64.div(total, n) }

proc report(n: i64, total: i64) {
  if 0 < n { print_line(average(n, total)) } else { print_line("nothing yet") }
}

proc main() {
  report(4, 30);
  report(0, 0);
}
// prints: 7
// prints: nothing yet
```

In `average` the fact `0 < n` is known, because it stands after `where`. So the division is accepted; dividing by zero never is. And `report` may call `average`, because
the call stands inside of an `if` that says the same. Nothing of this is left in the finished program but the one test in `report`.

## Numbers go round

This looks right, and is not:

```vow-error
// expect: E2035
// Is the byte at `i` followed by the same one?
fn doubled(ref s: Str, i: i64) -> Bool {
  if 0 <= i && i + 1 < Str.len(s) { s[i] == s[i + 1] } else { false }
}
```

The message says for which `i`: 9223372036854775807, the largest number there is. One more is the smallest one, far below zero, and that is
less than any length. In most languages this is a hole that nobody notices for years. Put the 1 on the side where it can do no harm:

```vow
// Is the byte at `i` followed by the same one?
fn doubled(ref s: Str, i: i64) -> Bool {
  if 0 <= i && i < Str.len(s) - 1 { s[i] == s[i + 1] } else { false }
}

proc main() {
  print_line(if doubled("letter", 2) { "yes" } else { "no" });
}
// prints: yes
```

A length is never below zero, so one less is always a number. The compiler knows this about lengths; it is the line `Str.len_nonneg` in the message.

## Loops

A loop is checked once, for all of its rounds together. So of its variables the compiler knows only what is true in *every* round, and that you have
to say. Here it was not said:

```vow-error
// expect: E2035
proc sum(n: i64, ref a: Array(i64, n)) -> i64 {
  loop (i: i64 = 0, total: i64 = 0) -> i64 {
    if i < n { continue(i + 1, total + a[i]) } else { break(total) }
  }
}
```

`i < n` is a fact, from the `if`. That `i` is not below zero is clear to you, because it begins at 0 and only grows. Say it after `where`:

```vow
proc sum(n: i64, ref a: Array(i64, n)) -> i64 {
  loop (i: i64 = 0, total: i64 = 0) -> i64 where 0 <= i {
    if i < n { continue(i + 1, total + a[i]) } else { break(total) }
  }
}

proc main() {
  let a = Array.set(Array.new(3, 5), 1, 20);
  print_line(sum(3, a));
  Array.drop(a);
}
// prints: 30
```

Now the compiler checks two things: that it is true at the start, `0 <= 0`, and that if it is true in one round, it is true in the next. With both it is true
in every round, however many there are. Such a condition is called an **invariant**. The usual ones are `0 <= i`, `i <= n`, and `lo <= hi` when
two places move towards each other.

(`Array(i64, n)` is an array of `n` whole numbers: its length is a part of its type, so `sum(3, a)` fits only an array of three.)

## Keep what you know

A test is soon forgotten. The next function gets a number, does not know that it was tested, and has to do it again. So keep the fact together with the
number, in a type:

```vow
// A place in a row of `n` seats. None can be made that is not in the row.
type Place(n: i64) { place(at: i64) where 0 <= at && at < n, none }

// Tested once, here.
fn place(n: i64, wish: i64) -> Place(n) {
  if 0 <= wish && wish < n { Place.place(wish) } else { Place.none() }
}

// Used without a test: whoever has a place knows that it exists.
fn take(n: i64, seats: Array(i64, n), p: Place(n)) -> Array(i64, n) {
  match p { place(at) => Array.set(seats, at, 1), none => seats }
}

proc main() {
  let seats = take(40, Array.new(40, 0), place(40, 12));
  let seats = take(40, seats, place(40, 99));
  print_line(seats[12]);
  Array.drop(seats);
}
// prints: 1
```

`Place.place(wish)` is only accepted where the condition is a fact. And whoever takes a `Place` apart with `match` has that fact again.

In the same way a rule can hold for all values of a type, for ever. Here an account could fall below zero:

```vow-error
// expect: E2035
type Account { account(balance: i64) where ok: 0 <= balance }

fn withdraw(a: Account, sum: i64) -> Account {
  Account.account(a.balance - sum)
}
```

With a test in front it is accepted:

```vow
// No account is ever below zero: one that is cannot be made.
type Account { account(balance: i64) where ok: 0 <= balance }

fn withdraw(a: Account, sum: i64) -> Account {
  if 0 <= sum && sum <= a.balance {
    Account.account(a.balance - sum)
  } else {
    a
  }
}

proc main() {
  let a = withdraw(Account.account(100), 30);
  let a = withdraw(a, 500);
  print_line(a.balance);
}
// prints: 70
```

Try it without `0 <= sum`. It is not accepted either: somebody could take out a sum below zero, so large that the balance goes round to the other end.

## Say more than you must

So far the library asked and you answered. You can state facts of your own, about your own functions:

```vow
// The largest of three numbers.
fn largest(a: i64, b: i64, c: i64) -> i64 {
  if a < b { if b < c { c } else { b } } else { if a < c { c } else { a } }
}

// Not a test: this holds for all numbers, or the program is not accepted.
fn largest_is(a: i64, b: i64, c: i64)
  -> a <= largest(a, b, c) && b <= largest(a, b, c) && c <= largest(a, b, c) {
  auto
}

proc main() {
  print_line(largest(3, 9, 4));
}
// prints: 9
```

`largest_is` is a function whose result is a fact, and `auto` says: find the proof yourself. There are 2^192 ways to call `largest`, and this covers them all in a few
milliseconds. Change a `<` in it and look what happens.

What you do not state, nobody checks. This one says that no number is larger than the result. It does not say that the result is one of the three.

`auto` is good at sums, differences, products with fixed numbers, comparisons and `if`. It does not look into a function that calls itself.

## Functions that call themselves

You can skip this part until you need it. To know something about a function that calls itself, you do one step by hand, and use the fact for the smaller number:

```vow
fn half(n: i64) -> i64 decreases n { if n <= 1 { 0 } else { half(n - 2) + 1 } }

// half(n) is never below zero, and above n only when n is below zero.
fn half_lo(n: i64) -> 0 <= half(n) && (n < 0 || half(n) <= n) decreases n {
  // What `half(n)` is, by its definition.
  ghost let _ = half.unfold(n);
  if n <= 1 { auto } else {
    // The same is true for n - 2, which is smaller. So it follows for n.
    ghost let _ = half_lo(n - 2);
    auto
  }
}

// The compiler finds `half_lo` by its name. Without it, `0 <= half(x)` would
// not be known here.
fn middle(ref s: Str) -> i64 {
  let k = half(Str.len(s));
  if k < Str.len(s) { s[k] } else { -1 }
}

proc main() {
  print_line(middle("abc"));
}
// prints: 98
```

`decreases n` says what gets smaller with each call, so that the function ends. `ghost let` gives a name to a fact; what is `ghost` is there for the compiler only, and
the finished program does not have it. Mathematicians call this way to prove something **induction**. If a loop with an invariant does the same, write the loop.

## When you are stuck

- **Ask what is known.** Write `?` where the proof would stand, or `ghost let _: 0 <= i = ?;` anywhere, and the message lists the goal and every
  fact there.
- **Ask yourself how you know it.** If the numbers in the message cannot happen, there is a reason. Put this reason into an `if`, after a `where`, or into a type.
- **Take it apart.** `ghost let _: i <= n = auto;` proves a part of it on the line before. Then you see which part is missing.
- **Test it when the program runs.** An `if` is as good as a proof, and better than one that takes you a day.

## Words that you will meet

| Word | Meaning |
|---|---|
| goal | what has to be proved |
| fact | a condition that is known to be true at this place |
| `auto` | the part of the compiler that looks for proofs |
| `ghost` | only for the compiler; not in the finished program |
| invariant | a fact that is true in each round of a loop |
| lemma | a function whose result is a fact, such as `largest_is` |
| law, axiom | a fact that the library states without a proof, such as that no length is below zero |
| linear | with exactly one owner, who has to use it up ([Who frees the memory](TOUR.md#4-who-frees-the-memory)) |
| consumed | used up: given away or freed |

`where 0 <= i` is short for one more parameter, `ghost _: Eq(Bool, 0 <= i, true)`, a proof that `0 <= i` is `true`. Older programs and the [reference](LANGUAGE.md) have
this long form in places, and `vow expand` shows it for yours.

Next: [Tests](TESTING.md), for what you do not prove. The same patterns, shorter, are in the [guide for agents](AGENT_GUIDE.md).
