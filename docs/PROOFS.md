# How to prove things

A proof in Vow answers a question of the compiler, mostly "how do you know that this index exists?". It finds nearly all answers itself. This page is about the
others, and needs no mathematics.

What is proved is a **fact**: a condition that is true whenever the program comes to that place, such as `0 <= i`. A function lists the facts it needs after `where`, and
at each call the part of the compiler called `auto` looks for a proof of each.

## Test it

This reads one byte of a text. There may be none at `i`:

```vow-error
// expect: E2035
// The byte at the place `i` of a text.
fn at(ref s: Str, i: i64) -> i64 { s[i] }
```

The message has the `goal`, which had to be proved, each `fact` that was known (none here), and numbers for which the goal is false: `i` could be -1. When such numbers
surprise you, believe them; they are nearly always a case that was forgotten.

Test for it, and say what happens otherwise:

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

**Inside of an `if` its condition is a fact.** This is enough for most programs.

## Ask the caller

What is the average of no numbers? When there is no sensible answer, let the caller rule the case out:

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

In `average` the fact `0 < n` is known, because it stands after `where`, so the division is accepted. `report` may call `average` inside of the `if` that says the
same. The finished program has one test, the one in `report`.

## Sums that do not fit

This looks right:

```vow-error
// expect: E2035
// Is the byte at `i` followed by the same one?
fn doubled(ref s: Str, i: i64) -> Bool {
  if 0 <= i && i + 1 < Str.len(s) { s[i] == s[i + 1] } else { false }
}
```

The message names the `i` for which it fails: 9223372036854775807, the largest number. One more does not fit into an `i64`. The program would end there, but a
proof is about the number as it wraps around, and that is the smallest, less than any length. Put the 1 on the other side:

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

A length is never below zero, so one less than a length is always a number. The compiler knows this about lengths; it is the line `Str.len_nonneg` in the message.

## Loops

A loop is checked once, for all of its rounds. Of its variables the compiler knows only what you say is true in every round. Here nothing is said:

```vow-error
// expect: E2035
proc sum(n: i64, ref a: Array(i64, n)) -> i64 {
  loop (i: i64 = 0, total: i64 = 0) -> i64 {
    if i < n { continue(i + 1, total + a[i]) } else { break(total) }
  }
}
```

`i < n` is a fact, from the `if`. That `i` is not below zero has to stand after `where`:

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

The compiler checks that it is true at the start, `0 <= 0`, and that if it is true in one round, it is true in the next. Such a condition is called an **invariant**. The
usual ones are `0 <= i`, `i <= n`, and `lo <= hi` for two places that move towards each other.

(`Array(i64, n)` is an array of `n` whole numbers. The length is a part of its type.)

## Keep a fact in a type

A function that gets a number does not know that it was tested. A type can hold the number together with the fact:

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

`Place.place(wish)` is accepted only where the condition is a fact, and `match` gives the fact back.

A rule for all values of a type works the same way. Here an account could fall below zero:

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

Without `0 <= sum` it is not: for a sum far below zero the balance would not fit into an `i64`.

## Prove something about your own function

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

The result of `largest_is` is a fact, and `auto` finds its proof, for all 2^192 ways to call `largest`. Change a `<` in it and see what happens.

Only what you state is checked. This one says that no number is larger than the result. It does not say that the result is one of the three.

`auto` is good at sums, differences, products with fixed numbers, comparisons and `if`.

## Functions that call themselves

You can skip this until you need it. To know something about such a function, state it as a function of its own, with `auto` as its body:

```vow
fn half(n: i64) -> i64 decreases n { if n <= 1 { 0 } else { half(n - 2) + 1 } }

// half(n) is never below zero and never above n.
fn half_lo(n: i64) -> 0 <= half(n) && half(n) <= n where 0 <= n { auto }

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

- `decreases n` says what gets smaller with each call, so that the function ends.
- `auto` shows it for the smallest numbers, and for each other number from the smaller ones. This is called **induction**.
- State both sides. With `0 <= half(n)` alone, `half(n - 2) + 1` could be too large for an `i64`.

## Prove the simple one, run the fast one

State what you want with a simple function, write a fast one, and prove that both are equal. `compile` before that lemma makes the program call the
fast one wherever the simple one is written:

```vow
fn power(base: i64, n: i64) -> i64 decreases n { if n <= 0 { 1 } else { power(base, n - 1) *% base } }

fn power.onto(base: i64, n: i64, acc: i64) -> i64 decreases n {
  if n <= 0 { acc } else { power.onto(base, n - 1, base *% acc) }
}

// Says enough for its own induction: it is about every `acc`.
fn power.onto_is(base: i64, n: i64, acc: i64) -> Eq(i64, power.onto(base, n, acc), power(base, n) *% acc) { auto }

fn power.fast(base: i64, n: i64) -> i64 { power.onto(base, n, 1) }
compile fn power.fast_is(base: i64, n: i64) -> Eq(i64, power(base, n), power.fast(base, n)) { auto }

proc main() { print_line(power(3, 20)); }
// prints: 3486784401
```

Your other proofs are about `power` and stay as they are. If you change `power.fast` and it is no longer equal, the program is not accepted.
[`examples/faster.vow`](../examples/faster.vow) does it with a proof in steps, and [`LANGUAGE.md`](LANGUAGE.md) 5.15 has the rules.

## When you are stuck

- **See what is known.** Write `ghost let _: 0 <= i = ?;` anywhere. The message lists the goal and every fact there.
- **Ask how you know it.** If the numbers in the message cannot happen, there is a reason. Put it into an `if`, after a `where`, or into a type.
- **Prove a part.** `ghost let _: i <= n = auto;` on the line before shows which part is missing.
- **Name the lemma.** `auto` finds a lemma about `f` by its name, `f_..`. `auto(half_lo)` uses that one whatever it is called, and `auto(!half_lo)` leaves it out.
- **Test it at run time.** An `if` is as good as a proof. So is a sum in a `proc`: behind `let c = a + b;` it is known that `a + b` fits.

## Words

| Word | Meaning |
|---|---|
| goal | what has to be proved |
| fact | a condition known to be true at this place |
| `auto` | the part of the compiler that looks for proofs |
| `ghost` | only for the compiler; not in the finished program |
| invariant | a fact that is true in each round of a loop |
| lemma | a function whose result is a fact, such as `largest_is` |
| law | a fact about a function of the library, such as that no length is below zero |
| axiom | a fact that is stated without a proof, such as what a read after a write gives |
| linear | with one owner, who has to use it up ([Who frees the memory](TOUR.md#4-who-frees-the-memory)) |
| consumed | used up: given away or freed |

`where 0 <= i` is short for one more parameter, `ghost _: Eq(Bool, 0 <= i, true)`. The [reference](LANGUAGE.md) uses this long form in places, and `vow expand` shows it
for your program.

Next: [Tests](TESTING.md).
