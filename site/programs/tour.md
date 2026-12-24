# A tour in ten steps

Ten programs, each of at most 25 lines. Change them, and look at what the compiler says.

## 1. Values

[01-values.vow](tour/01-values.vow)

`let` gives a value a name. A value does not change, but a name can be given again. Whole numbers have 64 bits, and a sum
that is too large wraps around to the smallest number. Other numbers are written `1.5` and have operators of their own: `+.`, `*.`, `<.`.
A text that begins with `$"` has values in it.

## 2. Functions

[02-functions.vow](tour/02-functions.vow)

There are two kinds. A `fn` calculates. A `proc` may also do things, and only a `proc` may call another one. So the first word tells you
whether a call can print, wait or run for ever.

## 3. Data and match

[03-match.vow](tour/03-match.vow)

A `type` lists the forms that its values have, and `match` has an answer for each of them. There is no null: where something can be
missing, the type has a form for that, and `match` makes you look at it.

## 4. Ownership

[04-ownership.vow](tour/04-ownership.vow)

Texts, arrays, files and the like have one owner, who uses them up exactly once: gives them away, or frees them. `ref` lends
one for the time of a call. If you use a value that is gone, or forget one that is still there, the program is not accepted:

[04-ownership-wrong.vow](tour/04-ownership-wrong.vow)

So memory is freed at a known place, once, without a garbage collector.

## 5. A proof that fails, and its repair

`s[i]` reads one byte of a text. It asks for a proof that there is one at `i`. Most of the time you do not see this, because the
compiler finds the proof. Here it cannot, and it is right: the text might be empty.

[05-proof-wrong.vow](tour/05-proof-wrong.vow)

The message has the *goal*, what had to be proved, and an example where it is false: `Str.len(s) = 0`. There are two repairs.

[05-proof.vow](tour/05-proof.vow)

What is after `where` has to be true wherever `first` is called, and the compiler proves it there. The finished program
does not test it.

## 6. Loops

[06-loops.vow](tour/06-loops.vow)

A loop has variables. `continue(..)` goes round again with new values for them, and `break(..)` ends the loop with a result. The compiler
does not guess what stays true from round to round, so you say it after `where`: here that `i` is never below zero.

## 7. Errors

[07-errors.vow](tour/07-errors.vow)

A function that can fail says so in the type of its result. `let some(n) = .. else { .. }` goes on when there is a number and leaves the
function when there is none.

## 8. Files

[08-files.vow](tour/08-files.vow)

Reading and writing work the same way: each result is either what was asked for or a code that `io.message` turns into words. A `?`
behind a call is short for such an `else` that gives the error on.

## 9. Threads

[09-threads.vow](tour/09-threads.vow)

`par let` runs its calls at the same time. Two threads cannot change the same thing, because a thing has one owner; so
there are no data races, and nothing to lock here.

## 10. A page in the browser

[10-page.vow](tour/10-page.vow)

```sh
vow build cups.vow --target web -o cups --title "Cups"
python3 -m http.server --directory cups
```

A page has a state, here a number of cups. `view` says what a state looks like, `update` what comes after a click, and the library changes
in the page what is different. The three functions at the end are the same in every page.

Next: [How to prove things](proofs.md), and the [reference](../../docs/LANGUAGE.md).
