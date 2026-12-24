# How to prove things

A proof here is not mathematics on paper. It is the answer to a question that the compiler asks: *how do you know that this place exists?*
Most answers it finds itself. This page is about the other times.

A fact is a test that comes out as true, such as `0 <= i`. A function says after `where` which facts it wants, and the compiler looks
for a proof of each at every call. That search is called `auto`.

In full, `where 0 <= i` is one more parameter, `ghost h: Eq(Bool, 0 <= i, true)`: a proof that `0 <= i` and `true` are equal. You leave
it out in calls. Messages may show it, and `vow expand` writes all of them out.

## Look first

This reads a byte of a text, and there may be none at `i`:

[1-look-wrong.vow](proofs/1-look-wrong.vow)

The message says what had to be proved (`goal`), what was known (`fact`), and a case in which the goal is false. Believe the case: it is
nearly always one that you had not thought of. The simplest repair is to test, and to say what happens otherwise:

[1-look.vow](proofs/1-look.vow)

Inside of an `if` its condition is known. That is enough for most of the proofs you will ever need.

## Or let the caller know

Sometimes there is nothing sensible to do otherwise. What is the average of no numbers? Then the function demands the fact, and whoever
calls it has to have it:

[2-demand.vow](proofs/2-demand.vow)

A condition costs nothing. It is checked and then left out of the program.

## Numbers end somewhere

This looks right and is not:

[3-wrap-wrong.vow](proofs/3-wrap-wrong.vow)

The case is `i = 9223372036854775807`, the largest number there is. One more is the smallest, and that is less than any length. Move the 1 to
the side where it can do no harm:

[3-wrap.vow](proofs/3-wrap.vow)

## Loops

A loop is checked once, for every time round. So the compiler knows of the variables only what is true each time, and that you have to say:

[4-loop-wrong.vow](proofs/4-loop-wrong.vow)

It is known that `i < n`, from the `if`. That `i` is never below zero is not. It is true at the start, and if it is true in one round it is
true in the next, because `i` only grows and stops at `n`. Say it, and the compiler checks these two steps:

[4-loop.vow](proofs/4-loop.vow)

Such a line is called an invariant. The usual ones are `0 <= i`, `i <= n`, and `lo <= hi` when two ends move towards each other.

## Give a result what is known about it

A test is soon forgotten: the next function sees a number and has to test it again. Put the fact into the type, beside the number:

[5-result.vow](proofs/5-result.vow)

`Place.place(wish)` is accepted only where the fact is known. Everybody who has a place of this type has the proof, too.

The same way a rule can hold for all values of a type. This account could fall below zero:

[6-always-wrong.vow](proofs/6-always-wrong.vow)

[6-always.vow](proofs/6-always.vow)

Without `0 <= sum` it would not be accepted either: who takes out a large enough negative sum has more than the largest number.

## Say more than you must

So far the facts were those that the library asked for. You can state your own. A `fn` whose result is a fact is a theorem, and its body is the
proof:

[7-theorem.vow](proofs/7-theorem.vow)

`auto` decides what follows from sums, differences, products with fixed numbers, comparisons and `if`. What you do not state, nobody checks: if
`largest` were wrong in some other way, this theorem would not see it.

## Recursion

`auto` does not look into a function that calls itself. There you do one step by hand and use the theorem for the smaller number, which is
called induction:

[8-induction.vow](proofs/8-induction.vow)

`decreases n` says what gets smaller, so that the function ends. If you can write a loop with an invariant instead, do that first.

## When you are stuck

- Write `?` in the place of the proof. The message has the goal and all that is known there.
- If the case in the message cannot happen, ask how *you* know that, and put this into an `if`, a parameter, an invariant or a type.
- Give a part of it a name: `ghost let small: i <= n = auto;`. Then you see which part is missing.
- A test at run time is a proof as well. It is better than a proof that takes a day.

The same patterns, shorter, are in the [guide for agents](../../docs/AGENT_GUIDE.md); all of the rules are in the
[reference](../../docs/LANGUAGE.md).
