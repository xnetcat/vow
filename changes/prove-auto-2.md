### The language and its checkers

- In a `proc`, `auto` knows behind `a + b`, `a - b` and `a * b` that the result fitted, because the program would have ended there. `s[a + 1]` behind `let c = a + 1` needs no
  `if i64.add_fits(a, 1)`, and a loop `where 0 <= i` may go on with `i + 1`. Tests that the first one makes unnecessary are left out. In a `fn` nothing is known behind a sum: a
  proof may call it, and nothing runs there.
- `auto(f, !g)` looks for a proof with the lemma `f`, whatever it is called, and without `g`.
- `f.unfold(1, 0)` proves the equation that one writes for it also where `f` calls itself and proves a condition. It was `E2002`.
- Where a proof takes an induction about every accumulator, as `len(rev_onto(a, L.nil)) == len(a)` does, the message has the lemma that does it, ready to be pasted:
  `fn len_rev_onto(ghost a: L, ghost b: L) -> len(rev_onto(a, b)) == len(a) + len(b) { auto }`.
- `i64.add_must_fit(a, b)`, `i64.sub_must_fit` and `i64.mul_must_fit` are procs that give the proof that a result fits, or end the program.
- `auto` proves a goal that is word for word a fact in scope also where a function stands in it, and it knows that two masks one behind the other are one:
  `i64.and(i64.and(x, 1085102592571150095), 255) == i64.and(x, 15)`.
- True programs were refused with "the two checkers disagree" (`E2631`, `E2602`) where the type of a `let` or an argument was left out and has a condition about two literals in
  it, such as `0 <= 0`.
