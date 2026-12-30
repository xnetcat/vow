### The language and its checkers

- What `auto` proves about numbers is checked a second time. The solver writes down each step of a proof, and the second checker follows the steps with
  arithmetic of its own. Until now both checkers asked the same solver, so a mistake there was found by neither. `vow check` without a cache takes about
  an eighth more processor time for it, and `--no-recheck` none.
- The file that `vow core` writes says for each `auto` why its goal holds: that both sides are equal by definition, or the types it follows from and the steps of
  the proof. The first line of the file is now `vow-core 2`.
- `apps/vcheck`, the checker in Vow, judges an `auto` too: that both sides are equal by definition, and sums, differences, products with a constant, comparisons and conditions, also where they wrap.
  It is proved that such a goal holds for all numbers for which the facts do. In `examples/` 2,160 declarations are left that it does not judge because of `auto`; there were 3,700, with one program less.
- When a proof of the solver has too many steps, or numbers that are too large, to be written down, the message is `E2691` and says so. State a step of the proof in front of it.
