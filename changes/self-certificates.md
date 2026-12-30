### The language and its checkers

- What `auto` proves about numbers is checked a second time. The solver writes down each step of a proof, and the second checker follows the steps with
  arithmetic of its own. Until now both checkers asked the same solver, so a mistake there was found by neither. `vow check` takes longer for it.
- The file that `vow core` writes says for each `auto` why its goal holds: that both sides are equal by definition, or the types it follows from and the steps of
  the proof. The first line of the file is now `vow-core 2`.
