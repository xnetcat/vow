### The language and its checkers

- What `auto` proves about numbers is checked a second time. The solver writes down each step of a proof, and the second checker follows the steps with
  arithmetic of its own. Until now both checkers asked the same solver, so a mistake there was found by neither. `vow check` takes longer for it.
