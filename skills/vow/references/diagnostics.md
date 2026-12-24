# Diagnostics and what to change

| Code | What happened | Change |
|---|---|---|
| E0100, E0102 | grammar; `a < b < c` | two comparisons: `a < b && b < c` |
| E1001 | unknown name | declare it earlier, or `import` its file; `Type.ctor`; a module function needs its import |
| E1010, E2014 | proc call in a `fn`, type or ghost position | make the caller a `proc`; pass `fn` not `proc` to `free_all` and `update` |
| E1041 | `derive` misses a function for a field | add the word to the `derive` of that field's type, or write `T.eq` before |
| E1050 | a call needs a service that nothing gives | `needs S` after the caller's result type, or `provide S` around the call |
| E2001 | a hole `?` | write a term of the `goal` type |
| E2002 | type mismatch | compare `expected`/`actual`: missing type argument, or `Type` vs `Own` (`chan.put` vs `send`) |
| E2011, E2037 | recursion not shown to end | recurse on a part, add `decreases`, or use a `proc` |
| E2012 | ghost variable at run time | only in proofs; return `auto` instead of a hypothesis |
| E2021 | type of `match`/`if` unknown | annotate the `let` |
| E2035 | `auto` failed | the four patterns above |
| E2038 | proof too big for the kernel | split the function; `decreases 0` stops unfolding |
| E2061, E2062 | `?`: the result type has no such constructor; a value that nothing frees | the `let .. else` in the notes |
| E2050 | linear element `let`-bound or returned | lend it, match it in place, or `vec.swap`/`vec.remove` it |
| E2070 | a type or size left out that nothing says | write all arguments, as the hint shows, or the type of the `let` |
| E2501, E2502 | used after consuming | borrow first, consume last, use the returned value |
| E2503 | never consumed | drop, return or pass it on |
| E2504 | consumed on one branch only | consume on every branch |
| E2505 | consumed a `ref` | `Str.clone`, or take by value |
| E2508 | loop consumed an outer value | make it a loop variable |
| E2509 | lambda consumes or keeps a linear value | pass it as an argument of the function |
| E3005 | recursive data not linear | `: Own` |
| E3009 | type not known at run time | instantiate at a known type |
| E3060 | a page's own thread would wait for a channel | `spawn` a proc that waits, and get its results with `work.receive` |
