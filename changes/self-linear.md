### The language and its checkers

- `apps/vcheck`, the checker in Vow, judges linear values, `ref` and views (LANGUAGE.md 7.2, 7.3 and 7.5, but for loops and threads). Its rules stand in `uses.vow`, and `once.vow` proves of them that an owned variable is consumed once and not used after that, and that a borrowed one is not consumed, on each path through a body that does not end in a `match` without arms.
  Of the declarations of `examples/` it leaves 5,424 not judged, before 14,539, and proves 31,221, of these 11,646 with axioms and 2,950 with something that was not judged; there were 20,864, 3,771 and 1,034. It takes 7.3 s for them, before 2.1 s. `vow check` does not use it.
- The first line of the file that `vow core` writes is now `vow-core 4`. A `ref` parameter that `-> ref(a)` names has [a mark of its own](../docs/internals/self.md#the-format).
