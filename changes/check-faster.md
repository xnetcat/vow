### The language and its checkers

- `vow check` without a cache takes less processor time than in v0.3.1, although the second checker now follows a written proof for each `auto` about numbers: 201 s for 242 modules
  of the library, one after the other on one thread, where v0.3.1 took 219 s. The 60 programs in `examples/` took 32 s in both, 17 programs in `apps/` 41 s after 44 s. Modules whose proofs have become more
  take longer: `std/laws/map.vow` 5.8 s after 4.4 s.

### The compiler and the tools

- `vow check` uses what it remembers of whole files also in a package with `allow` in its `vow.pkg`. Before, it read and parsed every file again there.
- `vow fmt --light` and `vow expand` no longer copy all names of the library for each declaration that they try. For `apps/vjq/eval.vow` they take 12 % and 7 % less
  processor time than before that.
