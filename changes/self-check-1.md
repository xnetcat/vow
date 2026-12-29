### The compiler and the tools

- `vow core FILE -o OUT` writes the elaborated declarations of a program and of all that it imports, in a format with a version, for other checkers.
- `apps/vcheck` is a third checker for a part of the core language, in Vow. It is proved that what it accepts follows the rules that are written down beside it, in Vow, too.
  `docs/internals/self.md` says what is proved and what is not. `vow check` does not use it.
