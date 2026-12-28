### The compiler and the tools

- What rewrites a source file keeps every comment, in its order, but for those of a declaration that is removed: `vow fmt`, `vow fmt --light`, `vow lint --fix`, renaming and the
  actions of an editor. `fmt --light` deleted comments in the second and later members of a `rec` group, and `lint --fix` in statements, imports and branches that it took out. A
  finding whose fix would take a comment away is reported without a fix, and says so. A comment in an expression no longer hides a finding about it.
- `vow lint --fix` leaves what `vow test` calls by its name, such as `T.gen` for a test with a parameter of the type `T`, and the words `f.says` of a message. A fix is only made when
  `vow test` makes the same of the tests afterwards.
- `vow lint --fix` removes an unused declaration alone when something else stands on its line. It took the whole line, tests too.
- `source.fixAll.vow` gives an editor changes that do not overlap, and the fix for an unused declaration also removes what only uses it, so that the program checks when an
  editor makes that fix alone.
- `vow fmt --light` is done after one run. `(97 <= b && b <= 122) || c` became `(b in 97..=122) || c`, and only a second run took the brackets away.
- Renaming a function takes `f.says` along, and says why `T.eq` cannot get another name while `==` needs it.
- An action of an editor that adds arms or an import puts them behind the comment of the line before.
