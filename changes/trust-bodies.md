### The language and its checkers

- `vow check` reads the bodies of functions a second time, too, with the parser of the second checker, and compares them with the terms that were checked: a mistake of the parser or of the elaborator that would make a
  program do something else than its text is `E4109`, with its place. So far only statements were compared. That holds for all bodies: of a `fn`, a `proc`, a member of an instance, a law, a `bench` block and what
  `derive` writes. That includes when a sum is computed that can end the program, and which function an operator, `a[i]` or `$"{a}"` calls. `vow check` lists what it could not compare ([`LANGUAGE.md`](../docs/LANGUAGE.md#96-checking-and-trust)).
- The language server and the playground make the same comparison, for the files of the program: the server when nothing has come in for 300 ms, the playground at every check.
- `LANGUAGE.md` says when a sum in an argument is computed that stands in front of a call of a proc (7.3), and that what stands behind the `}` of an `if` or a `match` without a `;` still belongs to it (3.2), and when the last arm of a `match` may have the name of a constructor as a name for the value (3.4).
