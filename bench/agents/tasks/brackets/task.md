Write `brackets.vow`, a program that reads its standard input to the end and looks at the brackets `( ) [ ] { }` in it. Other bytes do not matter.

- All of them are closed by the right one in the right order: it prints `ok`, and its exit status is 0.
- Otherwise it prints one line and its exit status is 1: `wrong at N` for the first closing bracket that does not fit, where N is its place in
  bytes, from 0; or, when none is wrong but some are still open at the end, `open N`, where N is how many.
