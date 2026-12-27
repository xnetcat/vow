# Security

## What is a security problem

Vow promises that a checked program is memory safe and that what it proves is true. So these are
security problems:

- a program that `vow check` accepts and that reads or writes memory it does not own, uses
  memory after it is freed or frees it twice, in any target;
- a program that `vow check` accepts and that proves a false statement, without an `axiom` of
  its own that is false. That both checkers accept it is not needed: one of them accepting it
  while `vow check` says ok is enough;
- compiled code that does something else than the checked program says, in a way that leads to
  one of the above;
- `vow check`, `vow build`, `vow fetch` or `vow fmt` on a source file or package of a stranger
  running code, or reading or writing files outside what the command is about;
- a flaw in the standard library (for example in `std/tls.vow` or `std/http.vow`) or in `web/` that a stranger
  who sends input to a program can use.

The parts that are trusted without a proof are listed in [`README.md`](README.md). A mistake in
one of them counts as above. A compiler that crashes, rejects a correct program or prints a bad
message is an ordinary bug; open an issue.

`vow run`, `test`, `bench`, `profile` and `doc` execute code of the program, so they are not for programs you do not trust.

## How to report it

Use GitHub's private vulnerability reporting:
<https://github.com/xnetcat/vow/security/advisories/new> (the "Security" tab, "Report a
vulnerability"). Do not open a public issue. Send the smallest program that shows the problem,
the commands you ran, what happened, and the commit or version.

## Supported versions

Only the latest release, and `main`. There are no fixes for older versions.

No outside party has audited Vow.
