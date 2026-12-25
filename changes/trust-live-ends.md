### Added

- A `proc` can say that it `ends`, and both checkers prove it. A loop ends when one of its numbers gets smaller or larger in every round, or
  when it goes on with a part of a data value; where that is not seen, `ends by MEASURE` says what gets smaller, for a loop and for a proc that calls
  itself. A server says `forever`: only its loops with that word may go on, and each round ends or waits.
  What calls C can say neither: C may keep a proc and call it later.
- `vow check --ends` lists which procs end and what is in the way in the others.
- `vow check --stack` has a bound for a proc with a measure.

### Changed

- An operation that a signal interrupted is tried again a million times and no longer without an end; then it gives the error `io.interrupted()`.
