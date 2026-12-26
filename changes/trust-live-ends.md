### Added

- A `proc` can say that it `ends`, and both checkers prove it. A loop ends when one of its numbers gets smaller or larger in every round, or
  when it goes on with a part of a data value; where that is not seen, `ends by MEASURE` says what gets smaller, for a loop and for a proc that calls
  itself. A server says `forever`: only its loops with that word may go on.
  What calls C or the host of a page can say neither: C may keep a proc and call it later, and a script may call an `export` again.
- `vow check --ends` lists which procs end and what is in the way in the others.
- `vow check --stack` has a bound for a proc with a measure.

### Changed

- `io.read`, `io.write`, `io.write_all`, `net.connect`, `net.send_to`, `fs.open_with`, `fs.sync`, `time.sleep_until` and `random.fill` try an operation that
  a signal interrupted a million times in a row and no longer without an end; then they give the error `io.interrupted()`. The others, such as `net.accept`, are as before.
