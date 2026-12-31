### The compiler and the tools

- `vow check` lists what each `compile fn` replaces: the function, the one that runs, and the lemma, for the program and for each package. `--json` has them in
  `replaced`, and `vow build` says how many there are.

### The standard library

- A signal no longer makes a limit of time start again. `net.accept`, reads, writes and `net.connect` with a limit, on Linux, waited for ever in a program that
  got a signal more often than its limit is long. Such an operation now ends within twice its limit, and without signals as before. `net.connect` gives
  `io.timed_out()` also where the system calls it "already in progress", and `watch.readable` no longer says "no" early because of a signal.
