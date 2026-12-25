### Fixed

- A program that built its vectors by letting them grow, and then dropped them all at once, sometimes kept their memory: two threads with
  256 MB of `vec.push` in 1 of 700 runs on a Mac, and arrays that grow by a quarter or a half each time in most programs. It
  goes back to the system now. On Linux and macOS.
