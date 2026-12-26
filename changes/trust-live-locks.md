### Added

- `std/order.vow`: locks with levels. A thread that has a lock may only take one of a higher level, or the program does not compile, so threads
  cannot wait for each other's locks in a circle. `examples/philosophers.vow`.
- `vow check --waits` lists where threads wait without such an order (channels, cells, tokens) and where one waits for a connection or for
  bytes while it may have a lock. With `--window` it is about the window of a page.

### Fixed

- What a `derive` of the program made was in no file for `--waits`, `--ends`, `--stack` and the rules about whole programs in the first run, and at
  the `derive` when it came from the cache. Now it is at the `derive` in both, and the answers are the same.
- A note that names a place in what a `derive` made says the line there, and not one in the file with the `derive`.
