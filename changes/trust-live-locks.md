### Added

- `std/order.vow`: locks with levels. A thread that has a lock may only take one of a higher level, or the program does not compile, so threads
  cannot wait for each other's locks in a circle. `examples/philosophers.vow`.
- `vow check --waits` lists where threads wait without such an order (channels, cells, tokens) and where one waits for a connection or for
  bytes while it may have a lock. With `--window` it is about the window of a page.
