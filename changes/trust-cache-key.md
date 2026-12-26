### The compiler and the tools

- **A `.vow-cache` that came with somebody else's files is not used.** What `vow` remembers counts only if it was written with your key, which `vow` makes when it needs it first:
  `~/.local/state/vow/key`, on macOS `~/Library/Application Support/vow/key`. An earlier cache is written anew once.
- `VOW_CACHE_KEY` holds a key for CI jobs and containers that share a cache and begin with an empty home. Without a key there is no cache, and `vow` says so.
- A key in the directory of the program or of the cache is not used, unless that is in your home as the system knows it: it can have come with the program.
