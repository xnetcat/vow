### The compiler and the tools

- **A `.vow-cache` that came with somebody else's files is not used.** What `vow` remembers counts only if it was written with your key, which `vow` makes when it needs it first:
  `~/.local/state/vow/key`, on macOS `~/Library/Application Support/vow/key`. An earlier cache is written anew once.
- `VOW_CACHE_KEY` holds a key for CI jobs and containers that share a cache and begin with an empty home. Without a key there is no cache, and `vow` says so.
