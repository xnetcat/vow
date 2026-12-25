### Speed

- **`vow check`, `vow build` and `vow run` after no change** say and write again what the last run did, without checking or building.
- **After a change** only the files with it are read closely, and only what depends on it is checked. A comment, or the body of a `proc`, concerns nothing else.
  Code is generated again only if the change leaves something else to run.

### The compiler and the tools

- `.vow-cache` stays below 512 MiB: what was not used for the longest time is removed. A cache directory that other users can write to is not used.
