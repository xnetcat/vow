### Speed

- **`vow check`, `vow build` and `vow run` after no change** say and write again what the last run did, without checking or building.
- **After a change** only the files with it are read closely, and only what depends on it is checked. A comment, or the body of a `proc`, concerns nothing else.
  Code is generated again only if the change leaves something else to run.
  What a `derive` of the program makes of a type is made again when the file with its function changes, or one that this imports.

### The compiler and the tools

- `.vow-cache` stays below 512 MiB: what was not used for the longest time is removed. If other users can write to the cache or to a directory in it, that is not used, and `vow` says so.
  Version 0.1.0 made `.vow-cache` so that on many systems the group could write to it. `vow` takes that right away and uses it. A directory that `VOW_CACHE_DIR` names
  keeps its rights if it has another name: `chmod go-w DIR DIR/*` once, or delete it.
- A service in a file that another file does not import has no effect on that file any more. Before, a call of a function named like the service (`Log.twice` beside a
  `service Log`) could be refused with `E2002`, depending on the order of the imports.
- `vow build` into a directory that cannot be written is an error also when the file there is already right.
