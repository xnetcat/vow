Write `cache.vow`: a cache of texts that expire.

- `type Cache : Own`
- `proc cache_new(life: i64) -> Cache`: an empty one, whose entries live for `life` nanoseconds
- `proc cache_put(c: Cache, ref key: Str, value: Str) -> Cache`: puts a value there, in the place of an older one with this key, and its life begins
- `proc cache_get(ref c: Cache, ref key: Str) -> option.Owned(Str)`: a copy of the value, or `none` when there is none or when `life` nanoseconds or more have passed
- `proc cache_drop(c: Cache)`: frees everything

The time comes from the service `time.Clock` (`time.Clock.now()`), so that a test can give it a clock of its own; say so in the signatures of the procs that need
it, and of no others. Write tests as well, in `tests.vow`, with a clock that does not wait. `cache.vow` has no `main`.
