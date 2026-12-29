### The compiler and the tools

- `vow check` and `vow build` use several processors: as many as the process may use, at most 8. With 4 threads and nothing in the cache, `vow check` of `examples/http_server.vow` takes
  1.1 s where it took 2.1 s, and `vow build` of it 2.8 s where it took 4.1 s. `VOW_THREADS=N` sets another number, and `VOW_THREADS=1` works on one thread as before. The files that are
  built, the messages and the cache are the same with every number. A small program, and one that comes out of the cache, still takes one thread.
