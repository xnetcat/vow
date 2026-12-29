### The compiler and the tools

- A program that needed much memory once and then waits gives it back, also that of small blocks, which it kept before. An HTTP server with four threads that had answered six requests of 64 MB each
  kept 128 MB; now it has 4 MB after 0.2 s without a request. It happens before a wait for a channel, a token, a time, a pipe (not on Windows) or several sockets, if 16 MiB or more could go back. In WebAssembly nothing goes back.
- On Linux for x86-64 a heap that grows by small blocks gets memory pages of 2 MB, as one that grows by large ones did. Trees of 512 MB take about half the time.
- A program on Linux that stopped asking for such pages, because the system had none, asks again after about 10 s.
