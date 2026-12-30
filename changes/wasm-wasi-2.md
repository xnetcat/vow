### The compiler and the tools

- `vow build --target wasi2` makes a component of WASI 0.2 of a whole program, without an adapter: arguments, environment, streams, files, clocks, random numbers and sockets. wasmtime and
  jco run it. `net`, `http` as a client or for one connection after the other, and `tls` work there, with deadlines and tokens ([`docs/WEB.md`](../docs/WEB.md#a-program-as-a-component)).
- The exports of a component (`--target component`) may use files, streams, clocks, random numbers, the environment and sockets. The component imports the interfaces that they need and
  no others. Before, this was `E3900`. A component whose exports only compute is the same, byte for byte.

### The standard library

- New names, which a program cannot use for its own: `env.entries`, `net.lookup_here`, `net.resolve_once`, `net.resolved`, `net.tcp_socket`, `net.udp_socket`, `time.read`.
