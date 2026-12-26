### The standard library

- WebSocket (`std/websocket.vow`): server and client, also over TLS, and from other threads. `ui.socket` in a page.
  `examples/chat.vow` is a chat with its page and server.
- The Model Context Protocol (`std/mcp.vow`): servers and clients over the standard streams and over HTTP. `derive (schema)`
  writes the JSON Schema of a type.
- HTTP/2, server and client. A server offers it after `http.with_two`, and without TLS with `http.with_known_two`; `http.ask_all` sends several requests at once.
- HTTP/1.1: bodies in pieces, trailers, `Range` and tags, compression, forms with files, cookies, events (`std/sse.vow`, `ui.events`), and
  `std/client.vow`, a client that keeps connections and cookies and follows redirections, also through a proxy. From
  `https://` to `http://` it goes only after `client.allow_http`.
- `http.serve` waits for all connections that are silent or slow with one thread (`std/watch.vow`), also in the middle of a handshake or a request, so
  they no longer keep its threads busy. What it keeps of all of them together is limited (64 MiB and a body for each thread).
- TLS 1.3: sessions are resumed, clients may have certificates, stapled answers about revocation, ML-KEM with X25519, Ed25519, and several
  protocols on one port (`tls.offer`). AES and SHA-256 use the instructions of the processor.
- `std/crypto`: Ed25519, SHA-3 and ML-KEM.

### The compiler and the tools

- `vow mcp` gives an agent `check`, `query`, `expand`, `guide` and `test` as tools.
