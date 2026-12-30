### The language and its checkers

- Under `overflow trap`, which is the default, a loop ends where one of its variables is counted up by a sum: `loop (i: i64 = 0) { .. continue(i + 1) }`. The program ends at the latest when `i + 1` does
  not fit. It was `E2702`, unless the body compared `i` with something. With `overflow wrap` and `+%` nothing has changed. Programs that said `ends` and were refused for this alone are accepted.

### The library

- 3,500 of its 3,973 procs are known to end; it was 1,348 of 3,800. A program whose `main` says `ends` can read JSON, YAML, TOML, XML, Markdown, CBOR, MessagePack, Protocol Buffers, CSV, a grammar and
  regular expressions, and use channels, tasks, `std/shared.vow` and `std/par.vow`. For most of them the reason is a limit on how deep the input is or a number of rounds that is counted: at most 2^63.
- `chan.finish` and `chan.drop` end, so a program with channels can say `ends`.
- `task.jobs` says `forever`. A proc with `ends` that calls it is refused; before, nothing was known about it and it was refused as well.
- A read or a write that a signal interrupts is tried again as often as `io.tries()` says, in the last places that tried without a limit; then the error is given back.
- `chan.never(x)` is for an arm that is never taken: it takes `x` and gives any type, and ends the program if it is called.
- New names, which no program can declare any more (`E1003`): `chan.never`, `io.read_text_part`, `http.write_on`, `http.wire_bye`, `http.respond_with`, `json.free_values`, `md.free_nodes`, `toml.free_values`,
  `xml.free_nodes`, `protobuf.behind_comments`, `protobuf.Start`, and names with `_at` behind that of a proc of the library, such as `json.push_at`, `md.build_at`, `sqlite.eval_at` and `yaml.block_at`. The inner procs of these
  parsers that call each other have one parameter more.
- Reading grammars takes 1.3% fewer instructions, JSON, TOML, XML, YAML, Protocol Buffers and Markdown to HTML 0.2 to 0.9% more, and an answer of an HTTP server 0.4% fewer. Statements in SQLite take 1.7% more.
- Checking a program with SQLite, YAML, Markdown, Protocol Buffers and HTTP from an empty cache takes 15% more processor time (13.7 s, it was 11.8 s): there is more to prove.

### Tools

- `vow fmt --light` and `vow expand` read each file with its `overflow` mode, as `vow check` does. A loop that ends because a sum is tested was refused by them.
