# Input and output

How a Vow program reads files and streams, talks to other programs over the network, and
serves HTTP. The library is written in Vow over a small set of trusted operations. The
examples here are checked by `crates/cli/tests/guide.rs`.

## The modules

| Import | Has |
|---|---|
| `std/io.vow` | handles, the standard streams, reading and writing, buffered readers and writers, error codes |
| `std/fs.vow` | files and directories |
| `std/env.vow` | arguments and environment variables |
| `std/time.vow` | clocks, waiting, dates |
| `std/random.vow` | random bytes from the system, and a generator that repeats itself |
| `std/net.vow` | TCP and UDP over IPv4 and IPv6, addresses, names |
| `std/http.vow` | an HTTP/1.1 server and client, with and without TLS |
| `std/tls.vow` | TLS 1.3 over a connection: [`TLS.md`](TLS.md) |
| `std/text.vow` | searching, splitting, trimming, parsing, sorting strings |

Each module is an ordinary source file with a comment on every declaration: read it for the
details. A module imports what it needs, and a file that imports `std/http.vow` can use all of
the others.

## Three rules

**Effects are procs.** Everything that touches the outside world is a `proc`. A `fn` cannot call
one, so a type or a proof never depends on what a file says.

**A handle is owned.** An open file, stream or connection is an `io.Handle`, a linear value. It is
closed exactly once, by `io.close`; a program that forgets it, closes it twice, or uses it after
closing does not check. It comes only from an operation that opens something: it cannot be made
from a number. Operations that only use it take it as `ref`.

**An error is a value.** What can fail returns a type with a constructor `error(code)`. The code is
the Linux error number, the same on every target. The common ones have names (`io.not_found()`,
`io.timed_out()`, `io.broken_pipe()`), and `io.message(code)` gives the text of any. There are no
exceptions, and nothing is a signal: writing to a closed pipe is `error(32)`. `let s = fs.read(path)?;` passes an error on to the
caller ([`LANGUAGE.md`](LANGUAGE.md) 6.9), and `needs fs.Files` lets a test say what the disk does (5.10,
[`LIBRARY.md`](LIBRARY.md)).

```vow
import "std/fs.vow";

proc size_of(ref path: Str) -> i64 {
  match fs.open(path) {
    error(code) => 0 - code,
    ok(h) => {
      let r = match io.read_all(h) {
        ok(s) => { let n = Str.len(s); Str.drop(s); n },
        error(code) => 0 - code,
      };
      io.close(h);
      r
    },
  }
}

proc main() -> i64 {
  let path = "/no/such/file";
  io.print_i64(size_of(path));
  Str.drop(path);
  std.print_line(io.message(io.not_found()));
  0
}
// prints: -2
// prints: no such file or directory
```

```vow-error
// expect: E2503
import "std/fs.vow";

proc leak(ref path: Str) -> i64 {
  match fs.open(path) {
    error(code) => code,
    ok(h) => 0,
  }
}
```

## Arguments, lines, and the standard streams

`vow run FILE -- ARG...` passes arguments, and a built program takes them as usual. `env.args()`
gives them without the program's name. `io.reader` reads a handle in pieces of 64 KiB and owns it
until `io.close_reader`; every operation on it gives it back.

```vow
import "std/fs.vow";
import "std/env.vow";

// The number of lines that contain `wanted`.
proc matching(h: io.Handle, ref wanted: Str) -> io.Value {
  loop (r: io.Reader = io.reader(h), n: i64 = 0) -> io.Value {
    match io.read_line(r) {
      end(r) => { io.close_reader(r); break(io.Value.ok(n)) },
      error(r, code) => { io.close_reader(r); break(io.Value.error(code)) },
      line(r, s) => {
        let found = text.contains(s, wanted);
        Str.drop(s);
        continue(r, if found { n + 1 } else { n })
      },
    }
  }
}

proc main() -> i64 {
  match env.args() {
    error(code) => code,
    ok(args) => {
      let wanted = text.nth(args, 0, "");
      text.drop_list(args);
      let r = match io.stdin() { ok(h) => matching(h, wanted), error(code) => io.Value.error(code) };
      Str.drop(wanted);
      match r {
        ok(n) => { io.print_i64(n); 0 },
        error(code) => { io.eprint_line(io.message(code)); 1 },
      }
    },
  }
}
// prints: 0
```

- `io.read_line` allows a line of any length. For input from strangers use
  `io.read_line_max(r, most)`.
- `io.take_exact(r, s, n)`, `io.take_until(r, s, stop, most)` and `io.fill(r)` are for formats that
  are not lines. `io.write_back(r, s)` writes to the connection a reader reads from.
- `io.writer(h)` gathers what `io.put` and `io.put_line` give it. The first error stays in the
  writer, so that only `io.finish` needs to be looked at: it writes the rest, closes, and is `ok`
  when everything was written.
- `io.eprint_line(s)` writes to the standard error at once.

### When printed output is written

`io.print_str`, `io.print_i64` and `std.print_line` hold output back, up to 64 KiB, when the
standard output is a file or a pipe; to a terminal every call writes. What is held back is written

- when the program ends: by returning, `abort`, running out of memory or stack, or an invalid
  memory access;
- before an operation that can wait: a read, `accept`, `connect`, receiving, sleeping, and a write
  to anything else, so that a prompt is seen before the answer is awaited and the order of
  output to different streams is the order in the program;
- by `io.flush()`.

When the standard output cannot be written, the program ends there, with status 1. On a full disk or
another error it says so on the standard error; when the reader of a pipe has gone it says nothing,
as `head` expects of the programs before it.

`io.stdout()` gives a handle on the same stream. Mixing it with `print` keeps the order.

## Files

Paths are strings of bytes: they need not be UTF-8, and nothing in them is changed. A zero byte
in a path is the error `io.invalid()`.

| | |
|---|---|
| `fs.read(path)`, `fs.write(path, s)`, `fs.append_text(path, s)` | whole files |
| `fs.open`, `fs.create`, `fs.create_new`, `fs.append` | a handle; `create_new` fails when the file is there |
| `fs.copy(from, to)`, `fs.copy_all(from, to)` | by path, and between handles; a file is never copied onto itself |
| `fs.seek`, `fs.position`, `fs.seek_end`, `fs.sync` | on handles of files |
| `fs.metadata`, `fs.link_metadata`, `fs.metadata_of_handle`, `fs.exists` | kind, size, mode, time of change |
| `fs.list`, `fs.create_dir`, `fs.create_dir_all`, `fs.remove`, `fs.remove_dir`, `fs.rename`, `fs.join` | directories |

To replace a file so that nobody ever sees half of it, write a new file beside it, `fs.sync` it, and
`fs.rename` it over the old one.

## Time and random numbers

`time.now()` is the time in nanoseconds since 1970, `time.monotonic()` a clock for measuring that is
never set back. `time.sleep(ns)`; `time.after(at, ns)` is the end of a wait that begins at `at`, and
the largest number instead of one that wraps. `time.rfc3339(ns)` and `time.http_date(ns)` format,
`time.civil(ns)` gives the parts. All dates are in UTC; `std/calendar.vow` reads dates, counts with them and knows distances from
UTC ([`LIBRARY.md`](LIBRARY.md), section 5).

`random.fill` and `random.seed` get bytes from the system that are fit for keys. The generator
(`random.from`, `random.next`, `random.below`) is a pure function of its seed, not fit for secrets:

```vow
import "std/random.vow";

proc main() -> i64 {
  loop (i: i64 = 0, rng: random.Rng = random.from(42)) -> i64 {
    if i == 3 { break(0) } else {
      match random.below(6, rng, auto) {
        mk(value, rng, lo, hi) => { io.print_i64(value + 1); continue(i + 1, rng) },
      }
    }
  }
}
// prints: 1
// prints: 4
// prints: 4
```

## The network

```vow
import "std/net.vow";

// Sends one line and gives back the first line of the answer.
proc ask(ref host: Str, port: i64, line: Str) -> io.Text {
  match net.dial(host, port, 5000000000) {
    error(code) => { Str.drop(line); io.Text.error(code) },
    ok(h) => {
      net.set_timeouts(h, 5000000000, 5000000000);
      let r = io.reader(h);
      let whole = std.push_newline(line);
      let sent = io.write_back(r, whole);
      Str.drop(whole);
      match sent {
        error(code) => { io.close_reader(r); io.Text.error(code) },
        ok => match io.read_line_max(r, 1000) {
          line(r, s) => { io.close_reader(r); io.Text.ok(s) },
          end(r) => { io.close_reader(r); io.Text.error(io.reset()) },
          error(r, code) => { io.close_reader(r); io.Text.error(code) },
        },
      }
    },
  }
}

proc main() -> i64 {
  let s = "::1";
  match net.parse_ip(s, 80) { some(a) => std.print_line(net.show(a)), none => Unit.unit };
  Str.drop(s);
  0
}
// prints: [::1]:80
```

- A connection is an `io.Handle`: everything of `io` works on it.
- `net.listen(net.local(port))` listens on 127.0.0.1, which only this machine can reach;
  `net.any(port)` on every address. Port 0 is any free one, and `net.listener_address` says which.
  `net.accept` waits for the next connection. A listener is owned like a handle
  (`net.close_listener`).
- Everything waits. `net.set_timeouts(h, reading, writing)` limits each single read and write; after
  that it is the error `io.timed_out()`. Set it on every connection with someone you do not trust.
  0 is no limit; less than a microsecond, or a negative number, is a microsecond.
- A port is a number from 0 to 65535. With any other one every operation is the error
  `io.invalid()`, and `net.parse_ip` gives `none`.
- `net.finish_writing(h)` tells the other side that nothing more comes, and lets it still answer.
- `net.udp(address)`, `net.send_to`, `net.receive_from` for datagrams.
- `net.lookup(name, port)` finds the addresses of a name: in `/etc/hosts`, then from the name
  servers in `/etc/resolv.conf`, over UDP and, for long answers, TCP. Search domains and other
  options there are not used. It asks up to 3 servers twice, for at most 2 seconds each, however
  slowly an answer comes. IPv4 addresses come first. `io.not_found()` means that there is no such
  name; a file that cannot be read, or servers that do not answer, are other errors.
  `net.dial(name, port, wait)` connects to the first address that answers.

A thread serves one connection at a time. `http.serve` uses several threads, and `http.serve_with` gives each
of them a state, such as a handle to what they share ([`THREADS.md`](THREADS.md), section 4). For a server of
your own, `net.share_listener` gives each thread its own handle of the same listener.

**Waiting that can be stopped.** `net.accept_until`, `connect_until`, `dial_until`, `lookup_until`, `fill_until`, `write_until` and `receive_until` take a `task.Stop` as their
last argument ([`THREADS.md`](THREADS.md), section 7) and return `io.stopped()` when it is stopped or its deadline is over, whatever they wait for. Three things to know:

- The limits of `net.set_timeouts` do not hold for them. For a limit of one operation give it a child with a deadline, `task.child_for(s, ns)`.
- `net.accept_until` makes the listener one that does not wait, for everybody who shares it: from then on `net.accept` on it returns `io.timed_out()` when nobody is there.
- After `io.stopped()` from `net.write_until` a part of the text may have been sent, so the connection is of no more use for a protocol.

## HTTP

A server is a loop over connections, and in each a loop over requests. `http.next` gives a request
and a linear `http.Waiting`; the only way on is to answer it, so that every request gets exactly one
answer.

```vow
import "std/http.vow";

proc answer(w: http.Waiting, q: http.Request) -> http.Conn {
  match q {
    mk(method, target, minor, headers, body) => {
      let path = http.path(target);
      let root = "/";
      let found = text.compare(path, root) == 0;
      Str.drop(root);
      Str.drop(path);
      Str.drop(method);
      Str.drop(target);
      http.drop_headers(headers);
      Str.drop(body);
      http.respond(w, if found { http.text(200, "hello\n") } else { http.text(404, "nothing here\n") })
    },
  }
}

proc serve(h: io.Handle) -> Unit {
  loop (c: http.Conn = http.open(h, http.limits())) -> Unit {
    match http.next(c) {
      closed(why) => break(Unit.unit),
      request(w, q) => continue(answer(w, q)),
    }
  }
}

proc run(l: net.Listener) -> i64 {
  loop (l: net.Listener = l) -> i64 {
    match net.accept(l) {
      ok(h) => { serve(h); continue(l) },
      error(code) => { net.close_listener(l); break(code) },
    }
  }
}
```

`examples/http_server.vow` is a complete one. What the library does by itself:

- **Reading.** Bodies by length and chunked, several requests on a connection, `Expect:
  100-continue`, HTTP/1.0 clients. A request comes as a whole, with its body in memory.
- **Targets.** `/path?query`, `*` for `OPTIONS`, and `http://host/path?query`, which clients send to a
  proxy; of visible ASCII, without a `#`. When the target names a host, that is the host of the
  request: the field `host`, whatever it said, has it instead, so that a program sees one answer.
- **Refusing.** Anything that is not exactly the form of RFC 9112 is answered with a status from 400
  on and ends the connection; `http.next` then says `closed(status)`. That includes everything by
  which one request can be hidden in another: `Content-Length` twice, with a sign, or together with
  `Transfer-Encoding`; `Transfer-Encoding` that is not just `chunked`, or in HTTP/1.0; lines that end
  with LF alone; a space before a colon; continued lines; wrong chunk sizes; more than one `Host`,
  or none in HTTP/1.1; a `Host` that is not a name or an address with perhaps a port.
- **Limits.** `http.limits()` has the defaults: a first line of 8 KiB, fields of 64 KiB together and at
  most 100, a body of 1 MiB, 10 seconds without a byte, 60 seconds for a request and for the client to
  take each 64 KiB of an answer. `http.with_body` and `http.with_times` change them.
- **Answering.** `http.respond` adds `date`, `content-length` and `connection`. A response that would
  break the protocol (a name that is no token, a line end in a value, a `content-length` of its own)
  is replaced by the status 500, so text from outside in a header cannot add another header. The
  statuses 204, 205 and 304 are sent without the body. `http.start`, `http.send` and `http.finish`
  send an answer in pieces.
- **Paths.** `http.path`, `http.query(target, name)` and `http.decoded`. A path is not decoded and not
  cleaned of `..`: do both before using it as the name of a file.

A client fetches one document with `http.fetch(url, limits)`, sends any request with `http.request`, or
several on one connection with `http.connect` and `http.ask`. It has the same limits and is as strict.
`http.fetch_until`, `http.request_until` and `http.connect_until` give up when a token is stopped, and `http.serve_until` is a server that ends with one, after the requests
that have begun ([`THREADS.md`](THREADS.md), section 7).
Redirections are not followed. An `https://` address is fetched with TLS from a server whose certificate this
machine trusts, and `http.serve_secure` is a server with a certificate of its own: [`TLS.md`](TLS.md).

```vow
import "std/http.vow";

proc main() -> i64 {
  let url = "ftp://localhost/";
  let r = match http.fetch(url, http.with_body(http.limits(), 10000000)) {
    // `io.message` too, but it does not know the errors of TLS.
    error(code) => { std.print_line(tls.message(code)); 1 },
    ok(r) => match r {
      mk(status, headers, body) => {
        http.drop_headers(headers);
        std.print_line(body);
        if status == 200 { 0 } else { 1 }
      },
    },
  };
  Str.drop(url);
  r
}
// prints: invalid argument
```

## Targets

| | Linux, macOS | WebAssembly in Node | WebAssembly in a browser |
|---|---|---|---|
| Streams, arguments, environment | yes | yes | those given to `loadVow` |
| Files and directories | yes | yes | `io.unsupported()` |
| Clocks, random bytes | yes | yes | yes |
| Waiting | yes | yes | in a worker |
| Sockets, so `net` and `http` | yes | `io.unsupported()` | `io.unsupported()` |

A module imports the one function `vow.sys`, and only when it uses an operation. `web/vow.js` implements
it (`loadVow`, and `systemCalls` for other loaders). Sockets are missing in Node because Node has none
that a program can wait on.

A program that does not use an operation has none of this in it.

A program for macOS gives the same error numbers as on Linux, also where macOS has others or none, and the same
one of several. What the systems themselves do differently stays: the usual file system of macOS takes
`a` and `A` for the same name, takes only names that are UTF-8 (error 84), and has no `/proc`; a path has at most
1023 bytes there (error 36), and the time of a file ends in the year 2262.

## What is trusted

The declarations with `builtin` in the modules are believed, not proved. There are 41 and the type
`io.Handle`. Each does one operation of the system, or one step on a string, and the comment on each says why it is safe. In general:

- An address given to the system is the start of a `Bytes` or `Str` the program owns or borrows,
  plus an offset; the declaration demands proofs that the offset and the length lie inside.
- An operation that writes into a buffer consumes it and gives it back. What the bytes are is never
  stated: no proof can rest on what a file said, or on two reads giving the same.
- What is stated is only that the count that came back is between 0 and what was asked for. The
  generated code checks that before it gives the `ok`, and makes any other answer the error 5, so the
  promise does not rest on the host.
- `net.option_once` demands a proof that the option is one of eight whose value is only numbers: there
  are options whose value has an address in it, which the system would follow.

## For work on the compiler

The intermediate language has one operation for all of this, `Sys { op, args }`, and one table for what
each `op` is: `crates/ir/src/sys.rs`. A row gives the Linux number and, for each operand, whether it is a
number, an address the system reads or writes (and which operand is the length, or how many bytes a
structure has), or a path. Everything else follows from the row: the check of the operands
(`check.rs`), the test that every range lies in the memory before the system sees it, which memory the
optimiser must take for read or written, and whether the output held back is
written first (every row that is not `quiet`). The result
is an `i64`: a value, or minus the error number.

To add an operation: a row in the table, its behaviour in the interpreter's world
(`crates/backend/src/world.rs`), its number in `web/vow.js` if it makes sense there, a row in
`crates/lower/src/sys.rs` for the builtin, and the declaration in the module that owns it. The random
tests of the back end take it up from the table.

The world of the interpreter is in memory: files, streams, clocks, random bytes from a seed, and
connections whose other side is a script. `World::fail_at` makes one operation fail and
`World::limit_transfers` makes every transfer short. `with_faults` in
`crates/cli/tests/outside/mod.rs` runs a program once for each operation and error, and demands that it
leaves no block and no handle behind. Use it for every new module.
