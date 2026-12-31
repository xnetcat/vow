# Files, streams and the network

Everything here is a `proc`, returns its errors as values, and closes what it opened exactly once, or the program does not check.

| Import | Has |
|---|---|
| `std/io.vow` | handles, the standard streams, buffered readers and writers, error codes |
| `std/fs.vow` | files and directories |
| `std/dir.vow` | what is below an open directory, without following links |
| `std/env.vow` | arguments and environment variables |
| `std/time.vow`, `std/random.vow` | clocks, waiting, dates; random numbers |
| `std/net.vow` | TCP and UDP over IPv4 and IPv6, names |
| `std/watch.vow` | waiting for many connections with one thread |
| `std/http.vow` | an HTTP/1.1 and [HTTP/2](HTTP.md#http2) server and client; with [`TLS.md`](TLS.md) also HTTPS |
| `std/client.vow`, `std/content.vow`, `std/multipart.vow`, `std/cookie.vow` | what HTTP has besides messages: [`HTTP.md`](HTTP.md) |
| `std/websocket.vow`, `std/sse.vow` | WebSocket; events that a server sends while it has some |
| `std/mcp.vow` | the Model Context Protocol, server and client: [`MCP.md`](MCP.md) |
| `std/text.vow` | searching, splitting, trimming and parsing strings |

Other programs, questions to the user and the terminal are in [`TERMINAL.md`](TERMINAL.md).

`vow guide fs` lists the functions of a module with their types. A file that imports `std/http.vow` can use all the others.

## Reading a file

```vow
import "std/fs.vow";

proc size_of(ref path: Str) -> io.Value {
  let s = fs.read(path)?;                    // an error is the result of `size_of`
  let n = Str.len(s);
  Str.drop(s);
  io.Value.ok(n)
}

proc main() {
  match size_of("/no/such/file") {
    ok(n) => print_line(n),
    error(code) => print_line(io.message(code)),
  };
}
// prints: no such file or directory
```

The results are `io.Text` (`ok(s)`), `io.Value` (`ok(n)`), `io.Done` (`ok`) and `io.Open` (`ok(h)`), each with `error(code)`. The code is the
Linux error number on every target. The common ones have names, such as `io.not_found()` and `io.timed_out()`. Writing to a closed pipe is
`io.broken_pipe()` and no signal.

An operation that a signal interrupts is tried again. `io.read`, `io.write`, `io.write_all`, `net.connect`, `net.send_to`, `fs.open_with`, `fs.sync`, `time.sleep_until` and
`random.fill` do so a million times in a row (`io.tries()`), and then give the error `io.interrupted()`. Each part that was moved starts the count again.

An open file, stream or connection is an `io.Handle`, which has one owner. `io.close` uses it up. Forgetting it is an error:

```vow-error
// expect: E2503
import "std/fs.vow";

proc leak(ref path: Str) -> i64 {
  match fs.open(path) { error(code) => code, ok(h) => 0 }
}
```

A proc with `needs fs.Files` after its result type can be tested with a disk that the test makes up:
[`TESTING.md`](TESTING.md), and [`COOKBOOK.md`](COOKBOOK.md#test-a-full-disk) with a full one.

## Reading lines

`io.reader` reads a handle in pieces of 64 KiB and owns it until `io.close_reader`. Every operation on it gives it back.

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
  let ok(args) = env.args() else { error(code) => code };      // without the program's name
  let wanted = text.nth(args, 0, "");
  text.drop_list(args);
  let r = match io.stdin() { ok(h) => matching(h, wanted), error(code) => io.Value.error(code) };
  Str.drop(wanted);
  match r {
    ok(n) => { print_line(n); 0 },
    error(code) => { io.eprint_line(io.message(code)); 1 },
  }
}
// prints: 0
```

- `io.read_line` takes a line of any length. For input from strangers use `io.read_line_max(r, most)`.
- For formats that are not lines there are `io.take_exact(r, s, n)`, `io.take_until(r, s, stop, most)` and `io.fill(r)`.
- `io.write_back(r, s)` writes to the connection that a reader reads from.

## Writing

`fs.write(path, s)` writes a whole file. `io.writer(h)` gathers what `io.put` and `io.put_line` give it, and keeps the first error, so that only
`io.finish` needs to be looked at: it writes the rest, closes, and is `ok` when everything was written. `io.eprint_line(s)` writes to the
standard error at once.

`print` and `print_line` write at once to a terminal. To a file or a pipe they hold up to 64 KiB back, which is written

- when the program ends, also by `abort`, too little memory or stack, or an invalid access,
- before every operation that can wait, and before a write to anything else, so that the order of output stays,
- by `io.flush()`.

When the standard output cannot be written, the program ends with status 1. It says why on the standard error, except when the reader of a
pipe has gone.

## Files and directories

| | |
|---|---|
| `fs.read(path)`, `fs.write(path, s)`, `fs.append_text(path, s)` | whole files |
| `fs.open`, `fs.create`, `fs.create_new`, `fs.append` | a handle; `create_new` fails when the file is there |
| `fs.copy(from, to)`, `fs.copy_all(from, to)` | by path, and between handles; a file is never copied onto itself |
| `fs.seek`, `fs.position`, `fs.seek_end`, `fs.sync` | on handles of files |
| `fs.resize(h, size)` | cuts a file or fills it with zeros |
| `fs.lock(h, kind, first, count)`, `fs.find_lock` | locks on some bytes of a file, against other processes: `read`, `write` or `none`; not in WebAssembly. On Windows others cannot read what has a `write` lock ([more](internals/windows.md)) |
| `fs.set_mode(h, mode)`, `fs.set_owner(h, uid, gid)` | permissions and owner of an open file; the owner first, since that clears setuid; -1 leaves an owner or a group as it is |
| `fs.copy_access(from, to)` | the access list of an open file for another one: who may do what beside owner, group and others (POSIX ACL, ACL of macOS, ACL of NFSv4, DACL); on Windows not of a directory, which is the error `io.invalid()` |
| `fs.attributes(h)`, `fs.attribute(h, name)`, `fs.set_attribute(h, name, value)`, `fs.remove_attribute(h, name)` | extended attributes on Linux, macOS and FreeBSD, such as `user.note`; elsewhere the error 95 or 38 |
| `fs.sync_path(path)` | `fs.sync` for a file or a directory by its path |
| `fs.metadata`, `fs.link_metadata`, `fs.metadata_of_handle`, `fs.exists` | kind, size, mode, time of change |
| `fs.read_link`, `fs.real_path` | where a link leads, and a path from the root on without links, `.` and `..`; an error where a link leads to a place that has no path |
| `fs.from_system(path)` | a path from an argument or a variable, as the library writes paths: on Windows `src\a` becomes `src/a`, so that `std/path.vow` finds its names |
| `fs.is_absolute(p)`, `fs.normal(p)`, `fs.resolve(dir, p)`, `fs.name(p)`, `fs.parent(p)`, `fs.relative(from, to)` | the functions of [`std/path.vow`](LIBRARY.md#stdpathvow) by the system: on Windows they know disks, machines and `\` ([`std/winpath.vow`](LIBRARY.md#stdwinpathvow)), and what they give has `/`. `fs.resolve(dir, "C:/x")` is `C:/x` there and `dir/C:/x` on Linux, as the system reads it |
| `fs.list`, `fs.create_dir`, `fs.create_dir_all`, `fs.current_dir`, `fs.remove`, `fs.remove_dir`, `fs.rename`, `fs.join` | directories |

A path is a string of bytes, which need not be UTF-8. A zero byte in it is the error `io.invalid()`. To replace a file so that nobody sees half of it,
make a new one beside it with the mode 0600 (`fs.open_with(path, 193, 384)`), and give it the owner, the access list and the mode of the old one, in
this order. Then write it, set the mode once more, since writing takes setuid and setgid away, `fs.sync` it, and `fs.rename` it over the old one. With the mode alone, a file with an access list could be read by more
people than before. After `fs.sync_path` of the directory the new one is also there when the machine stops. `fake.survives` tests such a save with
every step failing ([Library](LIBRARY.md)).

`fs.owner(path)` and `fs.owner_of_handle(h)` give `ok(uid, gid)`, the numbers that `fs.set_owner` takes. `fs.is_same(a, b)` says whether two handles are open to the same file.

### Below an open directory

`std/fs.vow` takes whole paths. Whoever may change a directory in one can put a link in its place, also between a look at it and the use. `std/dir.vow`
is for names that somebody else wrote and for directories in which somebody else may write. A path begins at the open directory there, has to stay in it
(`path.is_local`), and no link on it is followed. The tools of `apps/` that replace files work in open directories in
the same way ([apps](../apps/README.md#files-that-a-tool-writes-again)).

```vow
import "std/dir.vow";

proc main() -> i64 {
  let ok(d) = dir.open(".") else { error(code) => code };
  let r = match dir.read(d, "../secret") { ok(s) => { Str.drop(s); 0 }, error(code) => code };
  dir.close(d);
  print_line(r);
  0
}
// prints: 22
```

| | |
|---|---|
| `dir.open(path)`, `dir.below(d, p)`, `dir.close(d)` | opens a directory: a path of the program, whose links are followed, or one below `d` |
| `dir.read(d, p)`, `dir.file(d, p)` | the content of a regular file, or a handle to read it; a pipe is an error and is not waited for |
| `dir.write(d, p, s)` | the whole file, which takes its name in one step when it is complete, with the permissions of the file that it replaces; makes the directories above it |
| `dir.create_new(d, p, mode)`, `dir.open_with(d, p, flags, mode)` | as in `std/fs.vow` |
| `dir.draft(d, p, mode)`, then `dir.keep(f)`, `dir.keep_new(f)` or `dir.discard(f)` | a file in the making: write to `f.h`. `keep` replaces what has the name, `keep_new` is `io.exists()` then. `mode` is for a new file |
| `dir.make(d, p)`, `dir.remove_dir`, `dir.list`, `dir.metadata`, `dir.remove` | `metadata` and `remove` of a link are about the link |
| `dir.rename(d, p, e, q)`, `dir.place(d, p, e, q)` | from `d` to `e`; `place` is `io.exists()` if something is there |
| `dir.rename_new(from, to)` | `fs.rename` for whole paths that replaces nothing |

A file that `dir.write` or `dir.keep` replaces gives the new one its permissions (0777), its group and its access list, before anything is written to it and again at the end. If the new one cannot
have the group or the list, its own group may do nothing with it, and the others no more than the old group could. Setuid and setgid do not stay. On macOS the new file has the list that its directory
gives to new files for a moment, while it is empty. On Windows, where only the list keeps others from a file, it is an error if the list of the old file cannot be read, and the old file stays. In WebAssembly no access list is seen, and in WASI there are no permissions: a new file has those that the host gives it.

The rights are those that the old file has right before the new one takes its name. Programs that write the same file have to take turns with a lock (`fs.lock` on a file of its own): else one can replace what another has just written, or
changed the rights of.

What comes out of an archive has the permissions of its entry less the mask of the user, whatever was there before: `archive.create`, `archive.draft` and `archive.keep` take nothing over from a file that they replace.

Until it is complete a file is called `.vow-N.part`, where `N` is a random number (so a program that writes like this also reaches `random` in `vow effects`). Names that begin with `.vow-` and end with
`.part` or `.new`, in small letters or capitals, and the short names that Windows gives such files (`VOW-12~1.PAR`), are `io.invalid()` for all that makes, writes or moves something here and in `std/archive.vow`. They can be read, are in the list of a directory, and
`dir.remove` removes one that is still there after a program was killed. `dir.keep` is `io.not_found()` if its file was removed, or the name has another file by then.

A link where a directory has to be is `io.not_directory()`, and one where a file has to be is `dir.is_link()`. A second name of a file (`ln` without `-s`) and a
file system that is mounted below the directory are parts of it. `place`, `keep_new` and `rename_new` are the error `io.invalid()` on a file system that has no such rename,
such as some that come over the network. A directory that may be passed through but not be read is passed through on Linux and by a native program on macOS,
and is `io.denied()` elsewhere.

For a program that goes from one open directory to the next, `std/dir.vow` also has calls that take one name, such as `dir.enter(h, name)`,
`dir.open_name` and `dir.read_link_name(h, name)`, which says where a link leads.

In WebAssembly:

- `place`, `keep_new` and `rename_new` cannot move a directory (error 1). They make a second name first, and then the old one goes. If the system refuses the second
  step, the error comes and both names are there. A file that another process puts at the old name in the meantime stays, except in the few microseconds between the
  last look at it and the removal.
- In Node on macOS and Windows, and in `node:wasi` on every system, a path begins at the name that the directory had when it was opened: there another process can still
  lead out of it ([more](WEB.md)). On Linux, Node needs `/proc`; without it the error is 95. wasmtime opens names in the directory itself.
- In WASI, also on Linux, a directory that may not be read is `io.denied()`. In `node:wasi` on Windows no directory can be listed (`dir.list`, `fs.list`): error 38. There `fs.resize` of a
  file that was opened to append is `io.invalid()`, too.

## Time and random numbers

| | |
|---|---|
| `time.now()` | nanoseconds since 1970 |
| `time.monotonic()` | a clock for measuring, which is never set back |
| `time.sleep(ns)`, `time.after(at, ns)` | waiting; the end of a wait that begins at `at`, without wrapping |
| `time.rfc3339(ns)`, `time.http_date(ns)`, `time.civil(ns)` | a date as text, and in parts, in UTC |
| `random.fill`, `random.seed` | bytes from the system that are fit for keys |
| `random.from`, `random.next`, `random.below` | a generator that gives the same numbers for the same seed; not for secrets |

`std/calendar.vow` reads dates and counts with them ([`LIBRARY.md`](LIBRARY.md#stdcalendarvow)).

```vow
import "std/random.vow";

proc main() -> i64 {
  loop (i: i64 = 0, rng: random.Rng = random.from(42)) -> i64 {
    if i == 3 { break(0) } else {
      match random.below(6, rng) {
        mk(value, rng) => { print_line(value + 1); continue(i + 1, rng) },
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
proc ask(ref host: Str, port: i64, ref line: Str) -> io.Text {
  let h = net.dial(host, port, 5000000000)?;             // at most 5 seconds
  net.set_timeouts(h, 5000000000, 5000000000);           // for each read and each write
  let r = io.reader(h);
  let whole = $"{line}\n";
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
}

proc main() {
  match net.parse_ip("::1", 80) { some(a) => print_line(net.show(a)), none => Unit.unit };
}
// prints: [::1]:80
```

A connection is an `io.Handle`, so everything of `io` works on it.

- **Listening.** `net.listen(net.local(port))` listens on 127.0.0.1, which only this machine can reach, `net.any(port)` on every address. Port 0 is
  any free one, and `net.listener_address` says which. `net.accept` waits for the next connection, `net.close_listener` ends it.
- **Limits of time.** `net.set_timeouts(h, reading, writing)` limits each single read and write; then the error is `io.timed_out()`. Set it on every
  connection with someone you do not trust. 0 is no limit. A signal that comes meanwhile does not end the operation: the limit is counted once more from
  the first signal on, and the others do not change it. So a read or `net.accept` ends within twice its limit, and a write within three times: when there is
  room for a part of it, it waits for more with its limit again. Where several threads wait for the same listener or connection, the limit is counted once more
  also when another one took what came.
- **Ports** are 0 to 65535. With another number every operation is `io.invalid()`, and `net.parse_ip` gives `none`.
- **Half closed.** `net.finish_writing(h)` tells the other side that nothing more comes, and lets it still answer.
- **Datagrams.** `net.udp(address)`, `net.send_to`, `net.receive_from`.
- **Names.** `net.dial(name, port, wait)` connects to the first address that answers. `net.lookup(name, port)` gives all, IPv4 first, from `/etc/hosts` and
  then from the servers in `/etc/resolv.conf`: up to 3, each asked twice, for at most 2 seconds. Search domains and the other options there are not
  used. `io.not_found()` means that there is no such name.
- **Several threads.** `http.serve` has several and keeps up to 10,000 connections open besides (see [slow clients](#http)). For a server of your own, `net.share_listener`
  gives each thread a handle of the same listener ([`THREADS.md`](THREADS.md), section 4).

In a component of WASI 0.2 ([`WEB.md`](WEB.md#a-program-as-a-component)) all of this is there but the servers with several threads. The host looks up names,
and the program gets the IPv4 addresses first. It does not read `/etc/hosts` and `/etc/resolv.conf` of its own directories. The host may use those of its machine.

### Waiting that can be stopped

`net.accept_until`, `connect_until`, `dial_until`, `lookup_until`, `fill_until`, `write_until` and `receive_until` take a `task.Stop` as their last
argument ([`THREADS.md`](THREADS.md), section 7). They return `io.stopped()` when it is stopped or its time is over.

- The limits of `net.set_timeouts` do not hold for them. To limit one operation, give it `task.child_for(s, ns)`.
- After `net.accept_until`, `net.accept` on the same listener no longer waits: it returns `io.timed_out()` when nobody is there.
- After `io.stopped()` from `net.write_until` a part of the text may have been sent. Close the connection.

## HTTP

`http.next` gives a request and an `http.Waiting`, which only an answer uses up. So every request gets exactly one.

```vow
import "std/http.vow";

proc answer(w: http.Waiting, q: http.Request) -> http.Step {
  let path = http.path(q.target);
  let r = match path {
    "/" => http.text(200, "hello\n"),
    _ => http.text(404, "nothing here\n"),
  };
  Str.drop(path);
  http.drop_request(q);
  http.Step.go(http.respond(w, r))
}

proc run(port: i64) -> io.Done {
  let l = net.listen(net.local(port))?;
  http.serve(l, 4, http.limits(), answer)                    // four threads
}
```

`examples/http_server.vow` is a complete server, with state that its threads share. What the library does by itself:

- **Reading.** Bodies by length and in chunks, several requests on a connection, `Expect: 100-continue`, HTTP/1.0 clients. A request comes as a
  whole, with its body in memory, or in pieces ([`HTTP.md`](HTTP.md#bodies-in-pieces)).
- **Refusing.** What does not have exactly the form of RFC 9112 is answered with a status from 400 on and ends the connection; `http.next` then says
  `closed(status)`. That includes what could hide one request in another: two `Content-Length`, one with a sign or together with
  `Transfer-Encoding`, a line that ends with LF alone, a space before a colon, a wrong size of a chunk, two `Host` or none.
- **Limits.** `http.limits()` allows a first line of 8 KiB, 100 fields of together 64 KiB, a body of 1 MiB, 10 seconds without a byte, and 60 seconds for a
  request and for each 64 KiB of the answer. `http.with_body` and `http.with_times` change them.
- **Slow clients.** With `http.serve` and its relatives a request gets a thread when all of it has come. Before that one more thread keeps the connection, up
  to 10,000 of them, wherever the client stopped: in the handshake of TLS, in a record, a field, the body, a frame. The limit for a request runs from its
  first byte, and one more byte does not renew it. What is kept of all these connections may have 64 MiB together and one body for each thread: unfinished
  bodies, fields with 112 bytes more for each (what they cost in memory), and with HTTP/2 the tables of fields. Beyond that those are closed of which the most is kept. The process may use up to
  about three times as much when the fields are small, as every thread has its own free memory. A client that does not take its answer does hold a thread, once the answer is longer than what the system keeps for a
  connection (from about 100 KB on, over a network): for 10 seconds when it takes nothing, and for up to 60 for each 64 KiB. So give a server with long answers more threads, or put a proxy
  that keeps answers in front of it. Your own loop with `http.next` waits for the slowest client with the thread that calls it.
- **Answering.** `http.respond` adds `date`, `content-length` and `connection`. A name or value that would break the protocol, such as one with a line end,
  makes it the status 500, so text from outside cannot add a header. `http.start`, `http.send` and `http.finish` send an answer in pieces.
- **Targets.** `http.path`, `http.query(target, name)`, `http.decoded`. A path is not decoded and still has its `..`: treat both before it is the name of a
  file. When a target names a host, that is the field `host` of the request.

As a client, `http.fetch(url, limits)` gets one document, `http.request` sends any request, and `http.connect` with `http.ask` several on one connection, with
the same limits. `std/client.vow` follows redirections and keeps cookies and connections ([`HTTP.md`](HTTP.md#a-client)). `https://` works, with certificates that this machine trusts, and `http.serve_secure` is a server with
its own ([`TLS.md`](TLS.md)). `http.fetch_until`, `http.request_until`, `http.connect_until` and `http.serve_until` can be stopped.

```vow
import "std/http.vow";

proc main() -> i64 {
  match http.fetch("ftp://localhost/", http.with_body(http.limits(), 10000000)) {
    error(code) => { print_line(tls.message(code)); 1 },     // `io.message` does not know the errors of TLS
    ok(r) => {
      let ok = r.status == 200;
      print_line(r.body);
      http.drop_response(r);
      if ok { 0 } else { 1 }
    },
  }
}
// prints: invalid argument
```

## WebSocket

`std/websocket.vow` (RFC 6455) makes a WebSocket of a request, or connects to a server that does. This server sends
back what comes, and says goodbye to who says `bye`:

```vow
import "std/websocket.vow";

// `c` can send until `websocket.finish` or `websocket.close` has taken it.
proc talk(c: websocket.Conn(true)) {
  loop (c: websocket.Conn(true) = c) -> Unit {
    match websocket.next(c) {
      text(c, s) => {
        let bye = Str.eq(s, "bye");
        let sent = if bye { websocket.Sent.ok(c) } else { websocket.send_text(c, s) };
        Str.drop(s);
        match sent {
          error(code) => break(Unit.unit),
          ok(c) => if bye { websocket.close(c); break(Unit.unit) } else { continue(c) },
        }
      },
      binary(c, s) => { Str.drop(s); continue(c) },
      closed(code, why) => { Str.drop(why); break(Unit.unit) },
      error(code) => break(Unit.unit),
    }
  }
}

proc answer(w: http.Waiting, q: http.Request) -> http.Step {
  match websocket.accept(w, q, "") {
    refused(c) => http.Step.go(c),
    ok(c) => { talk(c); http.Step.left },
  }
}

proc main() -> i64 {
  // A client. Nobody listens on this port.
  match websocket.connect("ws://127.0.0.1:1/", "", http.limits()) {
    ok(c) => { websocket.close(c); 0 },
    refused(status) => { print_line($"The server says {status}."); 1 },
    error(code) => { print_line(tls.message(code)); 1 },
  }
}
// prints: connection refused
```

- **Closing.** `websocket.finish(c, code, why)` says goodbye and gives a `websocket.Conn(false)`: `websocket.next` still
  reads from it, and sending on it does not compile. `websocket.close` also waits for the answer. After `closed` and
  `error` there is no connection any more.
- **Who may connect.** A page of any site can open a WebSocket to any server, with the cookies of that server.
  `websocket.accept` refuses it with 403 when the request names another origin than the server's own, and also when it asks
  for another host than `localhost`, `127.0.0.1` and `[::1]`, for a page can have its own name lead to this machine. **A server
  that others reach under a name has to give it**: `websocket.accept_to("shop.example", w, q, "")`.
  `websocket.accept_any` does not look. All answer 426 or 400 themselves when the request is for no WebSocket.
- **Limits** are those of `http.Limits`: `body` for a message, `total` for one to come after it has begun. After `wait`
  without a word the other side is asked whether it is still there, and after as long again it is `io.timed_out()`.
- **What is wrong** ends the connection with the code that RFC 6455 has for it: a frame without a mask from a client or with
  one from a server, a length that is not in its shortest form, bits that nothing has given a meaning, text that is not UTF-8.
- **Long messages.** `websocket.start`, `piece` and `done` send one in pieces.
- **Other threads.** `websocket.sender(c)` gives a connection that reads and a `websocket.Sender` for other threads, which
  `websocket.clone_sender` copies and `websocket.post_text` sends with. While the connection sends a message in pieces, up to 16 MiB from them wait for its end. `examples/chat.vow` sends what one writes to all.
- Each connection keeps a thread of `http.serve`: give it as many as there may be connections.
- `wss://` works as `https://` does. There is no compression (`permessage-deflate`), and no WebSocket over HTTP/2.

In a page `ui.socket` uses the one of the browser: [`WEB.md`](WEB.md).

## What works where

| | Linux, macOS, FreeBSD | WebAssembly in Node | WebAssembly in a browser |
|---|---|---|---|
| Streams, arguments, environment | yes | yes | those given to `loadVow` |
| Files and directories | yes | yes | `io.unsupported()` |
| Clocks, random bytes | yes | yes | yes |
| Waiting | yes | yes | in a worker |
| `net` and `http` | yes | `io.unsupported()` | `io.unsupported()` |

A WebAssembly module imports the one function `vow.sys`, and only when it uses an operation. `web/vow.js` implements it.

On macOS and FreeBSD the error numbers are those of Linux. [`internals/freebsd.md`](internals/freebsd.md) has the few things of FreeBSD that show through. What macOS does differently stays: `a` and `A` are usually the same file, names must be UTF-8 (error
84), there is no `/proc`, a path has at most 1023 bytes (error 36), and the time of a file ends in the year 2262.

## What is trusted

The declarations with `builtin` in the modules are believed, not proved. There are 60 and the type `io.Handle`. Each does one operation of the system
or one step on a string, and its comment says why it is safe:

- The system gets the start of a `Bytes` or `Str` that the program holds, and an offset. The declaration demands proofs that the offset and the
  length lie inside.
- What is stated of the result is that the count is between 0 and what was asked for, and the generated code tests it. Nothing is stated about the
  bytes, so no proof can rest on what a file says.
- `net.option_once` demands a proof that the option is one of eight whose value is only numbers. Others have an address in it, which the system would
  follow.

[How the compiler treats these operations](internals/io.md) is for work on the compiler.
