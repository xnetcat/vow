# HTTP

[`IO.md`](IO.md#http) has the server loop and the first client. This page is about the rest: what an answer depends on
besides its address, forms with files, cookies, bodies in pieces, and a client that keeps its connections.

| | |
|---|---|
| `std/http.vow` | messages, a server on several threads, requests one by one |
| `std/content.vow` | tags, ranges and compression |
| `std/multipart.vow` | forms with files |
| `std/cookie.vow` | cookies, for servers and for clients |
| `std/http2.vow`, `std/hpack.vow` | the frames and fields of [HTTP/2](#http2), which `std/http.vow` speaks by itself |
| `std/client.vow` | a client with open connections, redirections, cookies and proxies |
| `std/sse.vow` | events that a server sends as they happen |
| `std/websocket.vow` | WebSocket: [`IO.md`](IO.md#websocket) |

As a component of WASI 0.2 ([`WEB.md`](WEB.md#a-program-as-a-component)) a program can be a client, also over TLS, and a server that takes one connection after
the other with `net.accept` and `http.next`. `http.serve` needs threads, which WASI 0.2 does not have.

## An answer that fits the request

`content.fit(q, r)` turns the answer `r` into what the request `q` asks for.

```vow
import "std/content.vow";

proc show(field: Str, value: Str) {
  let q = http.Request.mk("GET", "/", 1, http.add(http.Headers.nil, field, value), "");
  let mk(status, hs, body) = content.fit(q, content.tagged(http.text(200, "0123456789")));
  print_line($"{status} {body}");
  Str.drop(body);
  http.drop_headers(hs);
  http.drop_request(q)
}

proc main() -> i64 {
  show("accept", "*/*");
  show("range", "bytes=2-4");
  show("range", "bytes=20-");
  show("if-none-match", "\"hNiYd_DUBB77a_ka\"");
  0
}
// prints: 200 0123456789
// prints: 206 234
// prints: 416 
// prints: 304 
```

- `content.tagged(r)` gives an answer an `etag`, a part of the SHA-256 of its content. A client that has this content
  already is answered with 304 and no body. `last-modified` in `r` does the same for a date.
- `Range` gives one part, or up to ten of them as `multipart/byteranges`. `If-Range` gives the whole when the content
  has changed.
- A text, JSON, JavaScript, SVG or WebAssembly of a kilobyte or more is sent with gzip to a client that reads it. The tag then is a weak one.
  A page that has a secret and also something that an attacker chooses must not be compressed, because its length tells
  about the secret: give it `cache-control: no-transform`.
- `content.allows(q, tag)` is for a request that changes something. It is false when the client has seen another version
  (`If-Match`) or expects none (`If-None-Match: *`). The answer to that is 412.

## Forms with files

`multipart.of(q, most)` reads a body of `multipart/form-data` into at most `most` parts.

```vow
import "std/multipart.vow";

proc main() -> i64 {
  let v = vec.push(vec.new(multipart.Part), multipart.Part.part("title", option.Owned.none(Str), "", "A cat"));
  let v = vec.push(v, multipart.Part.part("photo", option.Owned.some("cat.png"), "image/png", "..."));
  let form = multipart.write(v);
  vec.drain(v, multipart.Part.free);
  let ok(kind, body) = form else { error(code) => code };
  let r = match multipart.read(kind, body, 10) {
    bad(why) => { print_line(why); Str.drop(why); 1 },
    ok(v) => { print_line(vec.show(v, multipart.Part.show)); vec.drain(v, multipart.Part.free); 0 },
  };
  Str.drop(kind);
  Str.drop(body);
  r
}
// prints: [part("title", none, "", "A cat"), part("photo", some("cat.png"), "image/png", "...")]
```

The file name comes from the client and may be `../../x`: do not use it as the name of a file. The form is in memory as
a whole, within `http.with_body`. For a longer upload, read the body in pieces.

## Cookies

```vow
import "std/cookie.vow";

proc main() -> i64 {
  let r = cookie.add(http.text(200, "hello"), cookie.for_days(cookie.new("session", "c2VjcmV0"), 30));
  let set = http.get(r.headers, "set-cookie", "");
  print_line(set);
  Str.drop(set);
  http.drop_response(r);
  let hs = http.add(http.Headers.nil, "cookie", "theme=dark; session=c2VjcmV0");
  let r = match cookie.get(hs, "session") { none => 1, some(id) => { print_line(id); Str.drop(id); 0 } };
  http.drop_headers(hs);
  r
}
// prints: session=c2VjcmV0; Path=/; Max-Age=2592000; Secure; HttpOnly; SameSite=Lax
// prints: c2VjcmV0
```

A new cookie is for the whole site, over TLS only (browsers make an exception for `localhost`), out of reach of scripts,
and not sent with a form of another site. `cookie.Cookie` has fields for all of this. `cookie.secret()` is a random name
for a session. `cookie.gone(name)` takes a cookie away. A value may have visible ASCII without `"`, `,`, `;` and `\`;
another one makes the answer a 500 and is never sent. Write other texts with `encoding.percent`. The answer is a 500, too, for a
cookie that browsers would throw away: one whose name begins with `__Secure-` and that is not `secure`, one with `__Host-` that has
a `domain` or another path than `/`, one with `cookie.Site.none` that is not `secure`, and one whose name and value have more than 4096
bytes together.

## Pages of other sites

A page of any site can make a browser send requests to any server, with the cookies of that server, and it can have its own name
lead to this machine once it is loaded; the browser then shows it the answers. Ask `http.is_own(w, q)` before every answer that is
not for everybody. It is true when three things hold:

- The request asks for this server as `localhost`, `127.0.0.1` or `[::1]`. **A server that others reach under a name has to give it**:
  `http.is_own_as(w, q, "shop.example, localhost")`, with commas between the names and without ports; behind a proxy that is the name which the proxy sends.
- Its `origin`, if it has one, is this server. The port of the scheme is the same as none.
- What the browser says about it in `sec-fetch-site`, which no page can set, is none of another site:

| `sec-fetch-site` | who asks | own |
|---|---|---|
| `same-origin` | a page of this server | yes |
| `none` | nobody's page: an address that was typed, a bookmark | yes |
| `cross-site`, `same-site`, or another word | a page of another site, of another name under the same domain, or of another port | only for a visit |
| no such field | a program, a browser older than 2023, or any browser when the server has a name and no TLS | as `origin` and the name say |

A visit is a `GET` or `HEAD` with `sec-fetch-mode: navigate` and `sec-fetch-dest: document`: somebody follows a link to here, and the answer is a page of its own. So links
from other sites work, but no other site can put a picture, a script or a frame from here into its page. A `GET` changes nothing, then. A WebSocket is no visit, and its `origin` is always
there. In the last line of the table a picture in a page of another site cannot be told from a program: use TLS, or a cookie with `SameSite`.

`websocket.accept`, `mcp.respond` and `site.is_own` have this rule, and `websocket.accept_to`, `mcp.at` and `site.is_own_as` take the names. `wire.answer` and `wire.answer_to` have it, too, and
`wire.answer_to` can let other origins in. They see no connection, so a page without TLS is one of the server only under the names of this machine, or when the browser says `same-origin`.
Files that are for everybody, such as a picture that other sites may show, are answered before the question.

## Bodies in pieces

`http.serve_open` calls `answer` when the fields of a request are there. The body comes with `http.read`, piece by piece, and
`http.whole` reads what is left at once. Meanwhile the client has a thread of the server, however slow it is. For the requests for which the function
`whole` says `true` the server waits for the body without a thread, and `answer` gives them to `http.on_whole`. An answer goes out in pieces with `http.start`, `http.send` and
`http.finish`. `http.finish_with(t, trailers)` puts fields behind it.

```vow
import "std/http.vow";

// How many bytes the client sends, without keeping them.
proc count(u: http.Upload) -> http.Turn(Unit) {
  loop (u: http.Upload = u, n: i64 = 0) -> http.Turn(Unit) {
    match http.read(u) {
      some(u, s) => { let n = n + Str.len(s); Str.drop(s); continue(u, n) },
      end(w, trailers) => {
        http.drop_headers(trailers);
        break(http.Turn.go(Unit.unit, http.respond(w, http.text(200, $"{n} bytes"))))
      },
      closed(why) => break(http.Turn.left(Unit.unit)),
    }
  }
}

proc serve(l: net.Listener) -> io.Done {
  let u = Unit.unit;
  http.serve_open(
    l, http.Front.plain, 16, http.with_body(http.limits(), 10000000000), u, proc(ref u: Unit) => u,
    proc(ref q: http.Request) => false,
    proc(s: Unit, u: http.Upload, q: http.Request) => { http.drop_request(q); count(u) },
    proc(s: Unit) => s
  )
}
```

`http.unread(u)` gives up the rest of a body to answer at once, for example with 413. With HTTP/1.1 the connection then
ends with the answer. A client reads an answer in pieces with `http.begin` and `http.pull`, and sends a long body with
`http.begin_sending`, `http.give` and `http.answered`.

## A client

```vow
import "std/client.vow";

proc main() -> i64 {
  let c = client.with_env(client.new(http.with_body(http.limits(), 10000000)));
  match client.get(c, "http://127.0.0.1:1/") {
    error(c, code) => { print_line(tls.message(code)); client.close(c); 0 },
    downgrade(c, url) => { print_line($"sent on to {url}"); Str.drop(url); client.close(c); 0 },
    ok(c, r, url) => {
      print_line($"{r.status} from {url}: {r.body}");
      http.drop_response(r);
      Str.drop(url);
      client.close(c);
      0
    },
  }
}
// native only
// prints: connection refused
```

`client.send(c, method, url, headers, body)` sends any request, and `client.send_until` stops with a token
([`THREADS.md`](THREADS.md)). What the client does by itself:

- **Connections** stay open for the next request to the same server, up to 16 of them and for 30 seconds. A request with
  `GET`, `HEAD`, `PUT`, `DELETE` or `OPTIONS` is sent again when the server closed such a connection at that moment. A
  `POST` is never sent twice; it uses an open connection only within two seconds after its last use.
- **Redirections**: up to ten (`client.follow` changes it). 303, and 301 and 302 after a `POST`, go on with `GET` and
  without the body; the others repeat the request. To another scheme, host or port `authorization`, `proxy-authorization`,
  `cookie` and `host` do not go along. After too many the error is `too many symbolic links`. A server with TLS that sends
  the client on to an address without, `http://`, is not followed: the result is `downgrade(c, url)` with that address.
  `client.allow_http(c)` follows it. In a path or a query, characters such as `[`, `{`, `|`, `^`, a space or letters above ASCII get
  their `%` and two digits, as in browsers. A redirection to something that is no address, or to several, is the error `protocol
  error`. One to another scheme, such as `mailto:`, comes back as the answer that it is.
- **Cookies** that servers set are sent back to them, by the rules of browsers (RFC 6265bis), as long as the client lives, and
  for 400 days at most. An answer without TLS neither sets nor deletes nor hides a cookie that is `Secure`. A cookie for a domain without a dot,
  such as `com`, is not kept, but there is no list of the other domains under which anybody can register a name, such as `co.uk`. The client
  keeps 3000 cookies, and 100 of one domain; those that are `Secure` go last.
- **gzip** is asked for and unpacked. The limit for the body holds for the unpacked one.
- **Proxies**: `client.via(c, "http://proxy:3128", "localhost, .example.org")`, or `client.with_env(c)` for `http_proxy`,
  `https_proxy` and `no_proxy`. The last text names the servers that are asked without it: a name stands for itself and all names below it, `shop.test:8080` for that
  port alone, an address of IPv6 is `::1`, `[::1]` or `[::1]:8080`, and `*` is every server. `https://` goes through a tunnel, so that the proxy sees the name of the server and
  nothing else. The connection to the proxy itself has no TLS. When the address is none of `http://`, or cannot be read, every request that would go
  there is the error `invalid argument`; it does not go out without the proxy.
- **Certificates** that the machine trusts are read once. `client.trust(c, roots)` takes others.
- `client.trust`, `client.via` and `client.with_env` close the connections that are open, so what they say holds from the
  next request on.

## HTTP/2

`http.serve_secure(l, http.with_two(id), threads, limits, answer)` is a server that offers HTTP/2 and HTTP/1.1, and the
client chooses. Without `http.with_two` it offers HTTP/1.1. A server without a certificate speaks HTTP/1.1, and with the
limits `http.with_known_two(limits)` also HTTP/2 with a client that begins with it, as a proxy or
`curl --http2-prior-knowledge` does. The program is the same for both: requests, answers, bodies in pieces, trailers and
events. `http.spoken(w)` says which it was, `"h2"` or `"http/1.1"`.

A server with a certificate for each of several names, and with certificates that are exchanged while it runs, is in
[`TLS.md`](TLS.md#a-server-with-several-certificates).

What is different:

- **One connection, one request at a time.** A browser opens up to six connections with HTTP/1.1 and one with HTTP/2. The
  requests of a connection are answered one after the other, those that are complete first. A body that is still on its way holds up
  nobody, unless the program reads it in pieces (`http.read`): that request takes its turn when no complete one is there, and the others wait until it
  is answered. For
  files and quick answers HTTP/2 saves handshakes. Where answers wait for a database or another server, HTTP/1.1 is
  faster. The answers go out at the same time: one that the client does not take holds up no other.
- **Answers that take long.** `http.alone(w)` tells the client to use another connection for its other requests, and
  gives back those that have come already. `sse.start` does this by itself.
- `connection: close` in an answer, the end of the server, and silence for longer than `http.Limits` allows tell the client that it should connect again
  (`GOAWAY`).
  Requests that nobody has looked at are given back to it.
- An answer before the end of the body (`http.unread`) ends only the stream. So does a request that is wrong, too large,
  or given up by the client, or whose body does not come in time (408): each has the time of `http.Limits` for itself. That time runs
  while the server listens to the connection, which it also does when all threads are busy. It stands still while other requests of the connection are answered,
  while something that has come waits for a free thread, and while there is no room for more of the body. When a body is read in pieces with `http.read`, and does not come in time or is given up, the connection ends.
- There is no WebSocket over HTTP/2 (RFC 8441), no server push, and priorities are read and not used. Browsers open a
  connection with HTTP/1.1 for a WebSocket by themselves.

A client speaks HTTP/2 with `http.connect_two`, when the server offers it, and without TLS with `http.connect_two_plain`.
`http.connect_secure` stays with HTTP/1.1, which a WebSocket needs, and so does `client.send`, which has one request at a time.
`http.ask_all` sends several requests at once:

```vow
import "std/http.vow";

proc get(target: Str) -> http.Request { http.Request.mk("GET", target, 1, http.Headers.nil, "") }

proc main() -> i64 {
  // Nobody listens on this port.
  match http.connect_two_plain("127.0.0.1", 1, http.limits()) {
    error(code) => { print_line(io.message(code)); 0 },
    ok(c) => {
      let qs = vec.push(vec.push(vec.new(http.Request), get("/a")), get("/b"));
      let mk(c, replies) = http.ask_all(c, qs);
      vec.each(replies, proc(i, ref r) => match r {
        ok(r) => print_line($"{i}: {r.body}"),
        error(code) => print_line(io.message(code)),
      });
      vec.drain(replies, http.drop_reply);
      match c {
        none => 1,
        some(c) => { http.close_client(c); 0 },
      }
    },
  }
}
// native only
// prints: connection refused
```

Each request has a reply of its own. `io.broken_pipe()` (`broken pipe`) says that the server has not looked at the
request, so it can be sent again: it was never sent, or the server gave it back. When the connection breaks after a part of the request went out, the
error is another one, mostly `connection reset`, and the server may have done what it asks for. Both hold for HTTP/1.1 as well.

The limits are those of `http.Limits`. The others are fixed: 100 streams on a connection, 1 MiB of fields that wait on all of them together (a stream
beyond that is refused, so that the client asks again), 16 frames for a block of fields and one more for each 4 KiB that `http.Limits` allows, 64 KiB on a stream whose body
nobody reads yet and 1 MiB on the one that is being read, 8 MiB for all that a connection holds of bodies besides the longest one and the first 64 KiB of each, 1 MiB of answers that wait for the client, and a table of 4096
bytes for the fields in each direction. Frames that carry nothing (pings, settings, windows, resets, empty pieces) may
come 1000 at once and ten in a second; for each piece of an answer that goes out there may be two more. A connection that
goes beyond that ends with `ENHANCE_YOUR_CALM`.

`cookie`, `set-cookie` and `authorization` are never put into the table of fields, so that their length says nothing about a guess
that somebody else makes on the same connection. `std/http2.vow` has the frames and streams without any input and output,
and `std/hpack.vow` the fields, for programs that need them in another way.

## Events

`std/sse.vow` keeps an answer open and sends events on it. A page hears them with `ui.events` ([`WEB.md`](WEB.md)), and a program
like this:

```vow
import "std/sse.vow";
import "std/client.vow";

proc hear(d: http.Download) {
  loop (t: sse.Source = sse.listen(d)) -> Unit {
    match sse.hear(t) {
      some(t, name, id, data, retry) => {
        print_line($"{name}: {data}");
        Str.drop(name);
        Str.drop(id);
        Str.drop(data);
        continue(t)
      },
      end => break(Unit.unit),
      error(code) => break(print_line(io.message(code))),
    }
  }
}
```

`client.begin` gives the `http.Download`. After an end, connect again with `last-event-id` set to the last `id`. Each
listener keeps a thread of the server.
