# An HTTP server

A connection is a loop of requests; each request comes with an `http.Waiting` that must be answered exactly once.
State lives in the loop variables. This server answers one client at a time and counts requests.

```vow
// `vow run server.vow -- 8080`
import "std/http.vow";
import "std/env.vow";

type Step : Own { step(c: http.Conn, hits: i64) }

proc answer(w: http.Waiting, q: http.Request, hits: i64) -> Step {
  let mk(method, target, minor, headers, body) = q;          // take the request apart, free it all
  let path = http.path(target);
  let n = if Str.eq(path, "/hit") { hits + 1 } else { hits };
  let r = match path {
    "/hit" => http.text(200, std.push_newline(Str.from_i64(n))),
    "/hello" => match http.query(target, "name") {
      some(name) => {
        let greeting = Str.concat("hello ", name);
        Str.drop(name);
        http.text(200, greeting)
      }
      none => http.text(400, "no name\n"),
    }
    _ => http.text(404, "not found\n"),
  };
  Str.drop(path);
  Str.drop(method);
  Str.drop(target);
  http.drop_headers(headers);
  Str.drop(body);
  Step.step(http.respond(w, r), n)
}

proc connection(h: io.Handle, hits: i64) -> i64 {
  loop (c: http.Conn = http.open(h, http.limits()), n: i64 = hits) -> i64 {
    match http.next(c) {
      closed(why) => break(n),
      request(w, q) => match answer(w, q, n) { step(c, n) => continue(c, n) }
    }
  }
}

proc serve(l: net.Listener) -> i64 {
  loop (l: net.Listener = l, hits: i64 = 0) -> i64 {
    match net.accept(l) {
      ok(h) => continue(l, connection(h, hits)),
      error(code) => { net.close_listener(l); break(code) }
    }
  }
}

proc main() -> i64 {
  let ok(args) = env.args() else { error(code) => code };
  let port = text.nth(args, 0, "");
  text.drop_list(args);
  let n = option.or(i64, text.parse_i64(port), 0);
  Str.drop(port);
  if n <= 0 { io.eprint_line("usage: server PORT"); 2 } else {
    match net.listen(net.local(n)) {                 // 127.0.0.1; `net.any(n)`: every address
      ok(l) => serve(l),
      error(code) => { io.eprint_line(io.message(code)); 1 }
    }
  }
}
```

`http.serve(l, threads, http.limits(), answer)` uses several threads, with `answer(w, q) -> http.Step` returning
`http.Step.go(http.respond(w, r))` or `stop(..)`. State that requests share goes into a cell (see Threads), with a
handle for each thread: `http.serve_with(C, S, l, threads, limits, c, make, answer, free)` gives each thread the state
`make(c)`, and `answer(s, w, q)` returns `http.Turn.go(S, s, http.respond(w, r))`, as in `examples/http_server.vow`.
Client: `http.fetch(url, http.limits())`.

HTTPS: `http.fetch` takes `https://` addresses and checks the certificate; `tls.message(code)` instead of
`io.message(code)` has the texts of its errors. A server: `match tls.identity(chain_file, key_file) { ok(id) =>
http.serve_secure(l, id, threads, http.limits(), answer), error(code) => .. }`. More in `docs/TLS.md`.
