# An HTTP server

Each request comes with an `http.Waiting`, which only an answer uses up. State that requests share is in a cell (see Threads).

```vow
// `vow run server.vow -- 8080`
import "std/http.vow";
import "std/env.vow";
import "std/shared.vow";

fn Hits() -> Own { shared.Cell(i64) }

proc answer(hits: Hits(), w: http.Waiting, q: http.Request) -> http.Turn(Hits()) {
  let path = http.path(q.target);                            // and `q.method`, `q.headers`, `q.body`
  let r = match path {
    "/hit" => {
      let n = shared.use(hits, 1, proc(n, k) => shared.Did.did(n + k, n + k));
      http.text(200, $"{n}\n")
    }
    "/hello" => match http.query(q.target, "name") {
      some(name) => http.text(200, http.put("hello ", name)),
      none => http.text(400, "no name\n"),
    }
    _ => http.text(404, "not found\n"),
  };
  Str.drop(path);
  http.drop_request(q);
  http.Turn.go(Hits(), hits, http.respond(w, r))
}

proc leave(hits: Hits()) { shared.drop(hits, proc(n) => Unit.unit) }

proc serve(l: net.Listener) -> io.Done {
  let hits = shared.new(0);
  let r = http.serve_with(Hits(), Hits(), l, 4, http.limits(), hits, proc(ref h: Hits()) => shared.clone(h), answer, leave);
  leave(hits);
  r
}

proc main() -> i64 {
  let ok(args) = env.args() else { error(code) => code };
  let port = text.nth(args, 0, "");
  text.drop_list(args);
  let n = option.or(text.parse_i64(port), -1);
  Str.drop(port);
  let ok(l) = net.listen(net.local(n)) else { error(code) => { io.eprint_line("usage: server PORT"); 2 } };
  match serve(l) { ok => 0, error(code) => { io.eprint_line(io.message(code)); 1 } }
}
```

- Without shared state: `http.serve(l, threads, http.limits(), answer)`, where `answer(w, q)` returns `http.Step.go(http.respond(w, r))`.
- JSON: `http.json(200, json.write(x, T.to_json))` and `json.read(q.body, T.from_json)`. HTML: `http.html(200, s)`.
- `net.local(port)` is 127.0.0.1, `net.any(port)` every address.
- A client: `http.fetch(url, http.limits())` gives `ok(r)`, with `r.status` and `r.body`, or `error(code)`, whose text is `tls.message(code)`. It takes `https://`, too.
- HTTPS as a server: `http.serve_secure` with `tls.identity(chain_file, key_file)` ([TLS](https://xnetcat.github.io/vow/docs/tls.md)).

`vow guide std/http.vow` lists all functions.
