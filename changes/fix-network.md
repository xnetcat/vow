### What has to be changed in a program from 0.2.1

- **A server that others reach under a name has to say it**, and nothing tells you before the first request gets a 403. `websocket.accept`, `site.is_own` and
  `http.is_own` are true now only for requests to `localhost`, `127.0.0.1` and `[::1]`, as `wire.answer` and `mcp.respond` already were. Write
  `websocket.accept_to("shop.example", w, q, "")`, `site.is_own_as(w, q, "shop.example")` and `http.is_own_as(w, q, "shop.example")`, with commas between
  several names and without ports. Behind a proxy it is the name that the proxy sends.
- `http.is_own` and all that ask it, and `wire.answer`: a `GET` for a picture, a script or a frame in a page of another site is none of the server's own, and neither is a `GET` of a script there.
  Following a link is allowed as before. Answer what other sites may show, such as a logo, before you ask. With `wire.answer_to` give the origins whose scripts may read.
- Ask `site.is_own` before every answer that is not for everybody, also to a `GET`. If your server began as `vow new --server` or `vow new --page`, take the check over from a new one.
- `wire.answer_to` on a server without TLS that others reach under a name: a browser that does not send `sec-fetch-site` is refused there unless the server gives its own address as one
  of `sites`, `"http://shop.lan"`.
- `cookie.text` and the answers of `std/http.vow`: a cookie that browsers throw away is an error (the answer is a 500) and not sent in vain. That is one with `__Secure-` or `cookie.Site.none`
  that is not `secure`, one with `__Host-` that has a `domain` or another path than `/`, and one of more than 4096 bytes.
- `tls.begin` has a fourth parameter, `strict`. Write `false` for what it did before. `tls.Session.mk` has one field more, `checked`: 0 if nothing is known.

### The standard library

- WebSockets and `is_own` believed that a request came from a page of this server when it named the same host twice. The host has to be one of the server's own names now. The servers
  of `vow new` ask it for every request.
- `http.is_own` takes `origin: https://shop.example` with `host: shop.example:443`, as some proxies write it, and port 80 without TLS.
- The cookies of the HTTP client follow RFC 6265bis: a cookie with a new value keeps its place among the others, an answer without TLS neither replaces nor deletes nor hides a cookie that is `Secure`, `__Secure-` and `__Host-` hold what they
  promise, `SameSite=None` needs `Secure`, a cookie for a domain without a dot is not kept, dates are read as browsers read them, a cookie lives for 400 days at most and has 4096 bytes at
  most, and a client keeps 3000 of them, 100 for one domain.
- Reading takes time in proportion to the bytes, whatever they say and in however many pieces they come. It did not for long events in `std/sse.vow`, for cookies, for `content.wanted`,
  `http.query` and the head of a message in `std/jsonrpc.vow`, for the cookies and cut frames of HTTP/2, and for long answers in `redis.wait`.
- With `strict`, `std/tls.vow` goes on with an old session only as long as the server's proof is good that its certificate was not revoked. Before, it did not ask for one then.
- HTTP/2: a setting that makes the window of a stream larger than 2^31 - 1 ends the connection with `FLOW_CONTROL_ERROR`, as RFC 9113 says.
- `page.start` gets what `site.page` wrote for it, or `""`, also when an element or a heading of the page has the id `vow-data`.
- `html.attr` refuses a name such as `xlink:a:b`, for which a browser throws an error. `std/xml.vow` writes an instruction without the white space at the beginning of its text, which no
  reader gives back.
- `text.find_byte_until(s, b, from, to)` looks for a byte in a part of a text.
