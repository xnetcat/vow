### The standard library

- A server with HTTP/2 answers the other requests of a connection while a body is still on its way. Before, a slow body held up all of them, and one that did not come in time ended
  the connection. Now that request gets its 408, and the others go on, also when a frame has come only in part at that moment. The time
  of a body runs only while the server listens to the connection.
  A handler that reads its body in pieces still has the connection for itself.
- A program that calls `http.next` in a loop refuses a body that does not come after the time for a message. When the time for one read was longer, it waited for that.
- The HTTP/2 client takes an answer as soon as its end is there. `http.ask_all` and `http.ask` waited for more when a server sent the end of an answer and then nothing, and gave `timed out`
  for an answer that had come.
- `broken pipe` from the HTTP client says that the server has not looked at a request, also when the connection breaks while it is being sent: that is `connection reset` now. A program that
  sends again after `broken pipe` could do something twice.
- `no_proxy` and `client.via` take servers with a port (`shop.test:8080`) and addresses of IPv6 (`::1`, `[::1]`, `[::1]:8080`). Before, such an entry was ignored and the request went to the proxy.
- The HTTP/2 client refuses an answer to `HEAD`, or one with 204 or 304, that has a body, and one that is longer than its `content-length`, as soon as it is.
- A request that comes in time is not refused because all threads of the server were busy, over HTTP/1.1 or HTTP/2.
