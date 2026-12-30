### What has to be changed in a program from 0.3

- `x509.drop` and `http.clone_front` are procs, so an `fn` cannot call them. `ocsp.serial` is `x509.serial`.
- `http.Front` has one more constructor, `live`, and a `match` on it one more arm. `tls.begin` has one more parameter, the trusted certificates, before `old`. Programs that take `tls.Identity`,
  `tls.Session` or `x509.Pool` apart find other fields.

### The standard library

- A server with TLS can have several certificates: `tls.also(id, other)`. A client gets the one with the name it asks for (SNI), else one with a star for it, else the first; `tls.only_named(id)`
  refuses other names with `unrecognized_name`. One name may have certificates with keys of different kinds. Each has its own chain, key and answer of OCSP, and a session goes on only with the name
  and the certificate it was made with. This holds for `http.serve_secure`, for HTTP/2 and for loops of one's own (`docs/TLS.md`, "A server with several certificates").
- Certificates can be exchanged while the server runs, and connections go on: `http.Front.live(l)`, `tls.live(id)` and `tls.exchange(l, id)`. `examples/two_names.vow` reads its files again every hour.
- `std/crypto/crl.vow` reads lists of revoked certificates (CRL, RFC 5280), and `crl.trust(roots, l)` makes a client, or a server that asks for certificates, refuse those that are on one or on which there is no
  list that is good now (`tls.unlisted()`, 4012). A list with 100,000 entries is read in 23 ms, looked up in 0.1 microseconds, and shared by all connections.
- New names: all that begin with `crl.`; `tls.Shown`, `tls.Live`, `tls.Signs`, `tls.Called`, `tls.Pick`, `tls.also`, `tls.only_named`, `tls.live`, `tls.clone_live`, `tls.drop_live`, `tls.current`, `tls.let_go`,
  `tls.exchange`, `tls.shown`, `tls.has_name`, `tls.clone_shown`, `tls.drop_shown`, `tls.signs`, `tls.called`, `tls.host_at`, `tls.pick`, `tls.bond`, `tls.unknown_name`, `tls.bad_entry`, `tls.unlisted`, `tls.lists_of`;
  `x509.Extension`, `x509.List`, `x509.Lists`, `x509.Need`, `x509.Record`, `x509.next_extension`, `x509.serial`, `x509.apart`, `x509.no_lists`, `x509.drop_list`, `x509.drop_lists`, `x509.share_name`, `x509.is_at`,
  `x509.record`, `x509.mark`, `x509.lists_end`, `x509.fit`; `http.Meeting`, `http.live_front`, `http.drop_meeting`.
