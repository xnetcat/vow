# TLS and the cryptography under it

`std/tls.vow` speaks TLS 1.3 (RFC 8446), as a client and as a server. `std/http.vow` uses it for `https://`
addresses and to serve HTTPS. All of it is written in Vow, the ciphers and signatures too.

**Nobody from outside has looked at this cryptography.** It was written for this library, compared with
published test vectors and with OpenSSL on many inputs, and attacked by its own tests. That is not an audit.
Do not rest on it what must not fail; put a proxy with a proven implementation in front of a server that
matters.

The examples here are checked and built by `crates/cli/tests/guide.rs`, but not run, since tests stay on this
machine; `crates/cli/tests/tls.rs` tests connections, with servers and clients on it.

## A client

`http.fetch` and `http.request` take `https://` addresses. The server must show a certificate that this
machine trusts for the name in the address; otherwise nothing is sent and the result is an error.

```vow
import "std/http.vow";

// not run by the tests: it needs a server elsewhere
proc main() -> i64 {
  let url = "https://example.com/";
  let r = match http.fetch(url, http.limits()) {
    error(code) => { io.eprint_line(tls.message(code)); 1 },
    ok(r) => {
      let mk(status, headers, body) = r;
      http.drop_headers(headers);
      std.print_line(body);
      if status == 200 { 0 } else { 1 }
    },
  };
  Str.drop(url);
  r
}
```

`examples/fetch.vow` writes a document to a file. For several requests on one connection, or for a server
whose certificate comes from an authority of one's own, use `http.connect_secure` with the certificates to
trust, from `tls.roots(file)`. For another protocol than HTTP use `std/tls.vow` itself:

```vow
import "std/tls.vow";
import "std/net.vow";

// Sends `question` to port `port` of `host` and gives all that comes back.
proc ask(ref host: Str, port: i64, ref question: Str) -> io.Text {
  let roots = tls.system_roots()?;
  let h = net.dial(host, port, 5000000000)?;    // an error is the result, and `roots` is freed
  let opened = tls.connect(h, host, "", roots, 10000000000, 60000000000);
  x509.drop(roots);
  let c = opened?;
  tls.set_timeouts(c, 10000000000, 10000000000);
  let ok(c) = tls.write(c, question) else { error(c, code) => { tls.close(c); io.Text.error(code) } };
  loop (c: tls.Conn = c, all: Str = "") -> io.Text {
    match tls.read(c) {
      some(c, s) => { let all = Str.concat(all, s); Str.drop(s); continue(c, all) },
      end(c) => { tls.close(c); break(io.Text.ok(all)) },
      // `tls.cut_off()` too: what came may not be all.
      error(c, code) => { tls.close(c); Str.drop(all); break(io.Text.error(code)) },
    }
  }
}

// not run by the tests: it needs a server elsewhere
proc main() -> i64 {
  let host = "example.com";
  let r = match ask(host, 443, "GET / HTTP/1.0\r\nhost: example.com\r\n\r\n") {
    ok(s) => { io.print_str(s); Str.drop(s); 0 },
    error(code) => { io.eprint_line(tls.message(code)); 1 },
  };
  Str.drop(host);
  r
}
```

The last two numbers limit the handshake: 10 seconds for each read or write, and 60 for all of it. After it
only `tls.set_timeouts` limits anything, each read from the network by itself. `tls.read` may need several of
them until it has data: many for a long record that comes slowly.

There is no function and no argument that leaves the check of the certificate out. For a test, trust the
one certificate that the server has: `tls.roots` takes that file as well.

## A server

`tls.identity(chain, key)` reads two files in PEM form: the certificate of the server followed by those
between it and the authority, and its key (EC on P-256 or P-384, Ed25519, or RSA from 2048 to 4096 bits; as PKCS #8
or in the older forms, without a password). It is an error when the key is not that of the first certificate.
`http.serve_secure(l, id, threads, limits, answer)` is then what `http.serve` is without TLS, and
`http.serve_secure_with` what `http.serve_with` is, see
`examples/https_server.vow`. In a loop of one's own, `http.open_secure(h, id, limits)` stands for
`http.open`, and below that `tls.accept(h, id, protocol, wait, total)`. For HTTPS both come from the limits of
HTTP: `wait` for each read or write of the handshake, and `total` for all of it.

`http.serve_secure_until` ends when a token is stopped, and `tls.accept_until` and `tls.connect_until` are handshakes that do ([`THREADS.md`](THREADS.md), section 7).

The files are read once, by `tls.identity`; the next but one section shows a server that takes new ones.

`protocol` may name several with commas, the best first (`"h2,http/1.1"`), for clients and servers. The server's order
counts, and `tls.spoken(c)` is what was agreed.

A server that shares a port among threads gives each its own copy of the key (`tls.clone_identity`). A
connection belongs to one thread, unless `tls.halve` makes one half that reads and one that writes.

## A server with several certificates

`tls.also(id, other)` is the server `id`, which has the certificate of `other`, too. Each entry has its own chain, key and answer about revocation
(`tls.with_status`). The program is the same for all of them; `http.name_of(w)`, or `tls.name_of(c)`, is the name that the client asked for when it connected.

```vow
import "std/http.vow";

proc names() -> tls.Identified {
  let one = tls.identity("one.pem", "one.key")?;
  let two = tls.identity("two.pem", "two.key")?;
  tls.also(one, two)
}

proc answer(w: http.Waiting, q: http.Request) -> http.Step {
  let name = http.name_of(w);
  let r = http.text(200, $"This is {name}.\n");
  Str.drop(name);
  http.drop_request(q);
  http.Step.go(http.respond(w, r))
}

// Files and a port of this machine: not run by the tests.
proc main() -> i64 {
  let ok(id) = names() else { error(code) => 1 };
  match net.listen(net.local(8443)) {
    error(code) => { tls.drop_identity(id); 1 },
    ok(l) => match http.serve_secure(l, http.with_two(id), 16, http.limits(), answer) {
      ok => 0,
      error(code) => 1,
    },
  }
}
```

A client gets the certificate that has the very name it asks for, else one with a star that stands for it (one part, as below), else the first. Upper
and lower case and a dot at the end of the name make no difference. Only certificates with a kind of key that the client can check are looked at, so one name may
have two, such as one with ECDSA and one with RSA. Of several with the name, one goes first if the client can check how it and those it is sent with are
signed. The one added first counts among the rest.

| The client asks for | It gets |
|---|---|
| a name of one of the certificates | that certificate, or alert 40 when it can check the key of none that has the name |
| another name, no name, an address, or what cannot be a name | the first certificate that it can check; with `tls.only_named(id)` alert 112 (`unrecognized_name`) |
| two names, or another name when the server asks for a second hello | alert 47 |
| a list of names that is not well formed | alert 50 |

What `http.with_two`, `tls.ask_clients` and `tls.only_named` say holds for the whole server, and is said of the result of `tls.also`. An `other` with such a
wish of its own is the error `tls.bad_entry()`, and so is one without a name for a server.

A session goes on only for the name it was made for, with the certificate it was made with.

The field `host` of a request (`:authority` in HTTP/2) may have another name than the connection, also with `tls.only_named`: a browser uses one
connection of HTTP/2 for all names of a certificate, and another client may write what it likes. A server whose names must be kept apart compares
`host` with `http.name_of(w)` and answers 421 when they differ, as `examples/two_names.vow` does. `host` may have a port, capital letters and a dot at
its end, and `http.name_of(w)` has none of them.

## New certificates while the server runs

A server given the constructor `live(l)` of `http.Front` can exchange its certificates. `tls.live(id)` makes `l`, `tls.clone_live(l)` a second handle for
another thread, and `tls.exchange(l, id)` puts `id` in the place of what was there. Clients that connect from then on meet `id`. A handshake that
has begun ends with the certificate it began with, and connections go on. Sessions from before lead to a full handshake, also when `id` is a copy
of what was there (`tls.clone_identity`): it gets another key for tickets. The old keys are wiped when the last handshake that uses them is over.

```vow
import "std/http.vow";

// Files that cannot be used leave the server with what it has.
proc renew(ref live: tls.Live, ref chain: Str, ref key: Str) -> io.Done {
  let ok(id) = tls.identity(chain, key) else { error(code) => io.Done.error(code) };
  tls.exchange(live, id);
  io.Done.ok
}
```

`http.serve_front_until` and `http.serve_open` take an `http.Front`. `examples/two_names.vow` is a server with two names that reads its files again every
hour. In a loop of one's own, `tls.current(l)` is the identity for one client, `arc.at` lends it to `tls.accept` or `http.open_secure`, and `tls.let_go` gives it back.

## Certificates of clients

`tls.ask_clients(id, roots, must)` is the same server, which wants a certificate that one of `roots` has signed for
clients. With `must` a client without one is refused, else it is let in. `tls.peer(c)`, or `http.peer(w)` in a
handler, is the certificate in DER, or empty. The check says only that `roots` vouch for it: who it is stands in it,
and what they may do is for the program to say.

```vow
import "std/tls.vow";
import "std/crypto/sha2.vow";

// Whether the certificate of the other side is the one with this hash (SHA-256).
proc is_known(ref c: tls.Conn, ref hash: Str) -> Bool {
  let der = tls.peer(c);
  let h = sha2.of(256, der);
  let same = 0 < Str.len(der) && text.compare(h, hash) == 0;
  Str.drop(der);
  Str.drop(h);
  same
}

proc main() -> i64 { 0 }
```

A client shows its own when it is asked: `tls.connect_by` takes it as `me`, made with `tls.identity`.

## Going on with a session

A server gives each client a ticket with its first data. With it the next handshake needs no certificate and no
signature. The keys come from the old session and from a new key exchange together, so whoever learns the key of the
tickets later cannot read what was said. `tls.take_session(c)` takes the session out of a connection of a client's after the first
read, and `tls.connect_by` takes it as `old`. It is used once, only for the same name, and for seven days at most
after the certificate was seen, however many sessions follow each other. Use it with the same `roots`: they are not
asked again. With `strict` it is used only as long as an answer is good by which the server has shown that its certificate was not revoked;
after that, or when it never did, there is a full handshake.

The server keeps nothing. A ticket is the key of the session, encrypted with a key that is made when
`tls.identity` reads the files, and it is good for a day. After a new start of the server, or at another server with the
same certificate, there is a full handshake. A server that asks for certificates gives no tickets.

## Whether a certificate was revoked

An authority says in a signed answer (OCSP) that a certificate is still good, and the server sends the answer along.
`tls.with_status(id, answer)` is a server that does; the answer comes from the authority, for example with
`openssl ocsp -respout`, and is good for some days.

A client always asks for it. An answer that the certificate was revoked ends the handshake with the error 4010. When there is no
answer, or an old one, or one from nobody who may give it, the handshake goes on, unless the certificate itself says that
there must be one ("must staple") or `strict` was given to `tls.connect_by`: then the error is 4011. A client does not ask the
authority itself. So without one of these two, or a list (below), a stolen certificate that was revoked still works, because
the thief sends no answer. `ocsp.check` in `std/crypto/ocsp.vow` reads such an answer on its own.

## Lists of revoked certificates

An authority also publishes a list of what it has revoked (CRL, RFC 5280, section 5). `std/crypto/crl.vow` reads such lists, in DER or PEM. It
fetches nothing: the program brings the bytes, and brings new ones before `crl.end(l)`, when the first of the lists is over.

```vow
import "std/tls.vow";
import "std/crypto/crl.vow";

// The trusted certificates in `roots`, and the list of the authority. `none` when either cannot be used.
proc trusted(ref roots: Str, ref file: Str) -> option.Owned(x509.Pool) {
  let ok(p) = tls.roots(roots) else { error(code) => option.Owned.none() };
  let s = match fs.read(file) { ok(s) => s, error(code) => "" };
  let r = match crl.add(crl.new(), s, p) {
    ok(l) => option.Owned.some(crl.trust(p, l)),
    bad(l, why) => {
      io.eprint_line(crl.say(why));
      x509.drop_lists(l);
      x509.drop(p);
      option.Owned.none()
    },
  };
  Str.drop(s);
  r
}

proc main() -> i64 { 0 }
```

The result is a pool of trusted certificates as any other: for `tls.connect_by` and `http.connect_secure`, and for `tls.ask_clients`, which then
looks at the certificates of clients. The third argument of `crl.add` has the certificates that sign lists. For the list of an
authority in between that is a pool with its certificate (`x509.roots`).

A certificate that is on a list is refused with the error 4010, in every case and for every reason, also when the list is over: a certificate on
hold may come back only by a later list without it. That holds for a certificate that stands in `roots` itself, too, that of the other side or of an authority
in between. One that has signed itself is never looked up: take it out of `roots` when it is no longer good. What happens when no list says anything about a certificate is for the program to say:

| | A certificate on which no list is good now |
|---|---|
| `crl.trust(roots, l)` | is refused with the error 4012, and so is one of an authority in between. One that stands in `roots` needs none |
| `crl.trust_by(roots, l, x509.Need.first)` | is refused when it is that of the other side itself; authorities need none |
| `crl.trust_by(roots, l, x509.Need.none)` | is taken |

A list is about a certificate when the same name and key have signed both. Then it says that the certificate is good when it is within its time (five minutes
of difference between the clocks are allowed) and its scope: a list for a part of the certificates, by the places from which it comes (distribution
points) or for only authorities, or only others, says nothing about the rest. The key must be allowed to sign lists (`cRLSign`), when its certificate says what it may do.

`crl.add` refuses, with `bad(l, why)` and the lists that were there: a wrong signature; a list from somebody who is not among the issuers; one that does not say when
the next comes; one with a critical extension that is not known; one that holds only what changed (delta), only some reasons, or certificates of other
authorities (indirect), and an entry `removeFromCRL`, which only a delta can have; and one over 16 MB. Of two lists with the same scope the newer
stays: the one with the later date, and of the same day and second the one with the higher number (`cRLNumber`). When neither is newer both stay, and a certificate on
either is refused. A list from the future displaces none that is good now, and both stay until the next one is added. `crl.add_at` is `crl.add` with the time as an argument.

The signature is checked once, when the list is added. What is kept is a table of the serial numbers, which all copies of the pool share. With
100,000 entries (4.9 MB in DER) adding takes 23 ms from DER and 64 ms from PEM, and a lookup 0.1 microseconds, on one core of an AMD EPYC (Zen 3).

A session goes on only with the same lists, and not beyond their time: with new ones the next handshake is a full one. Exchange the identity of a
server (`tls.exchange`) to give it new lists for its clients.

## Errors

They are numbers like those of `std/io.vow`, from 2000 on, and `tls.message(code)` gives the text of both.

| Number | Meaning |
|---|---|
| 2000 + alert | the other side did something wrong, and was told so with this alert of RFC 8446 |
| 3000 + alert | the other side ended the connection with this alert |
| 4000 to 4009 | why the certificate was refused: expired, for another name, from nobody who is trusted, too much work to check, .. |
| 4010, 4011 | the certificate was revoked; nobody says that it was not, and somebody must |
| 4012 | no list that is good now says whether the certificate was revoked, and one must |
| `tls.unknown_name()` | 2112: the client asked for a name that the server has not, and `tls.only_named` refuses that |
| `tls.bad_entry()` | the second argument of `tls.also` has no name, or wishes that hold for a whole server |
| `tls.cut_off()` | the connection ended without the goodbye that TLS has: something may be missing |
| `tls.bad_identity()` | the files hold no certificate and its key |
| `tls.no_roots()` | no trusted certificates were found |

An error stays: whoever reads or writes again gets the same one, and `end` comes only after a goodbye. After a
time limit one can go on. An answer of HTTP that ends where the connection ends is only accepted with that
goodbye.

## What is spoken

| | |
|---|---|
| Version | TLS 1.3 only |
| Ciphers | AES-128-GCM with SHA-256, AES-256-GCM with SHA-384, ChaCha20-Poly1305 with SHA-256. A client names AES-128 first when its processor has instructions for AES, else ChaCha20. A server takes the client's first, or ChaCha20 when it has no such instructions |
| Key exchange | X25519 together with ML-KEM-768 (`X25519MLKEM768`); X25519; P-256. A client sends keys for the first two |
| Signatures of either side | ECDSA with P-256 and P-384, Ed25519, RSA-PSS |
| Signatures in certificates | the same, and RSA PKCS #1 v1.5; with SHA-256, SHA-384 or SHA-512. RSA-PSS with the same hash for its mask and a salt as long as the hash, as in TLS |
| Extensions | the server's name (SNI), by which a server chooses its certificate and which it confirms, the signatures that a client knows in certificates (`signature_algorithms_cert`), protocols (ALPN: `h2` and `http/1.1` for HTTP), a cookie for the second hello, tickets with a new key exchange, an answer about the certificate (OCSP) |
| After the handshake | new keys (KeyUpdate) when asked and after 8,388,608 records; one ticket for each connection; the goodbye (`close_notify`) in both directions |

With ML-KEM a recording of today cannot be read by somebody who has a large quantum computer one day, as long as either of the two
key exchanges holds. The signatures are the usual ones.

Not there: TLS 1.2 and older; certificates of clients that are asked for after the handshake; certificate transparency; lists of
revoked certificates that hold only changes, only some reasons or certificates of several authorities.

There is no data before the end of the handshake (0-RTT), on purpose. Whoever records it can send it to the server again, and the server cannot tell
the copy from the first, so an order could be carried out twice.

A certificate is accepted when it leads, by at most seven others that were sent, in whatever order, to one
that is trusted (or is itself trusted), and when for all of them: the signature is right; the time is within their dates; no critical
extension is unknown; those that sign are authorities whose key may sign certificates and whose limit on
the length of the chain is kept; the first is for servers; and names are within the limits (name constraints)
of those above. The name must be in the list of names of the certificate: the common name does not count. A
star stands for exactly one part, the first, with two more behind it. An address needs an entry for
addresses. RSA keys below 2048 bits, SHA-1 and MD5 are refused.

Refused, too, is what other programs read in different ways: an extension that is there twice, whether it is
known or not; a serial number that is empty, negative or has a zero in front that it does not need; and limits
on names that are not clearly one, such as `example.com.` with a dot at its end, `*.example.com`, a network
without its mask, or the name of a directory. The serial number 0 is accepted, although RFC 5280 forbids it,
because six authorities that Linux distributions trust have it: Go Daddy Root G2, Starfield Root G2, Starfield
Services Root G2, Security Communication RootCA2, and the RSA and the ECC root of the Hellenic Academic and
Research Institutions from 2015.

Trusted certificates come from the first of `/etc/ssl/certs/ca-certificates.crt`,
`/etc/pki/tls/certs/ca-bundle.crt`, `/etc/ssl/ca-bundle.pem`, `/etc/ssl/cert.pem` and
`/etc/pki/ca-trust/extracted/pem/tls-ca-bundle.pem` that has any. `http.request` reads that file every time,
which takes about 5 milliseconds; keep the result of `tls.system_roots()` for many connections. FreeBSD 15 has
`/etc/ssl/cert.pem`. FreeBSD 14 has only a file for each certificate; `cat /usr/share/certs/trusted/*.pem >
/etc/ssl/cert.pem`, once and as root, makes that one.

## What the other side can cost

Everything that the other side can make long or repeat has a limit, before and after it is known who it is.

| | Limit | Beyond it |
|---|---:|---|
| One read or write of a handshake | `wait` | `io.timed_out()` |
| A handshake | `total` | the same |
| A message of a handshake | 131,072 bytes | alert 50 |
| Certificates in it | 32 | 4000, "cannot be read" |
| Extensions of a certificate | 64 | the same |
| Signatures that are checked to find a way to a trusted one | 20 | 4009, "take too much work to check" |
| Names compared with limits on names, on the whole way | 8,388,608 bytes | the same |
| Data sent before the handshake is over (0-RTT), which is skipped if it was announced | 65,536 bytes | alert 20, or 10 when a second hello is due |
| Tickets of a client that a server looks at | 4 | a full handshake |
| The name that a client asks for | 253 bytes, parts of 63 | it is no name: the first certificate, or alert 112 |
| Answers about certificates that are looked at in one of OCSP | 64, and 2 certificates of who may answer | it is of no use |
| Records in a row without data after the handshake: empty ones, new keys, tickets | 32 | alert 10 |

Each comparison of a name with a limit counts as the length of that limit and 32 more. A signature is checked
before the names are looked at, so that names cost nothing unless whoever limits them has signed.

A program looks at its clock only when it reads or writes, so what it computes in between has to be short. The
most work that we found for the largest message with certificates, in millions of cycles (the test
`certificates_that_take_much_work`; `node crates/cli/tests/crypto/certs.mjs costly` makes them):

| Sent | Million cycles |
|---|---:|
| 19,000 names under 11,000 limits, with 25 certificates between them | 37 |
| 250 names of 241 letters under as many limits | 50 |
| A certificate of 110 KB and 31 that could have signed it | 185 |
| 31 that could have signed each other, with names of 1,700 letters | 126 |
| The same with RSA keys of 4096 bits and the largest exponent | 116 |

That is less than a tenth of a second at 2.5 GHz, once for each connection that a client opens. A server that asks for no
certificates checks none: it pays for its handshake (see "Speed") and for reading. Records of one byte are the
dearest: a message of the largest size in them costs 0.2 seconds, nearly all of it in the system, and up to
28,000 cycles for each when they are encrypted. But between any two records the clock is looked at. A thread
of a server still has one connection at a time: whoever says nothing keeps it for `wait`, and whoever says
little for `total`.

## What is proved and what is tested

**Proved**, as everywhere in Vow: no byte outside a buffer is read or written, whatever the other side
sends or a certificate says; every buffer is freed once; what is there only after a step (the keys, the
certificate) cannot be used before it, and a session or a secret cannot be used twice, because the states of a handshake are the constructors of
`tls.Client` and `tls.Server`, and each message is only looked at in the state it belongs to.

**Not proved, only tested:** that the arithmetic is the arithmetic of the standards, that the ciphers are
these ciphers, that certificates are judged as RFC 5280 wants, and that TLS is TLS. The tests:

- the examples of the standards (FIPS 180-4, RFC 4231, 5869, 7748, 8032, 8439, 6979, the GCM specification), and the key
  schedule of RFC 8448;
- 6,302 vectors that hold what other implementations got wrong: 24 files of Project Wycheproof for the ciphers, HMAC, HKDF, the
  curves, ECDSA, Ed25519 and RSA, and those of NIST for ML-KEM. They are not in the repository;
  `VOW_VECTORS=DIRECTORY cargo test --release --test crypto -- --ignored vectors_of_others` runs them;
- ML-KEM against a second implementation, written slowly after FIPS 203 (`crates/cli/tests/crypto/mlkem.mjs`);
- random and extreme inputs against OpenSSL, for every primitive, natively, without the optimiser and in
  WebAssembly;
- certificates that are right or wrong in one way each, and one with every byte changed or missing (every third in
  one run of the tests);
- answers about certificates that are right or wrong in one way each, one with a bit of every byte changed or cut
  at every place, and answers that OpenSSL has made;
- lists of revoked certificates that are right or wrong in one way each, one cut at every place, and those that `openssl ca -gencrl` makes, with
  `openssl verify -crl_check` as the second opinion;
- a server with seven certificates, asked by OpenSSL for right, wrong and impossible names, and exchanges of certificates while clients connect;
- connections with OpenSSL's `s_client` and `s_server`, `curl` and Node, with every cipher and kind of key, with
  sessions, certificates of clients, answers about certificates, and with ML-KEM (Node with OpenSSL 3.5);
- sessions that were changed, are too old, or come to another server or name;
- a handshake with one byte changed, a plain one, with a second hello, with a client's certificate and with a session, before and after encryption: it must end in an error, never in a crash, a
  connection or a wait without end. The usual tests change every 29th byte, a longer one
  (`cargo test --test tls -- --ignored`) every single one;
- records cut, merged, repeated and out of order, others that say nothing or one byte at a time, and text that
  is no TLS;
- certificates that take as much work as can be, silence at every point, and data before the handshake is over.

**Secrets and time.** No branch, no index and no division depends on a secret: AES has no tables, choices
are made with masks. The compiler could undo that, so `crates/cli/tests/crypto.rs` runs each primitive with
eight different secrets, ML-KEM and Ed25519 among them, and demands the same number of instructions and branches from `perf stat`. That shows no difference in which
addresses are read, and says nothing of what a processor does inside. The tests are for x86-64; in
WebAssembly the engine compiles once more, and nothing is known.

**Secrets in memory.** Keys are overwritten before their memory is freed. What the compiler had in registers
or on the stack is not, nor what the system wrote to its swap space; and a text that grew may have left a copy
where it was. `std/crypto/ct.vow` has `ct.wipe` and `ct.wipe_text` for keys of one's own.

**Trusted** beyond the operations of [`IO.md`](IO.md) are `i64.mul_high`, `word.load`, `word.store`, and those of
`std/crypto/hard.vow`, which are the instructions of the processor for AES and carry-less multiplication on x86-64
and ARM64. All of them demand proofs that the bytes are inside the buffers. `hard.has` asks the processor; without the
instructions, in WebAssembly and in the interpreter the versions in Vow run, which are tested against the same vectors. SHA-1 and
SHA-2 are written in Vow, and the compiler puts the instructions of the processor in place of their bodies ([`TRUST.md`](TRUST.md)).

## The parts

They can be used on their own, but it is easy to use them wrongly; each file says what it asks for.

| Import | Has |
|---|---|
| `std/tls.vow` | connections |
| `std/crypto/sha2.vow`, `hmac.vow`, `hkdf.vow` | SHA-256, SHA-384, SHA-512; HMAC; HKDF |
| `std/crypto/chacha.vow`, `aes.vow`, `gcm.vow`, `aead.vow` | ChaCha20-Poly1305; AES-GCM; one of them by its number in TLS |
| `std/crypto/hard.vow` | the instructions of the processor |
| `std/crypto/x25519.vow`, `ecdh.vow` | shared secrets with X25519, P-256 and P-384 |
| `std/crypto/mlkem.vow`, `sha3.vow` | ML-KEM-768 (FIPS 203); SHA-3 and SHAKE |
| `std/crypto/ecdsa.vow`, `ed25519.vow`, `rsa.vow` | signatures and checking them |
| `std/crypto/x509.vow`, `der.vow`, `pem.vow`, `keys.vow` | certificates, their encoding, base64, files of keys |
| `std/crypto/ocsp.vow`, `crl.vow` | answers whether a certificate was revoked; lists of those that were |
| `std/crypto/f25519.vow`, `mont.vow`, `ec.vow` | arithmetic for the above |
| `std/crypto/word.vow`, `ct.vow` | words in buffers; choices, comparisons and wiping that take the same time |

A key of AES takes 61 KB in memory, one for each direction of a connection: the bits of the round keys are
kept for 256 blocks side by side.

Checking a program that imports `std/tls.vow` for the first time takes about 3 seconds; after that it comes from
the cache. A program that does not use TLS has none of it in it, a server with `http.serve` included. Since
`std/http.vow` can use TLS, such a server is 4 KB larger (of 182) and runs 1.4 % more instructions for a request.

## Speed

Cycles on an AMD EPYC (Zen 3), one core, 16,384 bytes at a time, measured on 26 December 2026; OpenSSL 3.0.13 on the same machine, as
installed and with its use of vector and AES instructions turned off.

| | Vow | Vow without the instructions | OpenSSL | OpenSSL without |
|---|---:|---:|---:|---:|
| AES-128-GCM, per byte | 1.3 | 12.9 | 1.1 | 36.5 |
| AES-256-GCM, per byte | 1.4 | 14.9 | 1.1 | |
| ChaCha20-Poly1305, per byte | 5.7 | 5.7 | 1.7 | 7.8 |
| SHA-256, per byte | 2.1 | 19.9 | 2.1 | |
| SHA-384, per byte | 13.6 | 13.6 | 6.1 | |
| X25519, one secret | 223,000 | | 144,000 | |
| ML-KEM-768, keys | 350,000 | | | |
| ML-KEM-768, seal | 396,000 | | | |
| ML-KEM-768, open | 464,000 | | | |
| Ed25519, sign | 731,000 | | | |
| Ed25519, check | 533,000 | | | |
| ECDSA P-256, sign | 1,970,000 | | 78,000 | |
| ECDSA P-256, check | 2,640,000 | | 330,000 | |
| ECDSA P-384, sign | 5,420,000 | | 5,000,000 | |
| ECDSA P-384, check | 6,400,000 | | 2,700,000 | |

A whole connection with six bytes of data costs a server this much, in millions of cycles with those of the system, over 300 connections
of our own client with X25519 and ML-KEM:

| Key of the server | Full handshake | With a session |
|---|---:|---:|
| ECDSA P-256 | 6.4 | 3.1 |
| Ed25519 | 4.7 | 3.4 |

Without the instructions AES always makes 256 blocks of 16 bytes at once, so a record of a few bytes takes 28,000 cycles;
with them one of ten bytes takes 760, and ChaCha20-Poly1305 5,300. What is left to gain is in the signatures on P-256.
