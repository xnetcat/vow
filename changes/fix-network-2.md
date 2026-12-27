### What has to be changed in a program from 0.2.0

- `std/client.vow`: a proxy whose address cannot be read, or begins with `https://` or `socks5://`, makes requests an error. Before, they went out without the proxy, and nothing told you.
- `std/client.vow`: a redirection to something that is no address, or with two `location` fields, is the error `malformed message` and not an answer with the status 302.

### The standard library

- Certificates and answers of OCSP that are signed with RSA-PSS are accepted, as `docs/TLS.md` says: with SHA-256, SHA-384 or SHA-512, the same hash for the mask and a salt as long as
  the hash.
- The HTTP client follows redirections from and to addresses with characters such as `[`, `{`, `|` or `^` in the path or the query, with a space, and with letters above ASCII. It writes them
  with `%`.
- `redis.open` refuses an address in which an `@`, `/`, `?` or `#` of the password was not written with `%`, as `postgres.open` does. It could ask another server before.
- A server needs 3 to 6 percent fewer instructions for a request: the date of the answer is written without a text for each number.
