# TLS: how far it is

For whoever goes on with the branch. Deleted when everything is done.

Done and tested (`crates/cli/tests/crypto.rs`: published vectors, Node's OpenSSL as the oracle, and counting
instructions for different secrets; `crates/cli/tests/tls.rs`: RFC 8448, OpenSSL and Node in both directions,
and attacks on every byte):

- compiler: `i64.mul_high`, `word.load`, `word.store`, rotations of 32 bits, loops over `I32s`
- `std/crypto/`: `word`, `ct`, `sha2`, `hmac`, `hkdf`, `chacha`, `f25519`, `x25519`, `mont`, `ec`, `ecdsa`, `rsa`,
  `der`, `pem`, `x509`, `aead`, `ecdh`, `keys`
- `std/tls.vow`: client and server with all three suites (`aes`, `gcm` in `std/crypto/`)
- `https://` in `std/http.vow`, `http.serve_secure`, `examples/https_server.vow`, `examples/fetch.vow`

Next, in this order: `docs/TLS.md` and the places in other documents that say that there is no TLS; speed
against `openssl speed`; the final run of everything. Ideas for later: AES with the processor's instructions, a
faster P-256, Ed25519.

How to work on a module without building the compiler again after every change: copy the modules to
a directory of their own with `import "NAME.vow"` instead of `import "std/crypto/NAME.vow"`, and
build the test program `crates/cli/tests/crypto/tool.vow` from there.
