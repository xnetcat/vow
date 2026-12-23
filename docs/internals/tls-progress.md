# TLS: how far it is

For whoever goes on with the branch. Deleted when everything is done.

Done and tested (`crates/cli/tests/crypto.rs`: published vectors, Node's OpenSSL as the oracle, and counting
instructions for different secrets; `crates/cli/tests/tls.rs`: RFC 8448, OpenSSL and Node in both directions,
and attacks on every byte):

- compiler: `i64.mul_high`, `word.load`, `word.store`, rotations of 32 bits, loops over `I32s`
- `std/crypto/`: `word`, `ct`, `sha2`, `hmac`, `hkdf`, `chacha`, `f25519`, `x25519`, `mont`, `ec`, `ecdsa`, `rsa`,
  `der`, `pem`, `x509`, `aead`, `ecdh`, `keys`
- `std/tls.vow`: client and server, only with TLS_CHACHA20_POLY1305_SHA256

Next, in this order: arms of constructors that no part of a program builds are left out when lowering, so
that a server without TLS does not grow; `https://` in `std/http.vow`; examples; `docs/TLS.md`; then AES-GCM
(in `aead.vow` and `tls.choose`), and a faster P-256.

How to work on a module without building the compiler again after every change: copy the modules to
a directory of their own with `import "NAME.vow"` instead of `import "std/crypto/NAME.vow"`, and
build the test program `crates/cli/tests/crypto/tool.vow` from there.
