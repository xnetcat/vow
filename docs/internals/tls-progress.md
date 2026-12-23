# TLS: how far it is

For whoever goes on with the branch. Deleted when everything is done.

Done and tested (`crates/cli/tests/crypto.rs`: published vectors, Node's OpenSSL as the oracle, and counting
instructions for different secrets):

- compiler: `i64.mul_high`, `word.load`, `word.store`, rotations of 32 bits, loops over `I32s`
- `std/crypto/`: `word`, `ct`, `sha2`, `hmac`, `hkdf`, `chacha`, `f25519`, `x25519`, `mont`, `ec`, `ecdsa`, `rsa`

Next, in this order: `der`, `pem`, `x509` (chains, names, times), `tls` (records, key schedule, client,
server), `https://` in `std/http.vow`, examples, `docs/TLS.md`; then AES-GCM, and a faster P-256.

How to work on a module without building the compiler again after every change: copy the modules to
a directory of their own with `import "NAME.vow"` instead of `import "std/crypto/NAME.vow"`, and
build the test program `crates/cli/tests/crypto/tool.vow` from there.
