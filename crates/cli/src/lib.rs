//! The `vow` command-line driver: parse, check, lower and emit, plus diagnostics in text
//! and JSON. `main.rs` only parses arguments and calls into this library.

#[cfg(not(target_arch = "wasm32"))]
pub mod again;
pub mod code;
pub mod codes;
pub mod commands;
#[cfg(not(target_arch = "wasm32"))]
mod compared;
pub mod component;
pub mod derives;
pub mod effects;
pub mod files;
pub mod fmt;
pub mod foreign;
#[cfg(not(target_arch = "wasm32"))]
#[cfg_attr(windows, path = "host/windows.rs")]
pub mod host;
mod inside;
pub mod library;
pub mod library_names;
pub use vow_lsp::{disk, json};
pub mod ends;
pub mod load;
#[cfg(not(target_arch = "wasm32"))]
pub mod measure;
pub mod order;
pub mod pkg;
pub mod pool;
pub mod processors;
pub mod remember;
pub mod render;
#[cfg(not(target_arch = "wasm32"))]
pub mod replace;
pub mod say;
pub mod shrink;
pub mod stack;
pub mod statements;
#[cfg(not(target_arch = "wasm32"))]
pub mod units;
pub mod web;
mod wit;

use std::collections::{BTreeMap, HashMap, HashSet};

use vow_backend::symbols::{Place, Symbol};
use vow_core::{Decl, Diag, Link, Overflow, Span};
use vow_kernel::Env;
use vow_syntax::{parse_file, parse_file_expanding, Derived, Globals, ParseOptions};

/// The standard library's builtin declarations (LANGUAGE.md 5.6), file 0.
pub const STD_BUILTINS_SOURCE: &str = include_str!("../../../std/builtins.vow");
pub const STD_BUILTINS_PATH: &str = "<std>/builtins.vow";
/// The rest of the standard library, file 1.
pub const STD_SOURCE: &str = include_str!("../../../std/std.vow");
pub const STD_PATH: &str = "<std>/std.vow";
/// The standard library in load order, as `(path, text)`. It is parsed with `builtin`
/// declarations allowed and checked before every program.
pub const STD_FILES: &[(&str, &str)] = &[(STD_BUILTINS_PATH, STD_BUILTINS_SOURCE), (STD_PATH, STD_SOURCE)];
/// The library's files with sums that are tested when the program runs, since the checker has not shown that they fit
/// (docs/LANGUAGE.md 5.13). In all others `+`, `-` and `*` are proved, and one that is not is an error.
const TESTED: &[&str] = &[
    "api.vow",
    "api/wire.vow",
    "archive.vow",
    "arena.vow",
    "args.vow",
    "bench.vow",
    "bigint.vow",
    "blake3.vow",
    "brotli.vow",
    "calendar.vow",
    "cbor.vow",
    "cells.vow",
    "checksum.vow",
    "cli.vow",
    "client.vow",
    "content.vow",
    "cookie.vow",
    "cron.vow",
    "crypto/crl.vow",
    "crypto/der.vow",
    "crypto/mlkem.vow",
    "crypto/ocsp.vow",
    "crypto/pem.vow",
    "crypto/sha1.vow",
    "crypto/x509.vow",
    "csv.vow",
    "dates.vow",
    "decimal.vow",
    "deflate.vow",
    "deque.vow",
    "derive.vow",
    "diff.vow",
    "dir.vow",
    "disk.vow",
    "encoding.vow",
    "env.vow",
    "fake.vow",
    "fft.vow",
    "float.vow",
    "fs.vow",
    "fuzzy.vow",
    "gen.vow",
    "gif.vow",
    "grammar.vow",
    "graph.vow",
    "gzip.vow",
    "heap.vow",
    "hpack.vow",
    "html.vow",
    "http.vow",
    "http2.vow",
    "image.vow",
    "inflate.vow",
    "io.vow",
    "jpeg.vow",
    "json.vow",
    "jsonrpc.vow",
    "jwt.vow",
    "kv.vow",
    "laws/bigint.vow",
    "laws/simd.vow",
    "laws/sort.vow",
    "laws/table.vow",
    "list.vow",
    "log.vow",
    "lz.vow",
    "lz4.vow",
    "math.vow",
    "matrix.vow",
    "mcp.vow",
    "md.vow",
    "mdtables.vow",
    "model.vow",
    "msgpack.vow",
    "multipart.vow",
    "net.vow",
    "operators.vow",
    "ordmap.vow",
    "pack.vow",
    "path.vow",
    "peer.vow",
    "png.vow",
    "postgres.vow",
    "process.vow",
    "prompt.vow",
    "protobuf.vow",
    "pty.vow",
    "rational.vow",
    "redis.vow",
    "regex.vow",
    "regextab.vow",
    "row.vow",
    "rrule.vow",
    "search.vow",
    "semver.vow",
    "site.vow",
    "snappy.vow",
    "sort.vow",
    "sql.vow",
    "sqlite.vow",
    "sqlite/bind.vow",
    "sqlite/change.vow",
    "sqlite/define.vow",
    "sqlite/edit.vow",
    "sqlite/json.vow",
    "sqlite/moment.vow",
    "sqlite/page.vow",
    "sqlite/pager.vow",
    "sqlite/parse.vow",
    "sqlite/run.vow",
    "sqlite/schema.vow",
    "sqlite/sound.vow",
    "sqlite/tree.vow",
    "sqlite/value.vow",
    "sse.vow",
    "stats.vow",
    "stream.vow",
    "table.vow",
    "table/key.vow",
    "tar.vow",
    "task.vow",
    "term.vow",
    "text.vow",
    "time.vow",
    "tls.vow",
    "toml.vow",
    "tui.vow",
    "tui/placed.vow",
    "ui.vow",
    "ui/built.vow",
    "ui/chart.vow",
    "ui/desk.vow",
    "ui/dom.vow",
    "ui/draw.vow",
    "ui/edit.vow",
    "ui/face.vow",
    "ui/fonts.vow",
    "ui/keymap.vow",
    "ui/keys.vow",
    "ui/kit.vow",
    "ui/files.vow",
    "ui/prose.vow",
    "ui/layout.vow",
    "ui/linux.vow",
    "ui/look.vow",
    "ui/mac.vow",
    "ui/macfonts.vow",
    "ui/macread.vow",
    "ui/motion.vow",
    "ui/paint.vow",
    "ui/parts.vow",
    "ui/picture.vow",
    "ui/reader.vow",
    "ui/shell.vow",
    "ui/socket.vow",
    "ui/stage.vow",
    "ui/truetype.vow",
    "ui/valid.vow",
    "ui/view.vow",
    "ui/wayland.vow",
    "ui/window.vow",
    "ui/x11.vow",
    "unicode.vow",
    "unitables.vow",
    "url.vow",
    "vt.vow",
    "watch.vow",
    "websocket.vow",
    "winpath.vow",
    "xml.vow",
    "xz.vow",
    "yaml.vow",
    "zip.vow",
    "zone.vow",
    "zones.vow",
    "zstd.vow",
    "zstd_pack.vow",
    "zstd_unpack.vow",
];

/// What `+`, `-` and `*` do in the library's file `path` when a result may not be an `i64`.
pub fn library_overflow(path: &str) -> Overflow {
    let name = path.strip_prefix("<std>/").unwrap_or(path);
    if TESTED.contains(&name) {
        Overflow::Trap
    } else {
        Overflow::Prove
    }
}

/// The modules that show a page in a window (`vow run --window`), which no program can import: they call the system.
pub static WINDOW_MODULES: &[(&str, &str)] = &[
    ("ui/window.vow", include_str!("../../../std/ui/window.vow")),
    ("ui/macfonts.vow", include_str!("../../../std/ui/macfonts.vow")),
    ("ui/macread.vow", include_str!("../../../std/ui/macread.vow")),
    ("ui/mac.vow", include_str!("../../../std/ui/mac.vow")),
    ("ui/socket.vow", include_str!("../../../std/ui/socket.vow")),
    ("ui/keys.vow", include_str!("../../../std/ui/keys.vow")),
    ("ui/keymap.vow", include_str!("../../../std/ui/keymap.vow")),
    ("ui/desk.vow", include_str!("../../../std/ui/desk.vow")),
    ("ui/x11.vow", include_str!("../../../std/ui/x11.vow")),
    ("ui/wayland.vow", include_str!("../../../std/ui/wayland.vow")),
    ("ui/linux.vow", include_str!("../../../std/ui/linux.vow")),
];
/// The modules of the standard library that a program gets only when it imports them, as
/// `import "std/NAME.vow";`: the file's name in `std/` and its text. A module `NAME.vow` or
/// `DIR/NAME.vow` declares only names `NAME.*` (or `NAME`), and a part `DIR/X.vow` of the module
/// `DIR.vow` also `DIR.*`; `operators.vow` declares names `std.*`. No two modules declare one name; tests in load.rs hold this. A module may
/// contain `builtin` declarations, and imports other modules the same way.
pub static STD_MODULES: &[(&str, &str)] = &[
    ("operators.vow", include_str!("../../../std/operators.vow")),
    ("option.vow", include_str!("../../../std/option.vow")),
    ("float.vow", include_str!("../../../std/float.vow")),
    ("simd.vow", include_str!("../../../std/simd.vow")),
    ("simd32.vow", include_str!("../../../std/simd32.vow")),
    ("search.vow", include_str!("../../../std/search.vow")),
    ("derive.vow", include_str!("../../../std/derive.vow")),
    ("cli.vow", include_str!("../../../std/cli.vow")),
    ("row.vow", include_str!("../../../std/row.vow")),
    ("api.vow", include_str!("../../../std/api.vow")),
    ("api/wire.vow", include_str!("../../../std/api/wire.vow")),
    ("api/page.vow", include_str!("../../../std/api/page.vow")),
    ("soa.vow", include_str!("../../../std/soa.vow")),
    ("sums.vow", include_str!("../../../std/sums.vow")),
    ("math.vow", include_str!("../../../std/math.vow")),
    ("text.vow", include_str!("../../../std/text.vow")),
    ("io.vow", include_str!("../../../std/io.vow")),
    ("fs.vow", include_str!("../../../std/fs.vow")),
    ("env.vow", include_str!("../../../std/env.vow")),
    ("process.vow", include_str!("../../../std/process.vow")),
    ("pty.vow", include_str!("../../../std/pty.vow")),
    ("term.vow", include_str!("../../../std/term.vow")),
    ("cells.vow", include_str!("../../../std/cells.vow")),
    ("vt.vow", include_str!("../../../std/vt.vow")),
    ("time.vow", include_str!("../../../std/time.vow")),
    ("random.vow", include_str!("../../../std/random.vow")),
    ("net.vow", include_str!("../../../std/net.vow")),
    ("http.vow", include_str!("../../../std/http.vow")),
    ("eq.vow", include_str!("../../../std/eq.vow")),
    ("vec.vow", include_str!("../../../std/vec.vow")),
    ("sort.vow", include_str!("../../../std/sort.vow")),
    ("sorted.vow", include_str!("../../../std/sorted.vow")),
    ("list.vow", include_str!("../../../std/list.vow")),
    ("table/key.vow", include_str!("../../../std/table/key.vow")),
    ("table.vow", include_str!("../../../std/table.vow")),
    ("map.vow", include_str!("../../../std/map.vow")),
    ("intmap.vow", include_str!("../../../std/intmap.vow")),
    ("html.vow", include_str!("../../../std/html.vow")),
    ("ui.vow", include_str!("../../../std/ui.vow")),
    ("ui/parts.vow", include_str!("../../../std/ui/parts.vow")),
    ("ui/look.vow", include_str!("../../../std/ui/look.vow")),
    ("ui/motion.vow", include_str!("../../../std/ui/motion.vow")),
    ("ui/draw.vow", include_str!("../../../std/ui/draw.vow")),
    ("ui/valid.vow", include_str!("../../../std/ui/valid.vow")),
    ("ui/kit.vow", include_str!("../../../std/ui/kit.vow")),
    ("ui/files.vow", include_str!("../../../std/ui/files.vow")),
    ("ui/prose.vow", include_str!("../../../std/ui/prose.vow")),
    ("ui/chart.vow", include_str!("../../../std/ui/chart.vow")),
    ("ui/layout.vow", include_str!("../../../std/ui/layout.vow")),
    ("ui/paint.vow", include_str!("../../../std/ui/paint.vow")),
    ("ui/built.vow", include_str!("../../../std/ui/built.vow")),
    ("ui/truetype.vow", include_str!("../../../std/ui/truetype.vow")),
    ("ui/face.vow", include_str!("../../../std/ui/face.vow")),
    ("ui/edit.vow", include_str!("../../../std/ui/edit.vow")),
    ("ui/view.vow", include_str!("../../../std/ui/view.vow")),
    ("ui/picture.vow", include_str!("../../../std/ui/picture.vow")),
    ("ui/fonts.vow", include_str!("../../../std/ui/fonts.vow")),
    ("ui/shell.vow", include_str!("../../../std/ui/shell.vow")),
    ("ui/reader.vow", include_str!("../../../std/ui/reader.vow")),
    ("ui/stage.vow", include_str!("../../../std/ui/stage.vow")),
    ("tui/placed.vow", include_str!("../../../std/tui/placed.vow")),
    ("tui.vow", include_str!("../../../std/tui.vow")),
    ("prompt.vow", include_str!("../../../std/prompt.vow")),
    ("ui/dom.vow", include_str!("../../../std/ui/dom.vow")),
    ("json.vow", include_str!("../../../std/json.vow")),
    ("site.vow", include_str!("../../../std/site.vow")),
    ("chan.vow", include_str!("../../../std/chan.vow")),
    ("par.vow", include_str!("../../../std/par.vow")),
    ("crypto/hard.vow", include_str!("../../../std/crypto/hard.vow")),
    ("crypto/word.vow", include_str!("../../../std/crypto/word.vow")),
    ("laws/bigint.vow", include_str!("../../../std/laws/bigint.vow")),
    ("laws/intmap.vow", include_str!("../../../std/laws/intmap.vow")),
    ("laws/map.vow", include_str!("../../../std/laws/map.vow")),
    ("laws/natural.vow", include_str!("../../../std/laws/natural.vow")),
    ("laws/simd.vow", include_str!("../../../std/laws/simd.vow")),
    ("laws/sort.vow", include_str!("../../../std/laws/sort.vow")),
    ("laws/table.vow", include_str!("../../../std/laws/table.vow")),
    ("laws/lawseq.vow", include_str!("../../../std/laws/lawseq.vow")),
    ("laws/deque.vow", include_str!("../../../std/laws/deque.vow")),
    ("laws/ordtree.vow", include_str!("../../../std/laws/ordtree.vow")),
    ("laws/ordmap.vow", include_str!("../../../std/laws/ordmap.vow")),
    ("laws/ordcut.vow", include_str!("../../../std/laws/ordcut.vow")),
    ("laws/text.vow", include_str!("../../../std/laws/text.vow")),
    ("laws/protobuf.vow", include_str!("../../../std/laws/protobuf.vow")),
    ("laws/encoding.vow", include_str!("../../../std/laws/encoding.vow")),
    ("laws/bigmul.vow", include_str!("../../../std/laws/bigmul.vow")),
    ("laws/bigdiv.vow", include_str!("../../../std/laws/bigdiv.vow")),
    ("laws/sorted.vow", include_str!("../../../std/laws/sorted.vow")),
    ("crypto/ct.vow", include_str!("../../../std/crypto/ct.vow")),
    ("crypto/sha2.vow", include_str!("../../../std/crypto/sha2.vow")),
    ("crypto/sha1.vow", include_str!("../../../std/crypto/sha1.vow")),
    ("crypto/hmac.vow", include_str!("../../../std/crypto/hmac.vow")),
    ("crypto/hkdf.vow", include_str!("../../../std/crypto/hkdf.vow")),
    ("crypto/chacha.vow", include_str!("../../../std/crypto/chacha.vow")),
    ("crypto/f25519.vow", include_str!("../../../std/crypto/f25519.vow")),
    ("crypto/x25519.vow", include_str!("../../../std/crypto/x25519.vow")),
    ("crypto/ed25519.vow", include_str!("../../../std/crypto/ed25519.vow")),
    ("crypto/sha3.vow", include_str!("../../../std/crypto/sha3.vow")),
    ("crypto/mlkem.vow", include_str!("../../../std/crypto/mlkem.vow")),
    ("crypto/mont.vow", include_str!("../../../std/crypto/mont.vow")),
    ("crypto/ec.vow", include_str!("../../../std/crypto/ec.vow")),
    ("crypto/ecdsa.vow", include_str!("../../../std/crypto/ecdsa.vow")),
    ("crypto/rsa.vow", include_str!("../../../std/crypto/rsa.vow")),
    ("crypto/der.vow", include_str!("../../../std/crypto/der.vow")),
    ("crypto/pem.vow", include_str!("../../../std/crypto/pem.vow")),
    ("crypto/x509.vow", include_str!("../../../std/crypto/x509.vow")),
    ("crypto/ocsp.vow", include_str!("../../../std/crypto/ocsp.vow")),
    ("crypto/crl.vow", include_str!("../../../std/crypto/crl.vow")),
    ("crypto/aes.vow", include_str!("../../../std/crypto/aes.vow")),
    ("crypto/gcm.vow", include_str!("../../../std/crypto/gcm.vow")),
    ("crypto/aead.vow", include_str!("../../../std/crypto/aead.vow")),
    ("crypto/ecdh.vow", include_str!("../../../std/crypto/ecdh.vow")),
    ("crypto/keys.vow", include_str!("../../../std/crypto/keys.vow")),
    ("tls.vow", include_str!("../../../std/tls.vow")),
    ("deque.vow", include_str!("../../../std/deque.vow")),
    ("heap.vow", include_str!("../../../std/heap.vow")),
    ("set.vow", include_str!("../../../std/set.vow")),
    ("intset.vow", include_str!("../../../std/intset.vow")),
    ("ordmap.vow", include_str!("../../../std/ordmap.vow")),
    ("encoding.vow", include_str!("../../../std/encoding.vow")),
    ("url.vow", include_str!("../../../std/url.vow")),
    ("args.vow", include_str!("../../../std/args.vow")),
    ("regex.vow", include_str!("../../../std/regex.vow")),
    ("regextab.vow", include_str!("../../../std/regextab.vow")),
    ("ntt.vow", include_str!("../../../std/ntt.vow")),
    ("bigint.vow", include_str!("../../../std/bigint.vow")),
    ("decimal.vow", include_str!("../../../std/decimal.vow")),
    ("csv.vow", include_str!("../../../std/csv.vow")),
    ("log.vow", include_str!("../../../std/log.vow")),
    ("path.vow", include_str!("../../../std/path.vow")),
    ("winpath.vow", include_str!("../../../std/winpath.vow")),
    ("uuid.vow", include_str!("../../../std/uuid.vow")),
    ("semver.vow", include_str!("../../../std/semver.vow")),
    ("gzip.vow", include_str!("../../../std/gzip.vow")),
    ("calendar.vow", include_str!("../../../std/calendar.vow")),
    ("work.vow", include_str!("../../../std/work.vow")),
    ("fun.vow", include_str!("../../../std/fun.vow")),
    ("hash.vow", include_str!("../../../std/hash.vow")),
    ("shared.vow", include_str!("../../../std/shared.vow")),
    ("order.vow", include_str!("../../../std/order.vow")),
    ("md.vow", include_str!("../../../std/md.vow")),
    ("mdtables.vow", include_str!("../../../std/mdtables.vow")),
    ("toml.vow", include_str!("../../../std/toml.vow")),
    ("diff.vow", include_str!("../../../std/diff.vow")),
    ("fake.vow", include_str!("../../../std/fake.vow")),
    ("fake_http.vow", include_str!("../../../std/fake_http.vow")),
    ("gen.vow", include_str!("../../../std/gen.vow")),
    ("bench.vow", include_str!("../../../std/bench.vow")),
    ("model.vow", include_str!("../../../std/model.vow")),
    ("task.vow", include_str!("../../../std/task.vow")),
    ("websocket.vow", include_str!("../../../std/websocket.vow")),
    ("sse.vow", include_str!("../../../std/sse.vow")),
    ("mcp.vow", include_str!("../../../std/mcp.vow")),
    ("watch.vow", include_str!("../../../std/watch.vow")),
    ("content.vow", include_str!("../../../std/content.vow")),
    ("multipart.vow", include_str!("../../../std/multipart.vow")),
    ("cookie.vow", include_str!("../../../std/cookie.vow")),
    ("client.vow", include_str!("../../../std/client.vow")),
    ("hpack.vow", include_str!("../../../std/hpack.vow")),
    ("http2.vow", include_str!("../../../std/http2.vow")),
    ("blake3.vow", include_str!("../../../std/blake3.vow")),
    ("zone.vow", include_str!("../../../std/zone.vow")),
    ("zones.vow", include_str!("../../../std/zones.vow")),
    ("dates.vow", include_str!("../../../std/dates.vow")),
    ("cron.vow", include_str!("../../../std/cron.vow")),
    ("rrule.vow", include_str!("../../../std/rrule.vow")),
    ("grammar.vow", include_str!("../../../std/grammar.vow")),
    ("jsonrpc.vow", include_str!("../../../std/jsonrpc.vow")),
    ("unicode.vow", include_str!("../../../std/unicode.vow")),
    ("unitables.vow", include_str!("../../../std/unitables.vow")),
    ("yaml.vow", include_str!("../../../std/yaml.vow")),
    ("pack.vow", include_str!("../../../std/pack.vow")),
    ("msgpack.vow", include_str!("../../../std/msgpack.vow")),
    ("cbor.vow", include_str!("../../../std/cbor.vow")),
    ("protobuf.vow", include_str!("../../../std/protobuf.vow")),
    ("xml.vow", include_str!("../../../std/xml.vow")),
    ("jwt.vow", include_str!("../../../std/jwt.vow")),
    ("rational.vow", include_str!("../../../std/rational.vow")),
    ("matrix.vow", include_str!("../../../std/matrix.vow")),
    ("stats.vow", include_str!("../../../std/stats.vow")),
    ("fft.vow", include_str!("../../../std/fft.vow")),
    ("graph.vow", include_str!("../../../std/graph.vow")),
    ("arena.vow", include_str!("../../../std/arena.vow")),
    ("lru.vow", include_str!("../../../std/lru.vow")),
    ("trie.vow", include_str!("../../../std/trie.vow")),
    ("bloom.vow", include_str!("../../../std/bloom.vow")),
    ("fuzzy.vow", include_str!("../../../std/fuzzy.vow")),
    ("u8.vow", include_str!("../../../std/u8.vow")),
    ("u16.vow", include_str!("../../../std/u16.vow")),
    ("u32.vow", include_str!("../../../std/u32.vow")),
    ("u64.vow", include_str!("../../../std/u64.vow")),
    ("f32.vow", include_str!("../../../std/f32.vow")),
    ("ptr.vow", include_str!("../../../std/ptr.vow")),
    ("box.vow", include_str!("../../../std/box.vow")),
    ("arc.vow", include_str!("../../../std/arc.vow")),
    ("i8.vow", include_str!("../../../std/i8.vow")),
    ("i16.vow", include_str!("../../../std/i16.vow")),
    ("i32.vow", include_str!("../../../std/i32.vow")),
    ("i128.vow", include_str!("../../../std/i128.vow")),
    ("usize.vow", include_str!("../../../std/usize.vow")),
    ("checksum.vow", include_str!("../../../std/checksum.vow")),
    ("stream.vow", include_str!("../../../std/stream.vow")),
    ("inflate.vow", include_str!("../../../std/inflate.vow")),
    ("deflate.vow", include_str!("../../../std/deflate.vow")),
    ("lz.vow", include_str!("../../../std/lz.vow")),
    ("lz4.vow", include_str!("../../../std/lz4.vow")),
    ("snappy.vow", include_str!("../../../std/snappy.vow")),
    ("zstd.vow", include_str!("../../../std/zstd.vow")),
    ("zstd_pack.vow", include_str!("../../../std/zstd_pack.vow")),
    ("zstd_unpack.vow", include_str!("../../../std/zstd_unpack.vow")),
    ("xz.vow", include_str!("../../../std/xz.vow")),
    ("brotli.vow", include_str!("../../../std/brotli.vow")),
    ("brotli_words.vow", include_str!("../../../std/brotli_words.vow")),
    ("archive.vow", include_str!("../../../std/archive.vow")),
    ("tar.vow", include_str!("../../../std/tar.vow")),
    ("zip.vow", include_str!("../../../std/zip.vow")),
    ("image.vow", include_str!("../../../std/image.vow")),
    ("png.vow", include_str!("../../../std/png.vow")),
    ("jpeg.vow", include_str!("../../../std/jpeg.vow")),
    ("gif.vow", include_str!("../../../std/gif.vow")),
    ("sql.vow", include_str!("../../../std/sql.vow")),
    ("dir.vow", include_str!("../../../std/dir.vow")),
    ("disk.vow", include_str!("../../../std/disk.vow")),
    ("sqlite/page.vow", include_str!("../../../std/sqlite/page.vow")),
    ("sqlite/pager.vow", include_str!("../../../std/sqlite/pager.vow")),
    ("sqlite/tree.vow", include_str!("../../../std/sqlite/tree.vow")),
    ("sqlite/parse.vow", include_str!("../../../std/sqlite/parse.vow")),
    ("sqlite/json.vow", include_str!("../../../std/sqlite/json.vow")),
    ("sqlite/moment.vow", include_str!("../../../std/sqlite/moment.vow")),
    ("sqlite/value.vow", include_str!("../../../std/sqlite/value.vow")),
    ("sqlite/code.vow", include_str!("../../../std/sqlite/code.vow")),
    ("sqlite/bind.vow", include_str!("../../../std/sqlite/bind.vow")),
    ("sqlite/run.vow", include_str!("../../../std/sqlite/run.vow")),
    ("sqlite/schema.vow", include_str!("../../../std/sqlite/schema.vow")),
    ("sqlite/change.vow", include_str!("../../../std/sqlite/change.vow")),
    ("sqlite/edit.vow", include_str!("../../../std/sqlite/edit.vow")),
    ("sqlite/define.vow", include_str!("../../../std/sqlite/define.vow")),
    ("sqlite/sound.vow", include_str!("../../../std/sqlite/sound.vow")),
    ("sqlite.vow", include_str!("../../../std/sqlite.vow")),
    ("kv.vow", include_str!("../../../std/kv.vow")),
    ("peer.vow", include_str!("../../../std/peer.vow")),
    ("postgres.vow", include_str!("../../../std/postgres.vow")),
    ("redis.vow", include_str!("../../../std/redis.vow")),
    ("query.vow", include_str!("../../../std/query.vow")),
    ("postgres/password.vow", include_str!("../../../std/postgres/password.vow")),
    ("query/words.vow", include_str!("../../../std/query/words.vow")),
    ("query/typed.vow", include_str!("../../../std/query/typed.vow")),
    ("query/types.vow", include_str!("../../../std/query/types.vow")),
    ("query/schema.vow", include_str!("../../../std/query/schema.vow")),
    ("query/check.vow", include_str!("../../../std/query/check.vow")),
    ("query/says.vow", include_str!("../../../std/query/says.vow")),
    ("said.vow", include_str!("../../../std/said.vow")),
];
/// The name of the module `file`: `sha2` for `crypto/sha2.vow`. What it declares starts with it.
pub fn module_name(file: &str) -> &str {
    let last = file.rsplit('/').next().unwrap_or(file);
    last.strip_suffix(".vow").unwrap_or(last)
}
/// The first path segment reserved for the standard library.
pub const STD_PREFIX: &str = "std";

/// Whether the standard library declares a name under the first segment `name`, so that no
/// package can have it.
pub fn is_library_prefix(name: &str) -> bool {
    static PREFIXES: std::sync::OnceLock<HashSet<String>> = std::sync::OnceLock::new();
    let prefixes = PREFIXES.get_or_init(|| {
        let mut out: HashSet<String> =
            vow_core::builtins::BUILTINS.iter().map(|(n, _)| n.split('.').next().unwrap_or(n).to_string()).collect();
        let mut globals = Globals::with_builtins();
        for (i, (_, text)) in STD_FILES.iter().enumerate() {
            let options = ParseOptions { allow_builtin: true, visible: None };
            if let Ok(decls) = parse_file(&mut globals, i as u32, text, &options) {
                out.extend(decls.iter().flat_map(Decl::names).map(|n| n.split('.').next().unwrap_or("").to_string()));
            }
        }
        out
    });
    prefixes.contains(name)
}

/// The file number of the root file; the files it imports follow.
pub const FIRST_USER_FILE: u32 = STD_FILES.len() as u32;

/// The declaration checker behind `vow check`: [`vow_cache::CachedEnv`] with one second checker or another ([`new_checker_with`]).
pub trait DeclChecker {
    /// Checks one declaration; same contract as [`Env::check_decl`].
    fn check_decl(&mut self, decl: &Decl) -> Result<Decl, Vec<Diag>>;
    /// Same as [`Env::place`].
    fn place(&mut self, checked: &Decl, at: Span);
    /// The environment of everything checked so far.
    fn env(&self) -> &Env;
    /// How many declarations were taken from a cache instead of being checked.
    fn reused(&self) -> usize;
    /// How many declarations the independent second checker re-verified, or `None` when
    /// it is off.
    fn rechecked(&self) -> Option<usize>;
    /// What comes next, so that other threads can check it before its turn ([`vow_cache::CachedEnv::expect`]).
    fn expect(&mut self, _coming: Vec<vow_cache::Coming>) {}
    /// How many declarations the kernel accepted, and how many the second checker if there is one ([`vow_cache::CachedEnv::accepted`]).
    fn accepted(&self) -> (usize, Option<usize>);
    /// How many declarations a run after this one finds in the cache.
    fn kept(&self) -> usize {
        0
    }
    /// What was asked for and could not be read from a cache. Then nothing that was made of the environment counts.
    fn damaged(&self) -> Option<vow_cache::Damaged> {
        None
    }
    /// What the second checker takes without a proof, in the order of the program: axioms, and functions and types of the
    /// compiler, the host and C. Nothing without a second checker.
    fn assumptions(&self) -> Vec<String> {
        Vec::new()
    }
    /// The cache on disk that it uses, if any.
    fn cache(&self) -> Option<vow_cache::Cache> {
        None
    }
}

impl DeclChecker for vow_cache::CachedEnv {
    fn check_decl(&mut self, decl: &Decl) -> Result<Decl, Vec<Diag>> {
        vow_cache::CachedEnv::check_decl(self, decl)
    }

    fn place(&mut self, checked: &Decl, at: Span) {
        vow_cache::CachedEnv::place(self, checked, at);
    }

    fn env(&self) -> &Env {
        vow_cache::CachedEnv::env(self)
    }

    fn reused(&self) -> usize {
        vow_cache::CachedEnv::reused(self)
    }

    fn rechecked(&self) -> Option<usize> {
        self.rechecks().then(|| vow_cache::CachedEnv::rechecked(self))
    }

    fn expect(&mut self, coming: Vec<vow_cache::Coming>) {
        vow_cache::CachedEnv::expect(self, coming);
    }

    fn accepted(&self) -> (usize, Option<usize>) {
        vow_cache::CachedEnv::accepted(self)
    }

    fn kept(&self) -> usize {
        vow_cache::CachedEnv::kept(self)
    }

    fn damaged(&self) -> Option<vow_cache::Damaged> {
        vow_cache::CachedEnv::damaged(self)
    }

    fn assumptions(&self) -> Vec<String> {
        vow_cache::CachedEnv::assumptions(self)
    }

    fn cache(&self) -> Option<vow_cache::Cache> {
        vow_cache::CachedEnv::cache(self).cloned()
    }
}

/// The environment variable naming the cache directory.
pub const CACHE_DIR_VAR: &str = "VOW_CACHE_DIR";
/// The cache directory used when [`CACHE_DIR_VAR`] is unset, relative to the working
/// directory.
pub const DEFAULT_CACHE_DIR: &str = vow_cache::USUAL;

/// The checker to use. Every declaration the kernel accepts is re-verified by the
/// independent second checker (`vow-recheck`) unless `recheck` is false; a declaration
/// counts as verified only when both accept it, and each checks ownership on its own.
/// With `no_cache` nothing is read from or written to
/// disk. Otherwise successful checks are reused from the cache directory, which is
/// trusted (see `vow-cache`); entries are keyed by whether the second checker ran, and
/// by its version. A cache directory that cannot be opened is reported on standard error
/// and checking proceeds without it.
pub fn new_checker(no_cache: bool, recheck: bool) -> Box<dyn DeclChecker> {
    let second: Option<Box<dyn vow_cache::SecondChecker>> = if recheck { Some(Box::new(vow_recheck::Rechecker::new())) } else { None };
    new_checker_with(no_cache, second)
}

/// The directory for what `vow` remembers: checked declarations and results of tests.
pub fn cache_dir() -> std::path::PathBuf {
    let set = std::env::var_os(CACHE_DIR_VAR).filter(|v| !v.is_empty());
    set.map_or_else(|| DEFAULT_CACHE_DIR.into(), std::path::PathBuf::from)
}

/// The cache in [`cache_dir`], if it can be used. Nothing is said when it cannot: [`new_checker`] does that.
pub fn disk_cache() -> Option<vow_cache::Cache> {
    vow_cache::Cache::open(&cache_dir()).ok()
}

/// [`new_checker`] with any second checker: the seam that lets tests substitute one.
pub fn new_checker_with(no_cache: bool, second: Option<Box<dyn vow_cache::SecondChecker>>) -> Box<dyn DeclChecker> {
    let cache = if no_cache { None } else { usable(vow_cache::Cache::open(&cache_dir())) };
    let mut checker = vow_cache::CachedEnv::with_second_checker(cache, second);
    checker.work_with(processors::workers());
    Box::new(checker)
}

/// A part of the cache that was opened. If it cannot be used, that is said, once in each run, and everything goes on without it.
pub fn usable<T>(opened: std::io::Result<T>) -> Option<T> {
    static SAID: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
    opened
        .inspect_err(|e| {
            if !SAID.swap(true, std::sync::atomic::Ordering::Relaxed) {
                complain!("warning: the cache, or a part of it, cannot be used: {e}");
            }
        })
        .ok()
}

/// A source file by id.
#[derive(Clone, Debug)]
pub struct Source {
    pub path: String,
    pub text: String,
}

/// A list that is read from the cache only if somebody looks at it, and then is all there. If something of it is damaged,
/// [`DeclChecker::damaged`] says so afterwards.
pub type UserDecls = std::cell::LazyCell<Vec<Decl>, Box<dyn FnOnce() -> Vec<Decl>>>;

/// `all`, which needs no reading.
pub fn user_decls(all: Vec<Decl>) -> UserDecls {
    UserDecls::new(Box::new(move || all))
}

/// The outcome of parsing and checking one program.
pub struct Checked {
    pub checker: Box<dyn DeclChecker>,
    /// Every file by file number: the standard library's, then the user's.
    pub sources: Vec<Source>,
    pub diags: Vec<Diag>,
    /// Declarations given to the checker (standard library included).
    pub declarations: usize,
    /// The axioms the user's files declare, in declaration order: assumptions nothing
    /// checked. An axiom counts as the user's by the file it is in, whatever its name.
    pub axioms: Vec<String>,
    /// The laws of the standard library (axioms of `std/`) that the user's declarations
    /// depend on, transitively, in declaration order.
    pub laws: Vec<String>,
    /// The user's declarations as checked (elaborated when they checked), in check order.
    pub user_decls: UserDecls,
    /// The numbers of the files that have them.
    pub own_files: HashSet<u32>,
    /// What the dependencies make the program assume: their axioms (also in
    /// [`Checked::axioms`]) and `extern proc`s, by package, sorted by name.
    pub packages: Vec<PackageAssumptions>,
    /// What runs instead of what, by a `compile fn`. Empty when something is wrong with the program.
    pub replaced: Vec<vow_lower::Replacement>,
    /// What `derive` made in the user's files.
    pub derived: HashSet<vow_core::Name>,
    /// Where the code that is made of the program is kept, and looked for first.
    pub code: Option<code::Code>,
    pub made_by: effects::MadeBy,
    /// The functions of C that the files declare.
    pub foreign: Vec<foreign::Assumed>,
    /// The `link` lines of the packages that call C.
    pub libraries: BTreeMap<String, Vec<pkg::manifest::LibraryFile>>,
    /// What the user's files say, read a second time. Empty when the second checker is off.
    pub said: statements::Said,
}

/// The unchecked statements and host functions one dependency brings.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PackageAssumptions {
    pub name: String,
    pub axioms: Vec<String>,
    pub externs: Vec<String>,
}

/// The place `at` in the text of the file at `path`, for [`Checked::place`].
pub(crate) fn place_in(path: &str, text: &str, at: Span) -> String {
    let pos = render::position(text, at.start as usize);
    let name = match path.strip_prefix("<std>/") {
        Some(module) => format!("std/{module}"),
        None => path.rsplit(['/', '\\']).next().unwrap_or_default().to_string(),
    };
    format!("{name}:{}:{}", pos.line, pos.col)
}

/// `main.vow:12:9`, for a program to say where it ended itself. Without the way to the file, so that the
/// executable does not depend on where it was built.
impl vow_lower::Places for Checked {
    fn place(&self, at: Span) -> String {
        let Some(source) = self.sources.get(at.file as usize) else { return String::from("vow") };
        place_in(&source.path, &source.text, at)
    }
}

impl Checked {
    /// The program, for [`vow_lower`].
    pub fn given(&self) -> vow_lower::Given<'_> {
        vow_lower::Given { env: self.checker.env(), own: Some(&self.own_files), packages: None, at: Some(self), c_long: 8 }
    }

    /// The same for code for `target`.
    pub fn given_for(&self, target: Target) -> vow_lower::Given<'_> {
        vow_lower::Given { c_long: if target.is_windows() { 4 } else { 8 }, ..self.given() }
    }

    pub fn ok(&self) -> bool {
        self.diags.is_empty()
    }

    /// Whether the user's files declare an axiom. Nothing proves such a statement: a false
    /// one can "prove" an index in bounds that is not.
    pub fn declares_axioms(&self) -> bool {
        !self.axioms.is_empty()
    }
}

/// Parses the standard library, then the program whose root file is `path` with
/// contents `text` and every file it imports (read from disk), then checks every
/// declaration in order.
pub fn check_program(checker: Box<dyn DeclChecker>, path: &str, text: &str) -> Checked {
    match load::load(path, Some(text.to_string()), FIRST_USER_FILE) {
        Ok(loaded) => check_loaded(checker, &loaded),
        // Unreachable: the root's text is given.
        Err(e) => {
            let mut c = check_loaded(
                checker,
                &load::Loaded {
                    first_file: FIRST_USER_FILE,
                    files: Vec::new(),
                    order: Vec::new(),
                    diags: Vec::new(),
                    limits: Vec::new(),
                    ffi: BTreeMap::new(),
                },
            );
            c.diags.push(Diag::new(vow_lower::codes::E_INTERNAL, Span::NONE, format!("cannot load {path}: {e}")));
            c
        }
    }
}

/// The declarations of a program, not checked yet.
pub struct Parsed {
    /// Every file, by file number: the standard library, then the loaded ones.
    pub sources: Vec<Source>,
    pub diags: Vec<Diag>,
    /// In order, each with whether it is the user's.
    pub decls: Vec<(bool, Decl)>,
    /// The files that hold declarations, each with whether it is the user's. The `vow.pkg` of a package is another one of `sources`.
    pub files: Vec<(u32, bool)>,
    around: HashMap<u32, statements::Around>,
    /// What each `derive` stands for, in the files' order.
    pub derived: Vec<Derived>,
    /// The functions that the instances of interfaces stand for, each with what is said of an error in
    /// one that the program does not write.
    pub members: HashMap<String, Option<String>>,
    packages: BTreeMap<String, PackageAssumptions>,
    foreign: Vec<foreign::Assumed>,
    libraries: BTreeMap<String, Vec<pkg::manifest::LibraryFile>>,
    /// See [`load::Loaded::is_window`].
    window: bool,
    /// See [`load::Loaded::packages`].
    package_of: vow_lower::Packages,
}

/// Parses the standard library and the loaded files. Nothing is parsed when loading reported
/// an error.
pub fn parse_loaded(loaded: &load::Loaded) -> Parsed {
    parse_for(loaded, false, disk_cache())
}

/// The same, where `tests` says whether the tests with parameters in the first file get what
/// runs them. What a `derive` of the program made is kept in `cache`.
fn parse_for(loaded: &load::Loaded, tests: bool, cache: Option<vow_cache::Cache>) -> Parsed {
    let mut sources: Vec<Source> = STD_FILES.iter().map(|(path, text)| Source { path: path.to_string(), text: text.to_string() }).collect();
    sources.extend(loaded.files.iter().map(|f| Source { path: f.path.clone(), text: f.text.clone() }));
    let mut derived = Vec::new();
    let mut globals = Globals::with_builtins();
    let mut diags = loaded.diags.clone();
    let mut decls: Vec<(bool, Decl)> = Vec::new();
    let mut packages: BTreeMap<String, PackageAssumptions> = BTreeMap::new();
    let mut foreign = Vec::new();
    let mut around = HashMap::new();
    if diags.is_empty() {
        for (i, (path, text)) in STD_FILES.iter().enumerate() {
            let options = ParseOptions { allow_builtin: true, visible: None };
            let overflow = library_overflow(path);
            globals.set_overflow(i as u32, overflow);
            around.insert(i as u32, statements::Around { overflow, imports: (0..i as u32).collect() });
            match parse_file_expanding(&mut globals, i as u32, text, &options) {
                Ok((ds, texts)) => {
                    derived.extend(texts);
                    decls.extend(ds.into_iter().map(|d| (false, d)));
                }
                Err(ds) => diags.extend(ds),
            }
        }
        // Every name under `std.` belongs to the standard library.
        globals.reserve_prefix(STD_PREFIX);
        globals.reserve_names(library_names::LIBRARY_NAMES);
        for (n, f) in (loaded.first_file..).zip(&loaded.files).filter(|(_, f)| !f.library) {
            if let Some(module) = library_names::edited(&f.canon, &f.text) {
                globals.is_at(n, module);
            }
        }
        globals.run_derives_with(derives::Runner::of(loaded, || cache));
        if tests {
            globals.run_tests_of(loaded.first_file);
        }
        for &file in &loaded.order {
            let Some(f) = loaded.file(file) else { continue };
            let visible: HashSet<u32> = (0..STD_FILES.len() as u32).chain(loaded.transitive_imports(file)).collect();
            let options = ParseOptions { allow_builtin: f.library, visible: Some(&visible) };
            globals.set_overflow(file, f.overflow());
            around.insert(file, statements::Around { overflow: f.overflow(), imports: visible.iter().copied().collect() });
            match parse_file_expanding(&mut globals, file, &f.text, &options) {
                Ok((ds, texts)) => {
                    derived.extend(texts);
                    if let Some(p) = &f.package {
                        if file != loaded.first_file {
                            diags.extend(
                                ds.iter()
                                    .flat_map(Decl::named)
                                    .filter(|(name, _)| !globals.is_member(name))
                                    .filter_map(|(name, span)| outside_package(p, name, span)),
                            );
                        }
                        if p.dependency {
                            record_assumptions(&mut packages, &p.name, ds.iter().filter_map(assumption));
                        }
                    }
                    let calls = foreign::assumed(f, &ds);
                    diags.extend(calls.first().and_then(|c| foreign::undeclared(f, c, &loaded.ffi)));
                    foreign.extend(calls);
                    decls.extend(ds.into_iter().map(|d| (!f.library, d)))
                }
                Err(ds) => diags.extend(ds.into_iter().map(|d| explain(d, &|n| globals.file_of(n), loaded))),
            }
        }
    }
    let (libraries, window) = (loaded.ffi.clone(), loaded.is_window());
    let own = loaded.order.iter().map(|n| (*n, loaded.file(*n).is_some_and(|f| !f.library)));
    let files = (0..FIRST_USER_FILE).map(|n| (n, false)).chain(own).collect();
    Parsed {
        sources,
        diags,
        decls,
        files,
        around,
        derived,
        members: globals.members(),
        packages,
        foreign,
        libraries,
        window,
        package_of: loaded.packages(),
    }
}

/// The rules about the whole of a program whose declarations are right, for each way of checking one. `own`: the files of the user.
/// `packages`: [`load::Loaded::packages`]. `window`: it was loaded with its window ([`load::load_window`]); a program may have a proc with the name of that start itself.
pub(crate) fn check_whole(env: &vow_kernel::Env, own: &HashSet<u32>, packages: &vow_lower::Packages, window: bool) -> Vec<Diag> {
    let given = vow_lower::Given { env, own: Some(own), packages: Some(packages), at: None, c_long: 8 };
    vow_lower::check_whole(given, window.then_some(load::WINDOW_START))
}

/// Parses the standard library and the loaded files, then checks every declaration in
/// order. Nothing is checked when loading or parsing reported an error. When every
/// declaration checks, the type of `main` (if there is one) and the signatures of `extern`s
/// and `export`s are checked too (`E3002`, `E3014`, `E3015`), and what the packages of the program
/// reach is compared with what their `vow.pkg`s allow (`E5050`).
pub fn check_loaded(checker: Box<dyn DeclChecker>, loaded: &load::Loaded) -> Checked {
    let parsed = parse_for(loaded, false, checker.cache());
    let mut checked = check_parsed(checker, parsed);
    if checked.ok() {
        checked.diags = effects::check_limits(&effects::Effects::new(&checked, loaded));
        // Of a program with errors nothing runs instead of anything.
        if !checked.ok() {
            checked.replaced.clear();
        }
    }
    checked
}

/// [`check_loaded`] for `vow test` and `vow effects`: without a look at what is allowed, and with the
/// declarations that make values for the tests of the first file that have parameters
/// ([`Globals::run_tests_of`]).
pub fn check_tests(checker: Box<dyn DeclChecker>, loaded: &load::Loaded) -> Checked {
    let parsed = parse_for(loaded, true, checker.cache());
    check_parsed(checker, parsed)
}

/// Moves what is said about a part of a string into its literal.
fn point_inside(diags: &mut [Diag], sources: &[Source]) {
    let texts: Vec<_> = sources.iter().map(|s| inside::Source { path: &s.path, text: &s.text }).collect();
    diags.iter_mut().for_each(|d| inside::point(d, &texts));
}

fn check_parsed(mut checker: Box<dyn DeclChecker>, parsed: Parsed) -> Checked {
    let Parsed { sources, diags, decls, files, around, derived, members, packages, foreign, libraries, window, package_of } = parsed;
    let made_by = effects::made_by(&derived);
    let mut checking = Checking { diags, members, ..Checking::default() };
    if checking.diags.is_empty() {
        checking.derived(derived);
        checker.expect(decls.iter().map(|(_, d)| coming(d, checking.from.get(&d.span()), 0)).collect());
        for (user, decl) in &decls {
            checking.check(&mut *checker, *user, decl);
        }
        checking.diags.extend(not_all_checked(&*checker, decls.len()).filter(|_| checking.diags.is_empty()));
    }
    let Checking { mut diags, declarations, user_decls: own, made, from: derived, .. } = checking;
    // What was checked is compared with what the files say, also for what the cache knew: its key is
    // of the parsed declaration.
    let mut said = statements::Said::default();
    if diags.is_empty() && checker.rechecked().is_some() {
        let env = checker.env();
        match statements::compare_all((&sources, &around), derived.values().flat_map(Derived::all), &files, &decls, &|n| env.decl(n)) {
            Ok(all) => said = all,
            Err(wrong) => diags = wrong,
        }
    }
    point_inside(&mut diags, &sources);
    // The rules for `main` (LANGUAGE.md 9.1), if the file has one, and those of the host
    // interface (9.4) for every `extern` and `export`, reachable or not, so that a program
    // that checks is not refused for them by `build`. And those of `std/order.vow`.
    let own_files: HashSet<u32> = decls.iter().filter(|(user, _)| *user).map(|(_, d)| d.span().file).collect();
    if diags.is_empty() {
        diags.extend(check_whole(checker.env(), &own_files, &package_of, window));
    }
    let replaced = if diags.is_empty() { vow_lower::replacements(checker.env(), &package_of) } else { Vec::new() };
    let (axioms, laws) = axioms_used(checker.env(), &own);
    let packages = packages.into_values().collect();
    Checked {
        checker,
        sources,
        diags,
        declarations,
        axioms,
        laws,
        user_decls: user_decls(own),
        own_files,
        packages,
        replaced,
        derived: made,
        made_by,
        foreign,
        libraries,
        code: None,
        said,
    }
}

/// The error for a program of `declarations` that has no other one, unless each of them was accepted by both checkers. Whatever thread
/// checked a declaration, and whether it did: this is where the program would be taken as right.
pub(crate) fn not_all_checked(checker: &dyn DeclChecker, declarations: usize) -> Option<Diag> {
    let (kernel, second) = checker.accepted();
    if kernel == declarations && second.is_none_or(|n| n == declarations) {
        return None;
    }
    let second = second.map_or(String::new(), |n| format!(" and the second checker {n}"));
    let msg = format!("the program has {declarations} declarations, and the kernel accepted {kernel}{second}: it is not verified");
    Some(Diag::new(vow_kernel::codes::E_INTERNAL, Span::NONE, msg).note("please report this as a compiler bug, with this program"))
}

/// What [`Checking::check`] will give to the checker for `decl`, if `derive` made it `from` that, before which come `units`
/// ([`vow_cache::Coming`]).
pub(crate) fn coming(decl: &Decl, from: Option<&Derived>, units: usize) -> vow_cache::Coming {
    let (decl, at) = vow_syntax::as_checked(decl, from);
    vow_cache::Coming { decl: decl.clone(), at, units }
}

/// The declarations of a program that were checked so far, one after the other.
#[derive(Default)]
struct Checking {
    diags: Vec<Diag>,
    declarations: usize,
    /// The user's, as checked.
    user_decls: Vec<Decl>,
    /// What `derive` made, by its position, and the names of it in the user's files.
    from: HashMap<Span, Derived>,
    made: HashSet<vow_core::Name>,
    /// The types that did not check.
    refused: HashSet<String>,
    /// The functions that instances stand for, and what is said of an error in one ([`Globals::members`]).
    members: HashMap<String, Option<String>>,
}

impl Checking {
    fn derived(&mut self, derived: Vec<Derived>) {
        self.from.extend(derived.into_iter().map(|d| (d.span, d)));
    }

    /// Checks `decl`, the next one of the program. The elaborated declaration, if it checked.
    fn check(&mut self, checker: &mut dyn DeclChecker, user: bool, decl: &Decl) -> Option<Decl> {
        self.declarations += 1;
        // What was derived for a type that is refused would only repeat its error.
        let from = self.from.get(&decl.span());
        if from.is_some_and(|d| self.refused.contains(&d.data)) {
            return None;
        }
        // The only call to the checker.
        let checked = vow_syntax::check_made(decl, from, checker, |c, d| c.check_decl(d), |c, d, at| c.place(d, at));
        let elaborated = match checked {
            Ok(d) => Some(d),
            Err(ds) => {
                if let Decl::Data(d) = decl {
                    self.refused.insert(d.name.to_string());
                }
                let note = self.members.get(&**decl.name()).and_then(Option::as_deref);
                let mut ds = vow_lower::explain_levels(checker.env(), decl, ds);
                // What a field lacks for `by derive` is said once, and not for each function and law again.
                let known = |d: &Diag| self.diags.iter().any(|o| (o.code, o.span, &o.message) == (d.code, d.span, &d.message));
                ds.retain(|d| note.is_none() || !known(d));
                self.diags.extend(ds.into_iter().map(|d| note.iter().fold(d, |d, n| d.note(*n))));
                None
            }
        };
        if user {
            let known = elaborated.clone().unwrap_or_else(|| decl.clone());
            if from.is_some() {
                self.made.extend(known.names().cloned());
            }
            self.user_decls.push(known);
        }
        elaborated
    }
}

/// `E4027` if `name`, declared at `span` in an imported file of package `p`, is outside the
/// package's: `p` or `p.*`, so that packages can never clash. The program's own package
/// may also declare `main` and tests.
fn outside_package(p: &load::FilePackage, name: &str, span: Span) -> Option<Diag> {
    let first = name.split('.').next().unwrap_or(name);
    if first == p.name || (!p.dependency && (first == "test" || name.starts_with(vow_syntax::BENCH) || name == "main")) {
        return None;
    }
    let d = Diag::new(
        codes::E_PACKAGE_DECL_NAME,
        span,
        format!("`{name}` is declared in package `{0}`: every name it declares must be `{0}` or start with `{0}.`", p.name),
    );
    Some(if p.dependency && (first == "test" || name.starts_with(vow_syntax::BENCH)) {
        d.note("put tests and measurements in a file of their own that other packages do not import")
    } else {
        d
    })
}

/// Adds what a file of the package `name` makes the program assume: whether it is an axiom, and its name.
fn record_assumptions<'a>(
    packages: &mut BTreeMap<String, PackageAssumptions>,
    name: &str,
    all: impl Iterator<Item = (bool, &'a vow_core::Name)>,
) {
    for (is_axiom, assumed) in all {
        let p = packages.entry(name.to_string()).or_insert_with(|| PackageAssumptions {
            name: name.to_string(),
            axioms: Vec::new(),
            externs: Vec::new(),
        });
        let list = if is_axiom { &mut p.axioms } else { &mut p.externs };
        list.push(assumed.to_string());
    }
}

/// `d` for [`record_assumptions`], if it is assumed.
fn assumption(d: &Decl) -> Option<(bool, &vow_core::Name)> {
    match vow_cache::Is::of(d) {
        vow_cache::Is::Axiom => Some((true, d.name())),
        vow_cache::Is::Extern => Some((false, d.name())),
        _ => None,
    }
}

/// The first name between backquotes in `message`.
fn quoted_name(message: &str) -> Option<&str> {
    let rest = &message[message.find('`')? + 1..];
    Some(&rest[..rest.find('`')?])
}

/// `name` and the file of the library's module that declares it, if there is one that a program can import. A constructor and what
/// `derive` writes count as declared; `type.anything` does not.
fn module_of(name: &str) -> Option<(&str, &'static str)> {
    let file = library_names::module_of(name)?;
    STD_MODULES.iter().any(|(f, _)| *f == file).then_some((name, file))
}

/// Adds to a front-end diagnostic about a global of another file the file it is
/// declared in: for a name that is not visible, the import that would make it visible;
/// for a duplicate declaration, where the first one is. `file_of` gives the file that declares a
/// name.
fn explain(d: Diag, file_of: &dyn Fn(&str) -> Option<u32>, loaded: &load::Loaded) -> Diag {
    use vow_syntax::codes::{DERIVE_WORD, DUPLICATE_DECL, NOT_VISIBLE, UNKNOWN_NAME};
    if d.code == DERIVE_WORD {
        let module = quoted_name(&d.message).map(vow_syntax::derive_function);
        return match module.as_deref().and_then(module_of) {
            Some((name, file)) => {
                let note = format!("`{name}` is in the standard library; add `import \"std/{file}\";` to use it");
                Diag { notes: vec![note], ..d }
            }
            None => d,
        };
    }
    if d.code == UNKNOWN_NAME {
        return match quoted_name(&d.message).and_then(module_of) {
            Some((name, file)) => {
                let note = format!("`{name}` is in the standard library; add `import \"std/{file}\";` to use it");
                Diag { notes: vec![note], ..d }
            }
            None => d,
        };
    }
    if d.code != NOT_VISIBLE && d.code != DUPLICATE_DECL {
        return d;
    }
    let Some(name) = quoted_name(&d.message).map(str::to_string) else { return d };
    let name = name.as_str();
    let Some(decl_file) = file_of(name) else { return d };
    let declared = match loaded.file(decl_file) {
        Some(f) => f,
        None => return d,
    };
    if d.code == DUPLICATE_DECL {
        // One of the library says where it is.
        if decl_file == d.span.file || !d.notes.is_empty() {
            return d;
        }
        return d.note(format!("`{name}` is first declared in {}", declared.path));
    }
    if declared.library {
        return d.note(format!("`{name}` is in the standard library; add `import \"{}\";` to use it", load::library_import(declared)));
    }
    let Some(here) = loaded.file(d.span.file) else { return d };
    if let Some(p) = declared.package.as_ref().filter(|p| p.dependency && here.package.as_ref().map(|h| &h.name) != Some(&p.name)) {
        let rel = load::relative_path(&p.dir, &declared.canon);
        return d.note(format!("`{name}` is in package `{}`; add `import \"pkg:{}/{rel}\";` to use it here", p.name, p.name));
    }
    let dir = here.canon.parent().unwrap_or(std::path::Path::new("/"));
    let rel = load::relative_path(dir, &declared.canon);
    d.note(format!("`{name}` is declared in {}; add `import \"{rel}\";` to use it here", declared.path))
}

/// The axioms among the user's declarations `roots`, and those reachable from `roots`
/// through the globals each declaration mentions, which are the library's.
pub fn axioms_used(env: &Env, roots: &[Decl]) -> (Vec<String>, Vec<String>) {
    let own: HashSet<&str> = roots.iter().filter(|d| matches!(d, Decl::Axiom(_))).map(|d| &**d.name()).collect();
    let mut seen: HashSet<String> = HashSet::new();
    let mut work: Vec<Decl> = Vec::new();
    for d in roots {
        seen.extend(d.names().map(|n| n.to_string()));
        work.push(d.clone());
    }
    while let Some(d) = work.pop() {
        for dep in vow_kernel::deps(&d) {
            let Some(dd) = env.decl(&dep) else { continue };
            let name = dd.name().to_string();
            if seen.insert(name) {
                work.push(dd.clone());
            }
        }
    }
    env.axioms().iter().map(|a| a.to_string()).filter(|a| seen.contains(a)).partition(|a| own.contains(a.as_str()))
}

/// Build targets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Target {
    Wasm,
    /// WebAssembly for a host of WASI preview 1.
    Wasi,
    /// A component that a host of WASI 0.2 runs.
    Wasi2,
    /// A component of WebAssembly with the exports.
    Component,
    LinuxX86_64,
    LinuxArm64,
    MacosArm64,
    MacosX86_64,
    WindowsX86_64,
    WindowsArm64,
    FreebsdX86_64,
}

impl Target {
    /// Every target with the name that `--target` takes.
    pub const ALL: [(&str, Target); 11] = [
        ("wasm", Target::Wasm),
        ("wasi", Target::Wasi),
        ("wasi2", Target::Wasi2),
        ("component", Target::Component),
        ("linux-x86_64", Target::LinuxX86_64),
        ("linux-arm64", Target::LinuxArm64),
        ("macos-arm64", Target::MacosArm64),
        ("macos-x86_64", Target::MacosX86_64),
        ("windows-x86_64", Target::WindowsX86_64),
        ("windows-arm64", Target::WindowsArm64),
        ("freebsd-x86_64", Target::FreebsdX86_64),
    ];

    pub fn name(self) -> &'static str {
        Target::ALL.iter().find(|(_, t)| *t == self).map_or("", |(n, _)| n)
    }

    /// The native target of the machine and system this runs on, which `vow run` and `vow test`
    /// build for. `None`: there is none.
    pub fn host() -> Option<Target> {
        let host = vow_backend::Target::host()?;
        Target::ALL.iter().map(|(_, t)| *t).find(|t| t.backend() == host)
    }

    pub fn is_windows(self) -> bool {
        matches!(self, Target::WindowsX86_64 | Target::WindowsArm64)
    }

    /// Whether what is built is a WebAssembly module.
    pub fn is_wasm(self) -> bool {
        self.backend() == vow_backend::Target::Wasm
    }

    pub(crate) fn backend(self) -> vow_backend::Target {
        match self {
            Target::Wasm | Target::Wasi | Target::Wasi2 | Target::Component => vow_backend::Target::Wasm,
            Target::LinuxX86_64 => vow_backend::Target::X86_64Linux,
            Target::LinuxArm64 => vow_backend::Target::Arm64Linux,
            Target::MacosArm64 => vow_backend::Target::Arm64Macos,
            Target::MacosX86_64 => vow_backend::Target::X86_64Macos,
            Target::WindowsX86_64 => vow_backend::Target::X86_64Windows,
            Target::WindowsArm64 => vow_backend::Target::Arm64Windows,
            Target::FreebsdX86_64 => vow_backend::Target::X86_64FreeBsd,
        }
    }
}

/// What `vow run` and `vow test` say where they cannot build a program.
pub const NO_HOST: &str =
    "there is no native target for this machine and system (vow has linux-x86_64, linux-arm64, macos-arm64, macos-x86_64, windows-x86_64, windows-arm64 and freebsd-x86_64)";

/// Lowers and emits a checked program. Errors are `E3xxx` diagnostics; a program that
/// did not check (or that either checker rejected) is never emitted: its diagnostics are
/// returned.
///
/// A program that declares axioms of its own is compiled with the bounds checks that the
/// proofs otherwise make unnecessary (`Options::bounds_checks`), whatever `options` says:
/// an access outside the program's memory then stops it. (The checks know nothing about
/// single blocks: a false axiom can still let a program overwrite its own data.)
///
/// [`component::build`] and [`component::build_program`] make components.
pub fn build(checked: &Checked, target: Target, options: &vow_backend::Options) -> Result<Vec<u8>, Vec<Diag>> {
    if !checked.ok() {
        return Err(checked.diags.clone());
    }
    if target == Target::Wasm {
        return build_wasm(checked, options);
    }
    if matches!(target, Target::Component | Target::Wasi2) {
        let msg = "internal error: a component is built by `component::build` or `component::build_program`, which say what it needs, too";
        return Err(vec![Diag::new(vow_lower::codes::E_INTERNAL, Span::NONE, msg)]);
    }
    if target == Target::Wasi {
        let program = vow_lower::lower_wasi(checked.given())?;
        return emit_module(checked, &program, target, options);
    }
    let (program, nesting) = vow_lower::lower_counted(checked.given_for(target))?;
    native_code(checked, program, &nesting, target, options)
}

/// The module that opens windows on `target`.
pub fn window_host(target: Target) -> Option<&'static str> {
    match target {
        Target::MacosArm64 | Target::MacosX86_64 => Some("ui/mac.vow"),
        Target::LinuxX86_64 | Target::LinuxArm64 => Some("ui/linux.vow"),
        _ => None,
    }
}

/// Builds the program that shows a page in a window, from what [`load::load_window`] gave.
pub fn build_window(checked: &Checked, target: Target, options: &vow_backend::Options) -> Result<Vec<u8>, Vec<Diag>> {
    build_test(checked, target, load::WINDOW_START, (0, 1), options)
}

/// [`build`] for [`Target::Wasm`], which uses nothing of the other targets.
pub fn build_wasm(checked: &Checked, options: &vow_backend::Options) -> Result<Vec<u8>, Vec<Diag>> {
    if !checked.ok() {
        return Err(checked.diags.clone());
    }
    let env = checked.checker.env();
    let program = vow_lower::lower_wasm(checked.given(), options.threads)?;
    let mut bytes = emit_module(checked, &program, Target::Wasm, options)?;
    web::describe_exports(&mut bytes, &vow_lower::interface(env));
    Ok(bytes)
}

/// Builds the executable that runs the test `name` of a checked program (`vow test`) on
/// `target`, a native one: it exits with `pass` when the test returns `true` and `fail` when it
/// returns `false`.
pub fn build_test(
    checked: &Checked,
    target: Target,
    name: &str,
    (pass, fail): (u8, u8),
    options: &vow_backend::Options,
) -> Result<Vec<u8>, Vec<Diag>> {
    build_tests(checked, target, &[name], (pass, fail), options)
}

/// [`build_test`] for several tests in one executable: a process of it runs the one whose place in `names` is the size
/// of its file `vow_lower::WHICH`.
pub fn build_tests(
    checked: &Checked,
    target: Target,
    names: &[&str],
    (pass, fail): (u8, u8),
    options: &vow_backend::Options,
) -> Result<Vec<u8>, Vec<Diag>> {
    if !checked.ok() {
        return Err(checked.diags.clone());
    }
    let (program, nesting) = vow_lower::lower_tests_counted(checked.given_for(target), names, i64::from(pass), i64::from(fail))?;
    native_code(checked, program, &nesting, target, options)
}

/// The code of `program`, which was made before or which `make` makes and says whether it may be kept. Everything that it depends on is in `program` and `options`.
fn kept(
    checked: &Checked,
    program: &vow_ir::Program,
    target: Target,
    options: &vow_backend::Options,
    make: impl FnOnce() -> Result<(Vec<u8>, bool), vow_backend::BackendError>,
) -> Result<Vec<u8>, vow_backend::BackendError> {
    match &checked.code {
        Some(code) => code.get_or(program, target, options, make),
        None => make().map(|(code, _)| code),
    }
}

/// [`emit_native`] for who asks for the code alone.
fn native_code(
    checked: &Checked,
    program: vow_ir::Program,
    nesting: &vow_lower::Nesting,
    target: Target,
    options: &vow_backend::Options,
) -> Result<Vec<u8>, Vec<Diag>> {
    native_by(checked, program, nesting, target, options, |program, options| {
        // `options` have the depths of `nesting`, which decide how large the stacks are.
        kept(checked, program, target, options, || {
            let (code, used) = vow_backend::emit_native_and_stack(program, options, target.backend())?;
            // That functions were not compared is said each time, and who takes the code from the cache would not know it.
            Ok((code, used.not_compared == 0))
        })
    })
}

/// Emits the lowered program of a checked one for `target`, a native one, and says how much stack it needs. Its calls go as deep as
/// `nesting` says.
fn emit_native(
    checked: &Checked,
    program: vow_ir::Program,
    nesting: &vow_lower::Nesting,
    target: Target,
    options: &vow_backend::Options,
) -> Result<(Vec<u8>, vow_backend::StackUse), Vec<Diag>> {
    native_by(checked, program, nesting, target, options, |program, options| {
        vow_backend::emit_native_and_stack(program, options, target.backend())
    })
}

/// What `with` emits for a native target. No other way leads there, so every program has the stacks that `nesting` asks for.
fn native_by<T>(
    checked: &Checked,
    mut program: vow_ir::Program,
    nesting: &vow_lower::Nesting,
    target: Target,
    options: &vow_backend::Options,
    with: impl FnOnce(&vow_ir::Program, &vow_backend::Options) -> Result<T, vow_backend::BackendError>,
) -> Result<T, Vec<Diag>> {
    if let Some(import) = program.imports.iter().find(|i| i.c.is_none()) {
        return Err(vec![extern_without_host(checked, target, &import.module, &import.name)]);
    }
    if let Some(import) = program.imports.iter().find(|i| i.c.is_some() && target == Target::FreebsdX86_64) {
        return Err(vec![foreign::not_on_freebsd(checked, &import.module, &import.name)]);
    }
    foreign::find_libraries(checked, &mut program, target)?;
    let options = vow_backend::Options { nested: nesting.nested.clone(), ..options.clone() };
    emit(checked, &options, |options| with(&program, options))
}

/// Emits the lowered program of a checked one as a WebAssembly module for `target`.
fn emit_module(checked: &Checked, program: &vow_ir::Program, target: Target, options: &vow_backend::Options) -> Result<Vec<u8>, Vec<Diag>> {
    if let Some(import) = program.imports.iter().find(|i| i.c.is_some()) {
        return Err(vec![foreign::no_c(checked, target, &import.module, &import.name)]);
    }
    emit(checked, options, |options| kept(checked, program, target, options, || Ok((vow_backend::emit_wasm(program, options)?, true))))
}

/// What `with` emits for a checked program.
fn emit<T>(
    checked: &Checked,
    options: &vow_backend::Options,
    with: impl FnOnce(&vow_backend::Options) -> Result<T, vow_backend::BackendError>,
) -> Result<T, Vec<Diag>> {
    let bounds_checks = options.bounds_checks || checked.declares_axioms();
    let options = vow_backend::Options { bounds_checks, workers: processors::workers(), ..options.clone() };
    if checked.checker.damaged().is_some() {
        // The caller starts anew, and this is of a program that is not whole.
        return Err(Vec::new());
    }
    with(&options).map_err(|e| {
        vec![match e.kind {
            vow_backend::ErrorKind::Unsupported => {
                Diag::new(codes::E_UNSUPPORTED_ON_TARGET, Span::NONE, format!("not supported on this target: {}", e.message))
            }
            vow_backend::ErrorKind::Miscompiled => {
                Diag::new(codes::E_MISCOMPILED, Span::NONE, "a mistake of the compiler: the machine code is not that of the program")
                    .note(e.message)
                    .note("the program is not at fault, and nothing was written")
            }
            _ => Diag::new(vow_lower::codes::E_INTERNAL, Span::NONE, "internal error: code generation failed").note(e.message),
        }]
    })
}

/// An executable with its functions, and where each of them is declared, as far as it is a declaration or a part of one.
pub struct WithSymbols {
    pub bytes: Vec<u8>,
    pub symbols: Vec<Symbol>,
    pub places: Vec<Option<Place>>,
}

impl WithSymbols {
    /// The executable with tables that `perf`, `gdb` and others read.
    pub fn file(&self) -> Vec<u8> {
        vow_backend::symbols::with_sections(&self.bytes, &self.symbols, &self.places)
    }
}

/// [`build`], for Linux, with the functions. With `apart`, optimised code keeps the larger ones that the user wrote apart from their callers
/// ([`vow_backend::symbols::emit`]); without, it is the same as that of [`build`].
pub fn build_with_symbols(
    checked: &Checked,
    target: Target,
    options: &vow_backend::Options,
    apart: bool,
) -> Result<WithSymbols, Vec<Diag>> {
    if !checked.ok() {
        return Err(checked.diags.clone());
    }
    let (program, nesting) = vow_lower::lower_counted(checked.given_for(target))?;
    let mut lines: HashMap<&str, Place> = HashMap::new();
    for (name, span) in checked.user_decls.iter().flat_map(Decl::named) {
        if let Some(source) = checked.sources.get(span.file as usize) {
            let line = render::position(&source.text, span.start as usize).line as u32;
            lines.entry(name).or_insert(Place { file: source.path.clone(), line });
        }
    }
    let own = if apart { lines.keys().map(|n| n.to_string()).collect() } else { HashSet::new() };
    let (bytes, symbols) = native_by(checked, program, &nesting, target, options, |program, options| {
        vow_backend::symbols::emit(program, options, target.backend(), &own)
    })?;
    let place = |s: &Symbol| vow_backend::symbols::declaration(&s.name, |n| lines.contains_key(n)).map(|n| lines[n].clone());
    let places = symbols.iter().map(place).collect();
    Ok(WithSymbols { bytes, symbols, places })
}

/// `E3900` at the `extern proc` that is linked to `module` `name`.
fn extern_without_host(checked: &Checked, target: Target, module: &str, name: &str) -> Diag {
    let decl = checked
        .user_decls
        .iter()
        .find(|d| matches!(d, Decl::Extern(e) if matches!(&e.link, Link::Import { module: m, name: n } if **m == *module && **n == *name)));
    let span = decl.map_or(Span::NONE, |d| d.span());
    let what = decl.map_or_else(|| format!("\"{module}\" \"{name}\""), |d| format!("`{}`", d.name()));
    Diag::new(
        codes::E_UNSUPPORTED_ON_TARGET,
        span,
        format!("extern proc {what} is reachable at run time, but {} has no host to provide it", target.name()),
    )
    .note("build for wasm, or do not call the extern proc from main")
}

/// Test seams. Not a stable interface.
#[doc(hidden)]
pub mod testing {
    #[cfg(not(target_arch = "wasm32"))]
    pub use crate::commands::alone;
    use vow_core::{Decl, Diag};

    /// The environment variable that, in debug builds of `vow` only, makes the second
    /// checker reject the declaration it names, so that tests can drive the path where
    /// the two checkers disagree. It can only make checking fail, never succeed.
    pub const REJECT_VAR: &str = "VOW_TEST_RECHECK_REJECT";

    /// A second checker that behaves like `vow_recheck::Rechecker` except that it
    /// rejects the declaration named `reject`. Its fingerprint differs, so it never
    /// shares cache entries with the real one.
    pub struct RejectNamed {
        inner: vow_recheck::Rechecker,
        reject: String,
        fingerprint: String,
    }

    impl RejectNamed {
        pub fn new(reject: &str) -> RejectNamed {
            let fingerprint = format!("{}+test-reject:{reject}", vow_cache::RECHECK_VERSION);
            RejectNamed { inner: vow_recheck::Rechecker::new(), reject: reject.to_string(), fingerprint }
        }
    }

    impl vow_cache::SecondChecker for RejectNamed {
        fn fingerprint(&self) -> &str {
            &self.fingerprint
        }

        fn check(&mut self, elaborated: &Decl) -> Result<(), Vec<Diag>> {
            if **elaborated.name() == *self.reject {
                let msg = format!("`{}` rejected by the test second checker", self.reject);
                return Err(vec![Diag::new(vow_recheck::codes::E_MISMATCH, elaborated.span(), msg)]);
            }
            self.inner.add(elaborated)
        }

        fn assume(&mut self, elaborated: &Decl) -> Result<(), Vec<Diag>> {
            self.inner.assume(elaborated)
        }
    }
}
