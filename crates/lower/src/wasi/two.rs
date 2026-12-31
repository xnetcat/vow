//! Programs for a host of WASI 0.2 (`vow build --target wasi2`, and the outside world of `--target component`).
//!
//! What a program does with files, streams and paths is written once, in the module above, with the functions of preview 1. Here are functions
//! with their names and parameters on the interfaces of WASI 0.2 ([`Wasi::host2`]), and what preview 1 does not have: sockets, the names of
//! machines, and waiting for several things at once.
//!
//! What preview 1 has as the number of a file is here
//!
//! - 0 to 2: a standard stream, which the host gives when it is first used,
//! - from 3 on: a directory that the host gives, by its place in `get-directories`,
//! - or the address of [`SIZE`] bytes that say what the handle is: [`KIND`] and the fields behind it. They have the resources of the host.
//!   A stream, or whatever else came out of a resource, is dropped before that.
//!
//! The host calls `cabi_realloc` for what it gives back in memory, so a list is the inside of a string of the program and is freed as one. For
//! an empty list nothing is freed, because a host need not ask for memory then. A function that gives back more than one
//! number writes it to the static bytes at [`Wasi::ret`], and it is read from there before anything else is called.
//!
//! The canonical ABI ends the program for a text that is not UTF-8, so a path is looked at first ([`Wasi::utf8`]).

use super::*;
use crate::component::canonical_import;
use std::collections::HashMap;

/// The version of the interfaces: every host of WASI 0.2 has the first one.
pub(crate) const VERSION: &str = "0.2.0";

/// Each function of WASI 0.2 that a program can call, with the kinds of its parameters and of its result in WebAssembly: `4` for an
/// `i32`, `8` for an `i64`. A test of `vow-cli` compares them with the declarations in WIT.
pub const FUNCTIONS: &[(&str, &str, &str, &str)] = &[
    ("cli/environment", "get-arguments", "4", ""),
    ("cli/environment", "get-environment", "4", ""),
    ("cli/exit", "exit", "4", ""),
    ("cli/stderr", "get-stderr", "", "4"),
    ("cli/stdin", "get-stdin", "", "4"),
    ("cli/stdout", "get-stdout", "", "4"),
    ("clocks/monotonic-clock", "now", "", "8"),
    ("clocks/monotonic-clock", "subscribe-duration", "8", "4"),
    ("clocks/wall-clock", "now", "4", ""),
    ("filesystem/preopens", "get-directories", "4", ""),
    ("filesystem/types", "[method]descriptor.append-via-stream", "44", ""),
    ("filesystem/types", "[method]descriptor.create-directory-at", "4444", ""),
    ("filesystem/types", "[method]descriptor.get-type", "44", ""),
    ("filesystem/types", "[method]descriptor.link-at", "44444444", ""),
    ("filesystem/types", "[method]descriptor.metadata-hash", "44", ""),
    ("filesystem/types", "[method]descriptor.metadata-hash-at", "44444", ""),
    ("filesystem/types", "[method]descriptor.open-at", "4444444", ""),
    ("filesystem/types", "[method]descriptor.read", "4884", ""),
    ("filesystem/types", "[method]descriptor.read-directory", "44", ""),
    ("filesystem/types", "[method]descriptor.readlink-at", "4444", ""),
    ("filesystem/types", "[method]descriptor.remove-directory-at", "4444", ""),
    ("filesystem/types", "[method]descriptor.rename-at", "4444444", ""),
    ("filesystem/types", "[method]descriptor.set-size", "484", ""),
    ("filesystem/types", "[method]descriptor.stat", "44", ""),
    ("filesystem/types", "[method]descriptor.stat-at", "44444", ""),
    ("filesystem/types", "[method]descriptor.sync", "44", ""),
    ("filesystem/types", "[method]descriptor.unlink-file-at", "4444", ""),
    ("filesystem/types", "[method]descriptor.write", "44484", ""),
    ("filesystem/types", "[method]directory-entry-stream.read-directory-entry", "44", ""),
    ("filesystem/types", "[resource-drop]descriptor", "4", ""),
    ("filesystem/types", "[resource-drop]directory-entry-stream", "4", ""),
    ("filesystem/types", "filesystem-error-code", "44", ""),
    ("io/error", "[resource-drop]error", "4", ""),
    ("io/poll", "[method]pollable.block", "4", ""),
    ("io/poll", "[resource-drop]pollable", "4", ""),
    ("io/poll", "poll", "444", ""),
    ("io/streams", "[method]input-stream.blocking-read", "484", ""),
    ("io/streams", "[method]input-stream.read", "484", ""),
    ("io/streams", "[method]input-stream.subscribe", "4", "4"),
    ("io/streams", "[method]output-stream.blocking-flush", "44", ""),
    ("io/streams", "[method]output-stream.check-write", "44", ""),
    ("io/streams", "[method]output-stream.flush", "44", ""),
    ("io/streams", "[method]output-stream.subscribe", "4", "4"),
    ("io/streams", "[method]output-stream.write", "4444", ""),
    ("io/streams", "[resource-drop]input-stream", "4", ""),
    ("io/streams", "[resource-drop]output-stream", "4", ""),
    ("random/random", "get-random-bytes", "84", ""),
    ("random/random", "get-random-u64", "", "8"),
    ("sockets/instance-network", "instance-network", "", "4"),
    ("sockets/ip-name-lookup", "[method]resolve-address-stream.resolve-next-address", "44", ""),
    ("sockets/ip-name-lookup", "[method]resolve-address-stream.subscribe", "4", "4"),
    ("sockets/ip-name-lookup", "[resource-drop]resolve-address-stream", "4", ""),
    ("sockets/ip-name-lookup", "resolve-addresses", "4444", ""),
    ("sockets/tcp", "[method]tcp-socket.accept", "44", ""),
    ("sockets/tcp", "[method]tcp-socket.finish-bind", "44", ""),
    ("sockets/tcp", "[method]tcp-socket.finish-connect", "44", ""),
    ("sockets/tcp", "[method]tcp-socket.finish-listen", "44", ""),
    ("sockets/tcp", "[method]tcp-socket.local-address", "44", ""),
    ("sockets/tcp", "[method]tcp-socket.remote-address", "44", ""),
    ("sockets/tcp", "[method]tcp-socket.set-keep-alive-enabled", "444", ""),
    ("sockets/tcp", "[method]tcp-socket.set-listen-backlog-size", "484", ""),
    ("sockets/tcp", "[method]tcp-socket.shutdown", "444", ""),
    ("sockets/tcp", "[method]tcp-socket.start-bind", "444444444444444", ""),
    ("sockets/tcp", "[method]tcp-socket.start-connect", "444444444444444", ""),
    ("sockets/tcp", "[method]tcp-socket.start-listen", "44", ""),
    ("sockets/tcp", "[method]tcp-socket.subscribe", "4", "4"),
    ("sockets/tcp", "[resource-drop]tcp-socket", "4", ""),
    ("sockets/tcp-create-socket", "create-tcp-socket", "44", ""),
    ("sockets/udp", "[method]incoming-datagram-stream.receive", "484", ""),
    ("sockets/udp", "[method]incoming-datagram-stream.subscribe", "4", "4"),
    ("sockets/udp", "[method]outgoing-datagram-stream.check-send", "44", ""),
    ("sockets/udp", "[method]outgoing-datagram-stream.send", "4444", ""),
    ("sockets/udp", "[method]outgoing-datagram-stream.subscribe", "4", "4"),
    ("sockets/udp", "[method]udp-socket.finish-bind", "44", ""),
    ("sockets/udp", "[method]udp-socket.local-address", "44", ""),
    ("sockets/udp", "[method]udp-socket.start-bind", "444444444444444", ""),
    ("sockets/udp", "[method]udp-socket.stream", "444444444444444", ""),
    ("sockets/udp", "[method]udp-socket.subscribe", "4", "4"),
    ("sockets/udp", "[resource-drop]incoming-datagram-stream", "4", ""),
    ("sockets/udp", "[resource-drop]outgoing-datagram-stream", "4", ""),
    ("sockets/udp", "[resource-drop]udp-socket", "4", ""),
    ("sockets/udp-create-socket", "create-udp-socket", "44", ""),
];

/// Those of them that give back a list or a text, for which the host asks for memory. The same test looks at them.
pub const LISTS: &[&str] = &[
    "get-arguments",
    "get-environment",
    "get-directories",
    "[method]descriptor.read",
    "[method]descriptor.readlink-at",
    "[method]directory-entry-stream.read-directory-entry",
    "poll",
    "[method]input-stream.blocking-read",
    "[method]input-stream.read",
    "get-random-bytes",
    "[method]incoming-datagram-stream.receive",
];

/// Whether the host asks the program for memory, because of one of the functions that this imports.
pub(super) fn gets_memory(imports: &[Import]) -> bool {
    imports.iter().any(|i| i.module.contains("/wasi:") && LISTS.contains(&&*i.name))
}

/// Whether an operation is there for the sake of other threads, or may wait for one.
pub(crate) fn is_for_threads(op: PrimOp) -> bool {
    use PrimOp::*;
    matches!(op, Lock | Unlock | Wake | LoadWord | StoreWord | Own | SetOwn | Wait)
}

/// The export by which a host runs a program.
pub(crate) const RUN: &str = "cli/run";

/// The error of preview 1 for each `wasi:filesystem/types.error-code`, in their order.
const FILE_ERRORS: [u8; 37] = [
    2, 6, 7, 8, 10, 16, 19, 20, 22, 25, 26, 27, 28, 29, 31, 32, 34, 35, 37, 43, 44, 46, 48, 51, 54, 55, 56, 58, 59, 60, 61, 63, 64, 69, 70,
    74, 75,
];
/// The kind of a file in preview 1 for each `descriptor-type`.
const FILE_KINDS: [u8; 8] = [0, 1, 2, 3, 0, 7, 4, 6];
/// The error of Linux for each `wasi:sockets/network.error-code`.
const SOCKET_ERRORS: [u8; 21] = [5, 13, 95, 22, 12, 110, 114, 22, 11, 22, 24, 99, 98, 113, 111, 104, 103, 90, 2, 5, 5];

/// Errors of preview 1.
mod one {
    pub const BAD_FILE: i64 = 8;
    pub const TOO_LARGE: i64 = 22;
    pub const NOT_TEXT: i64 = 25;
    pub const INVALID: i64 = 28;
    pub const NOT_A_DIRECTORY: i64 = 54;
    pub const NO_PLACE: i64 = 70;
}

/// The kind of a directory in preview 1.
const DIRECTORY: i64 = 3;

/// Errors of Linux.
const IS_A_DIRECTORY: i64 = 21;
const FAILED: i64 = 5;
const AGAIN: i64 = 11;
const TOO_LARGE: i64 = 27;
const BROKEN: i64 = 32;
const NO_NUMBER: i64 = 33;
const NO_SOCKET: i64 = 88;
const NO_OPTION: i64 = 92;
const NO_FAMILY: i64 = 97;
const NO_WAY: i64 = 101;
const ABORTED: i64 = 103;
const RESET: i64 = 104;
const CONNECTED: i64 = 106;
const NOT_CONNECTED: i64 = 107;
const REFUSED: i64 = 111;
const ALREADY: i64 = 114;
const IN_PROGRESS: i64 = 115;

/// The number of the first handle that is not a standard stream. All of them are odd, and the addresses of [`BLOCKS`] are not, so that the lower half of
/// such a one is no handle either.
const NUMBERS: i64 = FILES + 1;

/// The fields of what is behind a handle.
/// [`MAGIC`] and one of the kinds below.
const KIND: i64 = 0;
/// How many handles there are for it.
const COUNT: i64 = 8;
/// The resource itself.
const RESOURCE: i64 = 16;
/// Where the next bytes of a file are.
const AT: i64 = 24;
/// The resources that came out of it, each with 1 added, or 0: to read from (of a directory, its entries), and to write to.
const IN: i64 = 32;
const OUT: i64 = 40;
/// How long reading and writing may wait, in nanoseconds, or 0 for no limit.
const READS: i64 = 48;
const WRITES: i64 = 56;
/// [`AT_ONCE`], [`APPENDS`], [`LEFT`].
const FLAGS: i64 = 64;
/// Of a TCP socket.
const STATE: i64 = 72;
/// Whether a socket is for IPv6.
const SIX: i64 = 80;
/// The most that a connection has ever taken for one write: when it takes as much again, the system has everything that was written.
const MOST: i64 = 144;
/// Where the number of a handle is in the table of all.
const PLACE: i64 = 152;
/// The name of an entry that did not fit, how long it is and what it is. Without one the address is 0.
const NAME: i64 = 88;
const LENGTH: i64 = 96;
const TYPE: i64 = 104;
/// An error that came behind some entries, or when a socket was only asked whether there is something, for the next call.
const WRONG: i64 = 112;
/// What came from a socket when it was only asked whether there is something: the list, or 0, which byte is the next, and how many there are.
const AHEAD: i64 = 120;
const FROM: i64 = 128;
const MANY: i64 = 136;
/// Of a connection in the list of those with something left to be sent: the next one, or 0.
const FOLLOWING: i64 = LENGTH;
const SIZE: i64 = 160;

/// Tells what is behind a handle from everything else. Nothing that a program says is taken for an address, so it only finds mistakes.
const MAGIC: i64 = 0x5677_6f77_6861_6e00;
const A_FILE: i64 = 1;
const TCP: i64 = 2;
const UDP: i64 = 3;
/// An end of a pipe through which nothing ever comes: a token has one, for threads.
const PIPE: i64 = 4;
/// The addresses of a machine: each read gives the next one as a `sockaddr` of [`ADDRESS`] bytes.
const NAMES: i64 = 5;
/// Standard input, in a program that waits for several things: what was read ahead of it.
const INPUT: i64 = 6;

/// Nothing on it waits.
const AT_ONCE: i64 = 1;
const APPENDS: i64 = 2;
/// Bytes were written of which nobody knows yet whether the system has them.
const LEFT: i64 = 4;
/// Nothing more is to be written, and the other side is told so when everything before is sent.
const SHUT: i64 = 8;
/// It is in the list of connections with something left to be sent, and no handle of the program is left for it.
const LISTED: i64 = 16;
const GONE: i64 = 32;
/// What a file was opened for.
const TO_READ: i64 = 64;
const TO_WRITE: i64 = 128;
const NO_DIRECTORY: i64 = 256;

const NEW: i64 = 0;
const CONNECTING: i64 = 1;
const OPEN: i64 = 2;
const LISTENING: i64 = 3;
const OVER: i64 = 4;
const STOPPED: i64 = 5;

const ADDRESS: i64 = 28;
/// The most bytes that go to the host, or come from it, in one call.
const PIECE: i64 = 1 << 20;
/// What a stream leads to.
#[derive(Clone, Copy, PartialEq, Eq)]
enum To {
    File,
    Connection,
    /// The standard output or error.
    Output,
}

/// The last place in a file that every host can say: jco has numbers of 53 bits, and writes to the start of the file for some that are larger.
const LAST_PLACE: i64 = (1 << 53) - 2 * PIECE;
/// How much of a connection is read to see whether there is something.
const LOOK: i64 = 1 << 16;
/// How long until somebody asks again for what no host tells.
const SOON: i64 = NS / 100;
/// How long the end of a program waits until the system has what was written to connections: Linux takes the bytes at once.
const LINGER: i64 = 10 * NS;
/// The longest that one call of the host waits. Whoever waits longer asks again.
const PAUSE: i64 = 3600 * NS;
/// The most directories of the host that are looked at. A larger number is an address.
const MOST_DIRECTORIES: i64 = 1000;

/// The static bytes: words, and then places for what the host reads and writes.
mod place {
    /// The standard streams, each with 1 added, or 0.
    pub const STREAMS: i64 = 0;
    /// Whether the directories were asked for, where their list is, and how long.
    pub const ASKED: i64 = 24;
    pub const LIST: i64 = 32;
    pub const DIRECTORIES: i64 = 40;
    /// The network, with 1 added, or 0.
    pub const NETWORK: i64 = 48;
    /// The word of the thread.
    pub const OWN: i64 = 56;
    /// Two resources to wait for, and the list of those that are ready.
    pub const PAIR: i64 = 64;
    pub const READY: i64 = 72;
    /// An address, and a datagram to send.
    pub const TARGET: i64 = 80;
    pub const DATAGRAM: i64 = 112;
    pub const RET: i64 = 160;
    /// The first of the connections that were closed, or are to be ended, too early for what was written to them, or 0.
    pub const CLOSED: i64 = 160 + 112;
    /// The table of the handles: where it is, how many bytes it has, and the first place that is free with 1 added, or a number that is not positive.
    pub const TABLE: i64 = CLOSED + 8;
    pub const ROOM: i64 = CLOSED + 16;
    pub const FREE: i64 = CLOSED + 24;
    pub const BYTES: usize = 160 + 112 + 32;
}

/// What looks for a file by its name: a program without any of these, and without `Open`, has no use for the directories of the host.
const BY_NAME: [SysOp; 13] = [
    SysOp::OpenAt,
    SysOp::Stat,
    SysOp::StatAt,
    SysOp::Lstat,
    SysOp::Rename,
    SysOp::RenameAt,
    SysOp::Mkdir,
    SysOp::MkdirAt,
    SysOp::Rmdir,
    SysOp::Unlink,
    SysOp::UnlinkAt,
    SysOp::Readlink,
    SysOp::ReadlinkAt,
];

/// What is known of a program for WASI 0.2.
#[derive(Clone, Copy)]
pub(crate) struct Two {
    /// It has a `main`, and may end itself. Else it is there for its exports, and what would end it is a trap.
    pub command: bool,
    /// The parts of the outside world that it can have a handle for: only for these there is code, and imports.
    streams: [bool; 3],
    pub files: bool,
    tcp: bool,
    udp: bool,
    names: bool,
    /// The clocks that it asks for.
    wall: bool,
    steady: bool,
    /// [`INPUT`], or 0.
    input: i64,
    at: i64,
    tables: i64,
}

impl Two {
    /// Looks through the program. `said`: the paths among its texts that mean something here.
    pub(crate) fn new(fns: &mut FnTable, command: bool) -> Two {
        let has = |fns: &FnTable, path: &str| command || fns.said.contains(path.as_bytes());
        let (mut streams, mut files, mut opens) = ([false; 3], false, false);
        let (mut tcp, mut udp) = (false, false);
        let (mut wall, mut steady, mut waits) = (false, false, false);
        // Out of the table, which says where the texts of the program are.
        let mut funcs = std::mem::take(&mut fns.funcs);
        let texts = &*fns;
        // It gives what was opened another number than those of the streams, which nothing has here. A function of the program may have the same name.
        let other_number = fns.made("rt.handle");
        for (i, f) in funcs.iter_mut().enumerate().filter_map(|(i, f)| Some((i, f.as_mut()?))) {
            if other_number.is_some_and(|id| id.0 as usize == i) {
                continue;
            }
            let known = numbers(&f.body);
            rewrite(&mut f.body, &mut |op, args| {
                let number = args.first().and_then(|a| number(a, &known));
                let first = number.map(Expr::Int).or_else(|| args.first().cloned());
                // No file, whatever else the program opens.
                let is_text = |at: i64| TEXTS.iter().any(|p| texts.is_path(at - STR_BYTES, p));
                match (op, first.as_ref()) {
                    (PrimOp::PrintI64 | PrimOp::PrintBytes, _) => streams[1] = true,
                    (PrimOp::Sys(SysOp::Open), _) if number.is_some_and(is_text) => {}
                    (PrimOp::Sys(SysOp::Open), _) => (files, opens) = (true, true),
                    (PrimOp::Sys(op), _) if BY_NAME.contains(&op) => files = true,
                    (PrimOp::Sys(SysOp::Socket), _) => {
                        let kind = args.get(1).and_then(|a| self::number(a, &known)).map(|n| n & 15);
                        tcp |= kind != Some(2);
                        udp |= kind != Some(1);
                    }
                    (PrimOp::Sys(SysOp::Poll | SysOp::Watch), _) => waits = true,
                    (PrimOp::Sys(SysOp::ClockGettime), which) => {
                        wall |= which != Some(&Expr::Int(1));
                        steady |= which != Some(&Expr::Int(0));
                    }
                    // The handle of a stream, or another one for what the program has.
                    (PrimOp::Sys(SysOp::Dup), Some(Expr::Int(n))) => (0..3).filter(|i| *i == *n).for_each(|i| streams[i as usize] = true),
                    (PrimOp::Sys(SysOp::Dup), _) => streams = [true; 3],
                    (PrimOp::Sys(SysOp::Write), Some(Expr::Int(n @ 0..3))) => streams[*n as usize] = true,
                    (PrimOp::AddOrStop | PrimOp::SubOrStop | PrimOp::MulOrStop | PrimOp::Abort, _) => streams[2] |= command,
                    _ => {}
                }
                None
            });
        }
        fns.funcs = funcs;
        for (i, (_, path)) in STREAMS.into_iter().enumerate() {
            streams[i] |= opens && has(fns, path);
        }
        let tables = fns.static_block(&[&FILE_ERRORS[..], &FILE_KINDS[..], &SOCKET_ERRORS[..]].concat());
        let names = fns.resolver.is_some();
        let input = match streams[0] && waits {
            true => {
                let mut block = [0; SIZE as usize];
                block[..8].copy_from_slice(&(MAGIC + INPUT).to_le_bytes());
                fns.static_block(&block)
            }
            false => 0,
        };
        Two { command, streams, files, tcp, udp, names, wall, steady, input, at: fns.static_block(&[0; place::BYTES]), tables }
    }
}

impl Two {
    /// Whether a handle can have a time after which reading and writing end: only sockets and names do.
    fn has_limits(self) -> bool {
        self.sockets() || self.names
    }

    fn sockets(self) -> bool {
        self.tcp || self.udp
    }
}

/// The number that `e` is, if the text of the function says it.
fn number(e: &Expr, known: &HashMap<LocalId, i64>) -> Option<i64> {
    match e {
        Expr::Int(n) => Some(*n),
        Expr::Local(l) => known.get(l).copied(),
        Expr::Prim { op: PrimOp::Add, args } => Some(number(&args[0], known)?.wrapping_add(number(&args[1], known)?)),
        _ => None,
    }
}

/// The locals of a function that are numbers which its text says.
fn numbers(body: &Expr) -> HashMap<LocalId, i64> {
    let (mut known, mut todo) = (HashMap::new(), vec![body]);
    while let Some(e) = todo.pop() {
        match e {
            Expr::Let { local, val, body } => {
                if let Expr::Int(n) = **val {
                    known.insert(*local, n);
                }
                todo.extend([&**val, &**body]);
            }
            Expr::Par { calls, body } => {
                todo.extend(calls.iter().flat_map(|c| &c.args));
                todo.push(body);
            }
            Expr::Call { args, .. }
            | Expr::CallImport { args, .. }
            | Expr::Ctor { args, .. }
            | Expr::Spawn { args, .. }
            | Expr::Prim { args, .. } => {
                todo.extend(args);
            }
            Expr::If { cond, then, els, .. } => todo.extend([&**cond, &**then, &**els]),
            Expr::Match { scrut, arms, .. } => {
                todo.push(scrut);
                todo.extend(arms.iter().map(|a| &a.body));
            }
            Expr::Local(_) | Expr::Int(_) | Expr::Bool(_) | Expr::Unit | Expr::F64(_) => {}
        }
    }
    known
}

/// The interface with its package and version.
pub(crate) fn interface(name: &str) -> String {
    format!("wasi:{name}@{VERSION}")
}

fn load16(a: Expr) -> Expr {
    prim(PrimOp::Load16U, vec![a])
}

fn or(a: Expr, b: i64) -> Expr {
    prim(PrimOp::Or, vec![a, int(b)])
}

/// The two bytes at `a`, the higher one first.
fn port(a: &Expr, at: i64) -> Expr {
    add(mul(byte(a, at), int(256)), byte(a, at + 1))
}

fn field(d: &Expr, at: i64) -> Expr {
    load(add(d.clone(), int(at)))
}

fn set_field(d: &Expr, at: i64, v: Expr) -> Expr {
    store(add(d.clone(), int(at)), v)
}

fn if1(cond: Expr, then: Expr) -> Expr {
    if_(cond, then, Expr::Unit, Ty::Unit)
}

/// The paths that are something else than a file, with the stream that each is.
pub(super) const STREAMS: [(i64, &str); 3] = [(0, "/dev/stdin"), (1, "/dev/stdout"), (2, "/dev/stderr")];

impl Wasi<'_> {
    fn t(&self) -> Two {
        self.two.expect("a program for WASI 0.2")
    }

    /// A call of the host.
    fn wasi(&mut self, module: &str, name: &str, args: Vec<Expr>) -> Expr {
        let row = FUNCTIONS.iter().find(|(m, n, ..)| *m == module && *n == name);
        let (_, _, params, ret) = row.unwrap_or_else(|| panic!("`{name}` of `{module}` is not in the list"));
        // The program has no such socket, so this is never reached, and is no import.
        if module.starts_with("sockets/tcp") && !self.t().tcp || module.starts_with("sockets/udp") && !self.t().udp {
            return if ret.is_empty() { Expr::Unit } else { int(0) };
        }
        Expr::CallImport { import: canonical_import(self.imports, &interface(module), name, params, ret), args }
    }

    fn drop_resource(&mut self, module: &str, resource: &str, handle: Expr) -> Expr {
        self.wasi(module, &format!("[resource-drop]{resource}"), vec![handle])
    }

    fn cell(&self, at: i64) -> Expr {
        int(self.t().at + at)
    }

    /// Where the host writes what it gives back.
    fn ret(&self, at: i64) -> Expr {
        self.cell(place::RET + at)
    }

    /// Of a result at [`Wasi::ret`]: whether it is an error.
    fn is_error(&self) -> Expr {
        ne0(load8(self.ret(0)), Expr::Bool(true), Expr::Bool(false), Ty::Bool)
    }

    /// The error of preview 1 for the one of files at `from`.
    fn file_error(&self, from: Expr) -> Expr {
        load8(add(int(self.t().tables), load8(from)))
    }

    /// Minus the error of Linux for the one of sockets at `from`.
    fn socket_error(&self, from: Expr) -> Expr {
        sub(int(0), load8(add(int(self.t().tables + (FILE_ERRORS.len() + FILE_KINDS.len()) as i64), load8(from))))
    }

    /// The same for the first bytes of a result: 0, or the error of preview 1, which is at `at`.
    fn file_result(&self, b: &mut Steps, at: i64) -> Expr {
        b.set(word(self.is_error(), self.file_error(self.ret(at)), int(0)))
    }

    /// 0, or minus the error of Linux.
    fn socket_result(&self, b: &mut Steps, at: i64) -> Expr {
        b.set(word(self.is_error(), self.socket_error(self.ret(at)), int(0)))
    }

    /// Frees the list of `n` elements at `p`.
    fn free_list(&mut self, p: Expr, n: Expr) -> Expr {
        ne0(n, call(self.fns.str_drop(), vec![sub(p, int(STR_BYTES))]), Expr::Unit, Ty::Unit)
    }

    /// Does what the function `name` of preview 1 does.
    pub(super) fn host2(&mut self, name: &str, args: Vec<Expr>) -> Expr {
        if name == EXIT {
            // A host of 0.2 only knows whether a program was right.
            let [status] = <[Expr; 1]>::try_from(args).expect("a status");
            return match self.t().command {
                true => {
                    let end = self.func("two.exit", 1, Ty::Unit, |w, b, _| {
                        b.run(w.finish_open());
                        b.run(w.finish());
                        w.wasi("cli/exit", "exit", vec![ne0(and(b.p(0), 0xFF), int(1), int(0), Ty::I64)])
                    });
                    call(end, vec![status])
                }
                false => prim(PrimOp::Abort, vec![status]),
            };
        }
        let func = match name {
            "fd_close" => self.close2(),
            "fd_fdstat_get" => self.kind2(),
            "fd_filestat_get" => self.stat2(),
            "fd_filestat_set_size" => self.of_file("set_size", 2, one::INVALID, |w, b, f| {
                let set = b.branch(|b| {
                    b.run(w.wasi("filesystem/types", "[method]descriptor.set-size", vec![f, b.p(1), w.ret(0)]));
                    w.file_result(b, 1)
                });
                word(le(b.p(1), int(LAST_PLACE)), set, int(one::TOO_LARGE))
            }),
            "fd_sync" => self.of_file("sync", 1, one::INVALID, |w, b, f| {
                b.run(w.wasi("filesystem/types", "[method]descriptor.sync", vec![f, w.ret(0)]));
                w.file_result(b, 1)
            }),
            "fd_seek" => self.seek2(),
            "fd_prestat_get" => self.directory2(),
            "fd_prestat_dir_name" => self.directory_name2(),
            "path_create_directory" => self.on_path2("create-directory-at"),
            "path_remove_directory" => self.on_path2("remove-directory-at"),
            "path_unlink_file" => self.on_path2("unlink-file-at"),
            "path_filestat_get" => self.stat_at2(),
            "path_link" => self.link2(),
            "path_open" => self.open2(),
            "path_readlink" => self.readlink2(),
            "path_rename" => self.rename2(),
            _ => unreachable!("`{name}` is not used with WASI 0.2"),
        };
        call(func, args)
    }

    /// The function for an operation that preview 1 does in another way or not at all.
    pub(super) fn operation2(&mut self, op: SysOp) -> Option<FuncId> {
        use SysOp::*;
        Some(match op {
            Dup => self.func("two.dup", 3, Ty::I64, |w, b, _| {
                let h = b.p(0);
                let more = b.branch(|b| {
                    let d = b.set(w.behind(&h));
                    b.run(set_field(&d, COUNT, add(field(&d, COUNT), int(1))));
                    h.clone()
                });
                let other = word(both(le(int(FILES), h.clone()), lt(h.clone(), int(BLOCKS))), more, int(-NOT_THERE));
                let own = word(lt(h.clone(), int(2 * FIRST_HANDLE)), h.clone(), other);
                word(lt(h.clone(), int(FIRST_HANDLE)), add(h, int(FIRST_HANDLE)), own)
            }),
            Getdents => self.entries2(),
            ClockGettime => self.clock2(),
            Sleep => self.func("two.sleep", 4, Ty::I64, |w, b, me| {
                let until = b.set(add(mul(load(b.p(2)), int(NS)), load(add(b.p(2), int(8)))));
                let now = b.set(w.now());
                let wait = b.branch(|b| {
                    b.run(call(w.nap(), vec![sub(until.clone(), now.clone())]));
                    call(me, (0..4).map(|i| b.p(i)).collect())
                });
                // What is negative here is a time that is long over: nobody asks for one after the year 2262.
                word(lt(now, until), wait, int(0))
            }),
            Getrandom => self.random2(),
            Socket => self.socket2(),
            Bind => self.bind2(),
            Connect => self.connect2(),
            Listen => self.listen2(),
            Accept => self.accept2(),
            Shutdown => self.shutdown2(),
            Getsockname => self.name2("two.near", "local-address"),
            Getpeername => self.name2("two.far", "remote-address"),
            Setsockopt => self.option2(),
            Sendto => self.send2(),
            Recvfrom => self.receive2(),
            Nonblock => self.func("two.at_once", 3, Ty::I64, |w, b, _| {
                let d = b.set(call(w.is_socket(), vec![b.p(0), int(0)]));
                let set = b.branch(|b| {
                    let others = and(field(&d, FLAGS), !AT_ONCE);
                    b.run(set_field(&d, FLAGS, ne0(load32(b.p(2)), or(others.clone(), AT_ONCE), others, Ty::I64)));
                    int(0)
                });
                word(lt(d.clone(), int(0)), int(-NOT_THERE), set)
            }),
            Poll => {
                let poll = self.poll2();
                self.func("two.poll_ms", 3, Ty::I64, |w, b, _| {
                    let ms = b.p(2);
                    let until = b.branch(|_| add(w.now(), mul(ms.clone(), int(1_000_000))));
                    let until = b.set(word(lt(ms.clone(), int(0)), int(-1), ne0(ms.clone(), until, int(0), Ty::I64)));
                    call(poll, vec![b.p(0), add(b.p(0), mul(b.p(1), int(8))), until])
                })
            }
            Watch => {
                let poll = self.poll2();
                self.func("two.watch", 5, Ty::I64, |w, b, _| {
                    let (seconds, more) = (b.set(load(b.p(2))), b.set(load(add(b.p(2), int(8)))));
                    let bad = either(lt(seconds.clone(), int(0)), either(lt(more.clone(), int(0)), le(int(NS), more.clone())));
                    let watch = b.branch(|b| {
                        const LONG: i64 = 1 << 32;
                        let whole = word(lt(seconds.clone(), int(LONG)), seconds.clone(), int(LONG));
                        let ns = b.set(add(mul(whole, int(NS)), more));
                        let until = b.branch(|_| add(w.now(), ns.clone()));
                        let until = b.set(ne0(ns.clone(), until, int(0), Ty::I64));
                        call(poll, vec![b.p(0), add(b.p(0), and(b.p(1), -8)), until])
                    });
                    word(bad, int(-INVALID), watch)
                })
            }
            Pipe => self.func("two.pipe", 2, Ty::I64, |w, b, _| {
                let new = w.new_handle();
                for i in [0, 4] {
                    let d = b.set(call(new, vec![int(PIPE), int(0)]));
                    b.run(store32(add(b.p(0), int(i)), w.handle(&d)));
                }
                int(0)
            }),
            _ => return None,
        })
    }

    /// What the operations of threads are where there is one: a lock is free, nobody writes a word meanwhile, and who waits for a change
    /// waits for the time.
    pub(super) fn alone(&mut self, op: PrimOp, args: &mut Vec<Expr>) -> Option<Expr> {
        Some(match op {
            PrimOp::Lock | PrimOp::Unlock | PrimOp::Wake => call(
                self.fns.memo(&format!("two.nothing{}", args.len()), |_, _| {
                    let steps = Steps::new(&vec![Ty::I64; args.len()]);
                    steps.fb.finish("two.nothing", Ty::Unit, Expr::Unit)
                }),
                std::mem::take(args),
            ),
            PrimOp::LoadWord => load(args.pop()?),
            PrimOp::StoreWord => {
                let value = args.pop()?;
                store(args.pop()?, value)
            }
            PrimOp::Own => load(self.cell(place::OWN)),
            PrimOp::SetOwn => store(self.cell(place::OWN), args.pop()?),
            PrimOp::Wait => {
                let wait = self.func("two.wait", 3, Ty::Unit, |w, b, _| {
                    let same = eq(and(b.p(1), 0xFFFF_FFFF), load32(b.p(0)));
                    let ns = b.p(2);
                    let ns = word(lt(ns.clone(), int(0)), int(PAUSE), ns);
                    let nap = call(w.nap(), vec![ns]);
                    if1(same, nap)
                });
                call(wait, std::mem::take(args))
            }
            _ => return None,
        })
    }

    // ----- Time -----

    /// The monotonic clock.
    fn now(&mut self) -> Expr {
        self.wasi("clocks/monotonic-clock", "now", vec![])
    }

    /// `two.nap(ns)`: waits for at most that long.
    fn nap(&mut self) -> FuncId {
        self.func("two.nap", 1, Ty::Unit, |w, b, _| {
            let pause = b.set(w.pause());
            let ns = word(lt(b.p(0), pause.clone()), b.p(0), pause);
            let timer = w.wasi("clocks/monotonic-clock", "subscribe-duration", vec![word(lt(int(0), ns.clone()), ns, int(0))]);
            let timer = b.set(timer);
            b.run(w.wasi("io/poll", "[method]pollable.block", vec![timer.clone()]));
            w.drop_resource("io/poll", "pollable", timer)
        })
    }

    /// `two.await(p, until) -> 1`, or 0 when it is `until` on the monotonic clock, unless that is -1: waits for what `p` stands for, and drops it. It
    /// may return 1 too early.
    fn await2(&mut self) -> FuncId {
        self.func("two.await", 2, Ty::I64, |w, b, _| {
            let (p, until) = (b.p(0), b.p(1));
            let pause = b.set(w.pause());
            let long = b.branch(|b| {
                b.run(w.wasi("io/poll", "[method]pollable.block", vec![p.clone()]));
                int(1)
            });
            let timed = b.branch(|b| {
                let left = b.set(word(is(&until, -1), pause.clone(), sub(until.clone(), w.now())));
                let some = b.branch(|b| {
                    let ns = word(lt(left.clone(), pause.clone()), left.clone(), pause.clone());
                    let timer = b.set(w.wasi("clocks/monotonic-clock", "subscribe-duration", vec![ns]));
                    b.run(store32(w.cell(place::PAIR), p.clone()));
                    b.run(store32(w.cell(place::PAIR + 4), timer.clone()));
                    b.run(w.wasi("io/poll", "poll", vec![w.cell(place::PAIR), int(2), w.cell(place::READY)]));
                    let (list, n) = (b.set(load32(w.cell(place::READY))), b.set(load32(w.cell(place::READY + 4))));
                    let free = w.free_list(list, n);
                    b.run(free);
                    b.run(w.drop_resource("io/poll", "pollable", timer));
                    int(1)
                });
                word(lt(int(0), left), some, int(0))
            });
            let r = b.set(word(both(is(&until, -1), is(&pause, PAUSE)), long, timed));
            b.run(w.drop_resource("io/poll", "pollable", p));
            r
        })
    }

    /// `two.until(d, what)`: until when an operation on `d` may wait: 0 for not at all, -1 for as long as it takes. `what`: [`READS`] or
    /// [`WRITES`].
    fn until(&mut self) -> FuncId {
        self.func("two.until", 2, Ty::I64, |w, b, _| {
            let d = b.p(0);
            let limit = b.set(load(add(d.clone(), b.p(1))));
            let end = b.branch(|_| add(w.now(), limit.clone()));
            let long = ne0(limit.clone(), end, int(-1), Ty::I64);
            ne0(and(field(&d, FLAGS), AT_ONCE), int(0), long, Ty::I64)
        })
    }

    /// The end of a function that would have to wait: `again` when the resource `p` says that there is something, or `over` when it is `until`.
    /// The function calls itself in `again`, as the last thing, so that it is a loop: a host may return from a wait at once, any number of times.
    fn wait_or(&mut self, until: &Expr, p: Expr, again: Expr, over: Expr) -> Expr {
        let wait = call(self.await2(), vec![p, until.clone()]);
        ne0(until.clone(), ne0(wait, again, over.clone(), Ty::I64), over, Ty::I64)
    }

    /// `ClockGettime(which, to)`, with the clocks that the program asks for.
    fn clock2(&mut self) -> FuncId {
        self.func("two.clock", 2, Ty::I64, |w, b, _| {
            const MONOTONIC: i64 = 1;
            let (which, to) = (b.p(0), b.p(1));
            let mut answer = int(-INVALID);
            if w.t().steady {
                let steady = b.branch(|b| {
                    let now = b.set(w.now());
                    b.run(store(to.clone(), div(now.clone(), NS)));
                    b.run(store(add(to.clone(), int(8)), rem(now, NS)));
                    int(0)
                });
                answer = word(is(&which, MONOTONIC), steady, answer);
            }
            if w.t().wall {
                let wall = b.branch(|b| {
                    b.run(w.wasi("clocks/wall-clock", "now", vec![w.ret(0)]));
                    b.run(store(to.clone(), load(w.ret(0))));
                    b.run(store(add(to.clone(), int(8)), load32(w.ret(8))));
                    int(0)
                });
                answer = word(is(&which, 0), wall, answer);
            }
            answer
        })
    }

    fn random2(&mut self) -> FuncId {
        self.func("two.random", 3, Ty::I64, |w, b, _| {
            const MOST: i64 = 1 << 16;
            let n = b.set(word(lt(b.p(1), int(MOST)), b.p(1), int(MOST)));
            b.run(w.wasi("random/random", "get-random-bytes", vec![n.clone(), w.ret(0)]));
            w.take_bytes(b, 0, b.p(0), n)
        })
    }

    /// Copies the list of bytes at `ret(at)` to `to`, where there is room for `n`, and frees it. Returns how many there were.
    fn take_bytes(&mut self, b: &mut Steps, at: i64, to: Expr, n: Expr) -> Expr {
        let take = self.func("two.take", 4, Ty::I64, |w, b, _| {
            let [list, len, to, n] = [0, 1, 2, 3].map(|i| b.p(i));
            let k = b.set(word(lt(len.clone(), n.clone()), len.clone(), n));
            let copy = call(w.fns.copy_bytes(), vec![to, list.clone(), add(list.clone(), k.clone())]);
            b.run(ne0(k.clone(), copy, Expr::Unit, Ty::Unit));
            let free = w.free_list(list, len);
            b.run(free);
            k
        });
        b.set(call(take, vec![load32(self.ret(at)), load32(self.ret(at + 4)), to, n]))
    }

    // ----- Streams -----

    /// The standard stream with this number, as the host has it.
    fn stream(&mut self, which: i64) -> Expr {
        let name = ["stdin", "stdout", "stderr"][which as usize];
        let f = self.func(&format!("two.{name}"), 0, Ty::I64, |w, b, _| {
            let at = w.cell(place::STREAMS + 8 * which);
            let get = b.branch(|b| {
                let new = b.set(add(w.wasi(&format!("cli/{name}"), &format!("get-{name}"), vec![]), int(1)));
                b.run(store(at.clone(), new.clone()));
                new
            });
            sub(ne0(load(at.clone()), load(at), get, Ty::I64), int(1))
        });
        call(f, vec![])
    }

    /// Minus the error of a stream, whose `stream-error` is at `ret(at)`. `closed`: what it is that the other side has ended it. What went
    /// wrong is a resource, and only one of a file says more.
    fn stream_error(&mut self, b: &mut Steps, at: i64, closed: i64, of_file: bool, other: i64) -> Expr {
        let failed = b.branch(|b| {
            let e = b.set(load32(self.ret(at + 4)));
            let code = if of_file {
                b.run(self.wasi("filesystem/types", "filesystem-error-code", vec![e.clone(), self.ret(0)]));
                let known = self.file_error(self.ret(1));
                let known = call(self.error(), vec![known]);
                b.set(word(self.is_error(), known, int(-other)))
            } else {
                int(-other)
            };
            b.run(self.drop_resource("io/error", "error", e));
            code
        });
        ne0(load8(self.ret(at)), int(-closed), failed, Ty::I64)
    }

    /// `two.{name}(stream, at, n, until)`: how many bytes were read, 0 at the end, or minus the error of Linux. `failed`: the error that
    /// a stream without a better one has.
    fn read_stream(&mut self, name: &str, failed: i64) -> FuncId {
        self.func(name, 4, Ty::I64, |w, b, me| {
            let [stream, at, n, until] = [0, 1, 2, 3].map(|i| b.p(i));
            let n = b.set(word(lt(n.clone(), int(PIECE)), n, int(PIECE)));
            let read = |w: &mut Wasi, name: &str| {
                w.wasi("io/streams", &format!("[method]input-stream.{name}"), vec![stream.clone(), n.clone(), w.ret(0)])
            };
            let long = read(w, "blocking-read");
            let ask = match w.t().has_limits() {
                true => if_(w.may_block(&until), long, read(w, "read"), Ty::Unit),
                false => long,
            };
            b.run(ask);
            let error = b.branch(|b| w.stream_error(b, 4, 0, false, failed));
            let some = b.branch(|b| {
                let got = w.take_bytes(b, 4, at, n.clone());
                let again = call(me, (0..4).map(|i| b.p(i)).collect());
                let wait = if w.t().has_limits() {
                    let p = w.wasi("io/streams", "[method]input-stream.subscribe", vec![stream.clone()]);
                    w.wait_or(&until, p, again, int(-AGAIN))
                } else {
                    again
                };
                ne0(got.clone(), got, wait, Ty::I64)
            });
            let body = word(w.is_error(), error, some);
            ne0(b.p(2), body, int(0), Ty::I64)
        })
    }

    /// `two.{name}(stream, at, n, until)`: how many bytes were written, or minus the error of Linux. Without a limit of time it returns
    /// when the system has them.
    fn write_stream(&mut self, name: &str, to: To, failed: i64) -> FuncId {
        let of_file = to == To::File;
        self.func(name, 4, Ty::I64, |w, b, me| {
            let [stream, at, n, until] = [0, 1, 2, 3].map(|i| b.p(i));
            let ask =
                |w: &mut Wasi, name: &str| w.wasi("io/streams", &format!("[method]output-stream.{name}"), vec![stream.clone(), w.ret(0)]);
            b.run(ask(w, "check-write"));
            let refused = b.branch(|b| w.stream_error(b, 8, BROKEN, of_file, failed));
            let write = b.branch(|b| {
                let most = b.set(load(w.ret(8)));
                let again = call(me, (0..4).map(|i| b.p(i)).collect());
                let wait = if w.t().has_limits() {
                    let p = w.wasi("io/streams", "[method]output-stream.subscribe", vec![stream.clone()]);
                    w.wait_or(&until, p, again, int(-AGAIN))
                } else {
                    // This, too, waits until there is room. An error comes with the next question.
                    let flush = ask(w, "blocking-flush");
                    b.branch(|b| {
                        b.run(flush);
                        again
                    })
                };
                let some = b.branch(|b| {
                    // The host says it without a sign.
                    let most = word(either(lt(most.clone(), int(0)), lt(int(PIECE), most.clone())), int(PIECE), most.clone());
                    let most = b.set(most);
                    let k = b.set(word(lt(n.clone(), most.clone()), n.clone(), most));
                    b.run(w.wasi("io/streams", "[method]output-stream.write", vec![stream.clone(), at.clone(), k.clone(), w.ret(0)]));
                    let error = b.branch(|b| w.stream_error(b, 4, BROKEN, of_file, failed));
                    let flush = b.branch(|b| {
                        let long = ask(w, "blocking-flush");
                        let sent = b.branch(|b| {
                            b.run(long);
                            let error = b.branch(|b| w.stream_error(b, 4, BROKEN, of_file, failed));
                            word(w.is_error(), error, k.clone())
                        });
                        match to {
                            // A file waits for no other side, and its stream is dropped now: a host forgets what it has not written then.
                            To::File => sent,
                            _ if !w.t().has_limits() => sent,
                            // Not every host returns from `flush` at once: jco waits until the bytes are sent. So that is left for the end.
                            To::Connection => word(w.may_block(&until), sent, k),
                            To::Output if !w.t().tcp => sent,
                            // Whoever reads this may wait for the end of a connection that was closed, so those go on meanwhile.
                            To::Output => {
                                let wait = b.branch(|b| {
                                    let flush = ask(w, "flush");
                                    b.run(flush);
                                    let refused = b.branch(|b| w.stream_error(b, 4, BROKEN, false, failed));
                                    let e = b.set(word(w.is_error(), refused, call(w.written(failed), vec![stream.clone()])));
                                    word(lt(e.clone(), int(0)), e, k.clone())
                                });
                                word(w.may_block(&until), sent, wait)
                            }
                        }
                    });
                    word(w.is_error(), error, flush)
                });
                ne0(most, some, wait, Ty::I64)
            });
            let body = word(w.is_error(), refused, write);
            ne0(n.clone(), body, int(0), Ty::I64)
        })
    }

    /// `two.written(stream)`: waits until the stream has done what `flush` asked for: 0, or minus the error of Linux.
    fn written(&mut self, failed: i64) -> FuncId {
        self.func("two.written", 1, Ty::I64, |w, b, me| {
            let stream = b.p(0);
            b.run(w.wasi("io/streams", "[method]output-stream.check-write", vec![stream.clone(), w.ret(0)]));
            let refused = b.branch(|b| w.stream_error(b, 8, BROKEN, false, failed));
            let wait = b.branch(|b| {
                let p = w.wasi("io/streams", "[method]output-stream.subscribe", vec![stream.clone()]);
                b.set(call(w.await2(), vec![p, int(-1)]));
                call(me, vec![stream])
            });
            let most = ne0(load(w.ret(8)), int(0), wait, Ty::I64);
            word(w.is_error(), refused, most)
        })
    }

    /// `two.read(file, at, n)`: `fd_read` for one piece, but with the number of bytes or minus the error of Linux.
    pub(super) fn read2(&mut self) -> FuncId {
        self.func("two.read", 3, Ty::I64, |w, b, _| {
            let [d, at, n] = [0, 1, 2].map(|i| b.p(i));
            let t = w.t();
            let mut r = int(-BAD_HANDLE);
            if t.files {
                let file = b.branch(|b| {
                    let from = b.set(field(&d, AT));
                    let read = b.branch(|b| {
                        let n = b.set(word(lt(n.clone(), int(PIECE)), n.clone(), int(PIECE)));
                        let args = vec![field(&d, RESOURCE), n.clone(), from.clone(), w.ret(0)];
                        b.run(w.wasi("filesystem/types", "[method]descriptor.read", args));
                        let e = w.file_result(b, 4);
                        let some = b.branch(|b| {
                            let got = w.take_bytes(b, 4, at.clone(), n);
                            b.run(set_field(&d, AT, add(from.clone(), got.clone())));
                            got
                        });
                        w.then(e, some)
                    });
                    // Not every host gives an error for a directory: jco ends the program. So each file is asked once what it is.
                    let ask = b.branch(|b| {
                        b.run(w.wasi("filesystem/types", "[method]descriptor.get-type", vec![field(&d, RESOURCE), w.ret(0)]));
                        let directory = is(&w.file_kind(w.ret(1)), DIRECTORY);
                        let directory = b.set(ne0(load8(w.ret(0)), int(0), word(directory, int(1), int(0)), Ty::I64));
                        b.run(ne0(directory.clone(), Expr::Unit, set_field(&d, FLAGS, or(field(&d, FLAGS), NO_DIRECTORY)), Ty::Unit));
                        directory
                    });
                    let directory = ne0(and(field(&d, FLAGS), NO_DIRECTORY), int(0), ask, Ty::I64);
                    let read = ne0(directory, int(-IS_A_DIRECTORY), read, Ty::I64);
                    ne0(and(field(&d, FLAGS), TO_READ), read, int(-BAD_HANDLE), Ty::I64)
                });
                r = word(w.is_kind(&d, A_FILE), file, r);
            }
            if t.tcp {
                let stream = w.read_stream("two.receive_some", RESET);
                let tcp = b.branch(|b| {
                    let until = b.set(call(w.until(), vec![d.clone(), int(READS)]));
                    w.read_ahead(b, &d, &at, &n, stream, until)
                });
                r = word(w.is_kind(&d, TCP), tcp, r);
            }
            if t.names {
                let next = w.next_name();
                let name = b.branch(|b| {
                    let until = b.set(call(w.until(), vec![d.clone(), int(READS)]));
                    word(lt(n.clone(), int(ADDRESS)), int(-INVALID), call(next, vec![d.clone(), at.clone(), until]))
                });
                r = word(w.is_kind(&d, NAMES), name, r);
            }
            let stdin = if t.streams[0] {
                let f = w.read_stream("two.read_stream", FAILED);
                match t.input {
                    0 => call(f, vec![w.stream(0), at, n, int(-1)]),
                    _ => b.branch(|b| {
                        let d = w.input(b);
                        w.read_ahead(b, &d, &at, &n, f, int(-1))
                    }),
                }
            } else {
                int(-BAD_HANDLE)
            };
            word(lt(d.clone(), int(FIRST_HANDLE)), word(is(&d, 0), stdin, int(-BAD_HANDLE)), r)
        })
    }

    /// Reads from the stream of `d` with the function `stream` of [`Wasi::read_stream`], but first what was read ahead.
    fn read_ahead(&mut self, b: &mut Steps, d: &Expr, at: &Expr, n: &Expr, stream: FuncId, until: Expr) -> Expr {
        let read = call(stream, vec![sub(field(d, IN), int(1)), at.clone(), n.clone(), until]);
        let read = ne0(field(d, IN), read, int(-NOT_CONNECTED), Ty::I64);
        let ahead = b.branch(|b| {
            let (list, from, many) = (b.set(field(d, AHEAD)), b.set(field(d, FROM)), b.set(field(d, MANY)));
            let left = b.set(sub(many.clone(), from.clone()));
            let k = b.set(word(lt(left.clone(), n.clone()), left.clone(), n.clone()));
            let first = b.set(add(list.clone(), from.clone()));
            b.run(call(self.fns.copy_bytes(), vec![at.clone(), first.clone(), add(first, k.clone())]));
            b.run(set_field(d, FROM, add(from, k.clone())));
            let free = self.free_list(list, many);
            let free = b.branch(|b| {
                b.run(free);
                set_field(d, AHEAD, int(0))
            });
            b.run(if1(eq(left, k.clone()), free));
            k
        });
        let some = ne0(field(d, AHEAD), ahead, self.wrong(b, d, read), Ty::I64);
        ne0(n.clone(), some, int(0), Ty::I64)
    }

    /// Where [`INPUT`] is, with its stream in it.
    fn input(&mut self, b: &mut Steps) -> Expr {
        let d = int(self.t().input);
        let stream = self.stream(0);
        b.run(set_field(&d, IN, add(stream, int(1))));
        d
    }

    /// `two.write(file, at, n)`: the same for `fd_write`.
    pub(super) fn write2(&mut self) -> FuncId {
        self.func("two.write", 3, Ty::I64, |w, b, _| {
            let [d, at, n] = [0, 1, 2].map(|i| b.p(i));
            let t = w.t();
            let mut r = int(-BAD_HANDLE);
            if t.files {
                let file = b.branch(|b| {
                    let at_end = b.branch(|b| w.append(b, &d, &at, &n));
                    let there = b.branch(|b| {
                        let from = b.set(field(&d, AT));
                        let write = b.branch(|b| {
                            let k = b.set(word(lt(n.clone(), int(PIECE)), n.clone(), int(PIECE)));
                            let args = vec![field(&d, RESOURCE), at.clone(), k, from.clone(), w.ret(0)];
                            b.run(w.wasi("filesystem/types", "[method]descriptor.write", args));
                            let e = w.file_result(b, 8);
                            let some = b.branch(|b| {
                                let done = b.set(load(w.ret(8)));
                                b.run(set_field(&d, AT, add(from.clone(), done.clone())));
                                done
                            });
                            w.then(e, some)
                        });
                        word(lt(int(LAST_PLACE), from), int(-TOO_LARGE), write)
                    });
                    let write = ne0(and(field(&d, FLAGS), APPENDS), at_end, there, Ty::I64);
                    ne0(and(field(&d, FLAGS), TO_WRITE), write, int(-BAD_HANDLE), Ty::I64)
                });
                r = word(w.is_kind(&d, A_FILE), file, r);
            }
            if t.tcp {
                let stream = w.write_stream("two.send_some", To::Connection, RESET);
                let tcp = b.branch(|b| {
                    let until = b.set(call(w.until(), vec![d.clone(), int(WRITES)]));
                    let write = b.branch(|b| {
                        let full = b.branch(|b| {
                            b.set(call(w.takes(), vec![d.clone()]));
                            Expr::Unit
                        });
                        b.run(ne0(field(&d, MOST), Expr::Unit, full, Ty::Unit));
                        let done = b.set(call(stream, vec![sub(field(&d, OUT), int(1)), at.clone(), n.clone(), until.clone()]));
                        let left = set_field(&d, FLAGS, or(field(&d, FLAGS), LEFT));
                        b.run(if1(lt(int(0), done.clone()), left));
                        done
                    });
                    let open = both(lt(int(0), field(&d, OUT)), is(&and(field(&d, FLAGS), SHUT), 0));
                    word(open, write, int(-BROKEN))
                });
                r = word(w.is_kind(&d, TCP), tcp, r);
            }
            for which in [2, 1] {
                let stream = if t.streams[which as usize] {
                    let f = w.write_stream("two.write_stream", To::Output, FAILED);
                    let stream = w.stream(which);
                    call(f, vec![stream, at.clone(), n.clone(), int(-1)])
                } else {
                    int(-BAD_HANDLE)
                };
                r = word(is(&d, which), stream, r);
            }
            // A text of the host has no number.
            word(lt(d, int(1)), int(-BAD_HANDLE), r)
        })
    }

    /// Writes to the end of the file `d`, and its place is the end of that then. Each time through a new stream: there are hosts for which a stream
    /// goes on where it began, and not at the end that the file has by now.
    fn append(&mut self, b: &mut Steps, d: &Expr, at: &Expr, n: &Expr) -> Expr {
        let write = self.write_stream("two.append", To::File, FAILED);
        let from = b.set(call(self.size2(), vec![field(d, RESOURCE)]));
        let there = b.branch(|b| {
            b.run(self.wasi("filesystem/types", "[method]descriptor.append-via-stream", vec![field(d, RESOURCE), self.ret(0)]));
            let e = self.file_result(b, 4);
            let some = b.branch(|b| {
                let stream = b.set(load32(self.ret(4)));
                let done = b.set(call(write, vec![stream.clone(), at.clone(), n.clone(), int(-1)]));
                b.run(self.drop_resource("io/streams", "output-stream", stream));
                b.run(if1(lt(int(0), done.clone()), set_field(d, AT, add(from.clone(), done.clone()))));
                done
            });
            self.then(e, some)
        });
        let failed = call(self.error(), vec![sub(int(0), from.clone())]);
        let there = word(lt(int(LAST_PLACE), from.clone()), int(-TOO_LARGE), there);
        word(lt(from, int(0)), failed, there)
    }

    // ----- Handles -----

    fn is_kind(&self, d: &Expr, kind: i64) -> Expr {
        eq(field(d, KIND), int(MAGIC + kind))
    }

    /// Where the fields of the handle `h` of the program are, which is one from [`FILES`] up to [`BLOCKS`].
    pub(super) fn behind(&self, h: &Expr) -> Expr {
        load(add(load(self.cell(place::TABLE)), sub(h.clone(), int(NUMBERS))))
    }

    /// The handle for `d`: where it is in the table, which is a multiple of 8, and [`NUMBERS`].
    pub(super) fn handle(&self, d: &Expr) -> Expr {
        add(field(d, PLACE), int(NUMBERS))
    }

    /// `two.behind(n)`: the same as [`Wasi::behind`] for a number that may be any from 0 on, or 0 if there is no such handle.
    fn behind_any(&mut self) -> FuncId {
        self.func("two.behind", 1, Ty::I64, |w, b, _| {
            let n = b.p(0);
            let at = b.set(sub(n.clone(), int(NUMBERS)));
            let inside = both(le(int(0), at.clone()), lt(at.clone(), load(w.cell(place::ROOM))));
            let some = b.branch(|b| {
                // One that is free has an odd number.
                let d = b.set(w.behind(&n));
                ne0(and(d.clone(), 1), int(0), d, Ty::I64)
            });
            word(both(inside, is(&and(at, 7), 0)), some, int(0))
        })
    }

    /// `two.new(kind, resource)`: a handle with nothing else.
    fn new_handle(&mut self) -> FuncId {
        // `two.link(table, from, end)`: makes the places between `from` and `end` free. Each has the next one with 1 added, and the last one -1.
        let link = self.func("two.link", 3, Ty::Unit, |_, b, me| {
            let [table, from, end] = [0, 1, 2].map(|i| b.p(i));
            let next = b.set(add(from.clone(), int(8)));
            let after = word(lt(next.clone(), end.clone()), add(from.clone(), int(9)), int(-1));
            b.run(store(add(table.clone(), from), after));
            if1(lt(next.clone(), end.clone()), call(me, vec![table, next, end]))
        });
        let grow = self.func("two.grow", 0, Ty::Unit, |w, b, _| {
            let (table, room) = (w.cell(place::TABLE), w.cell(place::ROOM));
            let (old, had) = (b.set(load(table.clone())), b.set(load(room.clone())));
            let has = b.set(ne0(had.clone(), mul(had.clone(), int(2)), int(64), Ty::I64));
            let new = b.set(add(call(w.fns.str_with_cap(), vec![has.clone()]), int(STR_BYTES)));
            let copy = b.branch(|b| {
                b.run(call(w.fns.copy(), vec![new.clone(), old.clone(), add(old.clone(), had.clone())]));
                call(w.fns.str_drop(), vec![sub(old.clone(), int(STR_BYTES))])
            });
            b.run(ne0(had.clone(), copy, Expr::Unit, Ty::Unit));
            b.run(call(link, vec![new.clone(), had.clone(), has.clone()]));
            b.run(store(table, new));
            b.run(store(room, has));
            store(w.cell(place::FREE), add(had, int(1)))
        });
        self.func("two.new", 2, Ty::I64, |w, b, _| {
            let d = b.set(add(call(w.fns.str_with_cap(), vec![int(SIZE)]), int(STR_BYTES)));
            b.run(prim(PrimOp::Fill64, vec![d.clone(), int(SIZE / 8), int(0)]));
            b.run(set_field(&d, KIND, add(int(MAGIC), b.p(0))));
            b.run(set_field(&d, COUNT, int(1)));
            b.run(set_field(&d, RESOURCE, b.p(1)));
            let free = w.cell(place::FREE);
            b.run(if_(lt(int(0), load(free.clone())), Expr::Unit, call(grow, vec![]), Ty::Unit));
            let at = b.set(sub(load(free.clone()), int(1)));
            let slot = b.set(add(load(w.cell(place::TABLE)), at.clone()));
            b.run(store(free, load(slot.clone())));
            b.run(store(slot, d.clone()));
            b.run(set_field(&d, PLACE, at));
            d
        })
    }

    /// Takes `d` out of the table: from now on its number is that of nothing, and later of another.
    fn release(&mut self, d: &Expr) -> Expr {
        let f = self.func("two.release", 1, Ty::Unit, |w, b, _| {
            let at = b.set(field(&b.p(0), PLACE));
            let free = w.cell(place::FREE);
            b.run(store(add(load(w.cell(place::TABLE)), at.clone()), load(free.clone())));
            store(free, add(at, int(1)))
        });
        call(f, vec![d.clone()])
    }

    fn close2(&mut self) -> FuncId {
        self.func("two.close", 1, Ty::I64, |w, b, _| {
            let d = b.p(0);
            let t = w.t();
            let left = b.set(sub(field(&d, COUNT), int(1)));
            b.run(set_field(&d, COUNT, left.clone()));
            let end = b.branch(|b| {
                b.run(w.release(&d));
                // The resource in a field that has 1 added.
                let child = |w: &mut Wasi, at: i64, module: &str, resource: &str| {
                    let drop = w.drop_resource(module, resource, sub(field(&d, at), int(1)));
                    ne0(field(&d, at), drop, Expr::Unit, Ty::Unit)
                };
                let mut later = int(0);
                if t.files {
                    let drop = b.branch(|b| {
                        b.run(child(w, IN, "filesystem/types", "directory-entry-stream"));
                        let name = w.free_list(field(&d, NAME), field(&d, NAME));
                        b.run(name);
                        w.drop_resource("filesystem/types", "descriptor", field(&d, RESOURCE))
                    });
                    b.run(if1(w.is_kind(&d, A_FILE), drop));
                }
                if t.tcp {
                    let drop = b.branch(|b| {
                        b.set(call(w.sweep_all(), vec![]));
                        let free = w.forget(b, &d);
                        b.run(free);
                        b.run(child(w, IN, "io/streams", "input-stream"));
                        let over = b.branch(|b| {
                            b.run(child(w, OUT, "io/streams", "output-stream"));
                            b.run(w.drop_resource("sockets/tcp", "tcp-socket", field(&d, RESOURCE)));
                            int(0)
                        });
                        // The other side does not read. Linux would send the rest behind the back of the program; here, whoever waits or closes
                        // another connection looks after it, and the end of the program.
                        let later = b.branch(|b| {
                            b.run(set_field(&d, IN, int(0)));
                            b.run(set_field(&d, KIND, int(0)));
                            b.run(w.keep(&d, GONE));
                            int(1)
                        });
                        let listed = and(field(&d, FLAGS), LISTED);
                        let settled = ne0(listed, int(0), call(w.settled(), vec![d.clone()]), Ty::I64);
                        ne0(settled, over, later, Ty::I64)
                    });
                    later = b.set(word(w.is_kind(&d, TCP), drop, int(0)));
                }
                if t.udp {
                    let drop = b.branch(|b| {
                        let free = w.forget(b, &d);
                        b.run(free);
                        b.run(child(w, IN, "sockets/udp", "incoming-datagram-stream"));
                        b.run(child(w, OUT, "sockets/udp", "outgoing-datagram-stream"));
                        w.drop_resource("sockets/udp", "udp-socket", field(&d, RESOURCE))
                    });
                    b.run(if1(w.is_kind(&d, UDP), drop));
                }
                if t.names {
                    let drop = w.drop_resource("sockets/ip-name-lookup", "resolve-address-stream", field(&d, RESOURCE));
                    b.run(if1(w.is_kind(&d, NAMES), drop));
                }
                let free = b.branch(|b| {
                    b.run(set_field(&d, KIND, int(0)));
                    call(w.fns.str_drop(), vec![sub(d.clone(), int(STR_BYTES))])
                });
                b.run(ne0(later, Expr::Unit, free, Ty::Unit));
                int(0)
            });
            ne0(left, int(0), end, Ty::I64)
        })
    }

    // ----- Files -----

    /// `two.{name}(file, ..)`: what `then` does with the resource of a file or directory. `wrong`: the error for a handle that is none.
    fn of_file(&mut self, name: &str, params: usize, wrong: i64, then: impl FnOnce(&mut Wasi, &mut Steps, Expr) -> Expr) -> FuncId {
        let resource = self.func("two.resource", 1, Ty::I64, |w, b, _| {
            let d = b.p(0);
            let i = b.set(sub(d.clone(), int(FIRST_HANDLE)));
            let given = load32(add(load(w.cell(place::LIST)), mul(i.clone(), int(12))));
            let own = word(w.is_kind(&d, A_FILE), field(&d, RESOURCE), int(-1));
            word(lt(i.clone(), int(0)), int(-1), word(lt(i, load(w.cell(place::DIRECTORIES))), given, own))
        });
        self.func(&format!("two.{name}"), params, Ty::I64, |w, b, _| {
            if !w.t().files {
                return int(wrong);
            }
            let f = b.set(call(resource, vec![b.p(0)]));
            let body = b.branch(|b| then(w, b, f.clone()));
            word(lt(f, int(0)), int(wrong), body)
        })
    }

    /// `two.utf8(p, n)`: 1 if the `n` bytes at `p` are UTF-8, else 0.
    fn utf8(&mut self) -> FuncId {
        // `two.more(p, end, k)`: whether `k` bytes from 0x80 to 0xBF are at `p`.
        let more = self.func("two.more", 3, Ty::I64, |_, b, me| {
            let [p, end, k] = [0, 1, 2].map(|i| b.p(i));
            let good = both(lt(p.clone(), end.clone()), is(&and(load8(p.clone()), 0xC0), 0x80));
            let next = call(me, vec![add(p, int(1)), end, sub(k.clone(), int(1))]);
            ne0(k, word(good, next, int(0)), int(1), Ty::I64)
        });
        let look = self.func("two.text", 2, Ty::I64, |_, b, me| {
            let (p, end) = (b.p(0), b.p(1));
            let char = b.branch(|b| {
                let first = b.set(load8(p.clone()));
                let second = b.set(word(lt(add(p.clone(), int(1)), end.clone()), byte(&p, 1), int(0)));
                let within = |low: i64, high: i64| both(le(int(low), second.clone()), le(second.clone(), int(high)));
                // How many bytes come after the first; 9 for one that begins nothing, or whose second one makes it too long, a surrogate, or more
                // than there is.
                let three = word(is(&first, 0xE0), word(within(0xA0, 0xBF), int(2), int(9)), int(2));
                let three = word(is(&first, 0xED), word(within(0x80, 0x9F), int(2), int(9)), three);
                let four = word(is(&first, 0xF0), word(within(0x90, 0xBF), int(3), int(9)), int(3));
                let four = word(is(&first, 0xF4), word(within(0x80, 0x8F), int(3), int(9)), four);
                let four = word(lt(first.clone(), int(0xF5)), four, int(9));
                let some = word(lt(first.clone(), int(0xE0)), int(1), word(lt(first.clone(), int(0xF0)), three, four));
                let some = word(lt(first.clone(), int(0xC2)), int(9), some);
                let k = b.set(word(lt(first, int(0x80)), int(0), some));
                let good = call(more, vec![add(p.clone(), int(1)), end.clone(), k.clone()]);
                let next = call(me, vec![add(p.clone(), add(k.clone(), int(1))), end.clone()]);
                word(is(&k, 9), int(0), ne0(good, next, int(0), Ty::I64))
            });
            word(lt(p.clone(), end.clone()), char, int(1))
        });
        self.func("two.utf8", 2, Ty::I64, |_, b, _| call(look, vec![b.p(0), add(b.p(0), b.p(1))]))
    }

    /// `body`, or the error for a path of `n` bytes at `at` that is not UTF-8, which no host takes.
    fn of_text(&mut self, at: Expr, n: Expr, body: Expr) -> Expr {
        ne0(call(self.utf8(), vec![at, n]), body, int(one::NOT_TEXT), Ty::I64)
    }

    fn on_path2(&mut self, name: &str) -> FuncId {
        self.of_file(name, 3, one::NOT_A_DIRECTORY, |w, b, f| {
            let body = b.branch(|b| {
                b.run(w.wasi("filesystem/types", &format!("[method]descriptor.{name}"), vec![f, b.p(1), b.p(2), w.ret(0)]));
                w.file_result(b, 1)
            });
            w.of_text(b.p(1), b.p(2), body)
        })
    }

    /// `path_link(from, follow, at, n, to_dir, to, to_n)`
    fn link2(&mut self) -> FuncId {
        self.two_paths("link-at", 7, 2, 4)
    }

    /// `path_rename(from, at, n, to_dir, to, to_n)`
    fn rename2(&mut self) -> FuncId {
        self.two_paths("rename-at", 6, 1, 3)
    }

    /// `first`, `second`: the parameters where the first path and the second directory are.
    fn two_paths(&mut self, name: &str, params: usize, first: u32, second: u32) -> FuncId {
        let other = self.of_file("itself", 1, 0, |_, _, f| add(f, int(1)));
        self.of_file(name, params, one::NOT_A_DIRECTORY, |w, b, f| {
            let to = b.set(call(other, vec![b.p(second)]));
            let body = b.branch(|b| {
                let mut args: Vec<Expr> = (0..params as u32).map(|i| b.p(i)).collect();
                args[0] = f;
                args[second as usize] = sub(to.clone(), int(1));
                args.push(w.ret(0));
                b.run(w.wasi("filesystem/types", &format!("[method]descriptor.{name}"), args));
                w.file_result(b, 1)
            });
            let body = w.of_text(b.p(second + 1), b.p(second + 2), body);
            let body = w.of_text(b.p(first), b.p(first + 1), body);
            ne0(to, body, int(one::NOT_A_DIRECTORY), Ty::I64)
        })
    }

    /// `path_readlink(dir, at, n, to, size, out)`
    fn readlink2(&mut self) -> FuncId {
        self.of_file("readlink", 6, one::NOT_A_DIRECTORY, |w, b, f| {
            let body = b.branch(|b| {
                b.run(w.wasi("filesystem/types", "[method]descriptor.readlink-at", vec![f, b.p(1), b.p(2), w.ret(0)]));
                let e = w.file_result(b, 4);
                let some = b.branch(|b| {
                    let n = w.take_bytes(b, 4, b.p(3), b.p(4));
                    b.run(store32(b.p(5), n));
                    int(0)
                });
                ne0(e.clone(), e, some, Ty::I64)
            });
            w.of_text(b.p(1), b.p(2), body)
        })
    }

    /// `path_open(dir, follow, at, n, how, rights, below, flags, out)`. The flags of paths and of opening are those of preview 1.
    fn open2(&mut self) -> FuncId {
        self.of_file("open", 9, one::NOT_A_DIRECTORY, |w, b, f| {
            const DIRECTORY: i64 = 2;
            const RIGHT_TO_READ: i64 = 1 << 1;
            const RIGHT_TO_WRITE: i64 = 1 << 6;
            const APPEND: i64 = 1;
            // Flags of a descriptor. Below a directory with the last one names can be made and removed.
            const READ: i64 = 1;
            const WRITE: i64 = 2;
            const CHANGE: i64 = 32;
            let new = w.new_handle();
            let body = b.branch(|b| {
                let rights = b.p(5);
                let bit = |of: i64, to: i64| ne0(and(rights.clone(), of), int(to), int(0), Ty::I64);
                let directory = b.set(and(b.p(4), DIRECTORY));
                let how =
                    b.set(ne0(directory.clone(), int(READ | CHANGE), add(bit(RIGHT_TO_READ, READ), bit(RIGHT_TO_WRITE, WRITE)), Ty::I64));
                let open = |w: &mut Wasi, b: &mut Steps, how: Expr| {
                    let args = vec![f.clone(), b.p(1), b.p(2), b.p(3), b.p(4), how, w.ret(0)];
                    b.run(w.wasi("filesystem/types", "[method]descriptor.open-at", args));
                    w.file_result(b, 4)
                };
                let e = open(w, b, how.clone());
                // A directory of a host that lets nobody write there.
                let again = b.branch(|b| open(w, b, int(READ)));
                let e = b.set(word(both(lt(int(0), directory), lt(int(0), e.clone())), again, e));
                let some = b.branch(|b| {
                    let d = b.set(call(new, vec![int(A_FILE), load32(w.ret(4))]));
                    let mode = |of: i64, to: i64| ne0(and(how.clone(), of), int(to), int(0), Ty::I64);
                    let mode = add(mode(READ, TO_READ), mode(WRITE, TO_WRITE));
                    b.run(set_field(&d, FLAGS, add(mode, ne0(and(b.p(7), APPEND), int(APPENDS), int(0), Ty::I64))));
                    b.run(store32(b.p(8), d));
                    int(0)
                });
                ne0(e.clone(), e, some, Ty::I64)
            });
            // WASI 0.2 cannot open a pipe without waiting for who has the other end, and hosts call it one or say that they do not know.
            const AT_ONCE: i64 = 4;
            const UNKNOWN: i64 = 0;
            const PIPE: i64 = 4;
            let look = b.branch(|b| {
                b.run(w.wasi("filesystem/types", "[method]descriptor.stat-at", vec![f.clone(), b.p(1), b.p(2), b.p(3), w.ret(0)]));
                let kind = b.set(load8(w.ret(8)));
                let pipe = word(either(is(&kind, UNKNOWN), is(&kind, PIPE)), int(1), int(0));
                ne0(load8(w.ret(0)), int(0), pipe, Ty::I64)
            });
            let waits = ne0(and(b.p(7), AT_ONCE), look, int(0), Ty::I64);
            let body = ne0(waits, int(one::INVALID), body, Ty::I64);
            w.of_text(b.p(2), b.p(3), body)
        })
    }

    /// `two.size(resource)`: how long a file is, or minus the error of preview 1.
    fn size2(&mut self) -> FuncId {
        self.func("two.size", 1, Ty::I64, |w, b, _| {
            b.run(w.wasi("filesystem/types", "[method]descriptor.stat", vec![b.p(0), w.ret(0)]));
            let e = w.file_result(b, 8);
            ne0(e.clone(), sub(int(0), e), load(w.ret(8 + 16)), Ty::I64)
        })
    }

    /// `fd_seek(file, by, from, out)`
    fn seek2(&mut self) -> FuncId {
        self.of_file("seek", 4, one::NO_PLACE, |w, b, f| {
            let [d, by, from] = [0, 1, 2].map(|i| b.p(i));
            let here = field(&d, AT);
            let end = call(w.size2(), vec![f]);
            let start = b.set(ne0(from.clone(), word(is(&from, 1), here, word(is(&from, 2), end, int(-one::INVALID))), int(0), Ty::I64));
            let to = b.set(add(start.clone(), by));
            let set = b.branch(|b| {
                b.run(set_field(&d, AT, to.clone()));
                b.run(store(b.p(3), to.clone()));
                int(0)
            });
            let there = both(le(int(0), to.clone()), le(to, int(LAST_PLACE)));
            word(lt(start.clone(), int(0)), sub(int(0), start), word(there, set, int(one::INVALID)))
        })
    }

    /// `fd_fdstat_get(file, to)`: the kind, and every right.
    fn kind2(&mut self) -> FuncId {
        self.of_file("kind", 2, one::BAD_FILE, |w, b, f| {
            b.run(w.wasi("filesystem/types", "[method]descriptor.get-type", vec![f, w.ret(0)]));
            let e = w.file_result(b, 1);
            let some = b.branch(|b| {
                b.run(store8(b.p(1), w.file_kind(w.ret(1))));
                b.run(store(add(b.p(1), int(16)), int(-1)));
                int(0)
            });
            ne0(e.clone(), e, some, Ty::I64)
        })
    }

    /// The kind of preview 1 for the `descriptor-type` at `from`.
    fn file_kind(&self, from: Expr) -> Expr {
        load8(add(int(self.t().tables + FILE_ERRORS.len() as i64), and(load8(from), 7)))
    }

    /// `fd_filestat_get(file, to)`
    fn stat2(&mut self) -> FuncId {
        let of_file = self.t().files.then(|| {
            self.of_file("stat", 2, one::BAD_FILE, |w, b, f| {
                let (stat, hash) = ("[method]descriptor.stat", "[method]descriptor.metadata-hash");
                w.describe(b, b.p(1), [(stat, vec![f.clone()]), (hash, vec![f])])
            })
        });
        self.func("two.stat_any", 2, Ty::I64, |w, b, _| {
            // Of the others nothing is known but what they are.
            const A_SOCKET: i64 = 6;
            let (d, to) = (b.p(0), b.p(1));
            let other = b.branch(|b| {
                b.run(prim(PrimOp::Fill64, vec![to.clone(), int(8), int(0)]));
                let socket = both(le(int(FIRST_HANDLE), d.clone()), either(w.is_kind(&d, TCP), w.is_kind(&d, UDP)));
                b.run(store8(add(to.clone(), int(16)), word(socket, int(A_SOCKET), int(0))));
                int(0)
            });
            let Some(f) = of_file else { return other };
            // The directories of the host have small numbers.
            let given = lt(d.clone(), add(load(w.cell(place::DIRECTORIES)), int(FIRST_HANDLE)));
            let file = both(le(int(FIRST_HANDLE), d.clone()), either(given, w.is_kind(&d, A_FILE)));
            word(file, call(f, vec![d, to]), other)
        })
    }

    /// `path_filestat_get(dir, follow, at, n, to)`
    fn stat_at2(&mut self) -> FuncId {
        self.of_file("stat_at", 5, one::NOT_A_DIRECTORY, |w, b, f| {
            let args = vec![f, b.p(1), b.p(2), b.p(3)];
            let (stat, hash) = ("[method]descriptor.stat-at", "[method]descriptor.metadata-hash-at");
            let body = b.branch(|b| w.describe(b, b.p(4), [(stat, args.clone()), (hash, args)]));
            w.of_text(b.p(2), b.p(3), body)
        })
    }

    /// Asks for a `descriptor-stat` and a `metadata-hash-value`, and writes the `filestat` of preview 1 to `to`. The hash stands for the numbers of
    /// the device and the file: it is the same for one file, and two files have different ones.
    fn describe(&mut self, b: &mut Steps, to: Expr, [stat, hash]: [(&str, Vec<Expr>); 2]) -> Expr {
        // `two.time(p)`: the nanoseconds since 1970 of the `option<datetime>` at `p`, or 0.
        let time = self.func("two.time", 1, Ty::I64, |_, b, _| {
            const LAST: i64 = i64::MAX / NS - 1;
            let p = b.p(0);
            let seconds = b.set(load(add(p.clone(), int(8))));
            let fits = both(le(int(-1 << 31), seconds.clone()), le(seconds.clone(), int(LAST)));
            let ns = add(mul(seconds, int(NS)), load32(add(p.clone(), int(16))));
            ne0(load8(p), word(fits, ns, int(i64::MAX)), int(0), Ty::I64)
        });
        let ask = |w: &mut Wasi, b: &mut Steps, (name, mut args): (&str, Vec<Expr>)| {
            args.push(w.ret(0));
            b.run(w.wasi("filesystem/types", name, args));
            w.file_result(b, 8)
        };
        let e = ask(self, b, stat);
        let some = b.branch(|b| {
            let put = |at: i64, v: Expr| store(add(to.clone(), int(at)), v);
            b.run(store8(add(to.clone(), int(16)), self.file_kind(self.ret(8))));
            b.run(put(24, load(self.ret(16)))); // links
            b.run(put(32, load(self.ret(24)))); // size
            for i in 0..3 {
                b.run(put(40 + 8 * i, call(time, vec![self.ret(32 + 24 * i)])));
            }
            let e = ask(self, b, hash);
            b.run(put(0, load(self.ret(16))));
            b.run(put(8, load(self.ret(8))));
            e
        });
        ne0(e.clone(), e, some, Ty::I64)
    }

    /// `two.directories()`: asks for the directories, once.
    fn directories(&mut self) -> FuncId {
        self.func("two.directories", 0, Ty::Unit, |w, b, _| {
            let ask = b.branch(|b| {
                b.run(w.wasi("filesystem/preopens", "get-directories", vec![w.ret(0)]));
                b.run(store(w.cell(place::LIST), load32(w.ret(0))));
                let n = b.set(load32(w.ret(4)));
                b.run(store(w.cell(place::DIRECTORIES), word(lt(n.clone(), int(MOST_DIRECTORIES)), n, int(MOST_DIRECTORIES))));
                store(w.cell(place::ASKED), int(1))
            });
            ne0(load(w.cell(place::ASKED)), Expr::Unit, ask, Ty::Unit)
        })
    }

    /// `fd_prestat_get(file, out)`: the length of its name, behind four bytes.
    fn directory2(&mut self) -> FuncId {
        self.func("two.directory", 2, Ty::I64, |w, b, _| {
            b.run(call(w.directories(), vec![]));
            let i = b.set(sub(b.p(0), int(FIRST_HANDLE)));
            let some = b.branch(|b| {
                b.run(store32(add(b.p(1), int(4)), load32(add(load(w.cell(place::LIST)), add(mul(i.clone(), int(12)), int(8))))));
                int(0)
            });
            word(lt(i.clone(), load(w.cell(place::DIRECTORIES))), some, int(one::BAD_FILE))
        })
    }

    /// `fd_prestat_dir_name(file, to, n)`
    fn directory_name2(&mut self) -> FuncId {
        self.func("two.directory_name", 3, Ty::I64, |w, b, _| {
            let entry = add(load(w.cell(place::LIST)), mul(sub(b.p(0), int(FIRST_HANDLE)), int(12)));
            let name = b.set(load32(add(entry, int(4))));
            b.run(call(w.fns.copy_bytes(), vec![b.p(1), name.clone(), add(name, b.p(2))]));
            int(0)
        })
    }

    /// `two.entries(h, to, n)`: the next entries of a directory as Linux writes them, at most `n` bytes.
    fn entries2(&mut self) -> FuncId {
        const HEAD: i64 = 19;
        // `two.next(d)`: 1 when there is an entry in the handle, 0 at the end, or minus the error of preview 1.
        let next = self.func("two.next", 1, Ty::I64, |w, b, _| {
            let d = b.p(0);
            let args = vec![sub(field(&d, IN), int(1)), w.ret(0)];
            let look = b.branch(|b| {
                b.run(w.wasi("filesystem/types", "[method]directory-entry-stream.read-directory-entry", args));
                let e = w.file_result(b, 4);
                let some = b.branch(|b| {
                    b.run(set_field(&d, TYPE, w.file_kind(w.ret(8))));
                    b.run(set_field(&d, NAME, load32(w.ret(12))));
                    b.run(set_field(&d, LENGTH, load32(w.ret(16))));
                    int(1)
                });
                ne0(e.clone(), sub(int(0), e), ne0(load8(w.ret(4)), some, int(0), Ty::I64), Ty::I64)
            });
            let before = b.branch(|b| {
                let e = b.set(field(&d, WRONG));
                b.run(set_field(&d, WRONG, int(0)));
                e
            });
            ne0(field(&d, WRONG), before, ne0(field(&d, NAME), int(1), look, Ty::I64), Ty::I64)
        });
        // `two.fill(d, from, to, end)`: writes entries from `to` on. Returns where they end, or minus an error of Linux if there is none.
        let fill = self.func("two.fill", 4, Ty::I64, |w, b, me| {
            let [d, from, to, end] = [0, 1, 2, 3].map(|i| b.p(i));
            let found = b.set(call(next, vec![d.clone()]));
            let first = eq(from.clone(), to.clone());
            let error = call(w.error(), vec![sub(int(0), found.clone())]);
            let later = b.branch(|b| {
                b.run(set_field(&d, WRONG, found.clone()));
                to.clone()
            });
            let error = word(first.clone(), error, later);
            let some = b.branch(|b| {
                let n = b.set(field(&d, LENGTH));
                let size = b.set(and(add(n.clone(), int(HEAD + 1 + 7)), -8));
                let after = b.set(add(to.clone(), size.clone()));
                let put = b.branch(|b| {
                    let name = b.set(field(&d, NAME));
                    // Nobody numbers the entries: it is enough that it is not 0, which is none for some.
                    b.run(store(to.clone(), int(1)));
                    b.run(store(add(to.clone(), int(8)), int(0)));
                    b.run(prim(PrimOp::Store16, vec![add(to.clone(), int(16)), size]));
                    let kind = load8(add(int(w.errors + ERRORS.len() as i64), and(field(&d, TYPE), 7)));
                    b.run(store8(add(to.clone(), int(18)), kind));
                    let text = add(to.clone(), int(HEAD));
                    b.run(call(w.fns.copy_bytes(), vec![text.clone(), name.clone(), add(name.clone(), n.clone())]));
                    b.run(store8(add(text, n.clone()), int(0)));
                    let free = w.free_list(name, n);
                    b.run(free);
                    b.run(set_field(&d, NAME, int(0)));
                    call(me, vec![d.clone(), from.clone(), after.clone(), end.clone()])
                });
                word(le(after, end), put, word(first, int(-INVALID), to.clone()))
            });
            word(lt(found.clone(), int(0)), error, ne0(found, some, to, Ty::I64))
        });
        self.func("two.entries", 3, Ty::I64, |w, b, _| {
            let (h, to, n) = (b.p(0), b.p(1), b.p(2));
            let read = b.branch(|b| {
                let d = b.set(w.file(h.clone()));
                let open = b.branch(|b| {
                    b.run(w.wasi("filesystem/types", "[method]descriptor.read-directory", vec![field(&d, RESOURCE), w.ret(0)]));
                    let e = w.file_result(b, 4);
                    let keep = set_field(&d, IN, add(load32(w.ret(4)), int(1)));
                    b.run(ne0(e.clone(), Expr::Unit, keep, Ty::Unit));
                    e
                });
                let e = b.set(ne0(field(&d, IN), int(0), open, Ty::I64));
                let some = b.branch(|b| {
                    let end = b.set(call(fill, vec![d.clone(), to.clone(), to.clone(), add(to.clone(), n)]));
                    word(lt(end.clone(), int(0)), end.clone(), sub(end, to))
                });
                let read = w.then(e, some);
                word(w.is_kind(&d, A_FILE), read, int(-NOT_A_DIRECTORY))
            });
            // Neither a standard stream nor a text of the host.
            word(both(le(int(FILES), h.clone()), lt(h, int(BLOCKS))), read, int(-NOT_A_DIRECTORY))
        })
    }

    /// The arguments or the environment in one piece, each with a zero at its end.
    pub(super) fn text2(&mut self, name: &str, what: &str) -> FuncId {
        // `two.length(p, end, n)`: `n`, the bytes of the texts in a list, and one more for each.
        let length = self.func("two.length", 3, Ty::I64, |_, b, me| {
            let [p, end, n] = [0, 1, 2].map(|i| b.p(i));
            let more = add(n.clone(), add(load32(add(p.clone(), int(4))), int(1)));
            word(lt(p.clone(), end.clone()), call(me, vec![add(p, int(8)), end, more]), n)
        });
        // `two.join(p, end, to, after, other)`: moves them to `to`, with the byte `after` or `other` behind each by turns.
        let join = self.func("two.join", 5, Ty::Unit, |w, b, me| {
            let [p, end, to, after, other] = [0, 1, 2, 3, 4].map(|i| b.p(i));
            let one = b.branch(|b| {
                let (text, n) = (b.set(load32(p.clone())), b.set(load32(add(p.clone(), int(4)))));
                let copy = call(w.fns.copy_bytes(), vec![to.clone(), text.clone(), add(text.clone(), n.clone())]);
                b.run(ne0(n.clone(), copy, Expr::Unit, Ty::Unit));
                b.run(store8(add(to.clone(), n.clone()), after.clone()));
                let free = w.free_list(text, n.clone());
                b.run(free);
                call(me, vec![add(p.clone(), int(8)), end.clone(), add(to, add(n, int(1))), other, after])
            });
            if1(lt(p, end), one)
        });
        let (host, texts, between) = match what {
            "args" => ("get-arguments", 1, 0),
            _ => ("get-environment", 2, i64::from(b'=')),
        };
        self.func(name, 0, Ty::I64, |w, b, _| {
            b.run(w.wasi("cli/environment", host, vec![w.ret(0)]));
            let (list, n) = (b.set(load32(w.ret(0))), b.set(load32(w.ret(4))));
            let end = b.set(add(list.clone(), mul(n.clone(), int(8 * texts))));
            let size = b.set(call(length, vec![list.clone(), end.clone(), int(0)]));
            let block = b.set(call(w.fns.str_with_cap(), vec![add(size.clone(), int(TEXT - STR_BYTES))]));
            let at = b.set(add(block.clone(), int(TEXT)));
            b.run(call(join, vec![list.clone(), end, at.clone(), int(between), int(0)]));
            let free = w.free_list(list, n);
            b.run(free);
            b.run(store(add(block.clone(), int(FILE)), int(-1)));
            b.run(store(add(block.clone(), int(NEXT)), at.clone()));
            b.run(store(add(block.clone(), int(END)), add(at, size)));
            add(block, int(BLOCKS))
        })
    }

    // ----- Sockets -----

    /// `two.socket(h, kind)`: what is behind the handle `h` if it is a socket of this kind, or of any for 0; else minus an error.
    fn is_socket(&mut self) -> FuncId {
        self.func("two.is_socket", 2, Ty::I64, |w, b, _| {
            let (h, kind) = (b.p(0), b.p(1));
            let inside = both(le(int(FILES), h.clone()), lt(h.clone(), int(BLOCKS)));
            let inside = b.set(word(inside, int(1), int(0)));
            let d = b.set(ne0(inside.clone(), w.behind(&h), int(0), Ty::I64));
            let any = either(w.is_kind(&d, TCP), either(w.is_kind(&d, UDP), w.is_kind(&d, NAMES)));
            let good = if_(is(&kind, 0), any, eq(field(&d, KIND), add(int(MAGIC), kind.clone())), Ty::Bool);
            ne0(inside, word(good, d.clone(), int(-NO_SOCKET)), int(-NO_SOCKET), Ty::I64)
        })
    }

    /// Does what `then` says with a socket.
    fn with_socket(&mut self, b: &mut Steps, h: Expr, kind: i64, then: impl FnOnce(&mut Wasi, &mut Steps, Expr) -> Expr) -> Expr {
        let d = b.set(call(self.is_socket(), vec![h, int(kind)]));
        let body = b.branch(|b| then(self, b, d.clone()));
        word(lt(d.clone(), int(0)), d, body)
    }

    fn network(&mut self) -> Expr {
        let f = self.func("two.network", 0, Ty::I64, |w, b, _| {
            let at = w.cell(place::NETWORK);
            let get = b.branch(|b| {
                let new = b.set(add(w.wasi("sockets/instance-network", "instance-network", vec![]), int(1)));
                b.run(store(at.clone(), new.clone()));
                new
            });
            sub(ne0(load(at.clone()), load(at), get, Ty::I64), int(1))
        });
        call(f, vec![])
    }

    /// `Socket(family, kind, 0)`
    fn socket2(&mut self) -> FuncId {
        self.func("two.socket", 3, Ty::I64, |w, b, _| {
            let six = b.set(word(is(&b.p(0), 10), int(1), int(0)));
            const AT_ONCE_FROM_THE_START: i64 = 0o4000;
            const CLOSED_FOR_OTHERS: i64 = 0o2_000_000;
            let asked = b.p(1);
            let kind = b.set(and(asked.clone(), 15));
            let new = w.new_handle();
            let mut make = |b: &mut Steps, own: i64, name: &str| {
                b.branch(|b| {
                    b.run(w.wasi(&format!("sockets/{name}-create-socket"), &format!("create-{name}-socket"), vec![six.clone(), w.ret(0)]));
                    let e = w.socket_result(b, 4);
                    let some = b.branch(|b| {
                        let d = b.set(call(new, vec![int(own), load32(w.ret(4))]));
                        b.run(set_field(&d, SIX, six.clone()));
                        b.run(set_field(&d, FLAGS, ne0(and(asked.clone(), AT_ONCE_FROM_THE_START), int(AT_ONCE), int(0), Ty::I64)));
                        w.handle(&d)
                    });
                    ne0(e.clone(), e, some, Ty::I64)
                })
            };
            let (tcp, udp) = (make(b, TCP, "tcp"), make(b, UDP, "udp"));
            let some = word(is(&kind, 1), tcp, word(is(&kind, 2), udp, int(-INVALID)));
            let some = ne0(and(asked, !(AT_ONCE_FROM_THE_START | CLOSED_FOR_OTHERS | 15)), int(-INVALID), some, Ty::I64);
            word(either(is(&b.p(0), 2), is(&b.p(0), 10)), some, int(-NO_FAMILY))
        })
    }

    /// The `ip-socket-address` for the `sockaddr` at `a`, as numbers for a call.
    fn address(&self, a: &Expr) -> Vec<Expr> {
        let six = |yes: Expr, no: Expr| word(is(&byte(a, 0), 10), yes, no);
        let mut out = vec![six(int(1), int(0)), port(a, 2), six(int(0), byte(a, 4))];
        for i in 0..8 {
            let four = if i < 3 { byte(a, 5 + i) } else { int(0) };
            out.push(six(port(a, 8 + 2 * i), four));
        }
        out.push(six(load32(add(a.clone(), int(24))), int(0)));
        out
    }

    /// Whether the `sockaddr` at `a` is of the family that the socket `d` is for.
    fn fits(&self, d: &Expr, a: &Expr) -> Expr {
        let six = word(is(&byte(a, 0), 10), int(1), word(is(&byte(a, 0), 2), int(0), int(2)));
        eq(field(d, SIX), six)
    }

    /// `two.given(a, size)`: a copy of the `sockaddr` in the `size` bytes at `a`, or minus an error. It has [`ADDRESS`] bytes, of which those are 0
    /// that its family does not have: nothing behind `size` is read.
    fn given(&mut self) -> FuncId {
        self.func("two.given", 2, Ty::I64, |w, b, _| {
            const FOUR: i64 = 16;
            let (a, size) = (b.p(0), b.p(1));
            let to = w.cell(place::TARGET);
            let word_at = |i: i64| store(add(to.clone(), int(i)), load(add(a.clone(), int(i))));
            let some = b.branch(|b| {
                let family = b.set(load16(a.clone()));
                b.run(word_at(0));
                b.run(word_at(8));
                b.run(store(add(to.clone(), int(16)), int(0)));
                b.run(store32(add(to.clone(), int(24)), int(0)));
                let six = b.branch(|b| {
                    b.run(word_at(16));
                    b.run(store32(add(to.clone(), int(24)), load32(add(a.clone(), int(24)))));
                    to.clone()
                });
                let six = word(lt(size.clone(), int(ADDRESS)), int(-INVALID), six);
                word(is(&family, 2), to.clone(), word(is(&family, 10), six, int(-NO_FAMILY)))
            });
            word(lt(size, int(FOUR)), int(-INVALID), some)
        })
    }

    /// Does what `then` says with the copy of an address, or gives the error.
    fn with_address(&mut self, b: &mut Steps, a: Expr, size: Expr, then: impl FnOnce(&mut Wasi, &mut Steps, Expr) -> Expr) -> Expr {
        let a = b.set(call(self.given(), vec![a, size]));
        let body = b.branch(|b| then(self, b, a.clone()));
        word(lt(a.clone(), int(0)), a, body)
    }

    /// `two.target(a)`: makes this machine of the address of all in such a copy: Linux takes it for that, and WASI refuses it.
    fn target(&mut self) -> FuncId {
        self.func("two.target", 1, Ty::Unit, |_, b, _| {
            let a = b.p(0);
            let none = eq(prim(PrimOp::Or, vec![load(add(a.clone(), int(8))), load(add(a.clone(), int(16)))]), int(0));
            let six = if1(none, store8(add(a.clone(), int(23)), int(1)));
            let four = if1(eq(load32(add(a.clone(), int(4))), int(0)), store32(add(a.clone(), int(4)), int(0x0100_007F)));
            if_(is(&byte(&a, 0), 10), six, four, Ty::Unit)
        })
    }

    /// `two.put(from, to)`: writes the `sockaddr` for the `ip-socket-address` at `from` to `to`, 28 bytes. Returns how many it needs.
    fn put_address(&mut self) -> FuncId {
        self.func("two.put", 2, Ty::I64, |_, b, _| {
            let (from, to) = (b.p(0), b.p(1));
            let at = |i: i64| add(to.clone(), int(i));
            b.run(prim(PrimOp::Fill64, vec![to.clone(), int(3), int(0)]));
            b.run(store32(at(24), int(0)));
            let turned = |b: &mut Steps, v: Expr, i: i64| {
                let v = b.set(v);
                b.run(store8(at(i), div(v.clone(), 256)));
                b.run(store8(at(i + 1), v));
            };
            turned(b, load16(add(from.clone(), int(4))), 2);
            let six = b.branch(|b| {
                b.run(store8(at(0), int(10)));
                for i in 0..8 {
                    turned(b, load16(add(from.clone(), int(12 + 2 * i))), 8 + 2 * i);
                }
                b.run(store32(at(24), load32(add(from.clone(), int(28)))));
                int(28)
            });
            let four = b.branch(|b| {
                b.run(store8(at(0), int(2)));
                for i in 0..4 {
                    b.run(store8(at(4 + i), byte(&from, 6 + i)));
                }
                int(16)
            });
            ne0(load8(from.clone()), six, four, Ty::I64)
        })
    }

    /// `two.finish_{kind}_{name}(resource)`: calls `finish-{name}` until it is done: 0, or minus an error.
    fn finish2(&mut self, kind: &str, name: &str) -> FuncId {
        let (module, ask) = (format!("sockets/{kind}"), format!("[method]{kind}-socket.finish-{name}"));
        self.func(&format!("two.finish_{kind}_{name}"), 1, Ty::I64, |w, b, me| {
            let s = b.p(0);
            b.run(w.wasi(&module, &ask, vec![s.clone(), w.ret(0)]));
            let e = w.socket_result(b, 1);
            let wait = b.branch(|b| {
                let p = w.wasi(&module, &format!("[method]{kind}-socket.subscribe"), vec![s.clone()]);
                b.set(call(w.await2(), vec![p, int(-1)]));
                call(me, vec![s])
            });
            word(is(&e, -AGAIN), wait, e)
        })
    }

    /// `Bind(h, address, size)`. A socket for datagrams gets its two streams then.
    fn bind2(&mut self) -> FuncId {
        self.func("two.bind", 3, Ty::I64, |w, b, _| {
            let (given, size) = (b.p(1), b.p(2));
            let bind = |w: &mut Wasi, b: &mut Steps, d: Expr, a: Expr| {
                let mut bind = |b: &mut Steps, kind: &str| {
                    b.branch(|b| {
                        let s = field(&d, RESOURCE);
                        let mut args = vec![s.clone(), w.network()];
                        args.extend(w.address(&a));
                        args.push(w.ret(0));
                        b.run(w.wasi(&format!("sockets/{kind}"), &format!("[method]{kind}-socket.start-bind"), args));
                        let e = w.socket_result(b, 1);
                        let finish = call(w.finish2(kind, "bind"), vec![s]);
                        b.set(ne0(e.clone(), e, finish, Ty::I64))
                    })
                };
                let tcp = bind(b, "tcp");
                let bound = bind(b, "udp");
                let udp = b.branch(|b| {
                    let e = b.set(bound);
                    let streams = b.branch(|b| {
                        // For the datagrams of everybody.
                        let mut args = vec![field(&d, RESOURCE)];
                        args.resize(14, int(0));
                        args.push(w.ret(0));
                        b.run(w.wasi("sockets/udp", "[method]udp-socket.stream", args));
                        let e = w.socket_result(b, 4);
                        let keep = b.branch(|b| {
                            b.run(set_field(&d, IN, add(load32(w.ret(4)), int(1))));
                            b.run(set_field(&d, OUT, add(load32(w.ret(8)), int(1))));
                            int(0)
                        });
                        ne0(e.clone(), e, keep, Ty::I64)
                    });
                    ne0(e.clone(), e, streams, Ty::I64)
                });
                let any = word(w.is_kind(&d, TCP), tcp, word(w.is_kind(&d, UDP), udp, int(-NO_SOCKET)));
                word(w.fits(&d, &a), any, int(-NO_FAMILY))
            };
            w.with_socket(b, b.p(0), 0, |w, b, d| w.with_address(b, given, size, |w, b, a| bind(w, b, d, a)))
        })
    }

    /// `Connect(h, address, size)`
    fn connect2(&mut self) -> FuncId {
        // `two.connected(d, until, busy)`: ends what was started. `busy`: the error when it is `until` before that.
        let connected = self.func("two.connected", 3, Ty::I64, |w, b, me| {
            let [d, until, busy] = [0, 1, 2].map(|i| b.p(i));
            b.run(w.wasi("sockets/tcp", "[method]tcp-socket.finish-connect", vec![field(&d, RESOURCE), w.ret(0)]));
            let e = w.socket_result(b, 4);
            let some = b.branch(|b| {
                b.run(set_field(&d, IN, add(load32(w.ret(4)), int(1))));
                b.run(set_field(&d, OUT, add(load32(w.ret(8)), int(1))));
                b.run(set_field(&d, STATE, int(OPEN)));
                int(0)
            });
            let p = w.wasi("sockets/tcp", "[method]tcp-socket.subscribe", vec![field(&d, RESOURCE)]);
            let again = call(me, vec![d.clone(), until.clone(), busy.clone()]);
            let wait = w.wait_or(&until, p, again, sub(int(0), busy));
            let failed = b.branch(|b| {
                b.run(set_field(&d, STATE, int(OVER)));
                e.clone()
            });
            ne0(e.clone(), word(is(&e, -AGAIN), wait, failed), some, Ty::I64)
        });
        self.func("two.connect", 3, Ty::I64, |w, b, _| {
            let (given, size) = (b.p(1), b.p(2));
            let connect = |w: &mut Wasi, b: &mut Steps, d: Expr, a: Expr| {
                let until = b.set(call(w.until(), vec![d.clone(), int(WRITES)]));
                let state = b.set(field(&d, STATE));
                let start = b.branch(|b| {
                    b.run(call(w.target(), vec![a.clone()]));
                    let mut args = vec![field(&d, RESOURCE), w.network()];
                    args.extend(w.address(&a));
                    args.push(w.ret(0));
                    b.run(w.wasi("sockets/tcp", "[method]tcp-socket.start-connect", args));
                    let e = w.socket_result(b, 1);
                    b.run(set_field(&d, STATE, ne0(e.clone(), int(OVER), int(CONNECTING), Ty::I64)));
                    ne0(e.clone(), e, call(connected, vec![d.clone(), until.clone(), int(IN_PROGRESS)]), Ty::I64)
                });
                // Nobody listens at the port 0, and there is no way to many at once: WASI takes both for a mistake.
                let start = word(eq(port(&a, 2), int(0)), int(-REFUSED), start);
                let first = byte(&a, 4);
                let many =
                    either(both(le(int(224), first.clone()), lt(first, int(240))), eq(load32(add(a.clone(), int(4))), int(0xFFFF_FFFF)));
                let many = if_(is(&byte(&a, 0), 10), is(&byte(&a, 8), 0xFF), many, Ty::Bool);
                let start = word(many, int(-NO_WAY), start);
                let start = word(w.fits(&d, &a), start, int(-NO_FAMILY));
                let goes_on = call(connected, vec![d, until.clone(), ne0(until, int(IN_PROGRESS), int(ALREADY), Ty::I64)]);
                let other = word(is(&state, OPEN), int(-CONNECTED), word(is(&state, OVER), int(-ABORTED), int(-INVALID)));
                word(is(&state, NEW), start, word(is(&state, CONNECTING), goes_on, other))
            };
            w.with_socket(b, b.p(0), TCP, |w, b, d| w.with_address(b, given, size, |w, b, a| connect(w, b, d, a)))
        })
    }

    /// `Listen(h, waiting)`
    fn listen2(&mut self) -> FuncId {
        self.func("two.listen", 2, Ty::I64, |w, b, _| {
            let most = b.set(word(lt(int(0), b.p(1)), b.p(1), int(1)));
            w.with_socket(b, b.p(0), TCP, |w, b, d| {
                let s = b.set(field(&d, RESOURCE));
                // A wish, which the host may refuse.
                b.run(w.wasi("sockets/tcp", "[method]tcp-socket.set-listen-backlog-size", vec![s.clone(), most, w.ret(0)]));
                b.run(w.wasi("sockets/tcp", "[method]tcp-socket.start-listen", vec![s.clone(), w.ret(0)]));
                let e = w.socket_result(b, 1);
                let finish = call(w.finish2("tcp", "listen"), vec![s]);
                let e = b.set(ne0(e.clone(), e, finish, Ty::I64));
                b.run(ne0(e.clone(), Expr::Unit, set_field(&d, STATE, int(LISTENING)), Ty::Unit));
                e
            })
        })
    }

    /// `Accept(h, 0, 0, flags)`. What comes has the limits of time of the listener, as on Linux.
    fn accept2(&mut self) -> FuncId {
        let new = self.new_handle();
        let come = self.func("two.come", 2, Ty::I64, |w, b, me| {
            let (d, until) = (b.p(0), b.p(1));
            b.run(w.wasi("sockets/tcp", "[method]tcp-socket.accept", vec![field(&d, RESOURCE), w.ret(0)]));
            let e = w.socket_result(b, 4);
            let some = b.branch(|b| {
                let (read, write) = (b.set(load32(w.ret(8))), b.set(load32(w.ret(12))));
                let c = b.set(call(new, vec![int(TCP), load32(w.ret(4))]));
                b.run(set_field(&c, IN, add(read, int(1))));
                b.run(set_field(&c, OUT, add(write, int(1))));
                b.run(set_field(&c, STATE, int(OPEN)));
                for at in [READS, WRITES, SIX] {
                    b.run(set_field(&c, at, field(&d, at)));
                }
                w.handle(&c)
            });
            let p = w.wasi("sockets/tcp", "[method]tcp-socket.subscribe", vec![field(&d, RESOURCE)]);
            let again = call(me, vec![d.clone(), until.clone()]);
            let wait = w.wait_or(&until, p, again, int(-AGAIN));
            ne0(e.clone(), word(is(&e, -AGAIN), wait, e), some, Ty::I64)
        });
        self.func("two.accept", 4, Ty::I64, |w, b, _| {
            w.with_socket(b, b.p(0), TCP, |w, b, d| {
                let accept = b.branch(|b| {
                    let until = b.set(call(w.until(), vec![d.clone(), int(READS)]));
                    call(come, vec![d.clone(), until])
                });
                word(is(&field(&d, STATE), LISTENING), accept, int(-INVALID))
            })
        })
    }

    /// `two.settled(d) -> 1`: whether the system has what was written to a connection. Dropping the stream before that would lose it, or wait
    /// for the other side for ever: hosts do both.
    fn settled(&mut self) -> FuncId {
        self.func("two.settled", 1, Ty::I64, |w, b, _| {
            let d = b.p(0);
            let ask = b.branch(|b| {
                // `flush` does not return in every host before everything is sent: so not while something waits.
                let flush = b.branch(|b| {
                    b.run(w.wasi("io/streams", "[method]output-stream.flush", vec![sub(field(&d, OUT), int(1)), w.ret(0)]));
                    let over = b.branch(|b| {
                        let e = w.stream_error(b, 4, 0, false, 0);
                        b.set(e);
                        int(1)
                    });
                    word(w.is_error(), over, call(w.takes(), vec![d.clone()]))
                });
                let done = b.set(ne0(call(w.takes(), vec![d.clone()]), flush, int(0), Ty::I64));
                b.run(ne0(done.clone(), set_field(&d, FLAGS, and(field(&d, FLAGS), !LEFT)), Expr::Unit, Ty::Unit));
                done
            });
            ne0(and(field(&d, FLAGS), LEFT), ask, int(1), Ty::I64)
        })
    }

    /// `two.takes(d) -> 1`: whether a connection takes as much as it ever has, or nothing more will be sent.
    fn takes(&mut self) -> FuncId {
        self.func("two.takes", 1, Ty::I64, |w, b, _| {
            let d = b.p(0);
            b.run(w.wasi("io/streams", "[method]output-stream.check-write", vec![sub(field(&d, OUT), int(1)), w.ret(0)]));
            let over = b.branch(|b| {
                let e = w.stream_error(b, 8, 0, false, 0);
                b.set(e);
                int(1)
            });
            let some = b.branch(|b| {
                // The host says it without a sign.
                let k = b.set(prim(PrimOp::And, vec![load(w.ret(8)), int(i64::MAX)]));
                b.run(if1(lt(field(&d, MOST), k.clone()), set_field(&d, MOST, k.clone())));
                word(both(lt(int(0), k.clone()), eq(k, field(&d, MOST))), int(1), int(0))
            });
            word(w.is_error(), over, some)
        })
    }

    /// Puts `d` into the list of those with something left to be sent, unless it is there, with this flag.
    fn keep(&mut self, d: &Expr, flag: i64) -> Expr {
        let f = self.func("two.keep", 2, Ty::Unit, |w, b, _| {
            let (d, flag) = (b.p(0), b.p(1));
            let closed = w.cell(place::CLOSED);
            let put = b.branch(|b| {
                b.run(set_field(&d, FOLLOWING, load(closed.clone())));
                store(closed, d.clone())
            });
            b.run(ne0(and(field(&d, FLAGS), LISTED), Expr::Unit, put, Ty::Unit));
            set_field(&d, FLAGS, prim(PrimOp::Or, vec![field(&d, FLAGS), prim(PrimOp::Or, vec![flag, int(LISTED)])]))
        });
        call(f, vec![d.clone(), int(flag)])
    }

    /// `two.sweep(d, kept)`: ends or drops the connections of the list from `d` on for which the system has everything by now. Returns the list of
    /// the others, in front of `kept`.
    fn sweep(&mut self) -> FuncId {
        self.func("two.sweep", 2, Ty::I64, |w, b, me| {
            let (d, kept) = (b.p(0), b.p(1));
            let one = b.branch(|b| {
                let next = b.set(field(&d, FOLLOWING));
                let over = b.branch(|b| {
                    let flags = b.set(field(&d, FLAGS));
                    b.run(set_field(&d, FLAGS, and(flags.clone(), !(LISTED | SHUT))));
                    let end = w.wasi("sockets/tcp", "[method]tcp-socket.shutdown", vec![field(&d, RESOURCE), int(1), w.ret(0)]);
                    b.run(ne0(and(flags.clone(), SHUT), end, Expr::Unit, Ty::Unit));
                    let drop = b.branch(|b| {
                        b.run(w.drop_resource("io/streams", "output-stream", sub(field(&d, OUT), int(1))));
                        b.run(w.drop_resource("sockets/tcp", "tcp-socket", field(&d, RESOURCE)));
                        call(w.fns.str_drop(), vec![sub(d.clone(), int(STR_BYTES))])
                    });
                    b.run(ne0(and(flags, GONE), drop, Expr::Unit, Ty::Unit));
                    kept.clone()
                });
                let keep = b.branch(|b| {
                    b.run(set_field(&d, FOLLOWING, kept.clone()));
                    d.clone()
                });
                let kept = b.set(ne0(call(w.settled(), vec![d.clone()]), over, keep, Ty::I64));
                call(me, vec![next, kept])
            });
            ne0(d, one, kept, Ty::I64)
        })
    }

    /// `two.sweep_all() -> 1` when connections are left that have something to be sent.
    fn sweep_all(&mut self) -> FuncId {
        self.func("two.sweep_all", 0, Ty::I64, |w, b, _| {
            let closed = w.cell(place::CLOSED);
            let some = b.branch(|b| {
                let list = b.set(call(w.sweep(), vec![load(closed.clone()), int(0)]));
                b.run(store(closed.clone(), list.clone()));
                ne0(list, int(1), int(0), Ty::I64)
            });
            ne0(load(closed), some, int(0), Ty::I64)
        })
    }

    /// Whether one call of the host may wait for as long as it takes.
    fn may_block(&self, until: &Expr) -> Expr {
        let alone = if self.t().tcp { is(&load(self.cell(place::CLOSED)), 0) } else { is(&int(0), 0) };
        both(is(until, -1), alone)
    }

    /// The longest that a wait may take: less while there are such connections, so that the other side hears soon that they are over.
    fn pause(&mut self) -> Expr {
        match self.t().tcp {
            true => ne0(call(self.sweep_all(), vec![]), int(SOON), int(PAUSE), Ty::I64),
            false => int(PAUSE),
        }
    }

    /// Before a program ends: what was written to connections and is not with the system yet has some more time.
    pub(super) fn finish(&mut self) -> Expr {
        if !self.t().tcp {
            return Expr::Unit;
        }
        let wait = self.func("two.finish_until", 1, Ty::Unit, |w, b, me| {
            let until = b.p(0);
            let wait = b.branch(|b| {
                b.run(call(w.nap(), vec![int(SOON)]));
                call(me, vec![until.clone()])
            });
            let late = word(lt(w.now(), until), int(0), int(1));
            ne0(call(w.sweep_all(), vec![]), ne0(late, Expr::Unit, wait, Ty::Unit), Expr::Unit, Ty::Unit)
        });
        let f = self.func("two.finish", 0, Ty::Unit, |w, _, _| {
            ne0(load(w.cell(place::CLOSED)), call(wait, vec![add(w.now(), int(LINGER))]), Expr::Unit, Ty::Unit)
        });
        call(f, vec![])
    }

    /// The exports of a component wait at their end as a program does: nobody knows when the next call comes, and until then the other side of a
    /// connection that was closed would hear nothing. What the host calls to give memory or to free it must not call the host itself.
    pub(super) fn finish_exports(&mut self, exports: &mut [Export]) {
        if self.t().command || !self.t().tcp {
            return;
        }
        let of_memory = ["component.realloc", "component.post"].map(|key| self.fns.made(key));
        for e in exports.iter_mut().filter(|e| !of_memory.contains(&Some(e.func))) {
            let Some((name, types, ret)) = self.fns.funcs[e.func.0 as usize].as_ref().map(|f| {
                let types = f.locals[..f.params as usize].to_vec();
                (f.name.clone(), types, f.ret)
            }) else {
                continue;
            };
            let id = self.fns.reserve();
            let mut steps = Steps::new(&types);
            let args = (0..types.len() as u32).map(|i| steps.p(i)).collect();
            let result = steps.fb.fresh(ret);
            let last = self.finish();
            let body = steps.fb.seq(last, Expr::Local(result));
            let body = Expr::Let { local: result, val: Box::new(call(e.func, args)), body: Box::new(body) };
            self.fns.define(id, steps.fb.finish(&format!("{name} and its end"), ret, body));
            e.func = id;
        }
    }

    /// Before a program ends itself: the connections that are still open are among those that [`Wasi::finish`] waits for, too.
    fn finish_open(&mut self) -> Expr {
        if !self.t().tcp {
            return Expr::Unit;
        }
        let f = self.func("two.finish_open", 1, Ty::Unit, |w, b, me| {
            let at = b.p(0);
            let one = b.branch(|b| {
                let d = b.set(load(add(load(w.cell(place::TABLE)), at.clone())));
                let keep = w.keep(&d, 0);
                let keep = if1(both(w.is_kind(&d, TCP), lt(int(0), and(field(&d, FLAGS), LEFT))), keep);
                // A free place has an odd number.
                b.run(ne0(and(d, 1), Expr::Unit, keep, Ty::Unit));
                call(me, vec![add(at.clone(), int(8))])
            });
            if1(lt(at, load(w.cell(place::ROOM))), one)
        });
        call(f, vec![int(0)])
    }

    /// Minus the error that is left for the next call, or `other`.
    fn wrong(&mut self, b: &mut Steps, d: &Expr, other: Expr) -> Expr {
        let wrong = b.branch(|b| {
            let e = b.set(field(d, WRONG));
            b.run(set_field(d, WRONG, int(0)));
            sub(int(0), e)
        });
        ne0(field(d, WRONG), wrong, other, Ty::I64)
    }

    /// `two.look(d) -> 1`: whether reading from a socket, or [`INPUT`], would not wait. A host may say so of one that has nothing, until somebody reads from it
    /// (wasmtime does for each new connection), and what is read after a wait has no limit of time. So this reads, and keeps what comes.
    fn look(&mut self) -> FuncId {
        let receive = self.t().udp.then(|| self.receive_one());
        self.func("two.look", 1, Ty::I64, |w, b, _| {
            let d = b.p(0);
            let stream = b.branch(|b| {
                if !w.t().tcp && w.t().input == 0 {
                    return int(0);
                }
                let stream = sub(field(&d, IN), int(1));
                b.run(w.wasi("io/streams", "[method]input-stream.read", vec![stream, int(LOOK), w.ret(0)]));
                let error = b.branch(|b| {
                    // The end is said again.
                    let e = w.stream_error(b, 4, 0, false, RESET);
                    let e = b.set(e);
                    let e = b.set(word(both(lt(e.clone(), int(0)), w.is_kind(&d, INPUT)), int(-FAILED), e));
                    b.run(set_field(&d, WRONG, sub(int(0), e)));
                    int(1)
                });
                let some = b.branch(|b| {
                    let (list, n) = (b.set(load32(w.ret(4))), b.set(load32(w.ret(8))));
                    let keep = b.branch(|b| {
                        b.run(set_field(&d, AHEAD, list.clone()));
                        b.run(set_field(&d, FROM, int(0)));
                        b.run(set_field(&d, MANY, n.clone()));
                        int(1)
                    });
                    ne0(n, keep, int(0), Ty::I64)
                });
                word(w.is_error(), error, some)
            });
            let datagram = b.branch(|b| {
                let Some(receive) = receive else { return int(0) };
                let r = b.set(call(receive, vec![d.clone(), int(0)]));
                let error = b.branch(|b| {
                    b.run(set_field(&d, WRONG, sub(int(0), r.clone())));
                    int(1)
                });
                let some = b.branch(|b| {
                    b.run(set_field(&d, AHEAD, r.clone()));
                    int(1)
                });
                word(is(&r, -AGAIN), int(0), word(lt(r, int(0)), error, some))
            });
            let known = either(lt(int(0), field(&d, AHEAD)), either(lt(int(0), field(&d, WRONG)), is(&field(&d, IN), 0)));
            word(known, int(1), word(either(w.is_kind(&d, TCP), w.is_kind(&d, INPUT)), stream, word(w.is_kind(&d, UDP), datagram, int(1))))
        })
    }

    /// Frees what is left of [`AHEAD`] when a socket is closed.
    fn forget(&mut self, b: &mut Steps, d: &Expr) -> Expr {
        b.branch(|b| {
            let list = b.set(field(d, AHEAD));
            let datagram = b.branch(|b| {
                let data = self.free_list(load32(list.clone()), load32(add(list.clone(), int(4))));
                b.run(data);
                self.free_list(list.clone(), int(1))
            });
            let bytes = self.free_list(list.clone(), int(1));
            let free = if_(self.is_kind(d, UDP), datagram, bytes, Ty::Unit);
            ne0(list, free, Expr::Unit, Ty::Unit)
        })
    }

    /// `Shutdown(h, how)`: 0 for what comes, 1 for what goes, 2 for both.
    fn shutdown2(&mut self) -> FuncId {
        self.func("two.shutdown", 2, Ty::I64, |w, b, _| {
            let how = b.p(1);
            w.with_socket(b, b.p(0), TCP, |w, b, d| {
                let state = b.set(field(&d, STATE));
                let end = |w: &mut Wasi, b: &mut Steps, how: Expr| {
                    b.run(w.wasi("sockets/tcp", "[method]tcp-socket.shutdown", vec![field(&d, RESOURCE), how, w.ret(0)]));
                    let e = w.socket_result(b, 1);
                    // The only thing that can be wrong is that the connection is over.
                    word(is(&e, -INVALID), int(-NOT_CONNECTED), e)
                };
                let open = b.branch(|b| {
                    let now = b.branch(|b| end(w, b, how.clone()));
                    // As on Linux nobody waits, and nothing is lost: the other side hears of it behind the last byte.
                    let later = b.branch(|b| {
                        let read = b.branch(|b| end(w, b, int(0)));
                        let e = b.set(word(is(&how, 2), read, int(0)));
                        b.run(w.keep(&d, SHUT));
                        e
                    });
                    let settled = ne0(and(field(&d, FLAGS), SHUT), int(0), call(w.settled(), vec![d.clone()]), Ty::I64);
                    ne0(ne0(how.clone(), settled, int(1), Ty::I64), now, later, Ty::I64)
                });
                // A socket of WASI listens until it is dropped, so this one only stops to take what comes.
                let listening = b.branch(|b| {
                    b.run(set_field(&d, STATE, int(STOPPED)));
                    int(0)
                });
                let listening = word(is(&how, 1), int(0), listening);
                let other = word(either(is(&state, LISTENING), is(&state, STOPPED)), listening, int(-NOT_CONNECTED));
                let good = both(le(int(0), how.clone()), le(how, int(2)));
                word(good, word(is(&state, OPEN), open, other), int(-INVALID))
            })
        })
    }

    /// `Getsockname(h, to, size)` or `Getpeername`
    fn name2(&mut self, name: &str, ask: &str) -> FuncId {
        let put = self.put_address();
        self.func(name, 3, Ty::I64, |w, b, _| {
            let (to, size) = (b.p(1), b.p(2));
            w.with_socket(b, b.p(0), 0, |w, b, d| {
                let near = ask == "local-address";
                let mut get = |b: &mut Steps, kind: &str| {
                    b.branch(|b| {
                        b.run(w.wasi(
                            &format!("sockets/{kind}"),
                            &format!("[method]{kind}-socket.{ask}"),
                            vec![field(&d, RESOURCE), w.ret(0)],
                        ));
                        let e = w.socket_result(b, 4);
                        let some = b.branch(|b| {
                            b.run(store32(size.clone(), call(put, vec![w.ret(4), to.clone()])));
                            int(0)
                        });
                        ne0(e.clone(), word(is(&e, -INVALID), int(if near { -INVALID } else { -NOT_CONNECTED }), e), some, Ty::I64)
                    })
                };
                let tcp = get(b, "tcp");
                // Datagrams go to everybody here, so there is no other side.
                let udp = if near { get(b, "udp") } else { int(-NOT_CONNECTED) };
                word(w.is_kind(&d, TCP), tcp, word(w.is_kind(&d, UDP), udp, int(-NO_SOCKET)))
            })
        })
    }

    /// `Setsockopt(h, level, name, value, size)`
    fn option2(&mut self) -> FuncId {
        self.func("two.option", 5, Ty::I64, |w, b, _| {
            let [level, name, value] = [1, 2, 3].map(|i| b.p(i));
            w.with_socket(b, b.p(0), 0, |w, b, d| {
                let limit = b.branch(|b| {
                    // More than 100 years are no limit.
                    const LONG: i64 = 3_153_600_000;
                    let seconds = b.set(load(value.clone()));
                    let micro = b.set(load(add(value.clone(), int(8))));
                    let ns = add(mul(seconds.clone(), int(NS)), mul(micro.clone(), int(1000)));
                    let ns = word(lt(seconds.clone(), int(LONG)), ns, int(0));
                    // A time below 0 is over at once.
                    let ns = b.set(word(lt(seconds, int(0)), int(1), ns));
                    let set = b.branch(|b| {
                        b.run(store(add(d.clone(), word(is(&name, 20), int(READS), int(WRITES))), ns));
                        int(0)
                    });
                    word(both(le(int(0), micro.clone()), lt(micro, int(1_000_000))), set, int(-NO_NUMBER))
                });
                let alive = b.branch(|b| {
                    let on = ne0(load32(value.clone()), int(1), int(0), Ty::I64);
                    b.run(w.wasi("sockets/tcp", "[method]tcp-socket.set-keep-alive-enabled", vec![field(&d, RESOURCE), on, w.ret(0)]));
                    w.socket_result(b, 1)
                });
                let alive = word(w.is_kind(&d, TCP), alive, int(0));
                // An address can be used again at once, and one of IPv6 is for IPv6 only: WASI says so of all sockets.
                let general = word(is(&name, 2), int(0), word(is(&name, 9), alive, int(-NO_OPTION)));
                let general = word(either(is(&name, 20), is(&name, 21)), limit, general);
                // Small pieces are sent at once if the host does so: it cannot be told.
                let other = either(both(is(&level, 6), is(&name, 1)), both(is(&level, 41), is(&name, 26)));
                word(is(&level, 1), general, word(other, int(0), int(-NO_OPTION)))
            })
        })
    }

    /// `Sendto(h, at, n, 0, address, size)`
    fn send2(&mut self) -> FuncId {
        // `two.send_one(d, until)`: sends the datagram that is prepared: 0, or minus an error.
        let send = self.func("two.send_one", 2, Ty::I64, |w, b, me| {
            let (d, until) = (b.p(0), b.p(1));
            let stream = b.set(sub(field(&d, OUT), int(1)));
            b.run(w.wasi("sockets/udp", "[method]outgoing-datagram-stream.check-send", vec![stream.clone(), w.ret(0)]));
            let e = w.socket_result(b, 8);
            let send = b.branch(|b| {
                let args = vec![stream.clone(), w.cell(place::DATAGRAM), int(1), w.ret(0)];
                b.run(w.wasi("sockets/udp", "[method]outgoing-datagram-stream.send", args));
                let e = w.socket_result(b, 8);
                ne0(e.clone(), e, word(eq(load(w.ret(8)), int(0)), int(-AGAIN), int(0)), Ty::I64)
            });
            let e = b.set(ne0(e.clone(), e, word(eq(load(w.ret(8)), int(0)), int(-AGAIN), send), Ty::I64));
            let p = w.wasi("sockets/udp", "[method]outgoing-datagram-stream.subscribe", vec![stream]);
            let again = call(me, vec![d, until.clone()]);
            let wait = w.wait_or(&until, p, again, int(-AGAIN));
            word(is(&e, -AGAIN), wait, e)
        });
        self.func("two.send", 6, Ty::I64, |w, b, _| {
            let [at, n, _, given, size] = [1, 2, 3, 4, 5].map(|i| b.p(i));
            let send = |w: &mut Wasi, b: &mut Steps, d: Expr, a: Expr| {
                let body = b.branch(|b| {
                    let until = b.set(call(w.until(), vec![d.clone(), int(WRITES)]));
                    b.run(call(w.target(), vec![a.clone()]));
                    let place = |i: i64| w.cell(place::DATAGRAM + i);
                    b.run(store32(place(0), at));
                    b.run(store32(place(4), n.clone()));
                    b.run(store32(place(8), int(1)));
                    let six = is(&byte(&a, 0), 10);
                    b.run(store32(place(12), word(six.clone(), int(1), int(0))));
                    b.run(prim(PrimOp::Store16, vec![place(16), port(&a, 2)]));
                    let of_six = b.branch(|b| {
                        b.run(store32(place(20), int(0)));
                        for i in 0..8 {
                            b.run(prim(PrimOp::Store16, vec![place(24 + 2 * i), port(&a, 8 + 2 * i)]));
                        }
                        store32(place(40), load32(add(a.clone(), int(24))))
                    });
                    b.run(if_(six, of_six, store32(place(18), load32(add(a.clone(), int(4)))), Ty::Unit));
                    let e = b.set(call(send, vec![d.clone(), until]));
                    ne0(e.clone(), e, n, Ty::I64)
                });
                let bound = word(both(lt(int(0), field(&d, OUT)), lt(int(0), port(&a, 2))), body, int(-INVALID));
                word(w.fits(&d, &a), bound, int(-NO_FAMILY))
            };
            w.with_socket(b, b.p(0), UDP, |w, b, d| w.with_address(b, given, size, |w, b, a| send(w, b, d, a)))
        })
    }

    /// `two.receive_one(d, until)`: the address of a list with a datagram, or minus an error.
    fn receive_one(&mut self) -> FuncId {
        self.func("two.receive_one", 2, Ty::I64, |w, b, me| {
            let (d, until) = (b.p(0), b.p(1));
            let stream = b.set(sub(field(&d, IN), int(1)));
            b.run(w.wasi("sockets/udp", "[method]incoming-datagram-stream.receive", vec![stream.clone(), int(1), w.ret(0)]));
            let e = w.socket_result(b, 4);
            let e = b.set(ne0(e.clone(), e, word(eq(load32(w.ret(8)), int(0)), int(-AGAIN), int(0)), Ty::I64));
            let p = w.wasi("sockets/udp", "[method]incoming-datagram-stream.subscribe", vec![stream]);
            let again = call(me, vec![d, until.clone()]);
            let wait = w.wait_or(&until, p, again, int(-AGAIN));
            ne0(e.clone(), word(is(&e, -AGAIN), wait, e), load32(w.ret(4)), Ty::I64)
        })
    }

    /// `Recvfrom(h, to, n, 0, address, size)`. What does not fit is lost.
    fn receive2(&mut self) -> FuncId {
        let receive = self.receive_one();
        let put = self.put_address();
        self.func("two.receive", 6, Ty::I64, |w, b, _| {
            let [to, n, _, a, size] = [1, 2, 3, 4, 5].map(|i| b.p(i));
            w.with_socket(b, b.p(0), UDP, |w, b, d| {
                let body = b.branch(|b| {
                    let until = b.set(call(w.until(), vec![d.clone(), int(READS)]));
                    let new = call(receive, vec![d.clone(), until]);
                    let ahead = b.branch(|b| {
                        let list = b.set(field(&d, AHEAD));
                        b.run(set_field(&d, AHEAD, int(0)));
                        list
                    });
                    let new = w.wrong(b, &d, new);
                    let list = b.set(ne0(field(&d, AHEAD), ahead, new, Ty::I64));
                    let some = b.branch(|b| {
                        b.run(store32(size, call(put, vec![add(list.clone(), int(8)), a])));
                        b.run(store32(w.ret(0), load32(list.clone())));
                        b.run(store32(w.ret(4), load32(add(list.clone(), int(4)))));
                        let got = w.take_bytes(b, 0, to, n);
                        let free = w.free_list(list.clone(), int(1));
                        b.run(free);
                        got
                    });
                    word(lt(list.clone(), int(0)), list, some)
                });
                ne0(field(&d, IN), body, int(-INVALID), Ty::I64)
            })
        })
    }

    // ----- Names -----

    /// Defines [`FnTable::resolver`], if the program calls it.
    pub(super) fn resolver(&mut self) {
        if let Some(id) = self.fns.resolver {
            let resolve = self.resolve2();
            let steps = Steps::new(&[Ty::I64; 2]);
            let body = call(resolve, vec![steps.p(0), steps.p(1)]);
            self.fns.define(id, steps.fb.finish("two.resolver", Ty::I64, body));
        }
    }

    /// `two.resolve(name, n)`: a handle from which the addresses of the machine with this name of `n` bytes are read.
    fn resolve2(&mut self) -> FuncId {
        let new = self.new_handle();
        self.func("two.resolve", 2, Ty::I64, |w, b, _| {
            let n = b.p(1);
            let look = b.branch(|b| {
                let args = vec![w.network(), b.p(0), n.clone(), w.ret(0)];
                b.run(w.wasi("sockets/ip-name-lookup", "resolve-addresses", args));
                let e = w.socket_result(b, 4);
                let some = b.branch(|b| {
                    let d = b.set(call(new, vec![int(NAMES), load32(w.ret(4))]));
                    w.handle(&d)
                });
                // A text that is no name is not that of a machine.
                ne0(e.clone(), word(is(&e, -INVALID), int(-NO_ENTRY), e), some, Ty::I64)
            });
            ne0(call(w.utf8(), vec![b.p(0), n]), look, int(-NO_ENTRY), Ty::I64)
        })
    }

    /// `two.next_name(d, to, until)`: writes the next address to `to`: [`ADDRESS`], 0 when there is no other, or minus an error.
    fn next_name(&mut self) -> FuncId {
        self.func("two.next_name", 3, Ty::I64, |w, b, me| {
            let [d, to, until] = [0, 1, 2].map(|i| b.p(i));
            let s = b.set(field(&d, RESOURCE));
            b.run(w.wasi("sockets/ip-name-lookup", "[method]resolve-address-stream.resolve-next-address", vec![s.clone(), w.ret(0)]));
            let e = w.socket_result(b, 2);
            let some = b.branch(|b| {
                b.run(prim(PrimOp::Fill64, vec![to.clone(), int(3), int(0)]));
                b.run(store32(add(to.clone(), int(24)), int(0)));
                let six = b.branch(|b| {
                    b.run(store8(to.clone(), int(10)));
                    for i in 0..8 {
                        b.run(store8(add(to.clone(), int(8 + 2 * i)), load8(w.ret(7 + 2 * i))));
                        b.run(store8(add(to.clone(), int(9 + 2 * i)), load8(w.ret(6 + 2 * i))));
                    }
                    Expr::Unit
                });
                let four = b.branch(|b| {
                    b.run(store8(to.clone(), int(2)));
                    store32(add(to.clone(), int(4)), load32(w.ret(6)))
                });
                b.run(ne0(load8(w.ret(4)), six, four, Ty::Unit));
                int(ADDRESS)
            });
            let p = w.wasi("sockets/ip-name-lookup", "[method]resolve-address-stream.subscribe", vec![s]);
            let again = call(me, vec![d, to, until.clone()]);
            let wait = w.wait_or(&until, p, again, int(-AGAIN));
            ne0(e.clone(), word(is(&e, -AGAIN), wait, e), ne0(load8(w.ret(2)), some, int(0), Ty::I64), Ty::I64)
        })
    }

    // ----- Waiting for several things -----

    /// `two.poll(from, end, until)`: waits for one of the entries of `poll` between `from` and `end`, until that time, and says in each what is so.
    /// Returns for how many something is, which is 0 only when it is `until`.
    fn poll2(&mut self) -> FuncId {
        const READABLE: i64 = 1;
        const WRITABLE: i64 = 4;
        const NO_FILE: i64 = 32;
        const NEVER: i64 = -1;
        const NOW: i64 = -2;
        const NONE: i64 = -3;
        // `two.count(p, end, n)`: `n` and how many of the entries say something.
        let count = self.func("two.count", 3, Ty::I64, |_, b, me| {
            let [p, end, n] = [0, 1, 2].map(|i| b.p(i));
            let so = ne0(load16(add(p.clone(), int(6))), int(1), int(0), Ty::I64);
            word(lt(p.clone(), end.clone()), call(me, vec![add(p, int(8)), end, add(n.clone(), so)]), n)
        });
        // `two.wish_of(d, writes)`: the resource that `d` waits for, or one of the numbers above.
        let of = self.func("two.wish_of", 2, Ty::I64, |w, b, _| {
            let (d, writes) = (b.p(0), b.p(1));
            let t = w.t();
            // What the resource in a field says, which may have been taken away.
            let child = |w: &mut Wasi, at: i64, module: &str, resource: &str| {
                let p = w.wasi(module, &format!("[method]{resource}.subscribe"), vec![sub(field(&d, at), int(1))]);
                ne0(field(&d, at), p, int(NOW), Ty::I64)
            };
            let ahead = either(lt(int(0), field(&d, AHEAD)), lt(int(0), field(&d, WRONG)));
            let ahead = both(is(&writes, 0), ahead);
            let mut r = int(NONE);
            if t.names {
                let p = w.wasi("sockets/ip-name-lookup", "[method]resolve-address-stream.subscribe", vec![field(&d, RESOURCE)]);
                r = word(w.is_kind(&d, NAMES), p, r);
            }
            if t.tcp {
                let (reads, sends) = (child(w, IN, "io/streams", "input-stream"), child(w, OUT, "io/streams", "output-stream"));
                let open = ne0(writes.clone(), sends, reads, Ty::I64);
                let itself = w.wasi("sockets/tcp", "[method]tcp-socket.subscribe", vec![field(&d, RESOURCE)]);
                let state = field(&d, STATE);
                let waits = either(is(&state, CONNECTING), is(&state, LISTENING));
                r = word(w.is_kind(&d, TCP), word(is(&state, OPEN), open, word(waits, itself, int(NOW))), r);
            }
            if t.udp {
                let reads = child(w, IN, "sockets/udp", "incoming-datagram-stream");
                let sends = child(w, OUT, "sockets/udp", "outgoing-datagram-stream");
                r = word(w.is_kind(&d, UDP), ne0(writes, sends, reads, Ty::I64), r);
            }
            let r = if t.sockets() { word(both(either(w.is_kind(&d, TCP), w.is_kind(&d, UDP)), ahead), int(NOW), r) } else { r };
            word(w.is_kind(&d, PIPE), int(NEVER), word(w.is_kind(&d, A_FILE), int(NOW), r))
        });
        let behind = self.behind_any();
        // `two.wish(h, writes)`: the same for the handle `h`, which may be any number.
        let wish = self.func("two.wish", 2, Ty::I64, |w, b, _| {
            let (h, writes) = (b.p(0), b.p(1));
            let t = w.t();
            let d = b.set(call(behind, vec![h.clone()]));
            let other = ne0(d.clone(), call(of, vec![d, writes.clone()]), int(NONE), Ty::I64);
            let stream = b.set(word(lt(h.clone(), int(FIRST_HANDLE)), h.clone(), sub(h.clone(), int(FIRST_HANDLE))));
            let mut of = |which: i64, name: &str| match t.streams[which as usize] {
                true => b.branch(|b| {
                    let s = w.stream(which);
                    let wait = w.wasi("io/streams", &format!("[method]{name}-stream.subscribe"), vec![s]);
                    if which != 0 {
                        return wait;
                    }
                    let d = w.input(b);
                    let ahead = either(lt(int(0), field(&d, AHEAD)), lt(int(0), field(&d, WRONG)));
                    word(ahead, int(NOW), wait)
                }),
                false => int(NONE),
            };
            let (stdin, stdout, stderr) = (of(0, "input"), of(1, "output"), of(2, "output"));
            let out = ne0(writes.clone(), word(is(&stream, 1), stdout, stderr), int(NOW), Ty::I64);
            let standard = ne0(stream, out, ne0(writes, int(NOW), stdin, Ty::I64), Ty::I64);
            word(lt(h, int(2 * FIRST_HANDLE)), standard, other)
        });
        let mark = |entry: &Expr, bit: Expr| {
            let at = add(entry.clone(), int(6));
            prim(PrimOp::Store16, vec![at.clone(), prim(PrimOp::Or, vec![load16(at), bit])])
        };
        // `two.ask(p, end, list, whose, k)`: puts what the entries wait for into `list` from the place `k` on, and into `whose` the entry that each is
        // of, with 1 added for writing. Says at once what is so. Returns how many there are.
        let ask = self.func("two.ask", 5, Ty::I64, |_, b, me| {
            let [p, end, list, whose, k] = [0, 1, 2, 3, 4].map(|i| b.p(i));
            let one = b.branch(|b| {
                b.run(prim(PrimOp::Store16, vec![add(p.clone(), int(6)), int(0)]));
                // A number below 0 stands for no file, and nothing is said of it.
                const NOBODY: i64 = 1 << 31;
                let h = b.set(load32(p.clone()));
                let mut k = k.clone();
                for (writes, bit) in [(0, READABLE), (1, WRITABLE)] {
                    let asked = and(load16(add(p.clone(), int(4))), bit);
                    let wish = word(le(int(NOBODY), h.clone()), int(NEVER), call(wish, vec![h.clone(), int(writes)]));
                    let r = b.set(ne0(asked, wish, int(NEVER), Ty::I64));
                    let put = b.branch(|b| {
                        b.run(store32(add(list.clone(), mul(k.clone(), int(4))), r.clone()));
                        b.run(store(add(whose.clone(), mul(k.clone(), int(8))), add(p.clone(), int(writes))));
                        Expr::Unit
                    });
                    b.run(if1(le(int(0), r.clone()), put));
                    b.run(if1(is(&r, NOW), mark(&p, int(bit))));
                    b.run(if1(is(&r, NONE), mark(&p, int(NO_FILE))));
                    k = b.set(add(k.clone(), word(le(int(0), r), int(1), int(0))));
                }
                call(me, vec![add(p.clone(), int(8)), end.clone(), list.clone(), whose.clone(), k])
            });
            word(lt(p, end), one, k)
        });
        // `two.tell(p, end, whose, n)`: marks the entries of the places in the list between `p` and `end`.
        let tell = self.func("two.tell", 4, Ty::Unit, |_, b, me| {
            let [p, end, whose, n] = [0, 1, 2, 3].map(|i| b.p(i));
            let one = b.branch(|b| {
                let i = b.set(load32(p.clone()));
                let say = b.branch(|b| {
                    let of = b.set(load(add(whose.clone(), mul(i.clone(), int(8)))));
                    let writes = b.set(and(of.clone(), 1));
                    mark(&sub(of, writes.clone()), ne0(writes, int(WRITABLE), int(READABLE), Ty::I64))
                });
                b.run(if1(lt(i, n.clone()), say));
                call(me, vec![add(p.clone(), int(4)), end.clone(), whose, n])
            });
            if1(lt(p, end), one)
        });
        let drop_all = self.func("two.drop_all", 2, Ty::Unit, |w, b, me| {
            let (p, end) = (b.p(0), b.p(1));
            let one = b.branch(|b| {
                b.run(w.drop_resource("io/poll", "pollable", load32(p.clone())));
                call(me, vec![add(p.clone(), int(4)), end.clone()])
            });
            if1(lt(p, end), one)
        });
        // `two.check(p, end)`: takes back that something can be read if there is nothing after all.
        let check = (self.t().sockets() || self.t().input != 0).then(|| {
            let look = self.look();
            self.func("two.check", 2, Ty::Unit, |w, b, me| {
                let (p, end) = (b.p(0), b.p(1));
                let one = b.branch(|b| {
                    let says = b.set(load16(add(p.clone(), int(6))));
                    let h = b.set(load32(p.clone()));
                    let d = call(behind, vec![h.clone()]);
                    let d = match w.t().input {
                        0 => d,
                        input => word(either(is(&h, 0), is(&h, FIRST_HANDLE)), int(input), d),
                    };
                    let d = b.set(d);
                    let there = either(w.is_kind(&d, TCP), either(w.is_kind(&d, UDP), w.is_kind(&d, INPUT)));
                    let there = word(there, int(1), int(0));
                    let there = ne0(d.clone(), there, int(0), Ty::I64);
                    let nothing = ne0(there, ne0(call(look, vec![d]), int(0), int(1), Ty::I64), int(0), Ty::I64);
                    let nothing = ne0(and(says.clone(), READABLE), nothing, int(0), Ty::I64);
                    let back = prim(PrimOp::Store16, vec![add(p.clone(), int(6)), and(says, !READABLE)]);
                    b.run(ne0(nothing, back, Expr::Unit, Ty::Unit));
                    call(me, vec![add(p.clone(), int(8)), end.clone()])
                });
                if1(lt(p, end), one)
            })
        });
        self.func("two.poll", 3, Ty::I64, |w, b, me| {
            let [from, end, until] = [0, 1, 2].map(|i| b.p(i));
            // Two for each entry, and the time.
            let most = b.set(add(div(sub(end.clone(), from.clone()), 4), int(1)));
            let block = b.set(call(w.fns.str_with_cap(), vec![mul(most.clone(), int(12))]));
            let whose = b.set(add(block.clone(), int(STR_BYTES)));
            let list = b.set(add(whose.clone(), mul(most, int(8))));
            let k = b.set(call(ask, vec![from.clone(), end.clone(), list.clone(), whose.clone(), int(0)]));
            // Something is so already: then only a look at the others.
            let until = b.set(ne0(call(count, vec![from.clone(), end.clone(), int(0)]), int(0), until, Ty::I64));
            let pause = b.set(w.pause());
            let timer = b.branch(|b| {
                let left = word(is(&until, -1), pause.clone(), sub(until.clone(), w.now()));
                let left = b.set(ne0(until.clone(), left, int(0), Ty::I64));
                let left = word(lt(left.clone(), pause.clone()), left, pause.clone());
                let left = b.set(left);
                let timer = w.wasi("clocks/monotonic-clock", "subscribe-duration", vec![word(lt(int(0), left.clone()), left, int(0))]);
                b.run(store32(add(list.clone(), mul(k.clone(), int(4))), timer));
                add(k.clone(), int(1))
            });
            // A host takes no empty list, so who waits for ever for nothing waits for a long time.
            let endless = both(both(is(&until, -1), is(&pause, PAUSE)), lt(int(0), k.clone()));
            let all = b.set(word(endless, k.clone(), timer));
            b.run(w.wasi("io/poll", "poll", vec![list.clone(), all.clone(), w.cell(place::READY)]));
            let (ready, n) = (b.set(load32(w.cell(place::READY))), b.set(load32(w.cell(place::READY + 4))));
            b.run(call(tell, vec![ready.clone(), add(ready.clone(), mul(n.clone(), int(4))), whose, k]));
            let free = w.free_list(ready, n);
            b.run(free);
            b.run(call(drop_all, vec![list.clone(), add(list, mul(all, int(4)))]));
            b.run(call(w.fns.str_drop(), vec![block]));
            if let Some(check) = check {
                b.run(call(check, vec![from.clone(), end.clone()]));
            }
            let n = b.set(call(count, vec![from.clone(), end.clone(), int(0)]));
            let given = b.p(2);
            let more = word(is(&given, -1), int(1), word(lt(w.now(), given.clone()), int(1), int(0)));
            let more = ne0(given.clone(), more, int(0), Ty::I64);
            ne0(n.clone(), n, ne0(more, call(me, vec![from, end, given]), int(0), Ty::I64), Ty::I64)
        })
    }
}

/// The paths under which a program finds its environment and arguments.
const TEXTS: [&str; 2] = ["/proc/self/environ", "/proc/self/cmdline"];

/// The paths that [`Wasi::open`] knows, of which the lowering remembers those that a program says.
pub(crate) fn is_known_path(text: &[u8]) -> bool {
    let streams = STREAMS.into_iter().map(|(_, path)| path);
    streams.chain(TEXTS).any(|p| p.as_bytes() == text)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_functions_are_in_order_and_each_is_there_once() {
        assert!(FUNCTIONS.windows(2).all(|w| (w[0].0, w[0].1) < (w[1].0, w[1].1)));
    }

    #[test]
    fn every_error_has_a_number() {
        // access, exist, no-entry, not-directory, unsupported, cross-device
        assert_eq!([0, 7, 20, 24, 27, 36].map(|e: usize| super::ERRORS[FILE_ERRORS[e] as usize]), [13, 17, 2, 20, 95, 18]);
        // would-block, refused, reset, in use
        assert_eq!([8, 14, 15, 12].map(|e: usize| i64::from(SOCKET_ERRORS[e])), [AGAIN, REFUSED, RESET, 98]);
    }
}
