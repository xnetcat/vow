//! The operations of the IR's `SYS_TABLE` on macOS, in terms of the functions of libSystem.
//!
//! The table speaks the language of x86-64 Linux, and the standard library was written for it:
//! error numbers, flags, `struct stat`, socket addresses and options. Here every operation turns
//! its operands into what macOS expects, and the answer back. Where the two systems do different things,
//! not only name them differently, the operation does what Linux does as far as the documented functions
//! allow. Those places are:
//!
//! | operation | |
//! |---|---|
//! | read, write, sendto, recvfrom | more than 2^31-1 bytes are an error on macOS and a short count on Linux |
//! | open | `/proc/self/cmdline` and `/proc/self/environ`, from which `std/env.vow` reads the arguments and the environment, are made up here |
//! | fsync | `F_FULLFSYNC`, since `fsync` alone does not promise that the disk has the data |
//! | fcntl | the locks of open files have another number and `struct flock` another order |
//! | unlink | a directory is `EISDIR`, not `EPERM` |
//! | open, rename, mkdir, rmdir | which of several errors they report, and `O_CREAT` never opens a directory |
//! | getdents64 | `getattrlistbulk`, whose entries are rewritten in place. `.` and `..` come last |
//! | clock_gettime | the monotonic clock stands still while the machine sleeps, as on Linux |
//! | clock_nanosleep | `nanosleep` until the clock says that it is time |
//! | socket | datagrams may have 64 KiB, not 9 |
//! | sendto | a datagram of IPv6 that is too long is an error, and not dropped |
//! | connect, accept | the time limits of the socket count for these, too |
//! | connect | after an attempt that failed the next one says why, not that there is a connection |
//! | accept | the new socket does not wait or not wait because the listener does |
//! | poll | a listener that has ended is over |
//! | rt_sigprocmask | a signal that is held back comes, also when the program ignores it |
//! | shutdown | ends listening, on every handle of the listener |
//! | wait4, kill | signals have the numbers of Linux |
//!
//! Every operation finds its return address saved and `sp + 8` free. It takes the space it needs
//! below that; the 16 bytes at `sp` are for the arguments of `open` and `fcntl` that C calls
//! variable, which macOS passes on the stack.

use crate::a64::{self, access, access_at, addsub_imm, load, mov, pair, store, Asm, Cc, Label, Logic, Mem, Shift, Step, LR, SP, ZR};
use crate::a64par::{self, FILES_LOCK};
use crate::a64rt::{back, keep, Runtime, ARGUMENTS, ENVIRONMENT, MADE_UP};
use vow_ir::SysOp;

/// The numbers Linux has for the errors of macOS, by their numbers there. 0 is no error,
/// and what has no counterpart is `EIO` (5) or the nearest one.
pub(crate) const ERRORS: [u8; 107] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 35, 12, 13, 14, 15, // EDEADLK
    16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, //
    32, 33, 34, 11, 115, 114, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, // EAGAIN .. EAFNOSUPPORT
    98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 40, 36, // EADDRINUSE .. ENAMETOOLONG
    112, 113, 39, 11, 87, 122, 116, 66, 5, 5, 5, 5, 5, 37, 38, 22, // EHOSTDOWN .. EFTYPE
    13, 13, 5, 5, 75, 8, 8, 8, 8, 125, 43, 42, 84, 61, 74, 72, // EAUTH .. EMULTIHOP
    61, 67, 63, 60, 71, 62, 95, 5, 131, 130, 105, // ENODATA .. EQFULL
];

/// The numbers that Linux has for the signals of macOS, by their numbers there, and the other way round. `SIGEMT` and `SIGINFO` are
/// not on Linux, and become `SIGSYS` and `SIGUSR1`. `SIGSTKFLT` and `SIGPWR` are not on macOS and FreeBSD: 255 is a signal that both refuse, with `EINVAL`.
pub(crate) const LINUX_SIGNALS: [u8; 32] =
    [0, 1, 2, 3, 4, 5, 6, 31, 8, 9, 7, 11, 31, 13, 14, 15, 23, 19, 20, 18, 17, 21, 22, 29, 24, 25, 26, 27, 28, 10, 10, 12];
pub(crate) const MAC_SIGNALS: [u8; 32] =
    [0, 1, 2, 3, 4, 5, 6, 10, 8, 9, 30, 11, 31, 13, 14, 15, 255, 20, 19, 17, 18, 21, 22, 16, 24, 25, 26, 27, 28, 23, 255, 12];

// The numbers of Linux that are given here.
const EPERM: u64 = 1;
const ENOENT: i64 = 2;
const ENOMEM: i64 = 12;
const EACCES: i64 = 13;
const EBUSY: i64 = 16;
const EEXIST: i64 = 17;
const ENOTDIR: i64 = 20;
const EISDIR: i64 = 21;
const EINVAL: i64 = 22;
const EMFILE: i64 = 24;
const ENOTTY: i64 = 25;
const ERANGE: u64 = 34;
const ENAMETOOLONG: i64 = 36;
const ENOTEMPTY: i64 = 39;
const EMSGSIZE: i64 = 90;
const EOPNOTSUPP: i64 = 95;
const ENOPROTOOPT: i64 = 92;
const EAFNOSUPPORT: i64 = 97;
const EAGAIN: i64 = 11;
const ECONNABORTED: u64 = 103;
const ENOTCONN: u64 = 107;
const EALREADY: u64 = 114;
const EINPROGRESS: i64 = 115;
const EISCONN: i64 = 106;

// Of macOS, for `fcntl`:
const F_SETFD: i64 = 2;
const F_GETFL: i64 = 3;
const F_SETFL: i64 = 4;
const F_FULLFSYNC: i64 = 51;
const F_OFD_SETLK: i64 = 90;
const F_OFD_GETLK: i64 = 92;
const F_DUPFD_CLOEXEC: i64 = 67;
const O_NONBLOCK: u64 = 4;

// and for sockets:
const SOL_SOCKET: i64 = 0xFFFF;
const SO_SNDBUF: i64 = 0x1001;
const SO_SNDTIMEO: i64 = 0x1005;
const SO_RCVTIMEO: i64 = 0x1006;
const SO_NOSIGPIPE: i64 = 0x1022;
const SO_ERROR: i64 = 0x1007;
const IPPROTO_TCP: i64 = 6;
const TCP_CONNECTION_INFO: i64 = 0x106;
const TCPS_LISTEN: u64 = 1;
const POLLIN: i64 = 1;
const POLLOUT: i64 = 4;
const POLLHUP: i64 = 16;
/// How long `poll` waits for a listener at a time, in milliseconds: the end of listening does not wake it.
const SLICE: i64 = 20;

/// The most bytes that Linux reads or writes at once.
const MOST: i64 = 0x7FFF_F000;

/// Files that are made up: how many are open at [`MADE_UP`], and then for each the handle plus one
/// (0: free), the place of the next string in an array of strings, that of the next byte in the
/// string, and the array. What such a file says is these strings, each with its zero byte.
const FILES: i64 = 8;
const FILE: i64 = 32;

/// Labels of what several operations share. Each is written if an operation asks for it.
#[derive(Clone, Copy)]
pub(crate) struct Shared {
    /// `x0` = minus the number Linux has for the error `x9`.
    named: Label,
    /// `x9` = the entry of [`FILES`] that starts with `x10`, or 0. Destroys `x11` and `x12`.
    find: Label,
    /// Turns the address of a socket at `x1`, `x2` bytes long, into one for macOS at `x6`: `x1` and
    /// `x2` are for that one. `x7` is 0, or minus the number of an error. Destroys `x8`-`x10`.
    address: Label,
    /// `x0` = whether the socket `x0` is a listener: 1, or 0, or an error. If it is none, `x9` is the state of the connection.
    listens: Label,
    /// What Linux looks at first in the name of a file, `x0`: whether its directory is there. `x0` is 0
    /// or an error, `x1` says what the last part of the name is ([`DOT`] ...), and the [`NAME`] bytes
    /// at `x1` have the name without slashes at its end. `x2` is the place of the last part there.
    place: Label,
    /// `x0` = whether the directory of the file named `x0`, or one above, is the one whose
    /// `struct stat` is at `x1`: 1 or 0.
    within: Label,
}

/// The longest name of a file on macOS, `PATH_MAX`, and place for two more bytes.
const NAME: i64 = 1024 + 16;

// What the last part of a name is: `.`, `..`, or nothing in `/`, and whether a slash follows.
const DOT: i64 = 1;
const DOT_DOT: i64 = 2;
const ROOT: i64 = 3;
const SLASH: i64 = 4;

// `struct stat` of macOS: its size, and the places of the device, the kind and the number.
const STAT: i64 = 144;
const ST_DEV: i64 = 0;
const ST_MODE: i64 = 4;
const ST_INO: i64 = 8;
/// Where [`rename`] keeps the error of a name in place of the rest.
const ERROR: i64 = 16;

impl Shared {
    pub(crate) fn new(asm: &mut Asm) -> Shared {
        let [named, find, address, listens, place, within] = std::array::from_fn(|_| asm.label());
        Shared { named, find, address, listens, place, within }
    }
}

/// `d` = the bytes of memory the machine has, rounded down to a multiple of `unit`.
pub(crate) fn physical_memory(rt: &mut Runtime, asm: &mut Asm, d: u8, unit: i64) {
    let (name, after) = (asm.label(), asm.label());
    asm.add_imm(SP, SP, -16);
    asm.mov_imm(9, 1 << 34); // if it does not say
    asm.mov_imm(10, 8);
    keep(asm, 9, 10, 0);
    asm.address(0, name);
    asm.add_imm(1, SP, 0);
    asm.add_imm(2, SP, 8);
    asm.mov_imm(3, 0);
    asm.mov_imm(4, 0);
    rt.function(asm, "_sysctlbyname");
    asm.put(load(Mem::X, d, SP, 0));
    asm.add_imm(SP, SP, 16);
    asm.put(a64::logic_imm(Logic::And, d, d, -unit as u64));
    asm.jump(after);
    asm.bind(name);
    asm.bytes(b"hw.memsize\0");
    asm.bind(after);
}

/// Deletes the file of the program. The kernel gives its name as the first string at `x3`, which
/// is `executable_path=` and an absolute path, for one that was started by such a path.
pub(crate) fn delete_itself(rt: &mut Runtime, asm: &mut Asm) {
    let (next, found, done) = (asm.label(), asm.label(), asm.label());
    asm.put(load(Mem::X, 0, 3, 0));
    asm.jump_zero(0, done);
    asm.bind(next);
    asm.put(load(Mem::B, 9, 0, 0));
    asm.jump_zero(9, done);
    asm.put(a64::cmp_imm(9, b'/'.into()));
    asm.jump_if(Cc::Eq, found);
    asm.add_imm(0, 0, 1);
    asm.jump(next);
    asm.bind(found);
    rt.function(asm, "_unlink");
    asm.bind(done);
}

/// The routines behind `Labels::error` and [`Shared`].
pub(crate) fn shared(rt: &mut Runtime, asm: &mut Asm) {
    let s = rt.shared;
    let (table, unknown, say) = (asm.label(), asm.label(), asm.label());
    asm.bind(rt.labels.error);
    asm.put(pair(false, LR, ZR, SP, -16, Step::Before));
    rt.function(asm, "___error");
    asm.put(load(Mem::W, 9, 0, 0));
    asm.put(pair(true, LR, ZR, SP, 16, Step::After));
    asm.bind(s.named);
    asm.put(a64::cmp_imm(9, ERRORS.len() as u64));
    asm.jump_if(Cc::Hs, unknown);
    asm.address(10, table);
    asm.put(access_at(true, Mem::B, 9, 10, 9, false));
    asm.bind(say);
    asm.put(a64::sub(0, ZR, 9));
    asm.put(a64::RET);
    asm.bind(unknown);
    asm.mov_imm(9, 5); // EIO
    asm.jump(say);
    asm.bind(table);
    asm.bytes(&ERRORS);

    let uses = rt.uses;
    let has = |ops: &[SysOp]| ops.iter().any(|op| uses.has_sys(*op));
    if has(&[SysOp::Open]) {
        find(rt, asm);
    }
    if has(&[SysOp::Connect, SysOp::Bind, SysOp::Sendto]) {
        address(rt, asm);
    }
    if has(&[SysOp::Accept, SysOp::Shutdown, SysOp::Poll]) {
        listens(rt, asm);
    }
    if has(&[SysOp::Open, SysOp::OpenAt, SysOp::Rename, SysOp::Mkdir, SysOp::Rmdir]) {
        place(rt, asm);
    }
    if has(&[SysOp::Rename]) {
        within(rt, asm);
    }
}

fn place(rt: &mut Runtime, asm: &mut Asm) {
    let [copy, copied, trim, trimmed, last, found, out] = std::array::from_fn(|_| asm.label());
    let slash = b'/'.into();
    asm.bind(rt.shared.place);
    // [0]: struct stat, then the return address, what the name ends with, the last part and its start
    let (link, kind, part) = (STAT, STAT + 8, STAT + 16);
    asm.add_imm(SP, SP, -(STAT + 32));
    asm.put(store(Mem::X, LR, SP, link));
    asm.mov_imm(9, 0);
    asm.bind(copy);
    asm.put(access_at(true, Mem::B, 10, 0, 9, false));
    asm.put(access_at(false, Mem::B, 10, 1, 9, false));
    asm.jump_zero(10, copied);
    asm.add_imm(9, 9, 1);
    asm.put(a64::cmp_imm(9, 1024));
    asm.jump_if(Cc::Ne, copy);
    asm.mov_imm(0, -ENAMETOOLONG);
    asm.jump(out);
    asm.bind(copied);
    asm.mov_imm(0, -ENOENT);
    asm.jump_zero(9, out);
    asm.mov_imm(11, 0);
    asm.bind(trim);
    asm.add_imm(12, 9, -1);
    asm.put(access_at(true, Mem::B, 10, 1, 12, false));
    asm.put(a64::cmp_imm(10, slash));
    asm.jump_if(Cc::Ne, trimmed);
    asm.mov_imm(11, SLASH);
    asm.put(mov(9, 12));
    asm.jump_not_zero(9, trim);
    asm.put(store(Mem::B, ZR, 1, 1));
    asm.mov_imm(0, 0);
    asm.mov_imm(1, ROOT | SLASH);
    asm.jump(out);
    asm.bind(trimmed);
    asm.put(access_at(false, Mem::B, ZR, 1, 9, false));
    // The last part starts at x12.
    asm.bind(last);
    asm.put(access_at(true, Mem::B, 10, 1, 12, false));
    asm.put(a64::cmp_imm(10, slash));
    asm.add_imm(13, 12, 1);
    asm.put(a64::select(a64::Else::Same, 12, 13, 12, Cc::Eq));
    asm.jump_if(Cc::Eq, found);
    asm.jump_zero(12, found);
    asm.add_imm(12, 12, -1);
    asm.jump(last);
    asm.bind(found);
    asm.put(a64::add(2, 1, 12));
    asm.put(load(Mem::H, 10, 2, 0)); // with the zero after `.`
    asm.put(a64::sub(9, 9, 12));
    for (bytes, length, says) in [(0x2E, 1, DOT), (0x2E2E, 2, DOT_DOT)] {
        let other = asm.label();
        asm.mov_imm(12, bytes);
        asm.put(a64::cmp(10, 12));
        asm.jump_if(Cc::Ne, other);
        asm.put(a64::cmp_imm(9, length));
        asm.jump_if(Cc::Ne, other);
        asm.add_imm(11, 11, says);
        asm.bind(other);
    }
    asm.put(store(Mem::X, 11, SP, kind));
    keep(asm, 10, 2, part);
    asm.mov_imm(10, 0x2E);
    asm.put(store(Mem::H, 10, 2, 0));
    asm.put(mov(0, 1));
    asm.add_imm(1, SP, 0);
    rt.checked(asm, "_stat");
    back(asm, 10, 2, part);
    asm.put(store(Mem::H, 10, 2, 0));
    asm.put(load(Mem::X, 1, SP, kind));
    asm.bind(out);
    asm.put(load(Mem::X, LR, SP, link));
    asm.add_imm(SP, SP, STAT + 32);
    asm.put(a64::RET);
}

/// Goes up from the directory of the name, `..` by `..`, to the one that is its own parent.
fn within(rt: &mut Runtime, asm: &mut Asm) {
    let [up, no, yes, out] = std::array::from_fn(|_| asm.label());
    asm.bind(rt.shared.within);
    // [0]: struct stat, then the return address and the operand, where the name ends, the last number
    let (link, last, name) = (STAT, STAT + 16, STAT + 32);
    asm.add_imm(SP, SP, -(name + NAME));
    keep(asm, LR, 1, link);
    asm.add_imm(1, SP, name);
    asm.call(rt.shared.place);
    asm.jump_not_zero(0, no);
    asm.mov_imm(9, 0x2E);
    asm.put(store(Mem::H, 9, 2, 0));
    asm.add_imm(9, 2, 1);
    keep(asm, 9, ZR, last);
    asm.bind(up);
    asm.add_imm(0, SP, name);
    asm.add_imm(1, SP, 0);
    rt.checked(asm, "_stat");
    asm.jump_not_zero(0, no);
    asm.put(load(Mem::X, 10, SP, ST_INO));
    asm.put(load(Mem::W, 11, SP, ST_DEV));
    asm.put(load(Mem::X, 12, SP, link + 8));
    asm.put(load(Mem::X, 13, 12, ST_INO));
    asm.put(load(Mem::W, 14, 12, ST_DEV));
    asm.put(a64::cmp(10, 13));
    let other = asm.label();
    asm.jump_if(Cc::Ne, other);
    asm.put(a64::cmp(11, 14));
    asm.jump_if(Cc::Eq, yes);
    asm.bind(other);
    back(asm, 9, 13, last);
    asm.put(a64::cmp(10, 13)); // `/..` is `/`
    asm.jump_if(Cc::Eq, no);
    asm.mov_imm(11, i64::from(u32::from_le_bytes(*b"/..\0")));
    asm.put(store(Mem::W, 11, 9, 0));
    asm.add_imm(9, 9, 3);
    keep(asm, 9, 10, last);
    asm.add_imm(11, SP, name + 1024);
    asm.put(a64::cmp(9, 11));
    asm.jump_if(Cc::Lo, up);
    asm.bind(no);
    asm.mov_imm(0, 0);
    asm.jump(out);
    asm.bind(yes);
    asm.mov_imm(0, 1);
    asm.bind(out);
    asm.put(load(Mem::X, LR, SP, link));
    asm.add_imm(SP, SP, name + NAME);
    asm.put(a64::RET);
}

fn find(rt: &Runtime, asm: &mut Asm) {
    let (next, found) = (asm.label(), asm.label());
    asm.bind(rt.shared.find);
    rt.state(asm, 9, MADE_UP + 8);
    asm.mov_imm(11, FILES);
    asm.bind(next);
    asm.put(load(Mem::X, 12, 9, 0));
    asm.put(a64::cmp(12, 10));
    asm.jump_if(Cc::Eq, found);
    asm.add_imm(9, 9, FILE);
    asm.add_imm(11, 11, -1);
    asm.jump_not_zero(11, next);
    asm.mov_imm(9, 0);
    asm.bind(found);
    asm.put(a64::RET);
}

fn address(rt: &Runtime, asm: &mut Asm) {
    let [copy, four, six, other, invalid, set] = std::array::from_fn(|_| asm.label());
    asm.bind(rt.shared.address);
    // Of 2 to 128 bytes, the size of `struct sockaddr_storage`.
    asm.put(addsub_imm(true, false, 8, 2, 2));
    asm.put(a64::cmp_imm(8, 126));
    asm.jump_if(Cc::Hi, invalid);
    asm.put(mov(8, 2));
    asm.bind(copy);
    asm.add_imm(8, 8, -1);
    asm.put(access_at(true, Mem::B, 9, 1, 8, false));
    asm.put(access_at(false, Mem::B, 9, 6, 8, false));
    asm.jump_not_zero(8, copy);
    asm.put(load(Mem::H, 9, 6, 0)); // the family; macOS has a length and one byte for it
    asm.put(a64::cmp_imm(9, 2));
    asm.jump_if(Cc::Eq, four);
    asm.put(a64::cmp_imm(9, 10));
    asm.jump_if(Cc::Eq, six);
    asm.put(a64::cmp_imm(9, 255));
    asm.jump_if(Cc::Ls, set);
    asm.jump(other);
    // Linux takes a longer address for what it needs of it, and macOS only the exact length.
    asm.bind(four);
    asm.put(a64::cmp_imm(2, 16));
    asm.jump_if(Cc::Lo, invalid);
    asm.mov_imm(2, 16);
    asm.jump(set);
    asm.bind(six);
    asm.put(a64::cmp_imm(2, 24));
    asm.jump_if(Cc::Lo, invalid);
    let whole = asm.label();
    asm.put(a64::cmp_imm(2, 28));
    asm.jump_if(Cc::Hs, whole);
    asm.put(store(Mem::W, ZR, 6, 24)); // no scope
    asm.bind(whole);
    asm.mov_imm(2, 28);
    asm.mov_imm(9, 30);
    asm.bind(set);
    asm.put(store(Mem::B, 2, 6, 0));
    asm.put(store(Mem::B, 9, 6, 1));
    asm.put(mov(1, 6));
    asm.mov_imm(7, 0);
    asm.put(a64::RET);
    asm.bind(other);
    asm.mov_imm(7, -EAFNOSUPPORT);
    asm.put(a64::RET);
    asm.bind(invalid);
    asm.mov_imm(7, -EINVAL);
    asm.put(a64::RET);
}

fn listens(rt: &mut Runtime, asm: &mut Asm) {
    let failed = asm.label();
    asm.bind(rt.shared.listens);
    asm.add_imm(SP, SP, -160);
    asm.put(store(Mem::X, LR, SP, 144));
    asm.mov_imm(1, IPPROTO_TCP);
    asm.mov_imm(2, TCP_CONNECTION_INFO);
    socket_option(rt, asm, 16, 112, 136);
    asm.jump_not_zero(0, failed);
    asm.put(load(Mem::B, 9, SP, 16));
    asm.put(a64::cmp_imm(9, TCPS_LISTEN));
    asm.put(a64::cset(0, Cc::Eq));
    asm.bind(failed);
    asm.put(load(Mem::X, LR, SP, 144));
    asm.add_imm(SP, SP, 160);
    asm.put(a64::RET);
}

/// `getsockopt(x0, x1, x2, sp + at, size)`, with the size at `sp + length`. `x0` is 0, or minus the
/// number of the error.
fn socket_option(rt: &mut Runtime, asm: &mut Asm, at: i64, size: i64, length: i64) {
    asm.mov_imm(9, size);
    asm.put(store(Mem::X, 9, SP, length));
    asm.add_imm(3, SP, at);
    asm.add_imm(4, SP, length);
    rt.checked(asm, "_getsockopt");
}

/// `x0` = `fcntl(x0, command, x9)`
fn fcntl(rt: &mut Runtime, asm: &mut Asm, command: i64) {
    asm.put(store(Mem::X, 9, SP, 0));
    asm.mov_imm(1, command);
    rt.checked(asm, "_fcntl");
}

/// `r` = what the table has for the signal `r`, if it is one of its numbers. Destroys `x11`.
fn signal(asm: &mut Asm, r: u8, table: [u8; 32]) {
    let (numbers, after) = (asm.label(), asm.label());
    asm.put(a64::cmp_imm(r, 32));
    asm.jump_if(Cc::Hs, after);
    asm.address(11, numbers);
    asm.put(access_at(true, Mem::B, r, 11, r, false));
    asm.jump(after);
    asm.bind(numbers);
    asm.bytes(&table);
    asm.bind(after);
}

/// `r` = min(`r`, [`MOST`])
fn at_most(asm: &mut Asm, r: u8) {
    asm.mov_imm(9, MOST);
    asm.put(a64::cmp(r, 9));
    asm.put(a64::select(a64::Else::Same, r, r, 9, Cc::Lo));
}

/// Calls a function whose result has 64 bits, negative only for an error.
fn long(rt: &mut Runtime, asm: &mut Asm, name: &'static str) {
    rt.function(asm, name);
    rt.or_error(asm);
}

/// In a program with threads: the entries of made-up files are for this thread until [`give_files_back`].
/// `x0`-`x5` stay.
fn take_files(rt: &Runtime, asm: &mut Asm) {
    if rt.has_threads() {
        a64par::lock(rt, asm, FILES_LOCK);
    }
}

/// `x0`-`x5` stay.
fn give_files_back(rt: &Runtime, asm: &mut Asm) {
    if rt.has_threads() {
        a64par::unlock(rt, asm, FILES_LOCK);
    }
}

/// `x9` = the entry of the made-up file `x0`; goes to `none` if it is not one. The entries are taken
/// if it is.
fn made_up(rt: &Runtime, asm: &mut Asm, none: Label) {
    let (found, not) = (asm.label(), asm.label());
    // If this file is made up, this thread sees that there is one.
    rt.state(asm, 9, MADE_UP);
    asm.put(load(Mem::X, 9, 9, 0));
    asm.jump_zero(9, none);
    take_files(rt, asm);
    asm.put(a64::extract(true, 10, 0, 0, 32));
    asm.put(addsub_imm(false, true, 10, 10, 1));
    asm.jump_if(Cc::Le, not);
    asm.call(rt.shared.find);
    asm.jump_not_zero(9, found);
    asm.bind(not);
    give_files_back(rt, asm);
    asm.jump(none);
    asm.bind(found);
}

/// Adds `k` to the number of made-up files. Destroys `x9` and `x10`.
fn count_files(rt: &Runtime, asm: &mut Asm, k: i64) {
    rt.state(asm, 9, MADE_UP);
    asm.put(load(Mem::X, 10, 9, 0));
    asm.add_imm(10, 10, k);
    asm.put(store(Mem::X, 10, 9, 0));
}

/// One operation: absolute addresses and numbers in `x0`-`x5`, the result in `x0`.
pub(crate) fn operation(rt: &mut Runtime, asm: &mut Asm, op: SysOp) {
    let done = asm.label();
    let files = rt.uses.has_sys(SysOp::Open);
    // Linux looks at the name first, and macOS at the directory.
    let below = (SysOp::OpenAt..=SysOp::RenameAt).contains(&op);
    if below {
        let named = asm.label();
        asm.put(load(Mem::B, 9, 1, 0));
        asm.jump_not_zero(9, named);
        asm.mov_imm(0, -ENOENT);
        asm.jump(done);
        asm.bind(named);
        // [0]: the directory
        asm.add_imm(SP, SP, -16);
        asm.put(store(Mem::X, 0, SP, 0));
    }
    match op {
        SysOp::Read => {
            if files {
                let real = asm.label();
                made_up(rt, asm, real);
                read_made_up(asm);
                give_files_back(rt, asm);
                asm.jump(done);
                asm.bind(real);
            }
            at_most(asm, 2);
            long(rt, asm, "_read");
        }
        SysOp::Write => {
            at_most(asm, 2);
            long(rt, asm, "_write");
        }
        SysOp::Open => open(rt, asm),
        SysOp::Close => {
            if files {
                let real = asm.label();
                made_up(rt, asm, real);
                asm.put(store(Mem::X, ZR, 9, 0));
                count_files(rt, asm, -1);
                give_files_back(rt, asm);
                asm.bind(real);
            }
            rt.checked(asm, "_close");
        }
        SysOp::Stat => stat(rt, asm, "_stat", false),
        SysOp::Lstat => stat(rt, asm, "_lstat", false),
        SysOp::Fstat => stat(rt, asm, "_fstat", files),
        SysOp::OpenAt => open_at(rt, asm),
        SysOp::StatAt => stat(rt, asm, STAT_AT, false),
        SysOp::MkdirAt => rt.checked(asm, "_mkdirat"),
        SysOp::ReadlinkAt => long(rt, asm, "_readlinkat"),
        SysOp::UnlinkAt => unlink_at(rt, asm),
        SysOp::RenameAt => {
            let (any, done) = (asm.label(), asm.label());
            asm.jump_zero(4, any);
            unless_taken(rt, asm, done);
            asm.mov_imm(4, 4); // RENAME_EXCL
            rt.checked(asm, "_renameatx_np");
            asm.jump(done);
            asm.bind(any);
            rt.checked(asm, "_renameat");
            asm.bind(done);
        }
        SysOp::Lseek => {
            if files {
                let (real, other) = (asm.label(), asm.label());
                made_up(rt, asm, real);
                // Only back to the start.
                asm.put(a64::logic(Logic::Orr, false, 10, 1, 2, Shift::Lsl, 0));
                asm.mov_imm(0, -EINVAL);
                asm.jump_not_zero(10, other);
                asm.put(load(Mem::X, 10, 9, 24));
                asm.put(pair(false, 10, ZR, 9, 8, Step::None));
                asm.mov_imm(0, 0);
                asm.bind(other);
                give_files_back(rt, asm);
                asm.jump(done);
                asm.bind(real);
            }
            // SEEK_DATA and SEEK_HOLE are 3 and 4, and the other way round on macOS.
            let plain = asm.label();
            asm.put(addsub_imm(true, false, 9, 2, 3));
            asm.put(a64::cmp_imm(9, 1));
            asm.jump_if(Cc::Hi, plain);
            asm.mov_imm(9, 7);
            asm.put(a64::sub(2, 9, 2));
            asm.bind(plain);
            long(rt, asm, "_lseek");
        }
        SysOp::Dup => dup(rt, asm, files),
        SysOp::Fsync => {
            asm.add_imm(SP, SP, -32);
            asm.put(store(Mem::X, 0, SP, 16));
            asm.mov_imm(9, 0);
            fcntl(rt, asm, F_FULLFSYNC);
            let through = asm.label();
            asm.jump_bit(false, 0, 63, through);
            // Not every file system knows it. Any other error is that of the disk, which `fsync` might not tell again.
            let unknown = asm.label();
            for error in [EOPNOTSUPP, EINVAL, ENOTTY] {
                asm.put(addsub_imm(false, true, ZR, 0, error as u64));
                asm.jump_if(Cc::Eq, unknown);
            }
            asm.jump(through);
            asm.bind(unknown);
            asm.put(load(Mem::X, 0, SP, 16));
            rt.checked(asm, "_fsync");
            instead(asm, EOPNOTSUPP as u64, EINVAL);
            asm.bind(through);
            asm.add_imm(SP, SP, 32);
        }
        SysOp::Fchmod => rt.checked(asm, "_fchmod"),
        SysOp::Fchown => rt.checked(asm, "_fchown"),
        // The functions here have two operands more: a place in the value, which is for a kind of attribute that Linux has not, and how
        // links are followed.
        SysOp::Getxattr => {
            asm.mov_imm(4, 0);
            asm.mov_imm(5, 0);
            long(rt, asm, "_fgetxattr");
        }
        SysOp::Setxattr => {
            asm.mov_imm(4, 0);
            asm.mov_imm(5, 0);
            rt.checked(asm, "_fsetxattr");
        }
        SysOp::Listxattr => {
            asm.mov_imm(3, 0);
            long(rt, asm, "_flistxattr");
        }
        SysOp::Removexattr => {
            asm.mov_imm(2, 0);
            rt.checked(asm, "_fremovexattr");
        }
        SysOp::CopyAccess => copy_access(rt, asm),
        SysOp::Rename => rename(rt, asm),
        SysOp::Mkdir => {
            // For the name of a file with a slash after it, Linux says that there is something.
            named(rt, asm, "_mkdir", &[ENOTDIR], |rt, asm, out| {
                asm.add_imm(0, SP, 16 + STAT);
                asm.add_imm(1, SP, 16);
                rt.checked(asm, "_lstat");
                asm.jump_not_zero(0, out);
                asm.mov_imm(9, -EEXIST);
                asm.put(store(Mem::X, 9, SP, 0));
            });
        }
        SysOp::Rmdir => {
            named(rt, asm, "_rmdir", &[EINVAL, EISDIR], |_, asm, out| {
                asm.put(a64::logic_imm(Logic::And, 1, 1, 3));
                for (kind, error) in [(DOT_DOT, ENOTEMPTY), (ROOT, EBUSY)] {
                    let other = asm.label();
                    asm.put(a64::cmp_imm(1, kind as u64));
                    asm.jump_if(Cc::Ne, other);
                    asm.mov_imm(9, -error);
                    asm.put(store(Mem::X, 9, SP, 0));
                    asm.jump(out);
                    asm.bind(other);
                }
            });
        }
        SysOp::Unlink => {
            // [16]: the path, [32]: struct stat
            asm.add_imm(SP, SP, -176);
            asm.put(store(Mem::X, 0, SP, 16));
            rt.checked(asm, "_unlink");
            let out = asm.label();
            asm.put(addsub_imm(false, true, ZR, 0, EPERM));
            asm.jump_if(Cc::Ne, out);
            asm.put(load(Mem::X, 0, SP, 16));
            asm.add_imm(1, SP, 32);
            rt.checked(asm, "_lstat");
            let same = asm.label();
            asm.jump_not_zero(0, same);
            asm.put(load(Mem::H, 9, SP, 36));
            asm.put(a64::logic_imm(Logic::And, 9, 9, 0xF000));
            asm.put(a64::cmp_imm(9, 0x4000)); // S_IFDIR
            asm.mov_imm(0, -EISDIR);
            asm.jump_if(Cc::Eq, out);
            asm.bind(same);
            asm.mov_imm(0, -(EPERM as i64));
            asm.bind(out);
            asm.add_imm(SP, SP, 176);
        }
        SysOp::Getdents => entries(rt, asm),
        SysOp::ClockGettime => {
            clock(asm, done);
            rt.checked(asm, "_clock_gettime");
        }
        SysOp::Sleep => sleep(rt, asm),
        SysOp::Getrandom => random(rt, asm),
        SysOp::Socket => socket(rt, asm),
        SysOp::Connect => connect(rt, asm),
        SysOp::Accept => accept(rt, asm),
        SysOp::Sendto => {
            asm.add_imm(SP, SP, -144);
            message_flags(asm);
            let (no_address, out) = (asm.label(), asm.label());
            asm.put(store(Mem::X, 5, SP, 128));
            // No address: as if there were none. (A connected socket needs none.)
            asm.jump_zero(5, no_address);
            keep(asm, 1, 2, 0);
            asm.put(mov(1, 4));
            asm.put(mov(2, 5));
            asm.add_imm(6, SP, 16);
            asm.call(rt.shared.address);
            asm.put(mov(4, 1));
            asm.put(mov(5, 2));
            back(asm, 1, 2, 0);
            let fine = asm.label();
            asm.jump_zero(7, fine);
            asm.put(mov(0, 7));
            asm.jump(out);
            asm.bind(no_address);
            asm.mov_imm(4, 0);
            asm.bind(fine);
            at_most(asm, 2);
            long(rt, asm, "_sendto");
            // What is too long for a datagram of IPv6 is dropped here, without an error.
            asm.put(load(Mem::X, 9, SP, 128));
            asm.jump_zero(9, out);
            asm.mov_imm(9, MOST_IN_DATAGRAM);
            asm.put(a64::cmp(0, 9));
            asm.jump_if(Cc::Le, out);
            asm.mov_imm(0, -EMSGSIZE);
            asm.bind(out);
            asm.add_imm(SP, SP, 144);
        }
        SysOp::Recvfrom => {
            asm.put(pair(false, 4, 5, SP, -16, Step::Before));
            message_flags(asm);
            at_most(asm, 2);
            long(rt, asm, "_recvfrom");
            asm.put(pair(true, 1, 2, SP, 16, Step::After));
            linux_address(asm);
        }
        SysOp::Shutdown => {
            asm.add_imm(SP, SP, -32);
            keep(asm, 0, 1, 16);
            rt.checked(asm, "_shutdown");
            let (out, not_connected) = (asm.label(), asm.label());
            asm.put(addsub_imm(false, true, ZR, 0, ENOTCONN));
            asm.jump_if(Cc::Ne, out);
            asm.put(load(Mem::X, 0, SP, 16));
            asm.call(rt.shared.listens);
            asm.put(a64::cmp_imm(0, 1));
            asm.jump_if(Cc::Ne, not_connected);
            back(asm, 0, 1, 16);
            // A listener has no writing side: that is no error, and changes nothing.
            asm.put(a64::cmp_imm(1, 1));
            let end = asm.label();
            asm.jump_if(Cc::Ne, end);
            asm.mov_imm(0, 0);
            asm.jump(out);
            asm.bind(end);
            asm.mov_imm(1, 0); // SAE_ASSOCID_ANY
            asm.mov_imm(2, 0); // SAE_CONNID_ANY
            rt.checked(asm, "_disconnectx");
            asm.jump_zero(0, out);
            asm.bind(not_connected);
            asm.mov_imm(0, -(ENOTCONN as i64));
            asm.bind(out);
            asm.add_imm(SP, SP, 32);
        }
        SysOp::Bind => {
            asm.add_imm(SP, SP, -144);
            asm.add_imm(6, SP, 16);
            asm.call(rt.shared.address);
            let (fine, out) = (asm.label(), asm.label());
            asm.jump_zero(7, fine);
            asm.put(mov(0, 7));
            asm.jump(out);
            asm.bind(fine);
            rt.checked(asm, "_bind");
            asm.bind(out);
            asm.add_imm(SP, SP, 144);
        }
        SysOp::Listen => rt.checked(asm, "_listen"),
        SysOp::Getsockname | SysOp::Getpeername => {
            asm.put(pair(false, 1, 2, SP, -16, Step::Before));
            if op == SysOp::Getsockname {
                rt.checked(asm, "_getsockname");
            } else {
                rt.checked(asm, "_getpeername");
                // The connection is over.
                instead(asm, EINVAL as u64, ENOTCONN as i64);
            }
            asm.put(pair(true, 1, 2, SP, 16, Step::After));
            linux_address(asm);
        }
        SysOp::Setsockopt => option(rt, asm, "_setsockopt"),
        SysOp::Getsockopt => option(rt, asm, "_getsockopt"),
        SysOp::Poll => poll(rt, asm),
        SysOp::Pipe => {
            // Both ends are always closed when the program runs another. [16]: the ends, [24]: the flags
            let failed = asm.label();
            asm.add_imm(SP, SP, -32);
            asm.put(store(Mem::X, 0, SP, 16));
            asm.put(store(Mem::X, 1, SP, 24));
            asm.put(a64::logic_imm(Logic::And, 9, 1, !(1 << SOCK_CLOEXEC)));
            asm.put(a64::logic_imm(Logic::And, 9, 9, !(1 << SOCK_NONBLOCK)));
            asm.mov_imm(0, -EINVAL);
            asm.jump_not_zero(9, failed);
            asm.put(load(Mem::X, 0, SP, 16));
            rt.checked(asm, "_pipe");
            asm.jump_not_zero(0, failed);
            for end in [0, 4] {
                asm.put(load(Mem::X, 9, SP, 16));
                asm.put(load(Mem::W, 0, 9, end));
                asm.mov_imm(9, 1);
                fcntl(rt, asm, F_SETFD);
                let waits = asm.label();
                asm.put(load(Mem::X, 10, SP, 24));
                asm.jump_bit(false, 10, SOCK_NONBLOCK, waits);
                asm.put(load(Mem::X, 9, SP, 16));
                asm.put(load(Mem::W, 0, 9, end));
                asm.mov_imm(9, O_NONBLOCK as i64);
                fcntl(rt, asm, F_SETFL);
                asm.bind(waits);
            }
            asm.mov_imm(0, 0);
            asm.bind(failed);
            asm.add_imm(SP, SP, 32);
        }
        SysOp::Nonblock => {
            let (waits, done, out) = (asm.label(), asm.label(), asm.label());
            // [16]: the descriptor, [24]: whether not to wait
            asm.add_imm(SP, SP, -32);
            asm.put(load(Mem::W, 9, 2, 0));
            keep(asm, 0, 9, 16);
            asm.jump_zero(9, waits);
            asm.mov_imm(9, O_NONBLOCK as i64);
            asm.bind(waits);
            fcntl(rt, asm, F_SETFL);
            asm.jump_not_zero(0, out);
            back(asm, 0, 9, 16);
            asm.mov_imm(10, 0);
            asm.jump_zero(9, done);
            // Now it is the program that wants it so, and not `accept`: its mark goes. What is no socket has none.
            asm.put(store(Mem::X, 10, SP, 24));
            asm.mov_imm(1, SOL_SOCKET);
            asm.mov_imm(2, SO_NOSIGPIPE);
            asm.add_imm(3, SP, 24);
            asm.mov_imm(4, 4);
            rt.function(asm, "_setsockopt");
            asm.bind(done);
            asm.mov_imm(0, 0);
            asm.bind(out);
            asm.add_imm(SP, SP, 32);
        }
        SysOp::Sigmask => {
            // The numbers of the ways are one higher, and those of the first signals the same.
            asm.add_imm(SP, SP, -80);
            keep(asm, 0, 1, 16);
            swap_ignored(rt, asm);
            back(asm, 0, 1, 16);
            asm.add_imm(0, 0, 1);
            asm.mov_imm(2, 0);
            rt.checked(asm, "_sigprocmask");
            asm.add_imm(SP, SP, 80);
        }
        SysOp::Watch => {
            // poll(x0, how many entries, milliseconds, rounded up)
            let (wrong, out) = (asm.label(), asm.label());
            asm.put(a64::extract(false, 1, 1, 3, 61));
            asm.put(load(Mem::X, 9, 2, 0));
            asm.put(load(Mem::X, 10, 2, 8));
            // Linux refuses a time that is none. Without a sign it would be a long one.
            asm.jump_bit(true, 9, 63, wrong);
            asm.mov_imm(11, 1_000_000_000);
            asm.put(a64::cmp(10, 11));
            asm.jump_if(Cc::Hs, wrong);
            asm.mov_imm(11, 2_000_000);
            asm.put(a64::cmp(9, 11));
            asm.put(a64::select(a64::Else::Same, 9, 9, 11, Cc::Lo));
            asm.mov_imm(11, 1000);
            asm.put(a64::madd(false, 9, 9, 11, ZR));
            asm.mov_imm(11, 999_999);
            asm.put(a64::add(10, 10, 11));
            asm.mov_imm(11, 1_000_000);
            asm.put(a64::udiv(10, 10, 11));
            asm.put(a64::add(2, 9, 10));
            rt.checked(asm, "_poll");
            asm.jump(out);
            asm.bind(wrong);
            asm.mov_imm(0, -EINVAL);
            asm.bind(out);
        }
        SysOp::Processor | SysOp::Cipher | SysOp::Multiply | SysOp::Digest | SysOp::Digest1 | SysOp::Digest512 | SysOp::Fold => {
            unreachable!("instructions, of `crypt.rs`")
        }
        SysOp::Sigwait => {
            // It gives the number of an error, and the signal in memory.
            let failed = asm.label();
            asm.add_imm(SP, SP, -16);
            asm.add_imm(1, SP, 0);
            rt.function(asm, "_sigwait");
            asm.put(a64::extract(false, 9, 0, 0, 32));
            asm.jump_not_zero(9, failed);
            asm.put(load(Mem::W, 9, SP, 0));
            asm.put(a64::addsub(true, false, 9, ZR, 9, Shift::Lsl, 0));
            asm.bind(failed);
            asm.put(a64::addsub(true, false, 0, ZR, 9, Shift::Lsl, 0));
            asm.add_imm(SP, SP, 16);
        }
        // `madvise` only marks the pages there, and they count until the system is short of memory. New ones in their
        // place are what the call gives on Linux.
        SysOp::Discard => rt.map_again(asm),
        SysOp::Truncate => rt.checked(asm, "_ftruncate"),
        SysOp::Flags => {
            let done = asm.label();
            asm.add_imm(SP, SP, -16);
            asm.mov_imm(9, 0);
            fcntl(rt, asm, F_GETFL);
            asm.add_imm(SP, SP, 16);
            asm.jump_bit(true, 0, 63, done);
            // `O_NONBLOCK` as Linux has it.
            asm.put(a64::extract(false, 0, 0, O_NONBLOCK.trailing_zeros() as u8, 1));
            asm.put(a64::shift_imm(Shift::Lsl, 0, 0, 11));
            asm.bind(done);
        }
        SysOp::Lock | SysOp::FindLock => {
            // [16]: the struct flock of macOS: the first byte, the number of bytes, a process, the kind and where the range
            // counts from. [48]: where the program has its own.
            let (wrong, called, out) = (asm.label(), asm.label(), asm.label());
            asm.add_imm(SP, SP, -64);
            asm.put(store(Mem::X, 2, SP, 48));
            // Linux takes no process, and no other kinds. A lock to look for is one to read or to write.
            asm.put(load(Mem::W, 9, 2, 24));
            asm.jump_not_zero(9, wrong);
            asm.put(load(Mem::H, 9, 2, 0));
            asm.put(a64::cmp_imm(9, if op == SysOp::Lock { 2 } else { 1 }));
            asm.jump_if(Cc::Hi, wrong);
            asm.put(load(Mem::X, 9, 2, 8));
            asm.put(load(Mem::X, 10, 2, 16));
            asm.put(pair(false, 9, 10, SP, 16, Step::None));
            asm.put(store(Mem::X, ZR, SP, 32));
            asm.put(load(Mem::H, 9, 2, 0));
            // 0, 1 and 2 are 1, 3 and 2 there.
            asm.put(a64::logic(Logic::Orr, false, 9, ZR, 9, Shift::Lsl, 3));
            asm.mov_imm(10, 0x0002_0301);
            asm.put(a64::shift_by(Shift::Lsr, 10, 10, 9));
            asm.put(a64::logic_imm(Logic::And, 10, 10, 0xFF));
            asm.put(store(Mem::H, 10, SP, 36));
            asm.put(load(Mem::H, 10, 2, 2));
            asm.put(store(Mem::H, 10, SP, 38));
            asm.add_imm(9, SP, 16);
            fcntl(rt, asm, if op == SysOp::Lock { F_OFD_SETLK } else { F_OFD_GETLK });
            asm.jump(called);
            asm.bind(wrong);
            asm.mov_imm(0, -EINVAL);
            asm.bind(called);
            if op == SysOp::FindLock {
                // 1, 2 and 3 are 0, 2 and 1 here. After an error everything stays what it was.
                asm.jump_not_zero(0, out);
                asm.put(load(Mem::X, 2, SP, 48));
                asm.put(load(Mem::H, 9, SP, 36));
                asm.put(a64::logic(Logic::Orr, false, 9, ZR, 9, Shift::Lsl, 3));
                asm.mov_imm(10, 0x0102_0000);
                asm.put(a64::shift_by(Shift::Lsr, 10, 10, 9));
                asm.put(a64::logic_imm(Logic::And, 10, 10, 0xFF));
                asm.put(store(Mem::H, 10, 2, 0));
                // Where nobody has a lock, only the kind says so.
                asm.put(a64::cmp_imm(10, 2));
                asm.jump_if(Cc::Eq, out);
                asm.put(load(Mem::H, 9, SP, 38));
                asm.put(store(Mem::H, 9, 2, 2));
                asm.put(load(Mem::X, 9, SP, 16));
                asm.put(store(Mem::X, 9, 2, 8));
                asm.put(load(Mem::X, 9, SP, 24));
                asm.put(store(Mem::X, 9, 2, 16));
                asm.put(load(Mem::W, 9, SP, 32));
                asm.put(store(Mem::W, 9, 2, 24));
            }
            asm.bind(out);
            asm.add_imm(SP, SP, 64);
        }
        SysOp::Getcwd => {
            // It gives its first operand, or 0 for an error.
            let (there, byte, out) = (asm.label(), asm.label(), asm.label());
            rt.function(asm, "_getcwd");
            asm.jump_not_zero(0, there);
            asm.mov_imm(0, -1);
            rt.or_error(asm);
            asm.jump(out);
            asm.bind(there);
            asm.put(mov(9, 0));
            asm.bind(byte);
            asm.put(load(Mem::B, 10, 9, 0));
            asm.add_imm(9, 9, 1);
            asm.jump_not_zero(10, byte);
            asm.put(a64::sub(0, 9, 0));
            asm.bind(out);
        }
        SysOp::Readlink => long(rt, asm, "_readlink"),
        SysOp::Wait => {
            // [0]: where the status goes. Its lowest 7 bits are the number of a signal, or 0.
            let same = asm.label();
            asm.put(pair(false, 1, ZR, SP, -16, Step::Before));
            rt.checked(asm, "_wait4");
            asm.put(pair(true, 1, ZR, SP, 16, Step::After));
            asm.put(a64::cmp_imm(0, 0));
            asm.jump_if(Cc::Le, same);
            asm.put(load(Mem::B, 9, 1, 0));
            asm.put(a64::logic_imm(Logic::And, 10, 9, 0x7F));
            asm.put(a64::sub(9, 9, 10));
            signal(asm, 10, LINUX_SIGNALS);
            asm.put(a64::add(9, 9, 10));
            asm.put(store(Mem::B, 9, 1, 0));
            asm.bind(same);
        }
        SysOp::Kill => {
            signal(asm, 1, MAC_SIGNALS);
            rt.checked(asm, "_kill");
        }
        SysOp::Getpid => rt.checked(asm, "_getpid"),
        SysOp::Spawn | SysOp::Screen | SysOp::Pty | SysOp::Hold | SysOp::Release => rt.several(asm, op),
    }
    if below {
        in_no_directory(rt, asm);
        if op == SysOp::RenameAt {
            instead(asm, EOPNOTSUPP as u64, EINVAL);
        }
    }
    asm.bind(done);
}

/// What `x0` says after an operation in the open directory whose number is at `SP`, which goes from there. `EOPNOTSUPP` is also what macOS says of a handle
/// that is no directory, and Linux says so.
fn in_no_directory(rt: &mut Runtime, asm: &mut Asm) {
    let [out, none] = std::array::from_fn(|_| asm.label());
    asm.put(load(Mem::X, 9, SP, 0));
    asm.add_imm(SP, SP, 16);
    asm.put(addsub_imm(false, true, ZR, 0, EOPNOTSUPP as u64));
    asm.jump_if(Cc::Ne, out);
    asm.add_imm(SP, SP, -STAT);
    asm.put(mov(0, 9));
    asm.add_imm(1, SP, 0);
    rt.checked(asm, "_fstat");
    asm.put(load(Mem::H, 9, SP, ST_MODE));
    asm.add_imm(SP, SP, STAT);
    asm.jump_not_zero(0, none);
    asm.put(a64::logic_imm(Logic::And, 9, 9, 0xF000));
    asm.put(a64::cmp_imm(9, 0x4000)); // S_IFDIR
    asm.mov_imm(0, -EOPNOTSUPP);
    asm.jump_if(Cc::Eq, out);
    asm.bind(none);
    asm.mov_imm(0, -ENOTDIR);
    asm.bind(out);
}

/// `renameatx_np(x0, x1, x2, x3)` that replaces nothing gives a file its own name again without an error, where Linux says that there is one. So two names that
/// are the same are looked at before: with an answer in `x0` this goes to `out`.
fn unless_taken(rt: &mut Runtime, asm: &mut Asm, out: Label) {
    let [next, answer, free, differ] = std::array::from_fn(|_| asm.label());
    asm.put(mov(9, 1));
    asm.put(mov(10, 3));
    asm.bind(next);
    asm.put(load(Mem::B, 11, 9, 0));
    asm.put(load(Mem::B, 12, 10, 0));
    asm.put(a64::sub(12, 12, 11));
    asm.jump_not_zero(12, differ);
    asm.add_imm(9, 9, 1);
    asm.add_imm(10, 10, 1);
    asm.jump_not_zero(11, next);
    // [0]: the first directory and name, [16]: the second, [32]: struct stat
    asm.add_imm(SP, SP, -(32 + STAT));
    keep(asm, 0, 1, 0);
    keep(asm, 2, 3, 16);
    asm.add_imm(2, SP, 32);
    asm.mov_imm(3, LINK_ITSELF);
    rt.checked(asm, "_fstatat");
    asm.jump_not_zero(0, answer);
    back(asm, 0, 1, 16);
    asm.add_imm(2, SP, 32);
    asm.mov_imm(3, LINK_ITSELF);
    rt.checked(asm, "_fstatat");
    asm.jump_not_zero(0, free);
    asm.mov_imm(0, -EEXIST);
    asm.bind(answer);
    asm.add_imm(SP, SP, 32 + STAT);
    asm.jump(out);
    asm.bind(free);
    back(asm, 0, 1, 0);
    back(asm, 2, 3, 16);
    asm.add_imm(SP, SP, 32 + STAT);
    asm.bind(differ);
}

/// `x0` = the access list of the file `x0`, to be freed. If it has none, goes to `none`, and after an error to `out` with minus its number.
fn access_list(rt: &mut Runtime, asm: &mut Asm, none: Label, out: Label) {
    let there = asm.label();
    rt.function(asm, "_acl_get_fd");
    asm.jump_not_zero(0, there);
    asm.mov_imm(0, -1);
    rt.or_error(asm);
    // Not every file system has such lists.
    for error in [ENOENT, EOPNOTSUPP] {
        asm.put(addsub_imm(false, true, ZR, 0, error as u64));
        asm.jump_if(Cc::Eq, none);
    }
    asm.jump(out);
    asm.bind(there);
}

/// What `cp -p` does for the list of `x0` and the file `x1`, and `chmod -N` for `x1` when `x0` has none.
fn copy_access(rt: &mut Runtime, asm: &mut Asm) {
    /// `FILESEC_ACL` and `_FILESEC_REMOVE_ACL`
    const LIST: i64 = 5;
    const REMOVE: i64 = 1;
    let (none, fine, freed, out) = (asm.label(), asm.label(), asm.label(), asm.label());
    // [0]: the files, [16]: what has to be freed, [24]: the result
    asm.add_imm(SP, SP, -32);
    keep(asm, 0, 1, 0);
    access_list(rt, asm, none, out);
    asm.put(store(Mem::X, 0, SP, 16));
    asm.put(mov(1, 0));
    asm.put(load(Mem::X, 0, SP, 8));
    rt.checked(asm, "_acl_set_fd");
    asm.put(store(Mem::X, 0, SP, 24));
    asm.put(load(Mem::X, 0, SP, 16));
    rt.function(asm, "_acl_free");
    asm.put(load(Mem::X, 0, SP, 24));
    asm.jump(out);
    asm.bind(none);
    asm.put(load(Mem::X, 0, SP, 8));
    access_list(rt, asm, fine, out);
    rt.function(asm, "_acl_free");
    rt.function(asm, "_filesec_init");
    asm.put(store(Mem::X, 0, SP, 16));
    let some = asm.label();
    asm.jump_not_zero(0, some);
    asm.mov_imm(0, -ENOMEM);
    asm.jump(out);
    asm.bind(some);
    asm.mov_imm(1, LIST);
    asm.mov_imm(2, REMOVE);
    rt.checked(asm, "_filesec_set_property");
    asm.jump_not_zero(0, freed);
    asm.put(load(Mem::X, 0, SP, 8));
    asm.put(load(Mem::X, 1, SP, 16));
    rt.checked(asm, "_fchmodx_np");
    asm.bind(freed);
    asm.put(store(Mem::X, 0, SP, 24));
    asm.put(load(Mem::X, 0, SP, 16));
    rt.function(asm, "_filesec_free");
    asm.put(load(Mem::X, 0, SP, 24));
    asm.jump(out);
    asm.bind(fine);
    asm.mov_imm(0, 0);
    asm.bind(out);
    asm.add_imm(SP, SP, 32);
}

/// Goes to `other` unless `x0` is minus the number of one of these errors.
fn unless_one_of(asm: &mut Asm, errors: &[i64], other: Label) {
    asm.put(a64::sub(9, ZR, 0));
    asm.put(a64::cmp_imm(9, 63));
    asm.jump_if(Cc::Hi, other);
    asm.mov_imm(10, errors.iter().fold(0, |set, e| set | 1 << e));
    asm.put(a64::shift_by(Shift::Lsr, 10, 10, 9));
    asm.jump_bit(false, 10, 0, other);
}

/// Calls a function for the name `x0` and looks at the name again after one of `errors`: if its directory is not
/// there, this is the error, and otherwise `then` may put another one at `sp`. It finds what `Shared::place`
/// gives and the name at `sp + 16 + STAT`, and goes to its label when it is done.
fn named(rt: &mut Runtime, asm: &mut Asm, name: &'static str, errors: &[i64], then: impl FnOnce(&mut Runtime, &mut Asm, Label)) {
    let (done, kept) = (asm.label(), asm.label());
    // [0]: the result, [8]: the name, [16]: struct stat, then the name without slashes at its end
    let size = 16 + STAT + NAME;
    asm.add_imm(SP, SP, -size);
    asm.put(store(Mem::X, 0, SP, 8));
    rt.checked(asm, name);
    unless_one_of(asm, errors, done);
    asm.put(store(Mem::X, 0, SP, 0));
    asm.put(load(Mem::X, 0, SP, 8));
    asm.add_imm(1, SP, 16 + STAT);
    asm.call(rt.shared.place);
    asm.jump_not_zero(0, done);
    then(rt, asm, kept);
    asm.bind(kept);
    asm.put(load(Mem::X, 0, SP, 0));
    asm.bind(done);
    asm.add_imm(SP, SP, size);
}

/// Of the errors that say something about the names, Linux reports the first in this order: a
/// directory that is not there, `.`, `..` and `/`, an old name that is too long, no old file, a
/// new name that is too long, a slash after a file, a directory that would get into itself, or
/// replace one it is in, and a file in place of a directory or the other way round.
fn rename(rt: &mut Runtime, asm: &mut Asm) {
    let [done, kept, busy, no_directory, inside, not_empty, directory, new_file, no_new, is_file, short] =
        std::array::from_fn(|_| asm.label());
    // [0]: the result, then the two names, what they end with, both `struct stat`, and a name
    let (names, ends, old, new) = (16, 32, 48, 48 + STAT);
    let text = new + STAT;
    let size = text + NAME;
    asm.add_imm(SP, SP, -size);
    keep(asm, 0, 1, names);
    rt.checked(asm, "_rename");
    unless_one_of(asm, &[ENOENT, EBUSY, EEXIST, ENOTDIR, EISDIR, EINVAL, ENAMETOOLONG, ENOTEMPTY], done);
    asm.put(store(Mem::X, 0, SP, 0));
    for (k, stat) in [(0, old), (1, new)] {
        asm.put(load(Mem::X, 0, SP, names + 8 * k));
        asm.add_imm(1, SP, text);
        asm.call(rt.shared.place);
        asm.jump_not_zero(0, done);
        asm.put(store(Mem::X, 1, SP, ends + 8 * k));
        asm.add_imm(0, SP, text);
        asm.add_imm(1, SP, stat);
        rt.checked(asm, "_lstat");
        // No kind: there is nothing, and the error says why.
        let there = asm.label();
        asm.jump_zero(0, there);
        asm.put(store(Mem::H, ZR, SP, stat + ST_MODE));
        asm.put(store(Mem::X, 0, SP, stat + ERROR));
        asm.bind(there);
    }
    let kind = |asm: &mut Asm, d: u8, stat: i64| {
        asm.put(load(Mem::H, d, SP, stat + ST_MODE));
        asm.put(a64::logic_imm(Logic::And, d, d, 0xF000));
    };
    back(asm, 9, 10, ends);
    for r in [9, 10] {
        asm.put(a64::logic_imm(Logic::Ands, ZR, r, 3));
        asm.jump_if(Cc::Ne, busy);
    }
    kind(asm, 11, old);
    asm.put(load(Mem::X, 0, SP, old + ERROR));
    asm.jump_zero(11, done);
    kind(asm, 12, new);
    asm.jump_not_zero(12, short);
    asm.put(load(Mem::X, 0, SP, new + ERROR));
    asm.put(addsub_imm(false, true, ZR, 0, ENAMETOOLONG as u64));
    asm.jump_if(Cc::Eq, done);
    asm.bind(short);
    asm.put(a64::cmp_imm(11, 0x4000)); // S_IFDIR
    asm.jump_if(Cc::Ne, is_file);
    asm.put(load(Mem::X, 0, SP, names + 8));
    asm.add_imm(1, SP, old);
    asm.call(rt.shared.within);
    asm.jump_not_zero(0, inside);
    let checked = asm.label();
    asm.jump(checked);
    asm.bind(is_file);
    asm.put(a64::logic(Logic::Orr, false, 9, 9, 10, Shift::Lsl, 0));
    asm.jump_bit(true, 9, 2, no_directory);
    asm.bind(checked);
    kind(asm, 11, new);
    asm.jump_zero(11, no_new);
    asm.put(a64::cmp_imm(11, 0x4000));
    asm.jump_if(Cc::Ne, new_file);
    asm.put(load(Mem::X, 0, SP, names));
    asm.add_imm(1, SP, new);
    asm.call(rt.shared.within);
    asm.jump_not_zero(0, not_empty);
    kind(asm, 11, old);
    asm.put(a64::cmp_imm(11, 0x4000));
    asm.jump_if(Cc::Ne, directory);
    asm.jump(kept);
    asm.bind(new_file);
    kind(asm, 11, old);
    asm.put(a64::cmp_imm(11, 0x4000));
    asm.jump_if(Cc::Eq, no_directory);
    asm.bind(no_new);
    asm.bind(kept);
    asm.put(load(Mem::X, 0, SP, 0));
    asm.jump(done);
    for (label, error) in [(busy, EBUSY), (no_directory, ENOTDIR), (inside, EINVAL), (not_empty, ENOTEMPTY), (directory, EISDIR)] {
        asm.bind(label);
        asm.mov_imm(0, -error);
        asm.jump(done);
    }
    asm.bind(done);
    asm.add_imm(SP, SP, size);
}

/// Makes the error `other` of the error `number` in `x0`.
fn instead(asm: &mut Asm, number: u64, other: i64) {
    let same = asm.label();
    asm.put(addsub_imm(false, true, ZR, 0, number));
    asm.jump_if(Cc::Ne, same);
    asm.mov_imm(0, -other);
    asm.bind(same);
}

// ---------------------------------------------------------------------------------------
// Files

/// `x9` = the flags of `open` for those of Linux in `x1`, whose bits 21 and 22 are not set.
fn flags(asm: &mut Asm) {
    asm.put(a64::logic_imm(Logic::And, 9, 1, 3)); // to read, to write or both
    for (bit, flag) in [
        (6, 0x200),    // O_CREAT
        (7, 0x800),    // O_EXCL
        (8, 0x2_0000), // O_NOCTTY
        (9, 0x400),    // O_TRUNC
        (10, 0x8),     // O_APPEND
        (11, O_NONBLOCK),
        (12, 0x40_0000),  // O_DSYNC
        (13, 0x40),       // O_ASYNC
        (16, 0x10_0000),  // O_DIRECTORY
        (17, 0x100),      // O_NOFOLLOW
        (19, 0x100_0000), // O_CLOEXEC
        (20, 0x80),       // O_SYNC
        // With O_DIRECTORY this is O_PATH, and O_SEARCH here: a directory to pass through, which need not be readable.
        (21, 0x4000_0000), // O_EXEC
    ] {
        let without = asm.label();
        asm.jump_bit(false, 1, bit, without);
        asm.put(a64::logic_imm(Logic::Orr, 9, 9, flag));
        asm.bind(without);
    }
}

/// Goes to `no_path` if the flags in `r` have O_PATH without O_DIRECTORY, which macOS has no flag for.
fn without_directory(asm: &mut Asm, r: u8, no_path: Label) {
    let fine = asm.label();
    asm.jump_bit(false, r, 21, fine);
    asm.jump_bit(false, r, 16, no_path);
    asm.bind(fine);
}

/// `openat(x0, x1, x2, x3)`. The name is no file that this runtime makes up.
fn open_at(rt: &mut Runtime, asm: &mut Asm) {
    let [out, no_path, no_name] = std::array::from_fn(|_| asm.label());
    // As in `open`, and [32]: the directory
    asm.add_imm(SP, SP, -48);
    keep(asm, 3, 2, 0); // the mode for `openat`, and the flags
    asm.put(store(Mem::X, 1, SP, 16));
    asm.put(store(Mem::X, 0, SP, 32));
    without_directory(asm, 2, no_path);
    asm.jump_bit(true, 2, 22, no_name);
    asm.put(mov(1, 2));
    flags(asm);
    asm.put(mov(2, 9));
    asm.put(load(Mem::X, 1, SP, 16));
    rt.checked(asm, "_openat");
    asm.put(load(Mem::X, 9, SP, 8));
    asm.jump_bit(false, 9, 6, out);
    created(rt, asm, out, true);
    asm.jump(out);
    asm.bind(no_path);
    asm.mov_imm(0, -EINVAL);
    asm.jump(out);
    asm.bind(no_name);
    asm.mov_imm(0, -EOPNOTSUPP);
    asm.bind(out);
    asm.add_imm(SP, SP, 48);
}

/// `unlinkat(x0, x1, x2)`, whose flag has another number here. Of a directory that is to be removed as a file Linux says what it is.
fn unlink_at(rt: &mut Runtime, asm: &mut Asm) {
    let [out, same, plain] = std::array::from_fn(|_| asm.label());
    // [0]: the directory and the name, [16]: the flag, [32]: struct stat
    asm.add_imm(SP, SP, -(32 + STAT));
    keep(asm, 0, 1, 0);
    asm.put(store(Mem::X, 2, SP, 16));
    asm.jump_zero(2, plain);
    asm.mov_imm(2, 0x80); // AT_REMOVEDIR
    asm.bind(plain);
    rt.checked(asm, "_unlinkat");
    asm.put(addsub_imm(false, true, ZR, 0, EPERM));
    asm.jump_if(Cc::Ne, out);
    asm.put(load(Mem::X, 9, SP, 16));
    asm.jump_not_zero(9, out);
    back(asm, 0, 1, 0);
    asm.add_imm(2, SP, 32);
    asm.mov_imm(3, LINK_ITSELF);
    rt.checked(asm, "_fstatat");
    asm.jump_not_zero(0, same);
    asm.put(load(Mem::H, 9, SP, 32 + ST_MODE));
    asm.put(a64::logic_imm(Logic::And, 9, 9, 0xF000));
    asm.put(a64::cmp_imm(9, 0x4000)); // S_IFDIR
    asm.mov_imm(0, -EISDIR);
    asm.jump_if(Cc::Eq, out);
    asm.bind(same);
    asm.mov_imm(0, -(EPERM as i64));
    asm.bind(out);
    asm.add_imm(SP, SP, 32 + STAT);
}

fn open(rt: &mut Runtime, asm: &mut Asm) {
    let [real, start, out, full, arguments, environment, null, same, again, differs, denied, no_path, no_name] =
        std::array::from_fn(|_| asm.label());
    // [16]: the array of strings or the name, [24]: the handle
    asm.add_imm(SP, SP, -32);
    keep(asm, 2, 1, 0); // the mode for `open`, and the flags
    without_directory(asm, 1, no_path);
    asm.jump_bit(true, 1, 22, no_name);
    flags(asm);
    asm.put(mov(1, 9));
    for (text, strings) in [(arguments, ARGUMENTS), (environment, ENVIRONMENT)] {
        let other = asm.label();
        asm.address(9, text);
        asm.call(same);
        asm.jump_if(Cc::Ne, other);
        rt.state(asm, 9, strings);
        asm.put(load(Mem::X, 9, 9, 0));
        asm.jump(start);
        asm.bind(other);
    }
    asm.jump(real);

    // Whether the text at x0 is that at x9.
    asm.bind(same);
    asm.mov_imm(12, 0);
    asm.bind(again);
    asm.put(access_at(true, Mem::B, 10, 0, 12, false));
    asm.put(access_at(true, Mem::B, 11, 9, 12, false));
    asm.put(a64::cmp(10, 11));
    asm.jump_if(Cc::Ne, differs);
    asm.add_imm(12, 12, 1);
    asm.jump_not_zero(10, again);
    asm.bind(differs);
    asm.put(a64::RET);
    asm.bind(arguments);
    asm.bytes(b"/proc/self/cmdline\0");
    asm.bind(environment);
    asm.bytes(b"/proc/self/environ\0");
    asm.bind(null);
    asm.bytes(b"/dev/null\0");

    asm.bind(start);
    asm.put(store(Mem::X, 9, SP, 16));
    asm.put(a64::logic_imm(Logic::Ands, ZR, 1, 3));
    asm.jump_if(Cc::Ne, denied);
    asm.put(a64::logic_imm(Logic::And, 1, 1, 0x100_0000)); // O_CLOEXEC
    asm.address(0, null);
    rt.checked(asm, "_open");
    asm.jump_bit(true, 0, 63, out);
    asm.put(store(Mem::X, 0, SP, 24));
    take_files(rt, asm);
    asm.mov_imm(10, 0);
    asm.call(rt.shared.find);
    asm.jump_zero(9, full);
    back(asm, 10, 0, 16);
    asm.add_imm(11, 0, 1);
    asm.put(pair(false, 11, 10, 9, 0, Step::None));
    asm.put(pair(false, ZR, 10, 9, 16, Step::None));
    count_files(rt, asm, 1);
    give_files_back(rt, asm);
    asm.jump(out);
    asm.bind(full);
    give_files_back(rt, asm);
    asm.put(load(Mem::X, 0, SP, 24));
    rt.checked(asm, "_close");
    asm.mov_imm(0, -EMFILE);
    asm.jump(out);
    asm.bind(denied);
    asm.mov_imm(0, -EACCES);
    asm.jump(out);
    asm.bind(no_path); // O_PATH for what is no directory
    asm.mov_imm(0, -EINVAL);
    asm.jump(out);
    asm.bind(no_name); // O_TMPFILE, which not every file system has on Linux either
    asm.mov_imm(0, -EOPNOTSUPP);
    asm.jump(out);

    asm.bind(real);
    asm.put(store(Mem::X, 0, SP, 16));
    rt.checked(asm, "_open");
    asm.put(load(Mem::X, 9, SP, 8));
    asm.jump_bit(false, 9, 6, out);
    created(rt, asm, out, false);
    asm.bind(out);
    asm.add_imm(SP, SP, 32);
}

/// With `O_CREAT` Linux opens no directory, and says of every name with a slash at its end that it is one.
/// `x0` is what `open` returned, and `sp` as there, with the flags in `x9`. `below`: the name is one in an open directory, so that the error of a look at it from
/// where the program runs says nothing.
fn created(rt: &mut Runtime, asm: &mut Asm, out: Label, below: bool) {
    let [failed, same, directory] = std::array::from_fn(|_| asm.label());
    asm.jump_bit(true, 0, 63, failed);
    // Only a directory opened to be read got here.
    asm.put(a64::logic_imm(Logic::Ands, ZR, 9, 3));
    asm.jump_if(Cc::Ne, out);
    asm.put(store(Mem::X, 0, SP, 24));
    asm.add_imm(SP, SP, -STAT);
    asm.add_imm(1, SP, 0);
    rt.checked(asm, "_fstat");
    asm.put(load(Mem::H, 9, SP, ST_MODE));
    asm.add_imm(SP, SP, STAT);
    asm.put(a64::cmp_imm(0, 0));
    asm.put(load(Mem::X, 0, SP, 24));
    asm.jump_if(Cc::Ne, out);
    asm.put(a64::logic_imm(Logic::And, 9, 9, 0xF000));
    asm.put(a64::cmp_imm(9, 0x4000)); // S_IFDIR
    asm.jump_if(Cc::Ne, out);
    rt.checked(asm, "_close");
    asm.bind(directory);
    asm.mov_imm(0, -EISDIR);
    asm.jump(out);

    asm.bind(failed);
    unless_one_of(asm, &[ENOENT, EEXIST, ENOTDIR, ENAMETOOLONG], out);
    asm.put(store(Mem::X, 0, SP, 24));
    asm.put(load(Mem::X, 0, SP, 16));
    asm.add_imm(SP, SP, -NAME);
    asm.add_imm(1, SP, 0);
    asm.call(rt.shared.place);
    asm.add_imm(SP, SP, NAME);
    asm.jump_not_zero(0, if below { same } else { out });
    asm.put(a64::cmp_imm(1, SLASH as u64));
    asm.jump_if(Cc::Eq, directory);
    asm.put(a64::cmp_imm(1, (ROOT | SLASH) as u64));
    asm.jump_if(Cc::Ne, same);
    asm.put(load(Mem::X, 9, SP, 8));
    asm.jump_bit(false, 9, 7, directory); // without O_EXCL
    asm.bind(same);
    asm.put(load(Mem::X, 0, SP, 24));
}

/// `x0` = how many of the next `x2` bytes of the made-up file at `x9` are at `x1` now.
fn read_made_up(asm: &mut Asm) {
    let [string, byte, done] = std::array::from_fn(|_| asm.label());
    asm.put(pair(true, 10, 11, 9, 8, Step::None));
    asm.mov_imm(0, 0);
    asm.bind(string);
    asm.put(load(Mem::X, 12, 10, 0));
    asm.jump_zero(12, done); // the end of the array
    asm.bind(byte);
    asm.put(a64::cmp(0, 2));
    asm.jump_if(Cc::Hs, done);
    asm.put(access_at(true, Mem::B, 13, 12, 11, false));
    asm.put(access_at(false, Mem::B, 13, 1, 0, false));
    asm.add_imm(0, 0, 1);
    asm.add_imm(11, 11, 1);
    asm.jump_not_zero(13, byte);
    asm.add_imm(10, 10, 8);
    asm.mov_imm(11, 0);
    asm.jump(string);
    asm.bind(done);
    asm.put(pair(false, 10, 11, 9, 8, Step::None));
}

const STAT_AT: &str = "_fstatat";
/// `AT_SYMLINK_NOFOLLOW`.
const LINK_ITSELF: i64 = 0x20;

fn stat(rt: &mut Runtime, asm: &mut Asm, name: &'static str, files: bool) {
    // [0]: struct stat of macOS, [144]: the first operand, [152]: the place for the answer
    let failed = asm.label();
    asm.add_imm(SP, SP, -160);
    if name == STAT_AT {
        keep(asm, 0, 2, 144);
        asm.add_imm(2, SP, 0);
        asm.mov_imm(3, LINK_ITSELF);
    } else {
        keep(asm, 0, 1, 144);
        asm.add_imm(1, SP, 0);
    }
    rt.checked(asm, name);
    asm.jump_not_zero(0, failed);
    asm.put(load(Mem::X, 1, SP, 152));
    for (m, from, to) in [
        (Mem::W, 0, 0),    // st_dev
        (Mem::X, 8, 8),    // st_ino
        (Mem::H, 6, 16),   // st_nlink
        (Mem::H, 4, 24),   // st_mode, and st_uid is 0 until
        (Mem::X, 16, 28),  // st_uid and st_gid
        (Mem::W, 24, 40),  // st_rdev
        (Mem::X, 96, 48),  // st_size
        (Mem::W, 112, 56), // st_blksize
        (Mem::X, 104, 64), // st_blocks
        (Mem::X, 32, 72),  // st_atim
        (Mem::X, 40, 80),
        (Mem::X, 48, 88), // st_mtim
        (Mem::X, 56, 96),
        (Mem::X, 64, 104), // st_ctim
        (Mem::X, 72, 112),
    ] {
        asm.put(load(m, 9, SP, from));
        asm.put(access(false, Mem::X, 9, 1, to));
    }
    asm.put(store(Mem::W, ZR, 1, 36));
    asm.put(pair(false, ZR, ZR, 1, 120, Step::None));
    asm.put(store(Mem::X, ZR, 1, 136));
    if files {
        // A made-up file is one that everybody may read.
        asm.put(load(Mem::X, 0, SP, 144));
        let real = asm.label();
        made_up(rt, asm, real);
        give_files_back(rt, asm);
        asm.mov_imm(9, 0o100444);
        asm.put(store(Mem::W, 9, 1, 24));
        asm.put(store(Mem::X, ZR, 1, 40));
        asm.bind(real);
        asm.mov_imm(0, 0);
    }
    asm.bind(failed);
    asm.add_imm(SP, SP, 160);
}

fn dup(rt: &mut Runtime, asm: &mut Asm, files: bool) {
    let [out, full] = std::array::from_fn(|_| asm.label());
    // [16]: the old handle, [24]: the new one
    asm.add_imm(SP, SP, -48);
    asm.put(store(Mem::X, 0, SP, 16));
    asm.put(mov(9, 2));
    fcntl(rt, asm, F_DUPFD_CLOEXEC);
    if files {
        asm.jump_bit(true, 0, 63, out);
        asm.put(store(Mem::X, 0, SP, 24));
        asm.put(load(Mem::X, 0, SP, 16));
        let real = asm.label();
        made_up(rt, asm, real);
        asm.put(pair(true, 1, 2, 9, 8, Step::None));
        asm.put(load(Mem::X, 3, 9, 24));
        asm.mov_imm(10, 0);
        asm.call(rt.shared.find);
        asm.jump_zero(9, full);
        asm.put(load(Mem::X, 10, SP, 24));
        asm.add_imm(10, 10, 1);
        asm.put(pair(false, 10, 1, 9, 0, Step::None));
        asm.put(pair(false, 2, 3, 9, 16, Step::None));
        count_files(rt, asm, 1);
        give_files_back(rt, asm);
        asm.bind(real);
        asm.put(load(Mem::X, 0, SP, 24));
        asm.jump(out);
        asm.bind(full);
        give_files_back(rt, asm);
        asm.put(load(Mem::X, 0, SP, 24));
        rt.checked(asm, "_close");
        asm.mov_imm(0, -EMFILE);
    }
    asm.bind(out);
    asm.add_imm(SP, SP, 48);
}

/// `getdents64(x0, x1, x2)`.
///
/// `getattrlistbulk` leaves `.` and `..` out, which Linux gives in no particular place: they come
/// last. Then the position in the directory says that nothing is left.
fn entries(rt: &mut Runtime, asm: &mut Asm) {
    /// A position behind every entry.
    const ALL: i64 = i64::MAX - 1;
    /// The bytes that each of the two takes, whose names are short.
    const DOTS: i64 = 24;
    let [again, entry, no_error, no_name, no_type, no_number, byte, end, none, room, one, two, out] = std::array::from_fn(|_| asm.label());
    // [0]: struct attrlist (24 bytes), [24]: x0, [32]: x1, [40]: x2, [48]: struct stat
    asm.add_imm(SP, SP, -192);
    // The set of those returned, the error of the entry, its name, type and number.
    asm.mov_imm(9, (5 | 0xA200_0009_u64 << 32) as i64);
    keep(asm, 9, ZR, 0);
    asm.put(pair(false, ZR, 0, SP, 16, Step::None));
    keep(asm, 1, 2, 32);
    asm.mov_imm(1, 0);
    asm.mov_imm(2, 1); // SEEK_CUR
    long(rt, asm, "_lseek");
    asm.mov_imm(9, ALL);
    asm.put(a64::cmp(0, 9));
    asm.jump_if(Cc::Eq, none);
    asm.bind(again);
    asm.put(load(Mem::X, 0, SP, 24));
    asm.add_imm(1, SP, 0);
    back(asm, 2, 3, 32);
    asm.mov_imm(4, 0);
    rt.checked(asm, "_getattrlistbulk");
    instead(asm, ERANGE, EINVAL); // no room for one entry
    asm.jump_zero(0, end);
    asm.jump_bit(true, 0, 63, out);
    // x0 entries at x1. Each is longer than the one that takes its place at x2.
    asm.put(load(Mem::X, 1, SP, 32));
    asm.put(mov(2, 1));
    asm.bind(entry);
    asm.put(load(Mem::W, 3, 1, 0)); // its length
    asm.put(load(Mem::W, 5, 1, 4)); // what it has, in this order
    asm.add_imm(4, 1, 24);
    asm.jump_bit(false, 5, 29, no_error);
    asm.add_imm(4, 4, 4);
    asm.bind(no_error);
    asm.jump_bit(false, 5, 0, no_name);
    asm.put(load(Mem::Sw, 6, 4, 0));
    asm.put(a64::add(6, 6, 4)); // the name, with a zero byte
    asm.add_imm(4, 4, 8);
    asm.mov_imm(7, 0);
    asm.jump_bit(false, 5, 3, no_type);
    asm.put(load(Mem::W, 7, 4, 0));
    asm.add_imm(4, 4, 4);
    asm.bind(no_type);
    asm.mov_imm(8, 0);
    asm.jump_bit(false, 5, 25, no_number);
    asm.put(load(Mem::X, 8, 4, 0));
    asm.bind(no_number);
    asm.put(pair(false, 8, ZR, 2, 0, Step::None)); // d_ino, d_off
                                                   // Nothing, a file, directory, block device, character device, link, socket, pipe: DT_*.
    asm.mov_imm(9, 0x1CA2_6480);
    asm.put(a64::shift_imm(Shift::Lsl, 7, 7, 2));
    asm.put(a64::shift_by(Shift::Lsr, 9, 9, 7));
    asm.put(a64::logic_imm(Logic::And, 9, 9, 15));
    asm.put(store(Mem::B, 9, 2, 18)); // d_type
    asm.add_imm(7, 2, 19); // d_name
    asm.bind(byte);
    asm.put(load(Mem::B, 9, 6, 0));
    asm.put(store(Mem::B, 9, 7, 0));
    asm.add_imm(6, 6, 1);
    asm.add_imm(7, 7, 1);
    asm.jump_not_zero(9, byte);
    asm.put(a64::sub(9, 7, 2));
    asm.add_imm(9, 9, 7);
    asm.put(a64::logic_imm(Logic::And, 9, 9, -8i64 as u64));
    asm.put(store(Mem::H, 9, 2, 16)); // d_reclen
    asm.put(a64::add(2, 2, 9));
    asm.bind(no_name);
    asm.put(a64::add(1, 1, 3));
    asm.add_imm(0, 0, -1);
    asm.jump_not_zero(0, entry);
    asm.put(load(Mem::X, 9, SP, 32));
    asm.put(a64::addsub(true, true, 0, 2, 9, Shift::Lsl, 0));
    asm.jump_if(Cc::Eq, again); // none of them has a name
    asm.jump(out);

    asm.bind(end);
    asm.put(load(Mem::X, 9, SP, 40));
    asm.put(a64::cmp_imm(9, 2 * DOTS as u64));
    asm.jump_if(Cc::Hs, room);
    asm.mov_imm(0, -EINVAL);
    asm.jump(out);
    asm.bind(room);
    // The numbers of the directory and of the one it is in; 0 if it does not say.
    for (at, name) in [(0, one), (DOTS, two)] {
        asm.put(store(Mem::X, ZR, SP, 48 + 8));
        asm.put(load(Mem::X, 0, SP, 24));
        asm.address(1, name);
        asm.add_imm(2, SP, 48);
        asm.mov_imm(3, 0);
        rt.checked(asm, "_fstatat");
        asm.put(load(Mem::X, 9, SP, 48 + 8)); // st_ino
        asm.put(load(Mem::X, 2, SP, 32));
        asm.put(store(Mem::X, 9, 2, at));
        asm.put(store(Mem::X, ZR, 2, at + 8));
        // The length, DT_DIR, and a name of one or two dots.
        let name = if at == 0 { 0x2E } else { 0x2E2E };
        asm.mov_imm(9, DOTS | 4 << 16 | name << 24);
        asm.put(store(Mem::X, 9, 2, at + 16));
    }
    asm.put(load(Mem::X, 0, SP, 24));
    asm.mov_imm(1, ALL);
    asm.mov_imm(2, 0); // SEEK_SET
    long(rt, asm, "_lseek");
    asm.jump_bit(true, 0, 63, out);
    asm.mov_imm(0, 2 * DOTS);
    asm.jump(out);
    asm.bind(one);
    asm.bytes(b".\0");
    asm.bind(two);
    asm.bytes(b"..\0");
    asm.bind(none);
    asm.mov_imm(0, 0);
    asm.bind(out);
    asm.add_imm(SP, SP, 192);
}

// ---------------------------------------------------------------------------------------
// Time and random numbers

/// Turns the clock in `x0` into that of macOS. For a number that is none `x0` is the error, and
/// `invalid` comes next.
fn clock(asm: &mut Asm, invalid: Label) {
    let known = asm.label();
    asm.put(a64::cmp_imm(0, 8));
    asm.jump_if(Cc::Lo, known);
    asm.mov_imm(0, -EINVAL);
    asm.jump(invalid);
    asm.bind(known);
    // CLOCK_REALTIME, CLOCK_UPTIME_RAW for CLOCK_MONOTONIC, CLOCK_PROCESS_CPUTIME_ID,
    // CLOCK_THREAD_CPUTIME_ID, then again the first two for the raw and the coarse ones, and
    // CLOCK_MONOTONIC_RAW, which goes on while the machine sleeps, for CLOCK_BOOTTIME.
    asm.mov_imm(9, i64::from_le_bytes([0, 8, 12, 16, 8, 0, 8, 4]));
    asm.put(a64::shift_imm(Shift::Lsl, 10, 0, 3));
    asm.put(a64::shift_by(Shift::Lsr, 0, 9, 10));
    asm.put(a64::logic_imm(Logic::And, 0, 0, 0xFF));
}

/// `clock_nanosleep(x0, x1, x2, NULL)`
fn sleep(rt: &mut Runtime, asm: &mut Asm) {
    /// Seconds after which it looks at the clock again: someone may set it.
    const LONGEST: i64 = 60;
    const SECOND: i64 = 1_000_000_000;
    let [again, reached, invalid, end, out] = std::array::from_fn(|_| asm.label());
    clock(asm, out);
    // [0]: the clock, [16]: a time, [32]: the time to wake up
    asm.add_imm(SP, SP, -48);
    asm.put(store(Mem::X, 0, SP, 0));
    asm.put(pair(true, 10, 11, 2, 0, Step::None));
    asm.jump_bit(true, 10, 63, invalid);
    asm.mov_imm(9, SECOND);
    asm.put(a64::cmp(11, 9));
    asm.jump_if(Cc::Hs, invalid);
    keep(asm, 10, 11, 32);
    asm.jump_bit(true, 1, 0, again); // TIMER_ABSTIME
    asm.add_imm(1, SP, 16);
    rt.checked(asm, "_clock_gettime");
    back(asm, 10, 11, 32);
    back(asm, 12, 13, 16);
    let (no_carry, fits) = (asm.label(), asm.label());
    asm.put(a64::add(10, 10, 12));
    asm.put(a64::add(11, 11, 13));
    asm.mov_imm(9, SECOND);
    asm.put(a64::cmp(11, 9));
    asm.jump_if(Cc::Lo, no_carry);
    asm.put(a64::sub(11, 11, 9));
    asm.add_imm(10, 10, 1);
    asm.bind(no_carry);
    asm.jump_bit(false, 10, 63, fits);
    asm.mov_imm(10, i64::MAX);
    asm.bind(fits);
    keep(asm, 10, 11, 32);

    asm.bind(again);
    asm.put(load(Mem::X, 0, SP, 0));
    asm.add_imm(1, SP, 16);
    rt.checked(asm, "_clock_gettime");
    back(asm, 10, 11, 32);
    back(asm, 12, 13, 16);
    asm.put(a64::sub(10, 10, 12));
    asm.put(a64::sub(11, 11, 13));
    let no_borrow = asm.label();
    asm.jump_bit(false, 11, 63, no_borrow);
    asm.mov_imm(9, SECOND);
    asm.put(a64::add(11, 11, 9));
    asm.add_imm(10, 10, -1);
    asm.bind(no_borrow);
    asm.jump_bit(true, 10, 63, reached);
    asm.put(a64::logic(Logic::Orr, false, 9, 10, 11, Shift::Lsl, 0));
    asm.jump_zero(9, reached);
    asm.mov_imm(9, LONGEST);
    asm.put(a64::cmp(10, 9));
    asm.put(a64::select(a64::Else::Same, 10, 10, 9, Cc::Lo));
    keep(asm, 10, 11, 16);
    asm.add_imm(0, SP, 16);
    asm.mov_imm(1, 0);
    rt.function(asm, "_nanosleep");
    asm.jump(again); // also after a signal
    asm.bind(invalid);
    asm.mov_imm(0, -EINVAL);
    asm.jump(end);
    asm.bind(reached);
    asm.mov_imm(0, 0);
    asm.bind(end);
    asm.add_imm(SP, SP, 48);
    asm.bind(out);
}

/// `getrandom(x0, x1, x2)`
fn random(rt: &mut Runtime, asm: &mut Asm) {
    /// What Linux gives at most, and what `getentropy` does.
    const MOST_AT_ONCE: i64 = 0x1FF_FFFF;
    const PIECE: i64 = 256;
    let [next, all, end, valid, out] = std::array::from_fn(|_| asm.label());
    asm.put(a64::cmp_imm(2, 7));
    asm.jump_if(Cc::Ls, valid);
    asm.mov_imm(0, -EINVAL);
    asm.jump(out);
    asm.bind(valid);
    asm.mov_imm(9, MOST_AT_ONCE);
    asm.put(a64::cmp(1, 9));
    asm.put(a64::select(a64::Else::Same, 1, 1, 9, Cc::Lo));
    // [0]: where the next go, [8]: how many are left, [16]: how many there are in all
    asm.add_imm(SP, SP, -32);
    keep(asm, 0, 1, 0);
    asm.put(store(Mem::X, 1, SP, 16));
    asm.bind(next);
    back(asm, 0, 9, 0);
    asm.jump_zero(9, all);
    asm.mov_imm(10, PIECE);
    asm.put(a64::cmp(9, 10));
    asm.put(a64::select(a64::Else::Same, 1, 9, 10, Cc::Lo));
    asm.put(a64::add(11, 0, 1));
    asm.put(a64::sub(9, 9, 1));
    keep(asm, 11, 9, 0);
    rt.checked(asm, "_getentropy");
    asm.jump_zero(0, next);
    asm.jump(end);
    asm.bind(all);
    asm.put(load(Mem::X, 0, SP, 16));
    asm.bind(end);
    asm.add_imm(SP, SP, 32);
    asm.bind(out);
}

// ---------------------------------------------------------------------------------------
// Sockets

/// The bits of Linux for `socket` and `accept4`.
const SOCK_NONBLOCK: u8 = 11;
const SOCK_CLOEXEC: u8 = 19;

fn socket(rt: &mut Runtime, asm: &mut Asm) {
    /// The buffer of a socket for datagrams on Linux. It is also the longest datagram that macOS
    /// sends.
    const SEND_BUFFER: i64 = 212_992;
    let [four, inherited, waits, no_datagrams, out] = std::array::from_fn(|_| asm.label());
    // [16]: the kind, [24]: the handle, [32]: the value of an option
    asm.add_imm(SP, SP, -48);
    asm.put(store(Mem::X, 1, SP, 16));
    asm.put(a64::cmp_imm(0, 10));
    asm.jump_if(Cc::Ne, four);
    asm.mov_imm(0, 30); // AF_INET6
    asm.bind(four);
    asm.put(a64::logic_imm(Logic::And, 1, 1, !(1 << SOCK_NONBLOCK)));
    asm.put(a64::logic_imm(Logic::And, 1, 1, !(1 << SOCK_CLOEXEC)));
    rt.checked(asm, "_socket");
    asm.jump_bit(true, 0, 63, out);
    asm.put(store(Mem::X, 0, SP, 24));
    asm.put(load(Mem::X, 10, SP, 16));
    asm.jump_bit(false, 10, SOCK_CLOEXEC, inherited);
    asm.mov_imm(9, 1);
    fcntl(rt, asm, F_SETFD);
    asm.bind(inherited);
    back(asm, 10, 0, 16);
    asm.jump_bit(false, 10, SOCK_NONBLOCK, waits);
    asm.mov_imm(9, O_NONBLOCK as i64);
    fcntl(rt, asm, F_SETFL);
    asm.bind(waits);
    back(asm, 10, 0, 16);
    asm.put(a64::logic_imm(Logic::And, 10, 10, 15));
    asm.put(a64::cmp_imm(10, 2)); // SOCK_DGRAM
    asm.jump_if(Cc::Ne, no_datagrams);
    asm.mov_imm(9, SEND_BUFFER);
    asm.put(store(Mem::X, 9, SP, 32));
    asm.mov_imm(1, SOL_SOCKET);
    asm.mov_imm(2, SO_SNDBUF);
    asm.add_imm(3, SP, 32);
    asm.mov_imm(4, 4);
    rt.checked(asm, "_setsockopt");
    asm.bind(no_datagrams);
    asm.put(load(Mem::X, 0, SP, 24));
    asm.bind(out);
    asm.add_imm(SP, SP, 48);
}

/// Goes to `no_limit` unless the socket at `sp + handle` has a time limit of this kind and is one
/// that waits. The limit is at `sp + time` then. Uses 8 bytes at `sp + length`.
fn time_limit(rt: &mut Runtime, asm: &mut Asm, option: i64, [handle, time, length]: [i64; 3], no_limit: Label) {
    asm.put(load(Mem::X, 0, SP, handle));
    asm.mov_imm(1, SOL_SOCKET);
    asm.mov_imm(2, option);
    socket_option(rt, asm, time, 16, length);
    asm.jump_not_zero(0, no_limit); // no socket: the operation itself says so
    asm.put(load(Mem::X, 9, SP, time));
    asm.put(load(Mem::W, 10, SP, time + 8));
    asm.put(a64::logic(Logic::Orr, false, 9, 9, 10, Shift::Lsl, 0));
    asm.jump_zero(9, no_limit);
    asm.put(load(Mem::X, 0, SP, handle));
    asm.mov_imm(9, 0);
    fcntl(rt, asm, F_GETFL);
    asm.jump_bit(true, 0, O_NONBLOCK.trailing_zeros() as u8, no_limit);
}

/// `x0` = the time in nanoseconds, of a clock that nobody sets.
fn uptime(rt: &mut Runtime, asm: &mut Asm) {
    asm.mov_imm(0, 8); // CLOCK_UPTIME_RAW
    rt.function(asm, "_clock_gettime_nsec_np");
}

/// Waits until something of `events` holds for the socket at `sp + handle`: `x0` > 0 then, and
/// 0 when the time at `sp + time` (`struct timeval`) is over, however many signals come meanwhile. Uses 8 bytes at `sp + poll`
/// and at `sp + end`.
fn wait(rt: &mut Runtime, asm: &mut Asm, events: i64, [handle, time, poll, end]: [i64; 4]) {
    /// Seconds; `poll` takes milliseconds in 32 bits. A longer limit is this one.
    const LONGEST: i64 = 2_000_000;
    let (again, left) = (asm.label(), asm.label());
    uptime(rt, asm);
    asm.put(load(Mem::X, 9, SP, time));
    asm.put(load(Mem::W, 10, SP, time + 8));
    asm.mov_imm(11, LONGEST);
    asm.put(a64::cmp(9, 11));
    asm.put(a64::select(a64::Else::Same, 9, 9, 11, Cc::Lo));
    asm.mov_imm(11, 1_000_000);
    asm.put(a64::madd(false, 9, 9, 11, 10));
    asm.mov_imm(11, 1000);
    asm.put(a64::madd(false, 9, 9, 11, 0));
    asm.put(store(Mem::X, 9, SP, end));
    asm.bind(again);
    uptime(rt, asm);
    asm.put(load(Mem::X, 9, SP, end));
    asm.put(a64::addsub(true, true, 9, 9, 0, Shift::Lsl, 0));
    asm.jump_if(Cc::Hi, left);
    asm.mov_imm(9, 0);
    asm.bind(left);
    asm.mov_imm(10, 1_000_000);
    asm.add_imm(9, 9, 999_999);
    asm.put(a64::udiv(2, 9, 10));
    asm.put(load(Mem::W, 9, SP, handle));
    asm.mov_imm(10, events << 32);
    asm.put(a64::logic(Logic::Orr, false, 9, 9, 10, Shift::Lsl, 0));
    asm.put(store(Mem::X, 9, SP, poll));
    asm.add_imm(0, SP, poll);
    asm.mov_imm(1, 1);
    rt.function(asm, "_poll");
    asm.put(a64::extract(true, 0, 0, 0, 32));
    asm.jump_bit(true, 0, 63, again); // a signal
}

fn connect(rt: &mut Runtime, asm: &mut Asm) {
    let [valid, at_once, waiting, over, restore, connected, out] = std::array::from_fn(|_| asm.label());
    // [16]: the address, [144]: the socket, [152]: the length of the address, [160]: a time,
    // [176]: a length or `struct pollfd`, [184]: the flags of the socket, [192]: the result, [200]: when the time is over
    asm.add_imm(SP, SP, -208);
    asm.put(store(Mem::X, 0, SP, 144));
    asm.add_imm(6, SP, 16);
    asm.call(rt.shared.address);
    asm.put(store(Mem::X, 2, SP, 152));
    asm.jump_zero(7, valid);
    asm.put(mov(0, 7));
    asm.jump(out);
    asm.bind(valid);
    let call = |rt: &mut Runtime, asm: &mut Asm| {
        asm.put(load(Mem::X, 0, SP, 144));
        asm.add_imm(1, SP, 16);
        asm.put(load(Mem::X, 2, SP, 152));
        rt.checked(asm, "_connect");
    };
    // Linux gives up after the time limit for writing. macOS does not: so the socket does not wait, and
    // `poll` does.
    time_limit(rt, asm, SO_SNDTIMEO, [144, 160, 176], at_once);
    asm.put(store(Mem::X, 0, SP, 184));
    asm.put(a64::logic_imm(Logic::Orr, 9, 0, O_NONBLOCK));
    asm.put(load(Mem::X, 0, SP, 144));
    fcntl(rt, asm, F_SETFL);
    call(rt, asm);
    asm.put(addsub_imm(false, true, ZR, 0, EINPROGRESS as u64));
    asm.jump_if(Cc::Eq, waiting);
    asm.put(addsub_imm(false, true, ZR, 0, EALREADY));
    asm.jump_if(Cc::Ne, restore);
    asm.bind(waiting);
    wait(rt, asm, POLLOUT, [144, 160, 176, 200]);
    asm.jump_zero(0, over);
    asm.put(load(Mem::X, 0, SP, 144));
    asm.mov_imm(1, SOL_SOCKET);
    asm.mov_imm(2, SO_ERROR);
    socket_option(rt, asm, 192, 4, 176);
    asm.jump_not_zero(0, restore);
    asm.put(load(Mem::W, 9, SP, 192));
    asm.call(rt.shared.named);
    asm.jump(restore);
    asm.bind(over);
    asm.mov_imm(0, -EINPROGRESS);
    asm.bind(restore);
    asm.put(store(Mem::X, 0, SP, 192));
    asm.put(load(Mem::X, 0, SP, 144));
    asm.put(load(Mem::X, 9, SP, 184));
    fcntl(rt, asm, F_SETFL);
    asm.put(load(Mem::X, 0, SP, 192));
    asm.jump(out);
    asm.bind(at_once);
    call(rt, asm);
    // After an attempt that failed while nobody waited, macOS says that the socket is connected.
    asm.put(addsub_imm(false, true, ZR, 0, EISCONN as u64));
    asm.jump_if(Cc::Ne, out);
    asm.put(load(Mem::X, 0, SP, 144));
    asm.mov_imm(1, SOL_SOCKET);
    asm.mov_imm(2, SO_ERROR);
    socket_option(rt, asm, 192, 4, 176);
    asm.jump_not_zero(0, connected);
    asm.put(load(Mem::W, 9, SP, 192));
    asm.jump_zero(9, connected);
    asm.call(rt.shared.named);
    asm.jump(out);
    asm.bind(connected);
    asm.mov_imm(0, -EISCONN);
    asm.bind(out);
    asm.add_imm(SP, SP, 208);
}

/// `poll(x0, x1, x2)`
///
/// On Linux a listener that has ended is ready at once. Here `poll` says nothing about it, whether it ends before or
/// meanwhile. So when there is nothing to read, this looks at the first descriptor: one without a connection is over, and at one that
/// listens it looks again every [`SLICE`].
fn poll(rt: &mut Runtime, asm: &mut Asm) {
    let [look, listener, timed, slice, wait, over, out] = std::array::from_fn(|_| asm.label());
    // [16]: the descriptors and their number, [32]: the time in milliseconds, less than 0 for no limit, [40]: when
    // it is over for a listener, in nanoseconds, or 0
    asm.add_imm(SP, SP, -48);
    keep(asm, 0, 1, 16);
    keep(asm, 2, ZR, 32);
    asm.put(load(Mem::H, 9, 0, 4));
    asm.put(a64::cmp_imm(9, POLLIN as u64));
    asm.jump_if(Cc::Ne, wait);
    asm.mov_imm(2, 0);
    rt.checked(asm, "_poll");
    asm.jump_not_zero(0, out);
    asm.bind(look);
    asm.put(load(Mem::X, 9, SP, 16));
    asm.put(load(Mem::W, 0, 9, 0));
    asm.call(rt.shared.listens);
    asm.jump_bit(true, 0, 63, wait); // nothing of TCP
    asm.put(a64::cmp_imm(9, TCPS_LISTEN));
    asm.jump_if(Cc::Eq, listener);
    asm.jump_if(Cc::Hi, wait);
    asm.put(load(Mem::X, 9, SP, 16));
    asm.mov_imm(10, POLLHUP);
    asm.put(store(Mem::H, 10, 9, 6));
    asm.mov_imm(0, 1);
    asm.jump(out);

    asm.bind(listener);
    asm.mov_imm(2, SLICE);
    asm.put(load(Mem::X, 9, SP, 32));
    asm.jump_bit(true, 9, 63, slice);
    asm.mov_imm(0, 8); // CLOCK_UPTIME_RAW
    rt.function(asm, "_clock_gettime_nsec_np");
    back(asm, 10, 9, 32);
    asm.mov_imm(11, 1_000_000);
    asm.jump_not_zero(9, timed);
    asm.put(a64::madd(false, 9, 10, 11, 0));
    asm.put(store(Mem::X, 9, SP, 40));
    asm.bind(timed);
    asm.put(a64::addsub(true, true, 9, 9, 0, Shift::Lsl, 0));
    asm.jump_if(Cc::Le, over);
    asm.add_imm(9, 9, 999_999);
    asm.put(a64::udiv(9, 9, 11));
    asm.mov_imm(2, SLICE);
    asm.put(a64::cmp(9, 2));
    asm.put(a64::select(a64::Else::Same, 2, 9, 2, Cc::Lo));
    asm.bind(slice);
    back(asm, 0, 1, 16);
    rt.checked(asm, "_poll");
    asm.jump_zero(0, look);
    asm.jump(out);
    asm.bind(over);
    asm.mov_imm(0, 0);
    asm.jump(out);

    asm.bind(wait);
    back(asm, 0, 1, 16);
    asm.put(load(Mem::X, 2, SP, 32));
    rt.checked(asm, "_poll");
    asm.bind(out);
    asm.add_imm(SP, SP, 48);
}

/// Before the signals of the set at `x1` are held back (`x0` is 0) or let through again: those that the program ignores, because whoever
/// started it does (a shell for `program &`), are thrown away here even while they are held back, and `sigwait` never sees them. On
/// Linux it does. So they have a function that does nothing for as long, which nobody calls. Uses 48 bytes from `sp + 32` on.
fn swap_ignored(rt: &mut Runtime, asm: &mut Asm) {
    const SIG_IGN: i64 = 1;
    let [hold, chosen, each, nothing, done] = std::array::from_fn(|_| asm.label());
    // [32]: the signals that are left, [40]: the number of this one, [48]: what is to be replaced by what, [64]: struct sigaction
    asm.put(load(Mem::X, 11, 1, 0));
    asm.put(store(Mem::X, 11, SP, 32));
    asm.address(9, nothing);
    asm.mov_imm(10, SIG_IGN);
    asm.jump_zero(0, hold);
    keep(asm, 9, 10, 48);
    asm.jump(chosen);
    asm.bind(hold);
    keep(asm, 10, 9, 48);
    asm.bind(chosen);
    asm.bind(each);
    asm.put(load(Mem::X, 9, SP, 32));
    asm.jump_zero(9, done);
    asm.add_imm(10, 9, -1);
    asm.put(a64::logic(Logic::And, false, 10, 9, 10, Shift::Lsl, 0));
    for one in a64::zeros_below(0, 9) {
        asm.put(one);
    }
    asm.add_imm(0, 0, 1);
    keep(asm, 10, 0, 32);
    asm.mov_imm(1, 0);
    asm.add_imm(2, SP, 64);
    rt.function(asm, "_sigaction");
    asm.put(load(Mem::X, 9, SP, 64));
    back(asm, 10, 11, 48);
    asm.put(a64::cmp(9, 10));
    asm.jump_if(Cc::Ne, each);
    keep(asm, 11, ZR, 64);
    asm.put(load(Mem::X, 0, SP, 40));
    asm.add_imm(1, SP, 64);
    asm.mov_imm(2, 0);
    rt.function(asm, "_sigaction");
    asm.jump(each);
    asm.bind(nothing);
    asm.put(a64::RET);
    asm.bind(done);
}

/// `accept4(x0, NULL, NULL, x3)`
///
/// Linux gives up after the time limit for reading, macOS does not. `poll` would, but then another thread or program
/// can take the connection that it found, and `accept` waits for the next one. So a listener with a time limit
/// becomes one that does not wait, with a mark that says so: [`SO_NOSIGPIPE`], which means nothing where
/// `SIGPIPE` is ignored.
fn accept(rt: &mut Runtime, asm: &mut Asm) {
    /// Seconds: a longer limit is this one.
    const LONGEST: i64 = 2_000_000_000;
    let [no_limit, marked, again, poll, over, now, failed, ended, taken, inherited, out] = std::array::from_fn(|_| asm.label());
    // [16]: the listener, [24]: x3, [32]: a time or an option, [48]: a length or `struct pollfd`, [56]: the
    // flags of the listener or the new socket, [64]: when it gives up, in nanoseconds, or 0
    asm.add_imm(SP, SP, -80);
    asm.put(store(Mem::X, 0, SP, 16));
    asm.put(store(Mem::X, 3, SP, 24));
    let option = |rt: &mut Runtime, asm: &mut Asm, option: i64, size: i64| {
        asm.put(load(Mem::X, 0, SP, 16));
        asm.mov_imm(1, SOL_SOCKET);
        asm.mov_imm(2, option);
        socket_option(rt, asm, 32, size, 48);
        asm.jump_not_zero(0, now); // no socket: `accept` says so
    };
    let clock = |rt: &mut Runtime, asm: &mut Asm| {
        uptime(rt, asm);
        asm.put(load(Mem::X, 9, SP, 64));
    };
    option(rt, asm, SO_RCVTIMEO, 16);
    asm.put(load(Mem::X, 9, SP, 32));
    asm.put(load(Mem::W, 10, SP, 40));
    asm.mov_imm(11, LONGEST);
    asm.put(a64::cmp(9, 11));
    asm.put(a64::select(a64::Else::Same, 9, 9, 11, Cc::Lo));
    asm.mov_imm(11, 1_000_000);
    asm.put(a64::madd(false, 9, 9, 11, 10));
    asm.mov_imm(11, 1000);
    asm.put(a64::madd(false, 9, 9, 11, ZR));
    asm.put(store(Mem::X, 9, SP, 64));
    asm.jump_zero(9, no_limit);
    clock(rt, asm);
    asm.put(a64::add(9, 9, 0));
    asm.put(store(Mem::X, 9, SP, 64));
    asm.bind(no_limit);
    asm.put(load(Mem::X, 0, SP, 16));
    asm.mov_imm(9, 0);
    fcntl(rt, asm, F_GETFL);
    asm.jump_bit(true, 0, O_NONBLOCK.trailing_zeros() as u8, marked);
    asm.put(load(Mem::X, 9, SP, 64));
    asm.jump_zero(9, now);
    asm.put(store(Mem::X, 0, SP, 56));
    // First the mark: who finds that the listener does not wait must find it, too.
    asm.mov_imm(9, 1);
    asm.put(store(Mem::X, 9, SP, 32));
    asm.put(load(Mem::X, 0, SP, 16));
    asm.mov_imm(1, SOL_SOCKET);
    asm.mov_imm(2, SO_NOSIGPIPE);
    asm.add_imm(3, SP, 32);
    asm.mov_imm(4, 4);
    rt.checked(asm, "_setsockopt");
    asm.jump_not_zero(0, now);
    asm.put(load(Mem::X, 0, SP, 16));
    asm.put(load(Mem::X, 9, SP, 56));
    asm.put(a64::logic_imm(Logic::Orr, 9, 9, O_NONBLOCK));
    fcntl(rt, asm, F_SETFL);
    asm.jump(again);
    asm.bind(marked);
    option(rt, asm, SO_NOSIGPIPE, 4);
    asm.put(load(Mem::W, 9, SP, 32));
    asm.jump_zero(9, now); // the program wants it that way

    let accept = |rt: &mut Runtime, asm: &mut Asm| {
        asm.put(load(Mem::X, 0, SP, 16));
        asm.mov_imm(1, 0);
        asm.mov_imm(2, 0);
        rt.checked(asm, "_accept");
        asm.jump_bit(false, 0, 63, taken);
    };
    asm.bind(again);
    accept(rt, asm);
    asm.put(addsub_imm(false, true, ZR, 0, EAGAIN as u64));
    asm.jump_if(Cc::Ne, failed);
    // One that does not listen any more says the same for ever, because it does not wait.
    asm.put(load(Mem::X, 0, SP, 16));
    asm.call(rt.shared.listens);
    asm.jump_zero(0, ended);
    asm.mov_imm(2, SLICE);
    asm.put(load(Mem::X, 9, SP, 64));
    asm.jump_zero(9, poll);
    clock(rt, asm);
    asm.put(a64::addsub(true, true, 9, 9, 0, Shift::Lsl, 0));
    asm.jump_if(Cc::Le, over);
    asm.mov_imm(10, 1_000_000);
    asm.add_imm(9, 9, 999_999);
    asm.put(a64::udiv(9, 9, 10));
    asm.mov_imm(2, SLICE);
    asm.put(a64::cmp(9, 2));
    asm.put(a64::select(a64::Else::Same, 2, 9, 2, Cc::Lo));
    asm.bind(poll);
    asm.put(load(Mem::W, 9, SP, 16));
    asm.mov_imm(10, POLLIN << 32);
    asm.put(a64::logic(Logic::Orr, false, 9, 9, 10, Shift::Lsl, 0));
    asm.put(store(Mem::X, 9, SP, 48));
    asm.add_imm(0, SP, 48);
    asm.mov_imm(1, 1);
    rt.function(asm, "_poll");
    asm.jump(again);
    asm.bind(over);
    asm.mov_imm(0, -EAGAIN);
    asm.jump(out);
    asm.bind(now);
    accept(rt, asm);
    asm.put(addsub_imm(false, true, ZR, 0, EAGAIN as u64));
    asm.jump_if(Cc::Ne, failed);
    // The same when the program does not want to wait.
    asm.put(load(Mem::X, 0, SP, 16));
    asm.call(rt.shared.listens);
    asm.jump_zero(0, ended);
    asm.jump(over);
    asm.bind(failed);
    asm.put(addsub_imm(false, true, ZR, 0, ECONNABORTED));
    asm.jump_if(Cc::Ne, out);
    // Of a listener that ended this is said, too.
    asm.put(load(Mem::X, 0, SP, 16));
    asm.call(rt.shared.listens);
    asm.put(a64::cmp_imm(0, 1));
    asm.mov_imm(0, -(ECONNABORTED as i64));
    asm.jump_if(Cc::Eq, out);
    asm.bind(ended);
    asm.mov_imm(0, -EINVAL);
    asm.jump(out);

    asm.bind(taken);
    asm.put(store(Mem::X, 0, SP, 56));
    asm.put(load(Mem::X, 10, SP, 24));
    asm.jump_bit(false, 10, SOCK_CLOEXEC, inherited);
    asm.mov_imm(9, 1);
    fcntl(rt, asm, F_SETFD);
    asm.bind(inherited);
    asm.put(load(Mem::X, 0, SP, 56));
    asm.put(load(Mem::X, 9, SP, 24));
    asm.put(a64::extract(false, 9, 9, SOCK_NONBLOCK, 1));
    asm.put(a64::shift_imm(Shift::Lsl, 9, 9, O_NONBLOCK.trailing_zeros() as u8));
    fcntl(rt, asm, F_SETFL);
    asm.put(load(Mem::X, 0, SP, 56));
    asm.bind(out);
    asm.add_imm(SP, SP, 80);
}

/// The longest datagram there is: that of IPv6. One of IPv4 has 20 bytes less, and there macOS
/// reports the error.
const MOST_IN_DATAGRAM: i64 = 65_527;

/// Turns the flags of a message in `x3` into those of macOS. Those it does not know are wishes. There
/// is no signal for a connection that is closed anyway.
fn message_flags(asm: &mut Asm) {
    asm.put(a64::logic_imm(Logic::And, 9, 3, 7)); // MSG_OOB, MSG_PEEK, MSG_DONTROUTE
                                                  // MSG_TRUNC, MSG_DONTWAIT, MSG_EOR, MSG_WAITALL
    for (bit, flag) in [(5, 0x10), (6, 0x80), (7, 0x8), (8, 0x40)] {
        let without = asm.label();
        asm.jump_bit(false, 3, bit, without);
        asm.put(a64::logic_imm(Logic::Orr, 9, 9, flag));
        asm.bind(without);
    }
    asm.put(mov(3, 9));
}

/// Unless `x0` is an error: gives the address at `x1`, whose length is at `x2`, the form it has
/// on Linux.
fn linux_address(asm: &mut Asm) {
    let (same, out) = (asm.label(), asm.label());
    asm.jump_bit(true, 0, 63, out);
    asm.put(load(Mem::W, 9, 2, 0));
    asm.put(a64::cmp_imm(9, 2));
    asm.jump_if(Cc::Lo, out);
    asm.put(load(Mem::B, 9, 1, 1));
    asm.put(a64::cmp_imm(9, 30));
    asm.jump_if(Cc::Ne, same);
    asm.mov_imm(9, 10);
    asm.bind(same);
    asm.put(store(Mem::H, 9, 1, 0));
    asm.bind(out);
}

/// `setsockopt` or `getsockopt`
fn option(rt: &mut Runtime, asm: &mut Asm, function: &'static str) {
    /// (level, option) on Linux, and the same on macOS.
    const OPTIONS: [[u16; 4]; 12] = [
        [1, 2, 0xFFFF, 0x4],     // SO_REUSEADDR
        [1, 6, 0xFFFF, 0x20],    // SO_BROADCAST
        [1, 7, 0xFFFF, 0x1001],  // SO_SNDBUF
        [1, 8, 0xFFFF, 0x1002],  // SO_RCVBUF
        [1, 9, 0xFFFF, 0x8],     // SO_KEEPALIVE
        [1, 10, 0xFFFF, 0x100],  // SO_OOBINLINE
        [1, 13, 0xFFFF, 0x1080], // SO_LINGER, in seconds
        [1, 15, 0xFFFF, 0x200],  // SO_REUSEPORT
        [1, 20, 0xFFFF, 0x1006], // SO_RCVTIMEO
        [1, 21, 0xFFFF, 0x1005], // SO_SNDTIMEO
        [6, 1, 6, 1],            // TCP_NODELAY
        [41, 26, 41, 27],        // IPV6_V6ONLY
    ];
    let [table, next, found, out] = std::array::from_fn(|_| asm.label());
    asm.address(10, table);
    asm.mov_imm(11, OPTIONS.len() as i64);
    asm.put(a64::logic(Logic::Orr, false, 9, 1, 2, Shift::Lsl, 16));
    asm.bind(next);
    asm.put(load(Mem::W, 12, 10, 0));
    asm.put(a64::cmp(12, 9));
    asm.jump_if(Cc::Eq, found);
    asm.add_imm(10, 10, 8);
    asm.add_imm(11, 11, -1);
    asm.jump_not_zero(11, next);
    asm.mov_imm(0, -ENOPROTOOPT);
    asm.jump(out);
    asm.bind(table);
    for option in OPTIONS {
        asm.bytes(&option.map(u16::to_le_bytes).concat());
    }
    asm.bind(found);
    asm.put(load(Mem::H, 1, 10, 4));
    asm.put(load(Mem::H, 2, 10, 6));
    rt.checked(asm, function);
    asm.bind(out);
}
