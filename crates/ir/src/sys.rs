//! The operations of the outside world: files, sockets, clocks, random bytes. And four that only use what a processor has for
//! cryptography, since they take ranges of the memory in the same way.
//!
//! `PrimOp::Sys(op)` performs one of them. Its operands are `I64`, one per entry of the
//! operation's [`Row::args`], and its result is an `I64`: what the operation yields, or
//! minus the Linux error number. On x86-64 Linux it is the system call [`Row::number`]; in
//! WebAssembly a call of the one import `vow.sys`, whose parameters are the number and six
//! arguments (0 for those an operation does not have); in the interpreter it acts on a
//! world in memory that a test sets up.
//!
//! The table is all that a backend, the validator or an optimiser knows about an
//! operation. It says which operands are addresses in the linear memory and how many bytes
//! behind each may be read or written. The source program guarantees that these ranges lie
//! inside the memory; every implementation still checks them, since the cost is small next
//! to that of the operation. A backend that keeps the memory elsewhere than at address 0
//! translates exactly the operands the table calls addresses.
//!
//! An operation is an effect: it happens exactly once, in program order with every other
//! effect, whether or not its result is used. It reads and writes the memory its row says
//! and nothing else of it, and never changes the memory's size.
//!
//! Standard output: what the program printed before an operation that is not
//! [`Row::quiet`] is visible to the outside when the operation starts. An implementation
//! that collects output writes it out first.

/// One operation. [`SysOp::row`] describes it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[repr(u8)]
pub enum SysOp {
    Read,
    Write,
    Open,
    Close,
    Stat,
    Fstat,
    Lstat,
    Lseek,
    /// `fcntl` with `F_DUPFD_CLOEXEC`: another number for an open file, at least 3.
    Dup,
    Fsync,
    Rename,
    Mkdir,
    Rmdir,
    Unlink,
    Getdents,
    ClockGettime,
    /// `clock_nanosleep`, without the time that is left.
    Sleep,
    Getrandom,
    Socket,
    Connect,
    /// `accept4`, without the address of the other side.
    Accept,
    Sendto,
    Recvfrom,
    Shutdown,
    Bind,
    Listen,
    Getsockname,
    Getpeername,
    Setsockopt,
    /// `poll` of two descriptors, of which a negative one counts as none. The last operand is in
    /// milliseconds; a negative one is no limit.
    Poll,
    /// `pipe2`: the numbers of the end to read from and of the one to write to, 32 bits each.
    Pipe,
    /// `ioctl` with `FIONBIO`: whether operations on the file fail with `EAGAIN` instead of waiting.
    Nonblock,
    /// `rt_sigprocmask` for this thread: the operand is a set of 64 signals.
    Sigmask,
    /// `rt_sigtimedwait` without a limit: the number of a signal of the set that has come.
    Sigwait,
    /// `ppoll` of many descriptors, without a set of signals. The second operand is the size of their entries in bytes, 8 for
    /// each, where the system call has their number; the third is how long to wait, which may hold anything afterwards.
    Watch,
    /// `madvise` with `MADV_DONTNEED`: nobody needs what is in these pages, which may hold anything afterwards and take
    /// no memory until they are written. The address and the number of bytes are multiples of 64 KiB.
    Discard,
    /// `ftruncate`: the file has this many bytes afterwards; new ones are zeros.
    Truncate,
    /// `fcntl` with `F_OFD_SETLK`: takes, changes or gives back a lock on a range of bytes, which belongs to the open file.
    Lock,
    /// `fcntl` with `F_OFD_GETLK`: whether another open file has a lock that excludes this one. The kind becomes 2 if none has.
    FindLock,
    /// `getcwd`: the directory in which the program runs, with a zero byte behind it, and how many bytes that is.
    Getcwd,
    /// `readlink`: where a symbolic link leads, without a zero byte behind it.
    Readlink,
    /// This and the three after it are no system calls but instructions of the processor; `crypt.rs` in the backend says what
    /// they do. They come last: whatever is before them is a call of the system. Which of the others there are: a sum of bits.
    Processor,
    Cipher,
    Multiply,
    Digest,
}

/// What an operand is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SysArg {
    /// A number, passed as it is.
    Int,
    /// A number that must be the literal given here. (0 where the call takes a pointer
    /// that may be null: the operand is never an address.)
    Is(i64),
    /// The address of bytes that end with a zero byte, which lies inside the memory. The
    /// operation reads them.
    Text,
    /// The address of bytes the operation reads.
    Reads(Extent),
    /// The address of bytes the operation may write. What it does not write keeps its value.
    Writes(Extent),
    /// The address of bytes the operation reads and may then write.
    Updates(Extent),
}

/// How many bytes an operand's address stands for.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Extent {
    Bytes(i64),
    /// As many as this operand, a number, says.
    Operand(u8),
    /// As many as the 32-bit number at the address in this operand says before the call.
    At(u8),
}

/// One row of the table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Row {
    pub op: SysOp,
    /// The name of the system call.
    pub name: &'static str,
    /// Its number on x86-64 Linux, which WebAssembly hosts get, too.
    pub number: i64,
    pub args: &'static [SysArg],
    /// The operation cannot wait for anything outside the program and cannot observe what
    /// was printed, so that output may still be held back while it runs.
    pub quiet: bool,
}

impl Row {
    /// Whether the operation may write to the linear memory.
    pub fn writes(&self) -> bool {
        self.args.iter().any(|a| matches!(a, SysArg::Writes(_) | SysArg::Updates(_)))
    }

    /// Whether the operation may read the linear memory.
    pub fn reads(&self) -> bool {
        self.args.iter().any(|a| matches!(a, SysArg::Reads(_) | SysArg::Updates(_) | SysArg::Text))
    }
}

/// The most operands an operation has.
pub const MAX_SYS_ARGS: usize = 6;

/// `sizeof(struct stat)`.
pub const STAT_BYTES: i64 = 144;
/// `sizeof(struct timespec)`: seconds and nanoseconds, 64 bits each.
pub const TIMESPEC_BYTES: i64 = 16;
/// `F_DUPFD_CLOEXEC`.
const DUP_CLOSE_ON_EXEC: i64 = 1030;
/// The bytes of two `struct pollfd`: each a descriptor of 32 bits, what is asked and what is so, of 16.
pub const POLL_BYTES: i64 = 16;
/// `FIONBIO`.
pub const NONBLOCK: i64 = 0x5421;
/// The bytes of a set of signals.
const SIGNALS: i64 = 8;
/// Fifteen keys of 16 bytes, for the 14 rounds of AES with a key of 32 bytes.
pub const ROUND_KEYS: i64 = 240;
/// `MADV_DONTNEED`.
pub const DISCARD: i64 = 4;
/// `F_OFD_SETLK`.
pub const SET_LOCK: i64 = 37;
/// `F_OFD_GETLK`.
pub const GET_LOCK: i64 = 36;
/// `sizeof(struct flock)`: the kind (0 to read, 1 to write, 2 none) and where the range counts from, 16 bits each, 4 bytes of
/// nothing, the first byte and the number of bytes of the range (0: up to the end), 64 bits each, and 8 bytes that have to be 0.
pub const LOCK_BYTES: i64 = 32;
/// The first number of a file that is not one of the three standard streams.
pub const FIRST_HANDLE: i64 = 3;

use Extent::{At, Bytes, Operand};
use SysArg::{Int, Is, Reads, Text, Updates, Writes};

const fn row(op: SysOp, name: &'static str, number: i64, args: &'static [SysArg]) -> Row {
    Row { op, name, number, args, quiet: false }
}

const fn quiet(op: SysOp, name: &'static str, number: i64, args: &'static [SysArg]) -> Row {
    Row { op, name, number, args, quiet: true }
}

/// Every operation, in the order of [`SysOp`].
pub const SYS_TABLE: &[Row] = &[
    row(SysOp::Read, "read", 0, &[Int, Writes(Operand(2)), Int]),
    row(SysOp::Write, "write", 1, &[Int, Reads(Operand(2)), Int]),
    row(SysOp::Open, "open", 2, &[Text, Int, Int]),
    row(SysOp::Close, "close", 3, &[Int]),
    row(SysOp::Stat, "stat", 4, &[Text, Writes(Bytes(STAT_BYTES))]),
    row(SysOp::Fstat, "fstat", 5, &[Int, Writes(Bytes(STAT_BYTES))]),
    row(SysOp::Lstat, "lstat", 6, &[Text, Writes(Bytes(STAT_BYTES))]),
    row(SysOp::Lseek, "lseek", 8, &[Int, Int, Int]),
    quiet(SysOp::Dup, "fcntl", 72, &[Int, Is(DUP_CLOSE_ON_EXEC), Is(FIRST_HANDLE)]),
    row(SysOp::Fsync, "fsync", 74, &[Int]),
    row(SysOp::Rename, "rename", 82, &[Text, Text]),
    row(SysOp::Mkdir, "mkdir", 83, &[Text, Int]),
    row(SysOp::Rmdir, "rmdir", 84, &[Text]),
    row(SysOp::Unlink, "unlink", 87, &[Text]),
    row(SysOp::Getdents, "getdents64", 217, &[Int, Writes(Operand(2)), Int]),
    quiet(SysOp::ClockGettime, "clock_gettime", 228, &[Int, Writes(Bytes(TIMESPEC_BYTES))]),
    row(SysOp::Sleep, "clock_nanosleep", 230, &[Int, Int, Reads(Bytes(TIMESPEC_BYTES)), Is(0)]),
    row(SysOp::Getrandom, "getrandom", 318, &[Writes(Operand(1)), Int, Int]),
    quiet(SysOp::Socket, "socket", 41, &[Int, Int, Int]),
    row(SysOp::Connect, "connect", 42, &[Int, Reads(Operand(2)), Int]),
    row(SysOp::Accept, "accept4", 288, &[Int, Is(0), Is(0), Int]),
    row(SysOp::Sendto, "sendto", 44, &[Int, Reads(Operand(2)), Int, Int, Reads(Operand(5)), Int]),
    row(SysOp::Recvfrom, "recvfrom", 45, &[Int, Writes(Operand(2)), Int, Int, Writes(At(5)), Updates(Bytes(4))]),
    row(SysOp::Shutdown, "shutdown", 48, &[Int, Int]),
    quiet(SysOp::Bind, "bind", 49, &[Int, Reads(Operand(2)), Int]),
    quiet(SysOp::Listen, "listen", 50, &[Int, Int]),
    quiet(SysOp::Getsockname, "getsockname", 51, &[Int, Writes(At(2)), Updates(Bytes(4))]),
    quiet(SysOp::Getpeername, "getpeername", 52, &[Int, Writes(At(2)), Updates(Bytes(4))]),
    quiet(SysOp::Setsockopt, "setsockopt", 54, &[Int, Int, Int, Reads(Operand(4)), Int]),
    row(SysOp::Poll, "poll", 7, &[Updates(Bytes(POLL_BYTES)), Is(2), Int]),
    quiet(SysOp::Pipe, "pipe2", 293, &[Writes(Bytes(8)), Int]),
    quiet(SysOp::Nonblock, "ioctl", 16, &[Int, Is(NONBLOCK), Reads(Bytes(4))]),
    quiet(SysOp::Sigmask, "rt_sigprocmask", 14, &[Int, Reads(Bytes(SIGNALS)), Is(0), Is(SIGNALS)]),
    row(SysOp::Sigwait, "rt_sigtimedwait", 128, &[Reads(Bytes(SIGNALS)), Is(0), Is(0), Is(SIGNALS)]),
    row(SysOp::Watch, "ppoll", 271, &[Updates(Operand(1)), Int, Updates(Bytes(TIMESPEC_BYTES)), Is(0), Is(0)]),
    quiet(SysOp::Discard, "madvise", 28, &[Writes(Operand(1)), Int, Is(DISCARD)]),
    row(SysOp::Truncate, "ftruncate", 77, &[Int, Int]),
    row(SysOp::Lock, "fcntl", 72, &[Int, Is(SET_LOCK), Reads(Bytes(LOCK_BYTES))]),
    row(SysOp::FindLock, "fcntl", 72, &[Int, Is(GET_LOCK), Updates(Bytes(LOCK_BYTES))]),
    quiet(SysOp::Getcwd, "getcwd", 79, &[Writes(Operand(1)), Int]),
    row(SysOp::Readlink, "readlink", 89, &[Text, Writes(Operand(2)), Int]),
    // The numbers are none that Linux has.
    quiet(SysOp::Processor, "processor", 100_000, &[]),
    quiet(SysOp::Cipher, "cipher", 100_001, &[Reads(Bytes(ROUND_KEYS)), Int, Reads(Bytes(16)), Updates(Operand(4)), Int]),
    quiet(SysOp::Multiply, "multiply", 100_002, &[Updates(Bytes(16)), Reads(Bytes(128)), Reads(Operand(3)), Int]),
    quiet(SysOp::Digest, "digest", 100_003, &[Updates(Bytes(32)), Reads(Operand(2)), Int]),
];

impl SysOp {
    pub fn row(self) -> &'static Row {
        &SYS_TABLE[self as usize]
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_table_is_in_order_and_its_rows_make_sense() {
        let mut numbers = std::collections::HashSet::new();
        for (i, r) in SYS_TABLE.iter().enumerate() {
            assert_eq!(r.op as usize, i, "{:?} is out of place", r.op);
            assert_eq!(r.op.row(), r);
            assert!(r.args.len() <= MAX_SYS_ARGS);
            // `fcntl` is several operations, which its command tells apart.
            assert!(numbers.insert((r.number, r.args.get(1).filter(|_| r.name == "fcntl"))), "{} twice", r.number);
            for a in r.args {
                let (Reads(e) | Writes(e) | Updates(e)) = a else { continue };
                match e {
                    Bytes(n) => assert!(*n > 0),
                    // A count is a plain number, and one in memory has four bytes to be read.
                    Operand(j) => assert_eq!(r.args[*j as usize], Int, "{}", r.name),
                    At(j) => assert_eq!(r.args[*j as usize], Updates(Bytes(4)), "{}", r.name),
                }
            }
        }
    }
}
