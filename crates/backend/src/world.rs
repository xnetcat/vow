//! The world the reference interpreter's programs act on: files, streams, clocks, random
//! bytes and scripted connections, all in memory.
//!
//! A test sets the world up, runs a program and looks at what became of it. Everything is
//! deterministic: the clocks move only when they are read or slept on, and random bytes come
//! from a seed. Any operation can be made to fail ([`World::fail_at`]) and any transfer to
//! be short ([`World::limit_transfers`]), which is how a library is tested against a world
//! that goes wrong at every point.
//!
//! It follows Linux where a program can tell: numbers, error codes, the layout of the
//! structures in `struct stat`, `struct linux_dirent64`, `struct sockaddr_in` and
//! `sockaddr_in6`. It has no links, no permissions and no devices, and an operation that
//! would wait for ever yields `EAGAIN`, as if a time limit had passed.

use crate::crypt;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr};
use vow_ir::SysOp;

const EPERM: i64 = 1;
const ENOENT: i64 = 2;
const EINTR: i64 = 4;
const EIO: i64 = 5;
const EBADF: i64 = 9;
const EAGAIN: i64 = 11;
const EBUSY: i64 = 16;
const EEXIST: i64 = 17;
const ENOTDIR: i64 = 20;
const EISDIR: i64 = 21;
const EINVAL: i64 = 22;
const EMFILE: i64 = 24;
const EFBIG: i64 = 27;
const ESPIPE: i64 = 29;
const EPIPE: i64 = 32;
const ENAMETOOLONG: i64 = 36;
const ENOTEMPTY: i64 = 39;
const EOVERFLOW: i64 = 75;
const ENOTSOCK: i64 = 88;
const EMSGSIZE: i64 = 90;
const ERANGE: i64 = 34;
const EADDRINUSE: i64 = 98;
const ENOTCONN: i64 = 107;
const ECONNREFUSED: i64 = 111;
const EAFNOSUPPORT: i64 = 97;

const NS: i64 = 1_000_000_000;

/// How large a file can be.
const FILE_LIMIT: usize = 1 << 30;

/// What the other side of a connection does, in order. After the last event it has
/// finished sending: a read yields 0.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Event {
    /// These bytes arrive; one read yields at most one event's.
    Data(Vec<u8>),
    /// One read fails with this error number.
    Error(i64),
    /// Nothing arrives until one read's time limit has passed (`EAGAIN`).
    Silence,
    /// This many nanoseconds pass before what follows arrives. A read with a shorter time
    /// limit fails with `EAGAIN` before.
    Pause(i64),
}

/// A connection the program has or had, as the other side saw it.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Connection {
    /// What the program sent.
    pub sent: Vec<u8>,
    /// The program said that it will send no more.
    pub finished: bool,
    /// The program closed it.
    pub closed: bool,
    events: VecDeque<Event>,
}

#[derive(Clone, Debug)]
enum Node {
    File(usize),
    Dir,
}

#[derive(Clone, Debug)]
enum Kind {
    Stdin,
    Stdout,
    Stderr,
    File {
        file: usize,
        at: usize,
        read: bool,
        write: bool,
        append: bool,
    },
    Dir {
        path: Vec<u8>,
        entries: Vec<(Vec<u8>, bool)>,
        at: usize,
    },
    /// A stream socket before it listens or connects.
    Socket {
        v6: bool,
        bound: Option<SocketAddr>,
    },
    Listener {
        bound: SocketAddr,
    },
    Stream {
        connection: usize,
        near: SocketAddr,
        far: SocketAddr,
    },
    Datagram {
        v6: bool,
        bound: Option<SocketAddr>,
        arrived: VecDeque<(SocketAddr, Vec<u8>)>,
        /// It is connected to itself: what it sends arrives.
        own: bool,
    },
    /// An end of the pipe with this number; `true`: the one to write to.
    Pipe(usize, bool),
}

/// A lock on the bytes `from..to` of a file, which `open` has.
#[derive(Clone, Copy, Debug)]
struct Lock {
    file: usize,
    open: usize,
    /// The first byte and the last one, as the byte after the last one need not be a number.
    from: i64,
    to: i64,
    write: bool,
}

impl Lock {
    fn meets(&self, file: usize, from: i64, to: i64) -> bool {
        self.file == file && self.from <= to && from <= self.to
    }
}

/// Where a path leads, whether or not something is there.
struct Place {
    /// From the root, without `.` and `..`.
    path: Vec<u8>,
    last: Last,
    /// The path ends with `/`, which only a directory may.
    slash: bool,
    /// The last component is too long for a name.
    long: bool,
}

impl Place {
    fn named(self) -> Result<Place, i64> {
        if self.long {
            Err(ENAMETOOLONG)
        } else {
            Ok(self)
        }
    }
}

/// The last component of a path.
#[derive(PartialEq, Eq)]
enum Last {
    Root,
    Dot,
    DotDot,
    Name,
}

/// Answers a datagram sent to an address with any number of datagrams (from, bytes).
type Datagrams = Box<dyn FnMut(SocketAddr, &[u8]) -> Vec<(SocketAddr, Vec<u8>)> + Send>;

/// See the module documentation. Paths are absolute, or relative to `/`.
pub struct World {
    nodes: BTreeMap<Vec<u8>, Node>,
    files: Vec<Vec<u8>>,
    /// The permissions of files that do not have those of a new one.
    modes: BTreeMap<usize, u32>,
    /// The user and the group of the files that do not belong to 0.
    owners: BTreeMap<usize, (u32, u32)>,
    /// Whether the program is root, who may give files away.
    root: bool,
    stdin: Vec<u8>,
    stdin_at: usize,
    stderr: Vec<u8>,
    handles: BTreeMap<i64, usize>,
    /// What each handle stands for; several handles may share one.
    open: Vec<Kind>,
    /// The time limits of reads (`SO_RCVTIMEO`), in nanoseconds.
    limits: BTreeMap<usize, i64>,
    wall: i64,
    monotonic: i64,
    /// How often somebody has asked for the time since it moved, when it only moves with a reason.
    still: Option<u32>,
    random: u64,
    incoming: VecDeque<Vec<Event>>,
    servers: BTreeMap<SocketAddr, VecDeque<Vec<Event>>>,
    datagrams: Option<Datagrams>,
    connections: Vec<Connection>,
    next_port: u16,
    pipes: usize,
    /// What is open and does not wait.
    at_once: BTreeSet<usize>,
    operations: u64,
    failures: BTreeMap<u64, i64>,
    transfer: usize,
    locks: Vec<Lock>,
}

impl Default for World {
    fn default() -> World {
        World::new()
    }
}

impl World {
    /// An empty root directory, no input, no arguments; the wall clock starts at the first
    /// second of the year 2000.
    pub fn new() -> World {
        let mut world = World {
            nodes: BTreeMap::from([(b"/".to_vec(), Node::Dir)]),
            files: Vec::new(),
            modes: BTreeMap::new(),
            owners: BTreeMap::new(),
            root: false,
            stdin: Vec::new(),
            stdin_at: 0,
            stderr: Vec::new(),
            handles: BTreeMap::from([(0, 0), (1, 1), (2, 2)]),
            open: vec![Kind::Stdin, Kind::Stdout, Kind::Stderr],
            limits: BTreeMap::new(),
            wall: 946_684_800 * NS,
            monotonic: NS,
            still: None,
            random: 0,
            incoming: VecDeque::new(),
            servers: BTreeMap::new(),
            datagrams: None,
            connections: Vec::new(),
            pipes: 0,
            at_once: BTreeSet::new(),
            next_port: 40_000,
            operations: 0,
            failures: BTreeMap::new(),
            transfer: usize::MAX,
            locks: Vec::new(),
        };
        world.set_args(&["program"]);
        world.set_env(&[]);
        world
    }

    /// Puts a file there, and the directories above it.
    pub fn add_file(&mut self, path: &str, bytes: impl Into<Vec<u8>>) {
        let path = normal(path.as_bytes());
        self.add_parents(&path);
        self.files.push(bytes.into());
        self.nodes.insert(path, Node::File(self.files.len() - 1));
    }

    /// Gives a file to a user and a group, and lets the program do so: it is root then.
    pub fn set_owner(&mut self, path: &str, user: u32, group: u32) {
        let Some(&Node::File(i)) = self.nodes.get(&normal(path.as_bytes())) else { panic!("no file {path}") };
        self.owners.insert(i, (user, group));
        self.root = true;
    }

    pub fn owner_of(&self, path: &str) -> Option<(u32, u32)> {
        match self.nodes.get(&normal(path.as_bytes()))? {
            Node::File(i) => Some(self.owner(*i)),
            Node::Dir => None,
        }
    }

    /// Puts a directory there, and those above it.
    pub fn add_dir(&mut self, path: &str) {
        let path = normal(path.as_bytes());
        self.add_parents(&path);
        self.nodes.insert(path, Node::Dir);
    }

    fn add_parents(&mut self, path: &[u8]) {
        for (i, _) in path.iter().enumerate().skip(1).filter(|(_, b)| **b == b'/') {
            self.nodes.entry(path[..i].to_vec()).or_insert(Node::Dir);
        }
    }

    /// The bytes of the file there.
    pub fn file(&self, path: &str) -> Option<&[u8]> {
        match self.nodes.get(&normal(path.as_bytes()))? {
            Node::File(i) => Some(&self.files[*i]),
            Node::Dir => None,
        }
    }

    /// Whether there is a directory.
    pub fn is_dir(&self, path: &str) -> bool {
        matches!(self.nodes.get(&normal(path.as_bytes())), Some(Node::Dir))
    }

    pub fn set_stdin(&mut self, bytes: impl Into<Vec<u8>>) {
        (self.stdin, self.stdin_at) = (bytes.into(), 0);
    }

    /// The program's arguments, its name first: the contents of `/proc/self/cmdline`.
    pub fn set_args(&mut self, args: &[&str]) {
        self.add_file("/proc/self/cmdline", args.iter().flat_map(|a| [a.as_bytes(), b"\0"].concat()).collect::<Vec<u8>>());
    }

    /// The environment, each entry `NAME=value`: the contents of `/proc/self/environ`.
    pub fn set_env(&mut self, entries: &[&str]) {
        self.add_file("/proc/self/environ", entries.iter().flat_map(|a| [a.as_bytes(), b"\0"].concat()).collect::<Vec<u8>>());
    }

    /// The wall clock, in nanoseconds since 1970.
    pub fn set_time(&mut self, ns: i64) {
        self.wall = ns;
    }

    /// Where the random bytes come from.
    pub fn set_seed(&mut self, seed: u64) {
        self.random = seed;
    }

    /// One more connection to whatever the program listens on. When there are no more,
    /// accepting yields `EAGAIN`.
    pub fn add_incoming(&mut self, events: Vec<Event>) {
        self.incoming.push_back(events);
    }

    /// One more connection the program can make to this address. When there are none, it is
    /// refused.
    pub fn add_server(&mut self, at: SocketAddr, events: Vec<Event>) {
        self.servers.entry(at).or_default().push_back(events);
    }

    /// Who answers datagrams.
    pub fn set_datagrams(&mut self, f: impl FnMut(SocketAddr, &[u8]) -> Vec<(SocketAddr, Vec<u8>)> + Send + 'static) {
        self.datagrams = Some(Box::new(f));
    }

    /// Makes the operation with this number (the first is 0) fail with an error number,
    /// having done nothing; except that `close` always closes, as on Linux. An operation
    /// that never waits cannot be interrupted: `EINTR` (4) does not make it fail.
    pub fn fail_at(&mut self, operation: u64, error: i64) {
        self.failures.insert(operation, error);
    }

    /// Lets one operation read or write at most this many bytes (1 or more).
    pub fn limit_transfers(&mut self, bytes: usize) {
        self.transfer = bytes.max(1);
    }

    /// Closes the three standard streams, as a shell does for `<&- >&- 2>&-`.
    pub fn close_standard_streams(&mut self) {
        self.handles.retain(|h, _| *h > 2);
    }

    /// How many operations there were.
    pub fn operations(&self) -> u64 {
        self.operations
    }

    /// How many handles are open besides those the program started with.
    pub fn open_handles(&self) -> usize {
        self.handles.keys().filter(|h| **h > 2).count()
    }

    /// What was written to standard error.
    pub fn stderr(&self) -> &[u8] {
        &self.stderr
    }

    /// Every connection there was, in the order they were made.
    pub fn connections(&self) -> &[Connection] {
        &self.connections
    }

    /// Performs an operation whose ranges were checked against `memory`.
    pub(crate) fn perform(&mut self, op: SysOp, args: &[i64], memory: &mut [u8], output: &mut Vec<u8>) -> i64 {
        if crypt::is(op) {
            return instructions(op, args, memory);
        }
        let n = self.operations;
        self.operations += 1;
        let waits = matches!(
            op,
            SysOp::Read
                | SysOp::Write
                | SysOp::Open
                | SysOp::OpenAt
                | SysOp::Fsync
                | SysOp::Sleep
                | SysOp::Getrandom
                | SysOp::Connect
                | SysOp::Accept
                | SysOp::Sendto
                | SysOp::Recvfrom
        );
        if let Some(e) = self.failures.get(&n).copied().filter(|e| *e != EINTR || waits) {
            if op == SysOp::Close {
                let _ = self.close(args[0]);
            }
            return -e;
        }
        self.step(op, args, memory, output).unwrap_or_else(|e| -e)
    }

    fn step(&mut self, op: SysOp, a: &[i64], memory: &mut [u8], output: &mut Vec<u8>) -> Result<i64, i64> {
        let at = |i: usize| a[i] as usize;
        match op {
            SysOp::Read => {
                let bytes = self.receive(a[0], at(2).min(self.transfer))?;
                memory[at(1)..][..bytes.len()].copy_from_slice(&bytes);
                Ok(bytes.len() as i64)
            }
            SysOp::Write => {
                let bytes = &memory[at(1)..][..at(2).min(self.transfer)];
                self.send(a[0], bytes, output)?;
                Ok(bytes.len() as i64)
            }
            SysOp::Open => self.open(&text(memory, a[0]), a[1]),
            SysOp::Close => self.close(a[0]).map(|()| 0),
            SysOp::Stat | SysOp::Lstat => {
                let path = text(memory, a[0]);
                let node = self.node(&path)?;
                let s = self.stat(&self.place(&path)?.path, &node);
                memory[at(1)..][..s.len()].copy_from_slice(&s);
                Ok(0)
            }
            SysOp::OpenAt => self.open(&self.path_at(a[0], &text(memory, a[1]))?, a[2]),
            SysOp::StatAt => {
                let path = self.path_at(a[0], &text(memory, a[1]))?;
                let node = self.node(&path)?;
                let s = self.stat(&self.place(&path)?.path, &node);
                memory[at(2)..][..s.len()].copy_from_slice(&s);
                Ok(0)
            }
            SysOp::Fstat => {
                let s = match self.kind(a[0])? {
                    &mut Kind::File { file, .. } => self.stat(b"", &Node::File(file)),
                    Kind::Dir { path, .. } => {
                        let path = path.clone();
                        self.stat(&path, &Node::Dir)
                    }
                    Kind::Stdin | Kind::Stdout | Kind::Stderr => stat(0o010_600, 0, 0), // a pipe
                    _ => stat(0o140_777, 0, 0),
                };
                memory[at(1)..][..s.len()].copy_from_slice(&s);
                Ok(0)
            }
            SysOp::Lseek => {
                let length = match self.kind(a[0])? {
                    &mut Kind::File { file, .. } => self.files[file].len() as i64,
                    _ => return Err(ESPIPE),
                };
                let Kind::File { at, .. } = self.kind(a[0])? else { return Err(ESPIPE) };
                let base = match a[2] {
                    0 => 0,
                    1 => *at as i64,
                    2 => length,
                    _ => return Err(EINVAL),
                };
                let to = base.checked_add(a[1]).filter(|to| *to >= 0).ok_or(EINVAL)?;
                *at = to as usize;
                Ok(to)
            }
            SysOp::Dup => {
                let open = *self.handles.get(&a[0]).ok_or(EBADF)?;
                self.handle(open)
            }
            SysOp::Truncate => {
                // Linux looks at the size before the handle.
                let size = usize::try_from(a[1]).map_err(|_| EINVAL)?;
                let Kind::File { file, write: true, .. } = *self.kind(a[0])? else { return Err(EINVAL) };
                if size > FILE_LIMIT {
                    return Err(EFBIG);
                }
                self.files[file].resize(size, 0);
                Ok(0)
            }
            SysOp::Lock => {
                let open = *self.handles.get(&a[0]).ok_or(EBADF)?;
                let word = |i: usize| i64::from_le_bytes(memory[at(2) + i..][..8].try_into().unwrap());
                self.lock(open, word(0) as u16, (word(0) >> 16) as u16, word(8), word(16), word(24))
            }
            SysOp::FindLock => {
                let open = *self.handles.get(&a[0]).ok_or(EBADF)?;
                let b = &mut memory[at(2)..][..vow_ir::LOCK_BYTES as usize];
                let word = |i: usize| i64::from_le_bytes(b[i..][..8].try_into().unwrap());
                let kind = word(0) as u16;
                let (file, from, to) = self.lock_range(open, (word(0) >> 16) as u16, word(8), word(16))?;
                if kind > 1 || word(24) as i32 != 0 {
                    return Err(EINVAL);
                }
                let found = self.locks.iter().find(|l| l.open != open && l.meets(file, from, to) && (kind == 1 || l.write));
                match found {
                    None => b[..2].copy_from_slice(&2u16.to_le_bytes()),
                    Some(l) => {
                        let len = if l.to == i64::MAX { 0 } else { l.to - l.from + 1 };
                        b[..4].copy_from_slice(&u32::from(l.write).to_le_bytes());
                        b[8..16].copy_from_slice(&l.from.to_le_bytes());
                        b[16..24].copy_from_slice(&len.to_le_bytes());
                        b[24..28].copy_from_slice(&(-1i32).to_le_bytes());
                    }
                }
                Ok(0)
            }
            SysOp::Fsync => match self.kind(a[0])? {
                Kind::File { .. } | Kind::Dir { .. } => Ok(0),
                _ => Err(EINVAL),
            },
            SysOp::Fchmod => match self.kind(a[0])? {
                &mut Kind::File { file, .. } => {
                    self.modes.insert(file, a[1] as u32 & 0o7777);
                    Ok(0)
                }
                // This world does not keep the permissions of a directory.
                Kind::Dir { .. } => Err(EPERM),
                _ => Ok(0),
            },
            SysOp::Fchown => {
                // What the program makes belongs to 0, who is not allowed to give it away before `set_owner` was called.
                if !self.root && a[1..3].iter().any(|n| !matches!(*n as i32, 0 | -1)) {
                    return Err(EPERM);
                }
                if let &mut Kind::File { file, .. } = self.kind(a[0])? {
                    // As on Linux, a program loses the right to run as its owner or, if it has one, its group.
                    let mode = self.mode(file);
                    let group = if mode & 0o10 != 0 { 0o2000 } else { 0 };
                    self.modes.insert(file, mode & !(0o4000 | group));
                    let was = self.owner(file);
                    let pick = |new: i64, old: u32| if new as i32 == -1 { old } else { new as u32 };
                    self.owners.insert(file, (pick(a[1], was.0), pick(a[2], was.1)));
                }
                Ok(0)
            }
            // No file here has extended attributes, and `CopyAccess` is as on Linux.
            SysOp::Getxattr | SysOp::Setxattr | SysOp::Listxattr | SysOp::Removexattr => self.kind(a[0]).and(Err(95)),
            SysOp::CopyAccess => Err(38),
            SysOp::Rename => self.rename(&text(memory, a[0]), &text(memory, a[1])),
            SysOp::RenameAt => {
                let (old, new) = (self.path_at(a[0], &text(memory, a[1]))?, self.path_at(a[2], &text(memory, a[3]))?);
                match a[4] {
                    0 => {}
                    1 => {
                        self.node(&old)?;
                        if self.node(&new).is_ok() {
                            return Err(EEXIST);
                        }
                    }
                    _ => return Err(EINVAL),
                }
                self.rename(&old, &new)
            }
            SysOp::Mkdir | SysOp::MkdirAt => {
                let path = if op == SysOp::Mkdir { text(memory, a[0]) } else { self.path_at(a[0], &text(memory, a[1]))? };
                let place = self.place(&path)?;
                if place.last != Last::Name || self.nodes.contains_key(&place.path) {
                    return Err(EEXIST);
                }
                self.nodes.insert(place.path, Node::Dir);
                Ok(0)
            }
            SysOp::UnlinkAt => {
                let path = self.path_at(a[0], &text(memory, a[1]))?;
                match a[2] {
                    0 => self.unlink(&path),
                    512 => self.rmdir(&path),
                    _ => Err(EINVAL),
                }
            }
            SysOp::Rmdir => self.rmdir(&text(memory, a[0])),
            SysOp::Unlink => self.unlink(&text(memory, a[0])),
            SysOp::Getdents => {
                let Kind::Dir { entries, at: next, .. } = self.kind(a[0])? else { return Err(ENOTDIR) };
                let (start, room) = (at(1), at(2));
                let mut used = 0;
                while let Some((name, dir)) = entries.get(*next) {
                    let size = (19 + name.len() + 1).next_multiple_of(8);
                    if used + size > room {
                        if used == 0 {
                            return Err(EINVAL);
                        }
                        break;
                    }
                    let entry = &mut memory[start + used..][..size];
                    entry.fill(0);
                    entry[..8].copy_from_slice(&1u64.to_le_bytes());
                    entry[8..16].copy_from_slice(&(*next as i64 + 1).to_le_bytes());
                    entry[16..18].copy_from_slice(&(size as u16).to_le_bytes());
                    entry[18] = if *dir { 4 } else { 8 };
                    entry[19..][..name.len()].copy_from_slice(name);
                    used += size;
                    *next += 1;
                }
                Ok(used as i64)
            }
            SysOp::ClockGettime => {
                let ns = self.asked();
                self.pass(ns);
                let now = match a[0] {
                    0 => self.wall,
                    1 => self.monotonic,
                    _ => return Err(EINVAL),
                };
                memory[at(1)..][..8].copy_from_slice(&now.div_euclid(NS).to_le_bytes());
                memory[at(1) + 8..][..8].copy_from_slice(&now.rem_euclid(NS).to_le_bytes());
                Ok(0)
            }
            SysOp::Sleep => {
                let word = |at: usize| i64::from_le_bytes(memory[at..][..8].try_into().unwrap());
                let (s, ns) = (word(at(2)), word(at(2) + 8));
                if s < 0 || !(0..NS).contains(&ns) || !(0..=1).contains(&a[0]) {
                    return Err(EINVAL);
                }
                let until = s.saturating_mul(NS).saturating_add(ns);
                let now = if a[0] == 0 { self.wall } else { self.monotonic };
                let time = if a[1] == 1 { until.saturating_sub(now).max(0) } else { until };
                self.pass(time);
                Ok(0)
            }
            SysOp::Getrandom => {
                if !(0..8).contains(&a[2]) {
                    return Err(EINVAL);
                }
                let n = at(1).min(self.transfer);
                for i in 0..n {
                    memory[at(0) + i] = self.random_byte();
                }
                Ok(n as i64)
            }
            SysOp::Socket => {
                let v6 = match a[0] {
                    2 => false,
                    10 => true,
                    _ => return Err(EAFNOSUPPORT),
                };
                // The low bits are the type; the rest are SOCK_CLOEXEC and SOCK_NONBLOCK.
                let kind = match a[1] & 0xF {
                    1 => Kind::Socket { v6, bound: None },
                    2 => Kind::Datagram { v6, bound: None, arrived: VecDeque::new(), own: false },
                    _ => return Err(EINVAL),
                };
                self.add_as(kind, a[1])
            }
            SysOp::Connect => {
                let far = address(&memory[at(1)..][..at(2)])?;
                let near = self.unused_address(far.is_ipv6());
                if let Kind::Datagram { bound, own, .. } = self.kind(a[0])? {
                    // Only with itself, which is a way to wake a thread that waits for it.
                    *own = *bound == Some(far);
                    return if *own { Ok(0) } else { Err(ECONNREFUSED) };
                }
                match self.kind(a[0])? {
                    Kind::Socket { v6, .. } if *v6 == far.is_ipv6() => {}
                    Kind::Socket { .. } => return Err(EAFNOSUPPORT),
                    Kind::Stream { .. } => return Err(106), // EISCONN
                    _ => return Err(ENOTSOCK),
                }
                let events = self.servers.get_mut(&far).and_then(VecDeque::pop_front).ok_or(ECONNREFUSED)?;
                let connection = self.connect(events);
                *self.kind(a[0])? = Kind::Stream { connection, near, far };
                Ok(0)
            }
            SysOp::Accept => {
                let near = match self.kind(a[0])? {
                    Kind::Listener { bound } => *bound,
                    Kind::Socket { .. } | Kind::Stream { .. } => return Err(EINVAL),
                    _ => return Err(ENOTSOCK),
                };
                let Some(events) = self.incoming.pop_front() else { return Err(self.time_limit(a[0])) };
                let far = self.unused_address(near.is_ipv6());
                let connection = self.connect(events);
                self.add(Kind::Stream { connection, near, far })
            }
            SysOp::Sendto => {
                let to = address(&memory[at(4)..][..at(5)])?;
                let bytes = &memory[at(1)..][..at(2)];
                let Kind::Datagram { v6, .. } = self.kind(a[0])? else { return Err(ENOTSOCK) };
                if *v6 != to.is_ipv6() {
                    return Err(EAFNOSUPPORT);
                }
                if bytes.len() > if *v6 { 65_527 } else { 65_507 } {
                    return Err(EMSGSIZE);
                }
                let answers = self.datagrams.as_mut().map(|f| f(to, bytes)).unwrap_or_default();
                let near = self.unused_address(to.is_ipv6());
                let Kind::Datagram { bound, arrived, .. } = self.kind(a[0])? else { return Err(ENOTSOCK) };
                bound.get_or_insert(near);
                arrived.extend(answers);
                Ok(bytes.len() as i64)
            }
            SysOp::Recvfrom => {
                let Kind::Datagram { arrived, .. } = self.kind(a[0])? else { return Err(ENOTSOCK) };
                let Some((from, bytes)) = arrived.pop_front() else { return Err(self.time_limit(a[0])) };
                let n = bytes.len().min(at(2));
                memory[at(1)..][..n].copy_from_slice(&bytes[..n]);
                put_address(memory, at(4), at(5), from);
                Ok(n as i64)
            }
            SysOp::Shutdown => {
                let Kind::Stream { connection, .. } = self.kind(a[0])? else {
                    return Err(match self.kind(a[0])? {
                        Kind::Socket { .. } | Kind::Listener { .. } | Kind::Datagram { .. } => ENOTCONN,
                        _ => ENOTSOCK,
                    });
                };
                let c = *connection;
                match a[1] {
                    0 => self.connections[c].events.clear(),
                    1 => self.connections[c].finished = true,
                    2 => {
                        self.connections[c].events.clear();
                        self.connections[c].finished = true;
                    }
                    _ => return Err(EINVAL),
                }
                Ok(0)
            }
            SysOp::Bind => {
                let mut to = address(&memory[at(1)..][..at(2)])?;
                if to.port() == 0 {
                    to.set_port(self.unused_address(false).port());
                } else if self.open.iter().any(|k| matches!(k, Kind::Listener { bound } if *bound == to)) {
                    return Err(EADDRINUSE);
                }
                match self.kind(a[0])? {
                    Kind::Socket { v6, bound } | Kind::Datagram { v6, bound, .. } if *v6 == to.is_ipv6() && bound.is_none() => {
                        *bound = Some(to);
                        Ok(0)
                    }
                    Kind::Socket { .. } | Kind::Datagram { .. } | Kind::Listener { .. } | Kind::Stream { .. } => Err(EINVAL),
                    _ => Err(ENOTSOCK),
                }
            }
            SysOp::Listen => {
                let near = self.unused_address(false);
                let kind = self.kind(a[0])?;
                match kind {
                    Kind::Socket { bound, .. } => {
                        let bound = bound.unwrap_or(near);
                        *kind = Kind::Listener { bound };
                        Ok(0)
                    }
                    Kind::Listener { .. } => Ok(0),
                    Kind::Stream { .. } | Kind::Datagram { .. } => Err(EINVAL),
                    _ => Err(ENOTSOCK),
                }
            }
            SysOp::Getsockname => {
                let unbound = |v6: bool| SocketAddr::new(if v6 { Ipv6Addr::UNSPECIFIED.into() } else { Ipv4Addr::UNSPECIFIED.into() }, 0);
                let near = match self.kind(a[0])? {
                    Kind::Socket { v6, bound } | Kind::Datagram { v6, bound, .. } => bound.unwrap_or(unbound(*v6)),
                    Kind::Listener { bound } => *bound,
                    Kind::Stream { near, .. } => *near,
                    _ => return Err(ENOTSOCK),
                };
                put_address(memory, at(1), at(2), near);
                Ok(0)
            }
            SysOp::Getpeername => {
                let far = match self.kind(a[0])? {
                    Kind::Stream { far, .. } => *far,
                    Kind::Socket { .. } | Kind::Datagram { .. } | Kind::Listener { .. } => return Err(ENOTCONN),
                    _ => return Err(ENOTSOCK),
                };
                put_address(memory, at(1), at(2), far);
                Ok(0)
            }
            SysOp::Setsockopt => {
                let (Kind::Socket { .. } | Kind::Datagram { .. } | Kind::Listener { .. } | Kind::Stream { .. }) = self.kind(a[0])? else {
                    return Err(ENOTSOCK);
                };
                if (a[1], a[2]) == (1, 20) {
                    let word = |at: usize| i64::from_le_bytes(memory[at..][..8].try_into().unwrap());
                    let limit = word(at(3)).saturating_mul(NS).saturating_add(word(at(3) + 8).saturating_mul(1000));
                    self.limits.insert(self.handles[&a[0]], limit);
                }
                Ok(0)
            }
            SysOp::Getsockopt => {
                let (Kind::Socket { .. } | Kind::Datagram { .. } | Kind::Listener { .. } | Kind::Stream { .. }) = self.kind(a[0])? else {
                    return Err(ENOTSOCK);
                };
                let limit = if (a[1], a[2]) == (1, 20) { self.limits.get(&self.handles[&a[0]]).copied().unwrap_or(0) } else { 0 };
                memory[at(3)..][..8].copy_from_slice(&(limit / NS).to_le_bytes());
                memory[at(3) + 8..][..8].copy_from_slice(&(limit % NS / 1000).to_le_bytes());
                memory[at(4)..][..4].copy_from_slice(&16u32.to_le_bytes());
                Ok(0)
            }
            SysOp::Poll => {
                let limit = (a[2] >= 0).then(|| a[2].saturating_mul(1_000_000));
                self.poll(&mut memory[at(0)..][..16], limit)
            }
            SysOp::Watch => {
                let word = |at: usize| i64::from_le_bytes(memory[at..][..8].try_into().unwrap());
                let (seconds, more) = (word(at(2)), word(at(2) + 8));
                if seconds < 0 || !(0..NS).contains(&more) {
                    return Err(EINVAL);
                }
                let limit = seconds.saturating_mul(NS).saturating_add(more);
                self.poll(&mut memory[at(0)..][..a[1] as usize / 8 * 8], Some(limit))
            }
            SysOp::Processor | SysOp::Cipher | SysOp::Multiply | SysOp::Digest | SysOp::Digest1 | SysOp::Digest512 | SysOp::Fold => {
                unreachable!("instructions, of `crypt.rs`")
            }
            SysOp::Pipe => {
                if a[1] & !0o2_004_000 != 0 {
                    return Err(EINVAL);
                }
                self.pipes += 1;
                for (i, writer) in [false, true].into_iter().enumerate() {
                    let end = self.add_as(Kind::Pipe(self.pipes, writer), a[1])?;
                    memory[at(0) + 4 * i..][..4].copy_from_slice(&(end as i32).to_le_bytes());
                }
                Ok(0)
            }
            SysOp::Nonblock => {
                let open = *self.handles.get(&a[0]).ok_or(EBADF)?;
                match memory[at(2)..][..4] {
                    [0, 0, 0, 0] => self.at_once.remove(&open),
                    _ => self.at_once.insert(open),
                };
                Ok(0)
            }
            SysOp::Flags => {
                let open = self.handles.get(&a[0]).ok_or(EBADF)?;
                Ok(if self.at_once.contains(open) { 2048 } else { 0 })
            }
            // There are no other programs, and no terminals.
            SysOp::Spawn | SysOp::Pty => Err(38),
            SysOp::Wait => Err(10), // ECHILD
            SysOp::Kill => Err(3),  // ESRCH
            SysOp::Getpid => Ok(1),
            SysOp::Screen | SysOp::Hold => self.kind(a[0]).and(Err(25)), // ENOTTY
            SysOp::Release => Ok(0),
            // There are no signals.
            SysOp::Sigmask | SysOp::Sigwait => Err(38),
            // Whoever reads that finds something else than was there, and no zeros either.
            SysOp::Discard => {
                memory[at(0)..][..at(1)].fill(0xDB);
                Ok(0)
            }
            SysOp::Getcwd => {
                if at(1) < 2 {
                    return Err(ERANGE);
                }
                memory[at(0)..][..2].copy_from_slice(b"/\0");
                Ok(2)
            }
            // There are no links here.
            SysOp::Readlink => {
                if a[2] <= 0 {
                    return Err(EINVAL);
                }
                self.node(&text(memory, a[0])).and(Err(EINVAL))
            }
            SysOp::ReadlinkAt => {
                if a[3] <= 0 {
                    return Err(EINVAL);
                }
                let path = self.path_at(a[0], &text(memory, a[1]))?;
                self.node(&path).and(Err(EINVAL))
            }
        }
    }

    /// `poll` of these entries, which has `limit` nanoseconds.
    fn poll(&mut self, entries: &mut [u8], limit: Option<i64>) -> Result<i64, i64> {
        let polled: Vec<_> = entries
            .as_chunks::<8>()
            .0
            .iter()
            .map(|e| (i64::from(i32::from_le_bytes([e[0], e[1], e[2], e[3]])), u16::from_le_bytes([e[4], e[5]])))
            .collect();
        let first = polled.iter().filter_map(|(h, asked)| Some(self.polled(*h, *asked)?.0)).min();
        let waited = match (first, limit) {
            (Some(ns), Some(limit)) => Some(ns.min(limit)),
            (ns, limit) => ns.or(limit),
        };
        self.pass(waited.unwrap_or(0));
        let mut ready = 0;
        for (entry, (handle, asked)) in entries.as_chunks_mut::<8>().0.iter_mut().zip(polled) {
            let mut so = 0;
            match self.polled(handle, asked) {
                Some((ns, what)) if Some(ns) <= waited => so = what,
                _ => {}
            }
            self.waited(handle, waited.unwrap_or(0), so == 0);
            entry[6..].copy_from_slice(&so.to_le_bytes());
            ready += i64::from(so != 0);
        }
        // Without a limit nothing that could happen is left, but another thread may do something.
        if waited.is_none() {
            return Err(EINTR);
        }
        Ok(ready)
    }

    /// In how many nanoseconds something that was asked for, or an end, is so for this handle, and what; `None`: never.
    fn polled(&self, handle: i64, asked: u16) -> Option<(i64, u16)> {
        const IN: u16 = 1;
        const BAD: u16 = 0x20; // POLLNVAL
        const OVER: u16 = 0x10; // POLLHUP
        let kind = match self.handles.get(&handle) {
            _ if handle < 0 => return None,
            None => return Some((0, BAD)),
            Some(open) => &self.open[*open],
        };
        let (time, what) = match kind {
            Kind::Listener { .. } => (0, if self.incoming.is_empty() { 0 } else { asked & IN }),
            Kind::Pipe(k, false) => {
                let writes = |o: &usize| matches!(self.open[*o], Kind::Pipe(j, true) if j == *k);
                (0, if self.handles.values().any(writes) { 0 } else { OVER })
            }
            Kind::Datagram { arrived, .. } if arrived.is_empty() => (0, asked & !IN),
            Kind::Stream { connection, .. } if asked & !IN == 0 => match self.connections[*connection].events.front() {
                Some(Event::Silence) => (0, 0),
                Some(Event::Pause(ns)) => (*ns, asked),
                _ => (0, asked),
            },
            _ => (0, asked),
        };
        (what != 0).then_some((time, what))
    }

    /// `ns` nanoseconds passed for who waits for this handle, and nothing came if `nothing`.
    fn waited(&mut self, handle: i64, ns: i64, nothing: bool) {
        let Some(Kind::Stream { connection, .. }) = self.handles.get(&handle).map(|o| &self.open[*o]) else { return };
        let events = &mut self.connections[*connection].events;
        match events.front_mut() {
            Some(Event::Pause(left)) if *left > ns => *left -= ns,
            Some(Event::Pause(_)) => _ = events.pop_front(),
            Some(Event::Silence) if nothing => _ = events.pop_front(),
            _ => {}
        }
    }

    pub(crate) fn monotonic(&self) -> i64 {
        self.monotonic
    }

    /// Time only passes when a thread sleeps, or when one asks for it again and again.
    pub(crate) fn stand_still(&mut self) {
        self.still = Some(0);
    }

    /// The time that asking for it takes.
    fn asked(&mut self) -> i64 {
        match &mut self.still {
            None => 1000,
            Some(n) if *n < 1000 => {
                *n += 1;
                0
            }
            Some(_) => 1_000_000,
        }
    }

    /// Goes back to the time `before`: how long that is.
    pub(crate) fn take_back(&mut self, before: i64) -> i64 {
        let ns = self.monotonic - before;
        (self.wall, self.monotonic) = (self.wall - ns, before);
        ns
    }

    /// Lets time pass until the monotonic clock is at `until`, if it is not yet.
    pub(crate) fn pass_until(&mut self, until: i64) {
        self.pass(until.saturating_sub(self.monotonic).max(0));
    }

    /// Lets the time limit of a read pass, if there is one, and yields `EAGAIN`.
    fn time_limit(&mut self, handle: i64) -> i64 {
        let open = self.handles.get(&handle).filter(|open| !self.at_once.contains(open));
        let limit = open.and_then(|open| self.limits.get(open)).copied().unwrap_or(0);
        self.pass(limit);
        EAGAIN
    }

    fn pass(&mut self, ns: i64) {
        if ns > 0 {
            self.still = self.still.map(|_| 0);
        }
        self.wall = self.wall.saturating_add(ns);
        self.monotonic = self.monotonic.saturating_add(ns);
    }

    fn random_byte(&mut self) -> u8 {
        self.random = self.random.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let z = (self.random ^ (self.random >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        (z ^ (z >> 27)) as u8
    }

    fn kind(&mut self, handle: i64) -> Result<&mut Kind, i64> {
        self.handles.get(&handle).map(|i| &mut self.open[*i]).ok_or(EBADF)
    }

    fn add(&mut self, kind: Kind) -> Result<i64, i64> {
        self.open.push(kind);
        let open = self.open.len() - 1;
        let handle = (0..1024).find(|h| !self.handles.contains_key(h)).ok_or(EMFILE)?;
        self.handles.insert(handle, open);
        Ok(handle)
    }

    /// The same for something that is made with these flags, of which one says that nothing waits for it.
    fn add_as(&mut self, kind: Kind, flags: i64) -> Result<i64, i64> {
        let handle = self.add(kind)?;
        if flags & 0o4000 != 0 {
            self.at_once.insert(self.open.len() - 1);
        }
        Ok(handle)
    }

    /// Another handle, at least 3, for something open.
    fn handle(&mut self, open: usize) -> Result<i64, i64> {
        let handle = (vow_ir::FIRST_HANDLE..1024).find(|h| !self.handles.contains_key(h)).ok_or(EMFILE)?;
        self.handles.insert(handle, open);
        Ok(handle)
    }

    fn close(&mut self, handle: i64) -> Result<(), i64> {
        let open = self.handles.remove(&handle).ok_or(EBADF)?;
        if self.handles.values().all(|o| *o != open) {
            self.locks.retain(|l| l.open != open);
            if let Kind::Stream { connection, .. } = self.open[open] {
                self.connections[connection].closed = true;
            }
            if let Kind::Listener { .. } = self.open[open] {
                self.open[open] = Kind::Socket { v6: false, bound: None }; // its address is free again
            }
        }
        Ok(())
    }

    /// The file that `open` is, and the first and the last byte that a `struct flock` means: `len` from `start` on, all if `len` is 0.
    fn lock_range(&self, open: usize, whence: u16, start: i64, len: i64) -> Result<(usize, i64, i64), i64> {
        let Kind::File { file, at, .. } = self.open[open] else { return Err(EBADF) };
        let base = match whence {
            0 => 0,
            1 => at as i64,
            2 => self.files[file].len() as i64,
            _ => return Err(EINVAL),
        };
        let from = Some(base.checked_add(start).ok_or(EOVERFLOW)?).filter(|f| *f >= 0).ok_or(EINVAL)?;
        let (from, to) = match len {
            0 => (from, i64::MAX),
            1.. => (from, from.checked_add(len - 1).ok_or(EOVERFLOW)?),
            _ => (from.checked_add(len).filter(|f| *f >= 0).ok_or(EINVAL)?, from - 1),
        };
        Ok((file, from, to))
    }

    /// `F_OFD_SETLK`: `open` has the lock on these bytes afterwards.
    fn lock(&mut self, open: usize, kind: u16, whence: u16, start: i64, len: i64, pid: i64) -> Result<i64, i64> {
        let (file, from, to) = self.lock_range(open, whence, start, len)?;
        let Kind::File { read, write, .. } = self.open[open] else { return Err(EBADF) };
        if kind > 2 {
            return Err(EINVAL);
        }
        if kind == 0 && !read || kind == 1 && !write {
            return Err(EBADF);
        }
        // Linux looks at this last.
        if pid as i32 != 0 {
            return Err(EINVAL);
        }
        if kind < 2 && self.locks.iter().any(|l| l.open != open && l.meets(file, from, to) && (kind == 1 || l.write)) {
            return Err(EAGAIN);
        }
        let mut kept = Vec::new();
        for l in std::mem::take(&mut self.locks) {
            if l.open != open || !l.meets(file, from, to) {
                kept.push(l);
                continue;
            }
            if l.from < from {
                kept.push(Lock { to: from - 1, ..l });
            }
            if to < l.to {
                kept.push(Lock { from: to + 1, ..l });
            }
        }
        if kind < 2 {
            // Neighbours of one kind are one lock.
            let mut new = Lock { file, open, from, to, write: kind == 1 };
            kept.retain(|l| {
                let next = l.open == open
                    && l.file == file
                    && l.write == new.write
                    && (l.to.checked_add(1) == Some(from) || to.checked_add(1) == Some(l.from));
                if next {
                    new = Lock { from: new.from.min(l.from), to: new.to.max(l.to), ..new };
                }
                !next
            });
            kept.push(new);
        }
        self.locks = kept;
        Ok(0)
    }

    fn connect(&mut self, events: Vec<Event>) -> usize {
        self.connections.push(Connection { events: events.into(), ..Connection::default() });
        self.connections.len() - 1
    }

    fn unused_address(&mut self, v6: bool) -> SocketAddr {
        self.next_port = self.next_port.checked_add(1).unwrap_or(40_000);
        let ip = if v6 { IpAddr::V6(Ipv6Addr::LOCALHOST) } else { IpAddr::V4(Ipv4Addr::LOCALHOST) };
        SocketAddr::new(ip, self.next_port)
    }

    fn receive(&mut self, handle: i64, most: usize) -> Result<Vec<u8>, i64> {
        let open = *self.handles.get(&handle).ok_or(EBADF)?;
        let take = |bytes: &[u8], at: &mut usize| {
            let rest = bytes.get(*at..).unwrap_or(&[]);
            let part = rest[..rest.len().min(most)].to_vec();
            *at += part.len();
            part
        };
        match &mut self.open[open] {
            Kind::Stdin => Ok(take(&self.stdin, &mut self.stdin_at)),
            Kind::File { file, at, read: true, .. } => Ok(take(&self.files[*file], at)),
            Kind::Stdout | Kind::Stderr | Kind::File { .. } => Err(EBADF),
            Kind::Dir { .. } => Err(EISDIR),
            Kind::Stream { connection, .. } => {
                let events = &mut self.connections[*connection].events;
                if self.at_once.contains(&open) && matches!(events.front(), Some(Event::Pause(_) | Event::Silence)) {
                    return Err(EAGAIN);
                }
                if let Some(Event::Pause(ns)) = events.front_mut() {
                    let limit = self.limits.get(&open).copied().filter(|limit| *limit > 0).unwrap_or(i64::MAX);
                    if *ns > limit {
                        *ns -= limit;
                        return Err(self.time_limit(handle));
                    }
                    let ns = *ns;
                    events.pop_front();
                    self.pass(ns);
                    return self.receive(handle, most);
                }
                match events.pop_front() {
                    None => Ok(Vec::new()),
                    Some(Event::Error(e)) => Err(e),
                    Some(Event::Silence | Event::Pause(_)) => Err(self.time_limit(handle)),
                    Some(Event::Data(bytes)) if bytes.len() > most => {
                        let (now, later) = bytes.split_at(most);
                        events.push_front(Event::Data(later.to_vec()));
                        Ok(now.to_vec())
                    }
                    Some(Event::Data(bytes)) => Ok(bytes),
                }
            }
            Kind::Datagram { arrived, .. } => {
                let Some((_, bytes)) = arrived.pop_front() else { return Err(self.time_limit(handle)) };
                Ok(bytes[..bytes.len().min(most)].to_vec())
            }
            Kind::Socket { .. } | Kind::Listener { .. } => Err(ENOTCONN),
            // Whoever makes one here only asks whether it is over.
            Kind::Pipe(..) => Err(EBADF),
        }
    }

    fn send(&mut self, handle: i64, bytes: &[u8], output: &mut Vec<u8>) -> Result<(), i64> {
        let open = *self.handles.get(&handle).ok_or(EBADF)?;
        match &mut self.open[open] {
            Kind::Stdout => output.extend_from_slice(bytes),
            Kind::Stderr => self.stderr.extend_from_slice(bytes),
            Kind::File { file, at, write: true, append, .. } => {
                let file = &mut self.files[*file];
                if *append {
                    *at = file.len();
                }
                let end = at.checked_add(bytes.len()).filter(|end| *end <= FILE_LIMIT).ok_or(EFBIG)?;
                if !bytes.is_empty() {
                    if file.len() < end {
                        file.resize(end, 0);
                    }
                    file[*at..end].copy_from_slice(bytes);
                    *at = end;
                }
            }
            Kind::Stdin | Kind::File { .. } | Kind::Dir { .. } => return Err(EBADF),
            Kind::Stream { connection, .. } => {
                let c = &mut self.connections[*connection];
                if c.finished {
                    return Err(EPIPE);
                }
                c.sent.extend_from_slice(bytes);
            }
            Kind::Socket { .. } | Kind::Listener { .. } => return Err(EPIPE),
            Kind::Datagram { own: true, bound: Some(bound), arrived, .. } => arrived.push_back((*bound, bytes.to_vec())),
            Kind::Datagram { .. } => return Err(89), // EDESTADDRREQ
            Kind::Pipe(..) => return Err(EBADF),
        }
        Ok(())
    }

    /// Where a path leads: every component but the last must be a directory.
    fn place(&self, path: &[u8]) -> Result<Place, i64> {
        self.resolve(path).and_then(Place::named)
    }

    /// The same, before a look at the last component, which may be too long for a name.
    fn resolve(&self, path: &[u8]) -> Result<Place, i64> {
        if path.is_empty() {
            return Err(ENOENT);
        }
        if path.len() > 4095 {
            return Err(ENAMETOOLONG);
        }
        let mut place = Place { path: b"/".to_vec(), last: Last::Root, slash: path.ends_with(b"/"), long: false };
        for part in path.split(|b| *b == b'/').filter(|p| !p.is_empty()) {
            place = place.named()?;
            match self.nodes.get(&place.path) {
                None => return Err(ENOENT),
                Some(Node::File(_)) => return Err(ENOTDIR),
                Some(Node::Dir) => {}
            }
            match part {
                b"." => place.last = Last::Dot,
                b".." => {
                    place.last = Last::DotDot;
                    let up = place.path.iter().rposition(|b| *b == b'/').unwrap_or(0).max(1);
                    place.path.truncate(up);
                }
                name => {
                    place.long = name.len() > 255;
                    place.last = Last::Name;
                    if place.path != b"/" {
                        place.path.push(b'/');
                    }
                    place.path.extend_from_slice(name);
                }
            }
        }
        Ok(place)
    }

    /// What is at a path.
    fn node(&self, path: &[u8]) -> Result<Node, i64> {
        let place = self.place(path)?;
        match self.nodes.get(&place.path) {
            None => Err(ENOENT),
            Some(Node::File(_)) if place.slash => Err(ENOTDIR),
            Some(node) => Ok(node.clone()),
        }
    }

    /// The names of the entries of a directory and whether each is a directory.
    fn children(&self, dir: &[u8]) -> Vec<(Vec<u8>, bool)> {
        let prefix = if dir == b"/" { b"/".to_vec() } else { [dir, b"/"].concat() };
        self.nodes
            .iter()
            .filter_map(|(path, node)| {
                let name = path.strip_prefix(&prefix[..])?;
                (!name.is_empty() && !name.contains(&b'/')).then(|| (name.to_vec(), matches!(node, Node::Dir)))
            })
            .collect()
    }

    fn open(&mut self, path: &[u8], flags: i64) -> Result<i64, i64> {
        let flag = |bit: i64| flags & bit != 0;
        let (create, exclusive, truncate, append, directory) = (flag(0o100), flag(0o200), flag(0o1000), flag(0o2000), flag(0o200_000));
        let (read, write) = match flags & 3 {
            0 => (true, false),
            1 => (false, true),
            2 => (true, true),
            _ => return Err(EINVAL),
        };
        // Character devices a program may be given by name.
        match path {
            b"/dev/stdin" => return self.handles.get(&0).copied().ok_or(ENOENT).and_then(|o| self.handle(o)),
            b"/dev/stdout" => return self.handles.get(&1).copied().ok_or(ENOENT).and_then(|o| self.handle(o)),
            _ => {}
        }
        let place = self.resolve(path)?;
        if create && place.slash && place.last == Last::Name {
            return Err(EISDIR);
        }
        let place = place.named()?;
        let file = match self.nodes.get(&place.path).cloned() {
            Some(_) if create && exclusive => return Err(EEXIST),
            Some(Node::Dir) if write || create || truncate => return Err(EISDIR),
            Some(Node::Dir) => {
                let mut entries = vec![(b".".to_vec(), true), (b"..".to_vec(), true)];
                entries.extend(self.children(&place.path));
                return self.add(Kind::Dir { path: place.path, entries, at: 0 });
            }
            Some(Node::File(_)) if directory || place.slash => return Err(ENOTDIR),
            Some(Node::File(file)) => file,
            None if create => {
                self.files.push(Vec::new());
                self.nodes.insert(place.path, Node::File(self.files.len() - 1));
                self.files.len() - 1
            }
            None => return Err(ENOENT),
        };
        if truncate && write {
            self.files[file].clear();
        }
        self.add_as(Kind::File { file, at: 0, read, write, append }, flags)
    }

    /// The path that a name in the open directory `dir` has.
    fn path_at(&self, dir: i64, name: &[u8]) -> Result<Vec<u8>, i64> {
        if name.starts_with(b"/") {
            return Ok(name.to_vec());
        }
        if name.is_empty() {
            return Err(ENOENT);
        }
        let open = *self.handles.get(&dir).ok_or(EBADF)?;
        let Kind::Dir { path, .. } = &self.open[open] else { return Err(ENOTDIR) };
        Ok([path, &b"/"[..], name].concat())
    }

    fn rmdir(&mut self, path: &[u8]) -> Result<i64, i64> {
        let place = self.place(path)?;
        match (&place.last, self.nodes.get(&place.path)) {
            (Last::Dot, _) => return Err(EINVAL),
            (Last::DotDot, _) => return Err(ENOTEMPTY),
            (Last::Root, _) => return Err(EBUSY),
            (Last::Name, None) => return Err(ENOENT),
            (Last::Name, Some(Node::File(_))) => return Err(ENOTDIR),
            (Last::Name, Some(Node::Dir)) if !self.children(&place.path).is_empty() => return Err(ENOTEMPTY),
            (Last::Name, Some(Node::Dir)) => {}
        }
        self.nodes.remove(&place.path);
        self.open_dirs_go(&place.path, None);
        Ok(0)
    }

    /// The directory `from` is called `to` now, or is gone: who has it or one below it open has the same one as before, whatever is called `from` later.
    fn open_dirs_go(&mut self, from: &[u8], to: Option<&[u8]>) {
        // What is closed stays in the list.
        for open in self.handles.values() {
            let Kind::Dir { path, .. } = &mut self.open[*open] else { continue };
            let Some(rest) = path.strip_prefix(from).filter(|rest| rest.is_empty() || rest[0] == b'/') else { continue };
            // No name has a zero byte.
            *path = to.map_or_else(|| b"/\0".to_vec(), |to| [to, rest].concat());
        }
    }

    fn unlink(&mut self, path: &[u8]) -> Result<i64, i64> {
        let place = self.place(path)?;
        match self.nodes.get(&place.path) {
            _ if place.last != Last::Name => return Err(EISDIR),
            None => return Err(ENOENT),
            Some(Node::Dir) => return Err(EISDIR),
            Some(Node::File(_)) if place.slash => return Err(ENOTDIR),
            Some(Node::File(_)) => {}
        }
        self.nodes.remove(&place.path);
        Ok(0)
    }

    fn rename(&mut self, from: &[u8], to: &[u8]) -> Result<i64, i64> {
        let (old, new) = (self.resolve(from)?, self.resolve(to)?);
        if old.last != Last::Name || new.last != Last::Name {
            return Err(EBUSY);
        }
        let old = old.named()?;
        let node = self.nodes.get(&old.path).ok_or(ENOENT)?;
        let new = new.named()?;
        let inside = |inner: &[u8], outer: &[u8]| inner.starts_with(&[outer, b"/"].concat());
        match (node, self.nodes.get(&new.path)) {
            (Node::File(_), _) if old.slash || new.slash => return Err(ENOTDIR),
            _ if inside(&new.path, &old.path) => return Err(EINVAL),
            _ if inside(&old.path, &new.path) => return Err(ENOTEMPTY),
            _ if old.path == new.path => return Ok(0),
            (Node::File(_), Some(Node::Dir)) => return Err(EISDIR),
            (Node::Dir, Some(Node::File(_))) => return Err(ENOTDIR),
            (Node::Dir, Some(Node::Dir)) if !self.children(&new.path).is_empty() => return Err(ENOTEMPTY),
            _ => {}
        }
        let (from, at) = (old.path, new.path);
        let below = [&from[..], b"/"].concat();
        let moved: Vec<Vec<u8>> = self.nodes.keys().filter(|p| **p == from || p.starts_with(&below)).cloned().collect();
        for old in moved {
            let node = self.nodes.remove(&old).ok_or(EIO)?;
            self.nodes.insert([&at[..], &old[from.len()..]].concat(), node);
        }
        self.open_dirs_go(&at, None);
        self.open_dirs_go(&from, Some(&at));
        Ok(0)
    }

    fn owner(&self, file: usize) -> (u32, u32) {
        self.owners.get(&file).copied().unwrap_or((0, 0))
    }

    fn mode(&self, file: usize) -> u32 {
        self.modes.get(&file).copied().unwrap_or(0o644)
    }

    fn stat(&self, path: &[u8], node: &Node) -> [u8; 144] {
        match node {
            Node::File(i) => {
                let mut s = stat(0o100_000 | self.mode(*i), self.files[*i].len() as i64, *i as u64 + 2);
                let (user, group) = self.owner(*i);
                s[28..32].copy_from_slice(&user.to_le_bytes());
                s[32..36].copy_from_slice(&group.to_le_bytes());
                s
            }
            // Files have small numbers; a directory's comes from its path (FNV-1a).
            Node::Dir => {
                let hash = path.iter().fold(0xCBF2_9CE4_8422_2325, |h: u64, b| (h ^ *b as u64).wrapping_mul(0x100_0000_01B3));
                stat(0o040_755, 4096, hash >> 1 | 1 << 62)
            }
        }
    }
}

/// `struct stat` of x86-64 Linux.
fn stat(mode: u32, size: i64, inode: u64) -> [u8; 144] {
    let mut s = [0; 144];
    s[8..16].copy_from_slice(&inode.to_le_bytes());
    s[16..24].copy_from_slice(&1u64.to_le_bytes());
    s[24..28].copy_from_slice(&mode.to_le_bytes());
    s[48..56].copy_from_slice(&size.to_le_bytes());
    s[56..64].copy_from_slice(&4096i64.to_le_bytes());
    s[64..72].copy_from_slice(&((size + 511) / 512).to_le_bytes());
    for at in [72, 88, 104] {
        s[at..at + 8].copy_from_slice(&946_684_800i64.to_le_bytes());
    }
    s
}

/// The bytes before the zero byte at or after `at`; the caller checked that there is one.
fn text(memory: &[u8], at: i64) -> Vec<u8> {
    memory[at as usize..].iter().copied().take_while(|b| *b != 0).collect()
}

/// A path without `.`, `..` and repeated `/`, from the root.
fn normal(path: &[u8]) -> Vec<u8> {
    let mut parts: Vec<&[u8]> = Vec::new();
    for part in path.split(|b| *b == b'/') {
        match part {
            b"" | b"." => {}
            b".." => {
                parts.pop();
            }
            _ => parts.push(part),
        }
    }
    if parts.is_empty() {
        return b"/".to_vec();
    }
    parts.iter().flat_map(|p| [b"/", *p].concat()).collect()
}

fn address(bytes: &[u8]) -> Result<SocketAddr, i64> {
    if bytes.len() < 16 {
        return Err(EINVAL);
    }
    let port = u16::from_be_bytes([bytes[2], bytes[3]]);
    match u16::from_le_bytes([bytes[0], bytes[1]]) {
        2 => Ok(SocketAddr::new(IpAddr::V4(Ipv4Addr::new(bytes[4], bytes[5], bytes[6], bytes[7])), port)),
        10 if bytes.len() >= 28 => {
            let ip: [u8; 16] = bytes[8..24].try_into().map_err(|_| EINVAL)?;
            Ok(SocketAddr::new(IpAddr::V6(Ipv6Addr::from(ip)), port))
        }
        10 => Err(EINVAL),
        _ => Err(EAFNOSUPPORT),
    }
}

/// Stores an address at `at`, as much as fits in the number of bytes that the four bytes at
/// `length` say, and its whole length there.
fn put_address(memory: &mut [u8], at: usize, length: usize, address: SocketAddr) {
    let mut bytes = Vec::new();
    bytes.extend_from_slice(&(if address.is_ipv6() { 10u16 } else { 2 }).to_le_bytes());
    bytes.extend_from_slice(&address.port().to_be_bytes());
    match address.ip() {
        IpAddr::V4(ip) => {
            bytes.extend_from_slice(&ip.octets());
            bytes.extend_from_slice(&[0; 8]);
        }
        IpAddr::V6(ip) => {
            bytes.extend_from_slice(&[0; 4]);
            bytes.extend_from_slice(&ip.octets());
            bytes.extend_from_slice(&[0; 4]);
        }
    }
    let room = u32::from_le_bytes([memory[length], memory[length + 1], memory[length + 2], memory[length + 3]]) as usize;
    let n = room.min(bytes.len());
    memory[at..at + n].copy_from_slice(&bytes[..n]);
    memory[length..length + 4].copy_from_slice(&(bytes.len() as u32).to_le_bytes());
}

/// What `crypt.rs` says. Two ranges may overlap, so what is read is copied.
fn instructions(op: SysOp, a: &[i64], memory: &mut [u8]) -> i64 {
    let of = |memory: &[u8], at: i64, len: i64| memory[at as usize..][..len as usize].to_vec();
    match op {
        SysOp::Cipher => {
            let (keys, counter) = (of(memory, a[0], vow_ir::ROUND_KEYS), of(memory, a[2], 16));
            return crypt::cipher(&keys, a[1], &counter, &mut memory[a[3] as usize..][..a[4] as usize]);
        }
        SysOp::Multiply => {
            let (powers, data) = (of(memory, a[1], 128), of(memory, a[2], a[3]));
            crypt::multiply(&mut memory[a[0] as usize..][..16], &powers, &data);
        }
        SysOp::Digest => {
            let data = of(memory, a[1], a[2]);
            crypt::digest(&mut memory[a[0] as usize..][..32], &data);
        }
        SysOp::Digest1 => {
            let data = of(memory, a[1], a[2]);
            crypt::digest1(&mut memory[a[0] as usize..][..20], &data);
        }
        SysOp::Digest512 => {
            let data = of(memory, a[1], a[2]);
            crypt::digest512(&mut memory[a[0] as usize..][..64], &data);
        }
        SysOp::Fold => return crypt::fold(a[0], &of(memory, a[1], a[2]), a[3]),
        _ => {}
    }
    0
}
