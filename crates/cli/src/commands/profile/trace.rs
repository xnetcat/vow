//! Looks at a running program from outside, on Linux for x86-64: where each of its threads is, about a thousand times a second, or every time
//! it allocates memory.
//!
//! The program is a child that this thread traces (`ptrace`). It needs nothing for it, and no right that a user does not have.
//!
//! - **Samples.** A second thread sends `SIGSTOP` to the threads that run. Each stops, the tracer looks at its registers and its
//!   stack, and lets it go on without the signal, of which the program sees nothing.
//! - **Allocations.** Before the program starts, the functions that allocate get a jump to code of `log.rs`, which writes down
//!   how much was wanted and by whom. The program stops for the tracer only when its log is full.
//!
//! **The stack.** Optimised code has no chain of frames, but the emitter says how much each function puts on the stack, so the return address of a call lies at a
//! known place. At the edges of a function and in the routines of the runtime that is not so. There the first word is taken that can be a
//! return address: it points behind a call in the code of the program.

use std::collections::{HashMap, HashSet};
use std::process::Command;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

use vow_backend::symbols::Symbol;

use super::log::Log;

/// Not a divisor of a round number, so that nothing that happens a thousand times a second is always hit or never.
pub const PERIOD: Duration = Duration::from_micros(1009);
/// The deepest stack that is followed.
const MAX_DEPTH: usize = 400;
/// How far the return address is looked for where its place is not known, in words.
const MAX_SCAN: u64 = 1024;
const PAGE: u64 = 4096;

const TRACEME: i64 = 0;
const POKETEXT: i64 = 4;
const CONT: i64 = 7;
const GETREGS: i64 = 12;
const SETREGS: i64 = 13;
const SETOPTIONS: i64 = 0x4200;
/// A thread that the program starts is traced, too, a thread that ends says so while its memory is there, and all end with this process.
const OPTIONS: u64 = 1 << 3 | 1 << 6 | 1 << 20;
const EVENT_EXIT: i32 = 6;
const WALL: i32 = 0x4000_0000;
const SIGINT: i32 = 2;
const SIGTRAP: i32 = 5;
const SIGKILL: i32 = 9;
const SIGSTOP: i32 = 19;

/// `struct user_regs_struct`.
#[repr(C)]
#[derive(Clone, Copy, Default)]
struct Regs {
    r15: u64,
    r14: u64,
    r13: u64,
    r12: u64,
    rbp: u64,
    rbx: u64,
    r11: u64,
    r10: u64,
    r9: u64,
    r8: u64,
    rax: u64,
    rcx: u64,
    rdx: u64,
    rsi: u64,
    rdi: u64,
    /// The number of the system call that the thread is in, or -1.
    orig_rax: u64,
    rip: u64,
    cs: u64,
    eflags: u64,
    rsp: u64,
    ss: u64,
    bases: [u64; 2],
    segments: [u64; 4],
}

#[repr(C)]
struct Piece {
    base: u64,
    len: usize,
}

extern "C" {
    fn ptrace(request: i64, pid: i64, address: u64, data: u64) -> i64;
    fn waitpid(pid: i32, status: *mut i32, options: i32) -> i32;
    fn process_vm_readv(pid: i32, to: *const Piece, tos: u64, from: *const Piece, froms: u64, flags: u64) -> isize;
    fn syscall(number: i64, ...) -> i64;
    fn signal(number: i32, handler: usize) -> usize;
}

/// Reads the memory of the process `pid` from `from` on into `to`, and says how much of it there is.
pub fn read(pid: i32, from: u64, to: &mut [u8]) -> usize {
    let local = Piece { base: to.as_mut_ptr() as u64, len: to.len() };
    // SAFETY: the kernel writes at most as much to `to` as it is long, and says how much.
    let got = unsafe { process_vm_readv(pid, &local, 1, &Piece { base: from, len: to.len() }, 1, 0) };
    got.max(0) as usize
}

/// The memory of the program around the top of a stack, read page by page.
struct Memory {
    pid: i32,
    start: u64,
    bytes: Vec<u8>,
    end: bool,
}

impl Memory {
    fn at(pid: i32, start: u64) -> Memory {
        Memory { pid, start: start & !7, bytes: Vec::new(), end: false }
    }

    fn word(&mut self, at: u64) -> Option<u64> {
        let from = usize::try_from(at.checked_sub(self.start)?).ok()?;
        while self.bytes.len() < from.checked_add(8)? && !self.end {
            let next = self.start + self.bytes.len() as u64;
            // Up to the end of a page, behind which there may be nothing; more at once further up.
            let pages = (self.bytes.len() as u64 / PAGE).clamp(1, 16);
            let len = (pages * PAGE - next % PAGE) as usize;
            let old = self.bytes.len();
            self.bytes.resize(old + len, 0);
            let got = read(self.pid, next, &mut self.bytes[old..]);
            self.bytes.truncate(old + got);
            self.end = got == 0;
        }
        self.bytes.get(from..from + 8).and_then(|b| b.first_chunk()).map(|b| u64::from_le_bytes(*b))
    }
}

/// Where a thread is, or what called that.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Frame {
    /// One of [`Code::symbols`].
    Function(usize),
    /// Code of the runtime that belongs to no function.
    Runtime,
    /// Code that is not in the executable: a library, its loader or the kernel's page of calls.
    C,
    /// The stack goes on, further than it was followed.
    Deeper,
}

/// The functions and the code of a program.
pub struct Code<'a> {
    pub symbols: &'a [Symbol],
    pub file: &'a [u8],
    /// Its address and its size ([`vow_backend::symbols::loaded`]).
    loaded: (u64, u64),
}

impl<'a> Code<'a> {
    pub fn new(symbols: &'a [Symbol], file: &'a [u8]) -> Code<'a> {
        Code { symbols, file, loaded: vow_backend::symbols::loaded(file) }
    }

    pub fn bytes(&self, from: u64, len: usize) -> Option<&[u8]> {
        let at = usize::try_from(from.checked_sub(self.loaded.0)?).ok()?;
        self.file.get(at..at.checked_add(len)?)
    }

    pub fn function(&self, pc: u64) -> Option<usize> {
        let i = self.symbols.partition_point(|s| s.address <= pc).checked_sub(1)?;
        (pc < self.symbols[i].address + self.symbols[i].size).then_some(i)
    }

    /// Whether `at` stands behind a call.
    fn returns(&self, at: u64) -> bool {
        let near = at.checked_sub(5).and_then(|a| self.bytes(a, 5)).is_some_and(|b| b[0] == 0xE8);
        // `call reg`, with a prefix for the upper registers or without.
        near || at.checked_sub(2).and_then(|a| self.bytes(a, 2)).is_some_and(|b| b[0] == 0xFF && b[1] >> 3 == 0b11010)
    }

    /// Whether the function has a chain of `rbp`.
    fn chained(&self, i: usize) -> bool {
        self.symbols[i].frame == 0 && self.bytes(self.symbols[i].address, 4) == Some(&[0x55, 0x48, 0x89, 0xE5])
    }

    /// The functions that a thread is in, the innermost first.
    fn stack(&self, pid: i32, regs: &Regs) -> Vec<Frame> {
        let mut memory = Memory::at(pid, regs.rsp);
        let (mut pc, mut sp, mut rbp) = (regs.rip, regs.rsp, regs.rbp);
        let mut out = Vec::new();
        for depth in 0..MAX_DEPTH {
            let own = self.function(pc);
            if depth == 0 || own.is_some() {
                let (from, size) = self.loaded;
                let other = if (from..from + size).contains(&pc) { Frame::Runtime } else { Frame::C };
                out.push(own.map_or(other, Frame::Function));
            }
            let good = |m: &mut Memory, at: u64| m.word(at).filter(|r| self.returns(*r)).map(|r| (r, at + 8));
            let found = match own {
                Some(i) if self.chained(i) => {
                    // Before `mov rbp, rsp`, and at the `ret`, the caller's is still there.
                    let into = pc - self.symbols[i].address;
                    let at_edge = depth == 0 && (into < 4 || self.bytes(pc, 1) == Some(&[0xC3]));
                    let at = if at_edge { sp + if into == 1 { 8 } else { 0 } } else { rbp.wrapping_add(8) };
                    let up = good(&mut memory, at);
                    if !at_edge {
                        rbp = memory.word(rbp).unwrap_or(0);
                    }
                    up
                }
                Some(i) => {
                    let frame = self.symbols[i].frame;
                    let whole = good(&mut memory, sp + frame);
                    // At its edges less than that is on the stack.
                    whole.or_else(|| if depth == 0 { (0..frame / 8).find_map(|n| good(&mut memory, sp + 8 * n)) } else { None })
                }
                None => {
                    let up = (0..MAX_SCAN).find_map(|n| good(&mut memory, sp + 8 * n).filter(|(r, _)| self.function(r - 1).is_some()));
                    // What calls C puts the `rbp` of the program below the return address, and uses the register for itself.
                    if let Some(kept) = up.map(|(_, above)| above - 16).filter(|k| out.last() == Some(&Frame::C) || rbp == *k) {
                        rbp = memory.word(kept).unwrap_or(0);
                    }
                    up
                }
            };
            let Some((back, above)) = found else { break };
            // What calls `main` or the first function of a thread belongs to no function.
            if own.is_some() && self.function(back - 1).is_none() {
                break;
            }
            // The call, which may be the last instruction of the function.
            (pc, sp) = (back - 1, above);
            if depth + 1 == MAX_DEPTH {
                out.push(Frame::Deeper);
            }
        }
        out
    }
}

/// The places where the program was, and how often.
pub type Stacks = HashMap<Vec<Frame>, Weight>;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Weight {
    pub times: u64,
    /// Of memory, when it is about that.
    pub bytes: u64,
}

pub struct Seen {
    pub stacks: Stacks,
    /// How many of the samples were in a system call.
    pub in_system: u64,
    pub wall: Duration,
    /// As `waitpid` gives it. `None` when the time was up.
    pub status: Option<i32>,
}

/// The threads of the process `pid` that run or could.
fn running(pid: i32) -> Vec<i32> {
    let tasks = std::fs::read_dir(format!("/proc/{pid}/task")).into_iter().flatten().flatten();
    let runs = |tid: &i32| {
        let stat = std::fs::read_to_string(format!("/proc/{pid}/task/{tid}/stat")).unwrap_or_default();
        // Behind the name, which can have any characters in brackets.
        stat.rsplit_once(") ").is_some_and(|(_, rest)| rest.starts_with('R'))
    };
    tasks.filter_map(|t| t.file_name().to_str()?.parse().ok()).filter(runs).collect()
}

/// A child that this thread traces.
pub struct Child {
    pub pid: i32,
}

impl Child {
    /// A request to the kernel about the thread `tid`, which has to be stopped.
    fn ask(&self, request: i64, tid: i32, address: u64, data: u64) -> std::io::Result<()> {
        // SAFETY: the thread is one of a child of this one; `data` is a number, or a place as large as the request says.
        match unsafe { ptrace(request, i64::from(tid), address, data) } {
            n if n < 0 => Err(std::io::Error::last_os_error()),
            _ => Ok(()),
        }
    }

    fn registers(&self, tid: i32) -> std::io::Result<Regs> {
        let mut regs = Regs::default();
        self.ask(GETREGS, tid, 0, &mut regs as *mut Regs as u64).map(|_| regs)
    }

    /// The next thread that stopped or ended, and its status.
    fn wait(&self) -> std::io::Result<(i32, i32)> {
        loop {
            let mut status = 0;
            // SAFETY: the kernel writes one number to `status`.
            let tid = unsafe { waitpid(-1, &mut status, WALL) };
            if tid >= 0 {
                return Ok((tid, status));
            }
            let e = std::io::Error::last_os_error();
            if e.kind() != std::io::ErrorKind::Interrupted {
                return Err(e);
            }
        }
    }

    /// Writes to the memory of the program, also where it could not itself. `tid` is one of its threads that is stopped; the first one need not be.
    pub fn write(&self, tid: i32, at: u64, bytes: &[u8]) -> std::io::Result<()> {
        for (i, part) in bytes.chunks(8).enumerate() {
            let at = at + 8 * i as u64;
            let mut word = [0; 8];
            if part.len() < 8 && read(self.pid, at, &mut word) < 8 {
                return Err(std::io::Error::other("the program has no memory where it should"));
            }
            word[..part.len()].copy_from_slice(part);
            self.ask(POKETEXT, tid, at, u64::from_le_bytes(word))?;
        }
        Ok(())
    }

    /// Lets the program, which is at its entry point, make a system call.
    pub fn call(&self, number: u64, args: [u64; 6]) -> std::io::Result<u64> {
        let before = self.registers(self.pid)?;
        let mut old = [0; 8];
        read(self.pid, before.rip, &mut old);
        self.write(self.pid, before.rip, &[0x0F, 0x05, 0xCC])?; // syscall; int3
        let [rdi, rsi, rdx, r10, r8, r9] = args;
        let regs = Regs { rax: number, orig_rax: u64::MAX, rdi, rsi, rdx, r10, r8, r9, ..before };
        self.ask(SETREGS, self.pid, 0, &regs as *const Regs as u64)?;
        self.ask(CONT, self.pid, 0, 0)?;
        let (_, status) = self.wait()?;
        if status != SIGTRAP << 8 | 0x7F {
            return Err(std::io::Error::other("the program did not get as far as its first instruction"));
        }
        let result = self.registers(self.pid)?.rax;
        self.write(self.pid, before.rip, &old)?;
        self.ask(SETREGS, self.pid, 0, &before as *const Regs as u64)?;
        match result as i64 {
            n if (-4095..0).contains(&n) => Err(std::io::Error::from_raw_os_error(-n as i32)),
            _ => Ok(result),
        }
    }

    fn kill(&self) {
        // SAFETY: a signal to a child that nobody has waited for yet, or to nobody.
        unsafe { syscall(62, i64::from(self.pid), i64::from(SIGKILL)) }; // kill
    }
}

/// Runs `command`, whose executable is `code`, to its end or for `most`, deletes the file, and looks where it is: every time it allocates, or else regularly.
pub fn run(command: &mut Command, code: &Code, heap: bool, most: Option<Duration>) -> std::io::Result<Seen> {
    use std::os::unix::process::CommandExt;
    // SAFETY: no handler of ours runs, and the closure only makes system calls between `fork` and `exec`.
    unsafe {
        // Ctrl-C ends the program, and then there is something to say about it.
        let before = signal(SIGINT, 1);
        command.pre_exec(move || {
            signal(SIGINT, before);
            match ptrace(TRACEME, 0, 0, 0) {
                n if n < 0 => Err(std::io::Error::last_os_error()),
                _ => Ok(()),
            }
        });
    }
    let child = Child { pid: command.spawn()?.id() as i32 };
    if child.wait()?.1 & 0xFF != 0x7F {
        return Err(std::io::Error::other("the program ended before it began"));
    }
    // It runs without its name, and then nothing is left when this process is killed.
    let _ = std::fs::remove_file(command.get_program());
    let start = Instant::now();
    let seen = prepared(&child, code, heap).and_then(|log| follow(&child, code, log, most));
    if seen.is_err() {
        child.kill();
    }
    seen.map(|s| Seen { wall: start.elapsed(), ..s })
}

fn prepared(child: &Child, code: &Code, heap: bool) -> std::io::Result<Option<Log>> {
    child.ask(SETOPTIONS, child.pid, 0, OPTIONS)?;
    let log = if heap { Some(Log::new(child, code)?) } else { None };
    child.ask(CONT, child.pid, 0, 0)?;
    Ok(log)
}

fn follow(child: &Child, code: &Code, mut log: Option<Log>, most: Option<Duration>) -> std::io::Result<Seen> {
    let pid = child.pid;
    let start = Instant::now();
    let (ended, up) = (AtomicBool::new(false), AtomicBool::new(false));
    let samples = log.is_none();
    // Stops the threads for this one.
    let disturb = || loop {
        std::thread::sleep(PERIOD);
        if ended.load(Ordering::Relaxed) {
            return;
        }
        let over = most.is_some_and(|m| start.elapsed() > m);
        if over {
            up.store(true, Ordering::Relaxed);
        }
        let threads = if over {
            vec![pid]
        } else if samples {
            running(pid)
        } else {
            Vec::new()
        };
        for tid in threads {
            // SAFETY: a signal to a thread of a child that nobody has waited for yet, or to nobody.
            unsafe { syscall(234, i64::from(pid), i64::from(tid), i64::from(SIGSTOP)) };
            // tgkill
        }
    };
    let mut seen = Seen { stacks: HashMap::new(), in_system: 0, wall: Duration::ZERO, status: None };
    std::thread::scope(|scope| {
        scope.spawn(disturb);
        let done = events(child, code, &mut log, &up, &mut seen);
        ended.store(true, Ordering::Relaxed);
        done
    })?;
    if let Some(log) = log {
        seen.stacks = log.stacks;
    }
    Ok(seen)
}

/// Handles what the threads stop for, until the program ends or `up` says that its time is.
fn events(child: &Child, code: &Code, log: &mut Option<Log>, up: &AtomicBool, seen: &mut Seen) -> std::io::Result<()> {
    let mut known: HashSet<i32> = HashSet::from([child.pid]);
    loop {
        let (tid, status) = child.wait()?;
        if status & 0xFF != 0x7F {
            known.remove(&tid);
            if tid == child.pid {
                seen.status = (!up.load(Ordering::Relaxed)).then_some(status);
                return Ok(());
            }
            continue;
        }
        if up.load(Ordering::Relaxed) {
            if let Some(log) = log {
                log.take(tid, code);
            }
            child.kill();
            // One that is killed stops once more, to say that it ends.
            let _ = child.ask(CONT, tid, 0, 0);
            continue;
        }
        let (signal, event) = (status >> 8 & 0xFF, status >> 16);
        // A new thread begins with a stop of its own, and its creator with an event.
        let new = known.insert(tid);
        let mut pass = 0;
        match (log.as_mut(), signal) {
            (Some(log), _) if event == EVENT_EXIT => log.take(tid, code),
            _ if event != 0 || new => {}
            (Some(log), SIGTRAP) if child.registers(tid).is_ok_and(|r| log.stopped_at(r.rip)) => {
                log.take(tid, code);
                log.empty(child, tid)?;
            }
            (None, SIGSTOP) => {
                if let Ok(regs) = child.registers(tid) {
                    seen.stacks.entry(code.stack(child.pid, &regs)).or_default().times += 1;
                    seen.in_system += u64::from(regs.orig_rax as i64 >= 0);
                }
            }
            _ => pass = signal,
        }
        // It fails when the thread was killed meanwhile, of which the next round hears.
        let _ = child.ask(CONT, tid, 0, pass as u64);
    }
}
