//! [`host`](super) on Windows, where a process cannot put a program in its own place: the program runs as a child,
//! in a job that ends with this process.

use std::ffi::{c_void, OsString};
use std::io::{PipeReader, PipeWriter, Write};
use std::os::windows::io::{AsRawHandle, FromRawHandle, OwnedHandle};
use std::path::Path;
use std::process::{Child, Command, ExitStatus, Stdio};

type Handle = *mut c_void;

const JOB_OBJECT_EXTENDED_LIMIT_INFORMATION: u32 = 9;
const JOB_OBJECT_LIMIT_PROCESS_MEMORY: u32 = 0x100;
const JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE: u32 = 0x2000;
const DUPLICATE_SAME_ACCESS: u32 = 2;

/// `JOBOBJECT_EXTENDED_LIMIT_INFORMATION`.
#[repr(C)]
#[derive(Default)]
struct Limits {
    times: [i64; 2],
    flags: u32,
    working_set: [usize; 2],
    active: u32,
    affinity: usize,
    priority: [u32; 2],
    io: [u64; 6],
    memory: [usize; 4],
}

#[link(name = "kernel32")]
extern "system" {
    fn CreateJobObjectW(security: *const c_void, name: *const u16) -> Handle;
    fn SetInformationJobObject(job: Handle, class: u32, limits: *const Limits, size: u32) -> i32;
    fn AssignProcessToJobObject(job: Handle, process: Handle) -> i32;
    fn TerminateJobObject(job: Handle, status: u32) -> i32;
    fn SetConsoleCtrlHandler(handler: Option<extern "system" fn(u32) -> i32>, add: i32) -> i32;
    fn GetCurrentProcess() -> Handle;
    fn OpenProcess(access: u32, inherit: i32, pid: u32) -> Handle;
    fn WaitForSingleObject(handle: Handle, milliseconds: u32) -> u32;
    fn DuplicateHandle(from: Handle, handle: Handle, to: Handle, made: *mut Handle, access: u32, inherit: i32, options: u32) -> i32;
}

/// Processes that end when this one does, however it ends: the system closes the job then.
struct Job(OwnedHandle);

impl Job {
    fn new() -> Option<Job> {
        Job::with(Limits::default())
    }

    /// With these limits, too.
    fn with(limits: Limits) -> Option<Job> {
        // SAFETY: the calls read `limits`, which has the layout and the size that they are told, and nothing else; a
        // handle that is not null is this function's own.
        unsafe {
            let job = CreateJobObjectW(std::ptr::null(), std::ptr::null());
            if job.is_null() {
                return None;
            }
            let job = OwnedHandle::from_raw_handle(job);
            let limits = Limits { flags: limits.flags | JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE, ..limits };
            let size = size_of::<Limits>() as u32;
            let set = SetInformationJobObject(job.as_raw_handle(), JOB_OBJECT_EXTENDED_LIMIT_INFORMATION, &limits, size);
            (set != 0).then_some(Job(job))
        }
    }

    fn add(&self, child: &Child) {
        // SAFETY: both handles are open. When it fails, the child has ended, or it outlives this process.
        unsafe { AssignProcessToJobObject(self.0.as_raw_handle(), child.as_raw_handle()) };
    }
}

/// Runs the executable at `exe` and ends this process with its status. The file is removed afterwards. The terminal
/// and the standard streams are the program's; Ctrl-C reaches it, and this process waits for what it does. Returns only when
/// the program cannot be started.
pub fn become_program(exe: &Path, args: &[OsString]) -> std::io::Error {
    // SAFETY: `on_break` is a handler of the kind that the call wants, and stays. Children do not inherit handlers.
    unsafe { SetConsoleCtrlHandler(Some(on_break), 1) };
    let job = Job::new();
    let status = Command::new(exe).args(args).spawn().and_then(|mut child| {
        if let Some(job) = &job {
            job.add(&child);
        }
        child.wait()
    });
    // The system may still hold the file for a moment after the program has ended.
    for _ in 0..50 {
        match std::fs::remove_file(exe) {
            Err(e) if e.kind() == std::io::ErrorKind::PermissionDenied => std::thread::sleep(std::time::Duration::from_millis(10)),
            _ => break,
        }
    }
    match status {
        Ok(s) => std::process::exit(s.code().unwrap_or(1)),
        Err(e) => e,
    }
}

/// Handles Ctrl-C and Ctrl-Break by doing nothing; when the console closes, the default follows.
extern "system" fn on_break(event: u32) -> i32 {
    i32::from(event <= 1)
}

/// The limit is built into the program (`Options::most_memory`).
pub const LIMITS_MEMORY: bool = false;

/// Nothing to do before a test starts: its time is measured by `vow test`, and [`Watch`] ends it.
pub fn limit(_command: &mut Command, _memory: u64, _seconds: u64) {}

/// A process and what it starts: they end together, at the latest with this value, and each has at most so many bytes of memory. The
/// system has no limit for a file.
pub struct Group(Option<Job>);

impl Group {
    pub fn new(_command: &mut Command, memory: u64, _seconds: u64, _file: u64) -> Group {
        let memory = usize::try_from(memory).unwrap_or(usize::MAX);
        Group(Job::with(Limits { flags: JOB_OBJECT_LIMIT_PROCESS_MEMORY, memory: [memory, 0, 0, 0], ..Limits::default() }))
    }

    /// `child` is the process. What it started before this is not in the group: it has just begun.
    pub fn started(&self, child: &Child) {
        if let Some(job) = &self.0 {
            job.add(child);
        }
    }

    /// Ends all of them at once.
    pub fn ask_to_end(&self, _child: &Child) {
        if let Some(job) = &self.0 {
            // SAFETY: the handle is open.
            unsafe { TerminateJobObject(job.0.as_raw_handle(), 1) };
        }
    }
}

/// The stack of a program is a part of its file here, and nothing else is inherited.
pub fn inherited_limits() -> [u64; 4] {
    [0; 4]
}

/// How a program ended, as a status or as the signal that would have ended it elsewhere.
pub fn ended(status: ExitStatus) -> (Option<i32>, Option<i32>) {
    let Some(code) = status.code() else { return (None, None) };
    match code as u32 {
        0xC000_0005 | 0xC000_00FD => (None, Some(11)),
        0xC000_001D => (None, Some(4)),
        0xC000_013A => (None, Some(2)),
        _ => (Some(code), None),
    }
}

/// The variable that tells a test with parameters that the first 16 bytes of its standard input are two handles: the
/// one it reads requests from (file 3) and the one it writes replies to (file 4). `sys_dup` in
/// `crates/backend/src/x86win/system.rt` reads them. Handles that are inherited would also go to every other test that
/// starts at the same moment, and then the end of this one would not be seen.
const FILES: &str = "VOW_TEST_FILES";

/// The ends of two pipes on the way to a test.
pub struct Given {
    requests: PipeReader,
    replies: PipeWriter,
}

/// Prepares `command` for these ends of two pipes as its files 3 and 4.
pub fn give(command: &mut Command, requests: PipeReader, replies: PipeWriter) -> Given {
    command.env(FILES, "1").stdin(Stdio::piped());
    Given { requests, replies }
}

impl Given {
    /// Gives them to the process that `command` has started.
    pub fn arrive(self, child: &mut Child) -> std::io::Result<()> {
        let mut said = [0; 16];
        for (place, own) in said.chunks_mut(8).zip([self.requests.as_raw_handle(), self.replies.as_raw_handle()]) {
            let mut theirs: Handle = std::ptr::null_mut();
            // SAFETY: the handles are open, and the call writes one handle to the place it is given.
            let made =
                unsafe { DuplicateHandle(GetCurrentProcess(), own, child.as_raw_handle(), &mut theirs, 0, 0, DUPLICATE_SAME_ACCESS) };
            if made == 0 {
                return Err(std::io::Error::last_os_error());
            }
            place.copy_from_slice(&(theirs as u64).to_le_bytes());
        }
        child.stdin.take().map_or(Ok(()), |mut stdin| stdin.write_all(&said))
    }
}

/// The variable that says which of several tests in an executable is meant. The program finds it as the size of a file 5
/// (`sys_lseek` in `system.rt`), and removes it then.
const NUMBER: &str = "VOW_TEST_NUMBER";

/// The number of a test in its executable.
pub type Which = usize;

/// An executable that `vow test` or `vow bench` made, and what it has to be told so that it does its part.
#[derive(Clone, Debug)]
pub struct Program {
    pub exe: std::path::PathBuf,
    pub which: Option<Which>,
}

impl Program {
    /// What asks for number `n`.
    pub fn number(_dir: &Path, n: usize) -> std::io::Result<Which> {
        Ok(n)
    }

    /// Starts it.
    pub fn command(&self) -> Command {
        let mut command = Command::new(&self.exe);
        match self.which {
            Some(n) => command.env(NUMBER, n.to_string()),
            None => command.env_remove(NUMBER),
        };
        command
    }
}

/// Whether there is no process `pid` any more. When that is not known, there may be one.
pub fn has_ended(pid: u32) -> bool {
    const SYNCHRONIZE: u32 = 0x10_0000;
    const ERROR_INVALID_PARAMETER: i32 = 87;
    // SAFETY: the calls take numbers and a handle that the first one made, which is closed once.
    unsafe {
        let process = OpenProcess(SYNCHRONIZE, 0, pid);
        if process.is_null() {
            return std::io::Error::last_os_error().raw_os_error() == Some(ERROR_INVALID_PARAMETER);
        }
        let process = OwnedHandle::from_raw_handle(process);
        // Somebody may still have a handle of a process that has ended.
        WaitForSingleObject(process.as_raw_handle(), 0) == 0
    }
}

/// Nothing to do before a process starts: [`Watch`] ends it with this one.
pub fn ends_with_us(_command: &mut Command) {}

/// Nothing has to be held: see [`give`].
pub struct Numbers;

impl Numbers {
    pub fn hold() -> std::io::Result<Numbers> {
        Ok(Numbers)
    }
}

/// Keeps the tests that run in a job, which ends with this process.
pub struct Watch(Option<Job>);

impl Watch {
    pub fn new() -> Watch {
        Watch(Job::new())
    }

    /// This test runs now.
    pub fn started(&self, child: &Child) {
        if let Some(job) = &self.0 {
            job.add(child);
        }
    }

    /// It does not run any more.
    pub fn ended(&self, _child: &Child) {}
}

impl Default for Watch {
    fn default() -> Watch {
        Watch::new()
    }
}

/// See [`host`](super): only Linux can.
pub struct OneProcessor {}

impl OneProcessor {
    pub fn here() -> OneProcessor {
        OneProcessor {}
    }

    pub fn again(&mut self) {}
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::{BufRead, BufReader, Read};
    use std::time::{Duration, Instant};

    const MEMORY: u64 = 1 << 30;
    /// Longer than any of these tests.
    const LONG: &str = "ping -n 600 127.0.0.1";

    /// Starts `script` in a group, and waits until what it starts has said something.
    fn started(script: &str) -> (Group, Child, impl BufRead) {
        let mut c = Command::new("cmd");
        c.args(["/d", "/c", script]).stdin(Stdio::null()).stdout(Stdio::piped());
        let group = Group::new(&mut c, MEMORY, 0, 0);
        let mut child = c.spawn().expect("cmd runs");
        group.started(&child);
        let mut out = BufReader::new(child.stdout.take().expect("a pipe"));
        let mut said = String::new();
        while !said.contains("127.0.0.1") {
            assert!(out.read_line(&mut said).expect("text") > 0, "it ended: {said}");
        }
        (group, child, out)
    }

    /// The end of the pipe comes when nobody can write to it any more.
    fn ends(mut out: impl Read) {
        let start = Instant::now();
        out.read_to_end(&mut Vec::new()).expect("read");
        assert!(start.elapsed() < Duration::from_secs(300), "something of it still ran");
    }

    #[test]
    fn a_group_ends_with_what_it_started() {
        let (group, mut child, out) = started(LONG);
        group.ask_to_end(&child);
        assert!(!child.wait().expect("wait").success());
        ends(out);
        // The first process is gone, and what it left behind ends with the group.
        let (group, mut child, out) = started(&format!("start /b {LONG}"));
        child.wait().expect("wait");
        drop(group);
        ends(out);
    }

    /// The process of the next test, when that has started it.
    #[test]
    fn takes_memory() {
        if std::env::var_os("VOW_TEST_TAKES").is_some() {
            // By now it is in the group.
            std::thread::sleep(Duration::from_secs(2));
            let much = std::hint::black_box(vec![1u8; 600 << 20]);
            println!("took {}", much.len());
        }
    }

    #[test]
    fn a_group_has_limited_memory() {
        let took = |memory: u64| {
            let mut c = Command::new(std::env::current_exe().expect("a name"));
            c.args(["--exact", "host::tests::takes_memory", "--nocapture"]).env("VOW_TEST_TAKES", "1");
            c.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::null());
            let group = Group::new(&mut c, memory, 0, 0);
            let child = c.spawn().expect("it starts");
            group.started(&child);
            let out = child.wait_with_output().expect("wait");
            String::from_utf8_lossy(&out.stdout).contains("took 629145600")
        };
        assert!(took(MEMORY) && !took(300 << 20));
    }
}
