//! What `vow run` and `vow test` ask of the system they run on: to put a program in the place of
//! this process, and to keep a test within its limits. Linux and macOS differ in both.

use std::ffi::OsString;
use std::path::Path;
use std::process::{Child, Command};

/// Replaces this process with the executable at `exe`, which was made with `Options::deletes_itself`,
/// so that every signal, its exit status and the terminal are the program's own, and its file is
/// not left behind however the program ends. A child process would outlive a `vow run` that is
/// killed. Returns only when the program cannot be started, and then the file is gone too.
#[cfg(target_os = "linux")]
pub fn become_program(exe: &Path, args: &[OsString]) -> std::io::Error {
    use std::os::fd::AsRawFd;
    let opened = std::fs::File::open(exe);
    let _ = std::fs::remove_file(exe);
    let f = match opened {
        Ok(f) => f,
        Err(e) => return e,
    };
    let path = format!("/proc/self/fd/{}", f.as_raw_fd());
    let mut tries = 0;
    loop {
        let e = exec(Path::new(&path), args);
        // ETXTBSY: a child of another thread may still have it open for writing.
        if e.raw_os_error() != Some(26) || tries == 50 {
            return e;
        }
        tries += 1;
        std::thread::sleep(std::time::Duration::from_millis(10));
    }
}

/// The same where only a file with a name can be started. The program deletes it itself, by the
/// absolute path that it is started with: after `exec` the system still looks at the file and
/// kills the program if it is gone, so nobody else knows when it is time.
#[cfg(not(target_os = "linux"))]
pub fn become_program(exe: &Path, args: &[OsString]) -> std::io::Error {
    let e = match std::path::absolute(exe) {
        Ok(path) => exec(&path, args),
        Err(e) => e,
    };
    let _ = std::fs::remove_file(exe);
    e
}

fn exec(path: &Path, args: &[OsString]) -> std::io::Error {
    use std::os::unix::process::CommandExt;
    Command::new(path).arg0("vow-program").args(args).exec()
}

/// Whether `setrlimit` can limit the memory of a program. macOS has the call but does not count what a
/// program reserves, so there the limit is built into the program (`Options::most_memory`).
pub const LIMITS_MEMORY: bool = cfg!(target_os = "linux");

/// The limits of a test process: bytes of memory, where [`LIMITS_MEMORY`] says so, and seconds of
/// processor time. `std` links the C library, which has the calls.
pub fn limit(command: &mut Command, memory: u64, seconds: u64) {
    use std::os::unix::process::CommandExt;
    #[repr(C)]
    struct RLimit {
        current: u64,
        maximum: u64,
    }
    extern "C" {
        fn setrlimit(resource: i32, limit: *const RLimit) -> i32;
        #[cfg(target_os = "linux")]
        fn prctl(option: i32, a: u64, b: u64, c: u64, d: u64) -> i32;
    }
    // The first two have the same numbers on macOS.
    const RLIMIT_CPU: i32 = 0;
    const RLIMIT_CORE: i32 = 4;
    const RLIMIT_AS: i32 = 9;
    let limits = [
        (RLIMIT_CORE, 0),
        // A backstop, should this process be unable to kill the test.
        (RLIMIT_CPU, seconds.saturating_add(5)),
    ];
    // SAFETY: the closure runs between `fork` and `exec` and only makes system calls, on
    // values it owns.
    unsafe {
        command.pre_exec(move || {
            // The test dies with `vow test`, however that ends (on macOS, `Watch` sees to it).
            #[cfg(target_os = "linux")]
            prctl(1, 9, 0, 0, 0); // PR_SET_PDEATHSIG, SIGKILL
                                  // A limit the user already set lower stays: raising it fails, harmlessly.
            for (resource, value) in limits {
                setrlimit(resource, &RLimit { current: value, maximum: value });
            }
            if LIMITS_MEMORY {
                setrlimit(RLIMIT_AS, &RLimit { current: memory, maximum: memory });
            }
            Ok(())
        });
    }
}

/// A process and what it starts, each with these limits: bytes of memory, where [`LIMITS_MEMORY`] says so, seconds of processor time, and
/// bytes in one file.
pub struct Group;

impl Group {
    pub fn new(command: &mut Command, memory: u64, seconds: u64, file: u64) -> Group {
        use std::os::unix::process::CommandExt;
        #[repr(C)]
        struct RLimit {
            current: u64,
            maximum: u64,
        }
        extern "C" {
            fn setrlimit(resource: i32, limit: *const RLimit) -> i32;
        }
        const RLIMIT_FSIZE: i32 = 1;
        limit(command, memory, seconds);
        // SAFETY: the closure runs between `fork` and `exec` and only makes a system call, on a value it owns.
        unsafe {
            command.pre_exec(move || {
                // A limit that is lower already stays: raising it fails, harmlessly.
                setrlimit(RLIMIT_FSIZE, &RLimit { current: file, maximum: file });
                Ok(())
            });
        }
        Group
    }

    /// `child` is the process.
    pub fn started(&self, _child: &Child) {}

    /// Asks it to end, and it can end what it started then, too. An `ssh` ends when it can write to nobody, or when the server hangs up.
    pub fn ask_to_end(&self, child: &Child) {
        extern "C" {
            fn kill(pid: i32, signal: i32) -> i32;
        }
        if let Ok(pid) = i32::try_from(child.id()) {
            // SAFETY: the process was not waited for yet, so the number is still its own. 15 is SIGTERM.
            unsafe { kill(pid, 15) };
        }
    }
}

/// Lets a process die with this one, however that ends (on macOS, [`Watch`] sees to it).
pub fn ends_with_us(command: &mut Command) {
    limit(command, u64::MAX, u64::MAX);
}

/// What the system lets a new program use of the processor, its data, its stack and its addresses. The size of the
/// stack decides how deep it can recurse.
pub fn inherited_limits() -> [u64; 4] {
    #[repr(C)]
    struct RLimit {
        current: u64,
        maximum: u64,
    }
    extern "C" {
        fn getrlimit(resource: i32, limit: *mut RLimit) -> i32;
    }
    const RLIMIT_CPU: i32 = 0;
    const RLIMIT_DATA: i32 = 2;
    const RLIMIT_STACK: i32 = 3;
    const RLIMIT_AS: i32 = if cfg!(target_os = "macos") {
        5
    } else if cfg!(target_os = "freebsd") {
        10
    } else {
        9
    };
    [RLIMIT_CPU, RLIMIT_DATA, RLIMIT_STACK, RLIMIT_AS].map(|resource| {
        let mut limit = RLimit { current: 0, maximum: 0 };
        // SAFETY: the call writes one value of this layout to the place it is given.
        unsafe { getrlimit(resource, &mut limit) };
        limit.current
    })
}

/// The numbers of the files from which a test with parameters reads requests and to which it writes
/// replies (`gen.requests_once` and `gen.replies_once` in `crates/lower/src/sys.rs`).
pub const REQUESTS: i32 = 3;
pub const REPLIES: i32 = 4;

/// Holds the numbers 3 to 5 in this process, so that no file has them that a child process still needs
/// when it gets its own ([`give`], [`Program`]).
pub struct Numbers(#[allow(dead_code)] Vec<std::fs::File>);

impl Numbers {
    pub fn hold() -> std::io::Result<Numbers> {
        use std::os::fd::AsRawFd;
        let mut held = Vec::new();
        loop {
            let f = std::fs::File::open("/dev/null")?;
            let last = f.as_raw_fd() >= vow_lower::WHICH as i32;
            held.push(f);
            if last {
                return Ok(Numbers(held));
            }
        }
    }
}

/// Says which of several tests in an executable is meant: a file that is as long as the number of the test
/// (`vow_lower::WHICH`).
pub type Which = std::sync::Arc<std::fs::File>;

/// An executable that `vow test` or `vow bench` made, and what it has to be told so that it does its part.
#[derive(Clone, Debug)]
pub struct Program {
    pub exe: std::path::PathBuf,
    pub which: Option<Which>,
}

impl Program {
    /// What asks for number `n`; its file is made in `dir`.
    pub fn number(dir: &Path, n: usize) -> std::io::Result<Which> {
        let path = dir.join(format!("n{n}"));
        std::fs::File::create(&path)?.set_len(n as u64)?;
        std::fs::File::open(&path).map(Which::new)
    }

    /// Starts it. The caller sees to it that no other file of this process has the number.
    pub fn command(&self) -> Command {
        use std::os::fd::AsRawFd;
        use std::os::unix::process::CommandExt;
        extern "C" {
            fn dup2(from: i32, to: i32) -> i32;
        }
        let mut command = Command::new(&self.exe);
        if let Some(file) = self.which.clone() {
            // SAFETY: as in [`give`].
            unsafe {
                command.pre_exec(move || match dup2(file.as_raw_fd(), vow_lower::WHICH as i32) {
                    n if n < 0 => Err(std::io::Error::last_os_error()),
                    _ => Ok(()),
                });
            }
        }
        command
    }
}

/// Gives a child process these ends of two pipes as its files [`REQUESTS`] and [`REPLIES`]. The
/// caller sees to it that no other file of this process has these numbers.
pub fn give(command: &mut Command, requests: std::io::PipeReader, replies: std::io::PipeWriter) -> Given {
    use std::os::fd::AsRawFd;
    use std::os::unix::process::CommandExt;
    extern "C" {
        fn dup2(from: i32, to: i32) -> i32;
    }
    // SAFETY: the closure runs between `fork` and `exec` and only makes system calls; it owns the
    // files whose numbers it uses.
    unsafe {
        command.pre_exec(move || {
            // The copies stay open in the program, unlike all other files.
            for (from, to) in [(requests.as_raw_fd(), REQUESTS), (replies.as_raw_fd(), REPLIES)] {
                if dup2(from, to) < 0 {
                    return Err(std::io::Error::last_os_error());
                }
            }
            Ok(())
        });
    }
    Given
}

/// What [`give`] has promised to a process; here it takes the files along when it starts.
pub struct Given;

impl Given {
    pub fn arrive(self, _child: &mut Child) -> std::io::Result<()> {
        Ok(())
    }
}

/// How a program ended: with a status or by a signal.
pub fn ended(status: std::process::ExitStatus) -> (Option<i32>, Option<i32>) {
    (status.code(), std::os::unix::process::ExitStatusExt::signal(&status))
}

/// Whether there is no process `pid` any more. When that is not known, there may be one.
pub fn has_ended(pid: u32) -> bool {
    if Path::new("/proc/self").exists() {
        return !Path::new("/proc").join(pid.to_string()).exists();
    }
    let asked = Command::new("kill").args(["-0", &pid.to_string()]).stdin(std::process::Stdio::null()).output();
    asked.is_ok_and(|o| !o.status.success())
}

/// Kills the tests that still run when this process ends, however it ends. Linux does that itself
/// ([`limit`]). On macOS a shell waits at the end of a pipe that only this process holds, which the
/// system closes with it, and knows which tests there are.
pub struct Watch {
    #[cfg(not(target_os = "linux"))]
    shell: std::sync::Mutex<Option<Child>>,
}

#[cfg(target_os = "linux")]
impl Watch {
    pub fn new() -> Watch {
        Watch {}
    }

    /// This test runs now.
    pub fn started(&self, _child: &Child) {}

    /// It does not run any more.
    pub fn ended(&self, _child: &Child) {}
}

#[cfg(not(target_os = "linux"))]
impl Watch {
    pub fn new() -> Watch {
        use std::process::Stdio;
        // What ends this process from the terminal must not end the shell first.
        const SCRIPT: &str = r#"trap '' HUP INT QUIT TERM
live=' '
while read -r what pid; do
    case $what in
        +) live="$live$pid " ;;
        -) live="${live%% $pid *} ${live#* $pid }" ;;
    esac
done
for pid in $live; do kill -9 "$pid"; done"#;
        let mut shell = Command::new("/bin/sh");
        shell.args(["-c", SCRIPT]).stdin(Stdio::piped()).stdout(Stdio::null()).stderr(Stdio::null());
        Watch { shell: std::sync::Mutex::new(shell.spawn().ok()) }
    }

    /// This test runs now.
    pub fn started(&self, child: &Child) {
        self.say('+', child.id());
    }

    /// It does not run any more.
    pub fn ended(&self, child: &Child) {
        self.say('-', child.id());
    }

    fn say(&self, what: char, pid: u32) {
        use std::io::Write;
        if let Ok(mut shell) = self.shell.lock() {
            if let Some(pipe) = shell.as_mut().and_then(|s| s.stdin.as_mut()) {
                let _ = pipe.write_all(format!("{what} {pid}\n").as_bytes());
            }
        }
    }
}

#[cfg(not(target_os = "linux"))]
impl Drop for Watch {
    fn drop(&mut self) {
        if let Ok(shell) = self.shell.get_mut() {
            if let Some(mut s) = shell.take() {
                drop(s.stdin.take());
                let _ = s.wait();
            }
        }
    }
}

impl Default for Watch {
    fn default() -> Watch {
        Watch::new()
    }
}

/// Keeps this thread, and those that it starts, on one processor at a time, until it is dropped: when only one of them
/// does something at a time, waking another processor for each is most of the work. Only Linux can.
pub struct OneProcessor {
    #[cfg(target_os = "linux")]
    all: Option<Processors>,
    #[cfg(target_os = "linux")]
    since: std::time::Instant,
}

/// A bit for each processor, as the system has them.
#[cfg(target_os = "linux")]
type Processors = [u64; 128];

#[cfg(target_os = "linux")]
extern "C" {
    fn sched_getaffinity(thread: i32, size: usize, processors: *mut u64) -> i32;
    fn sched_setaffinity(thread: i32, size: usize, processors: *const u64) -> i32;
    fn sched_getcpu() -> i32;
}

#[cfg(target_os = "linux")]
impl OneProcessor {
    pub fn here() -> OneProcessor {
        let mut all: Processors = [0; 128];
        // SAFETY: the call writes at most as many bytes as it is told, and `all` has them.
        let got = unsafe { sched_getaffinity(0, size_of::<Processors>(), all.as_mut_ptr()) };
        let one = OneProcessor { all: (got >= 0).then_some(all), since: std::time::Instant::now() };
        one.choose();
        one
    }

    /// Now and then chooses again: the processor may have got something else to do.
    pub fn again(&mut self) {
        if self.since.elapsed() > std::time::Duration::from_millis(50) {
            self.free();
            self.choose();
            self.since = std::time::Instant::now();
        }
    }

    fn choose(&self) {
        if self.all.is_none() {
            return;
        }
        // The system chooses a processor when a thread wakes up.
        std::thread::sleep(std::time::Duration::from_micros(1));
        // SAFETY: a call without arguments that has no effect.
        let here = unsafe { sched_getcpu() };
        let mut only: Processors = [0; 128];
        if let Some(word) = usize::try_from(here).ok().and_then(|h| only.get_mut(h / 64)) {
            *word = 1 << (here % 64);
            Self::set(&only);
        }
    }

    fn free(&self) {
        if let Some(all) = &self.all {
            Self::set(all);
        }
    }

    fn set(processors: &Processors) {
        // SAFETY: the call reads as many bytes as it is told, and `processors` has them. That it fails does no harm.
        unsafe { sched_setaffinity(0, size_of::<Processors>(), processors.as_ptr()) };
    }
}

#[cfg(target_os = "linux")]
impl Drop for OneProcessor {
    fn drop(&mut self) {
        self.free();
    }
}

#[cfg(not(target_os = "linux"))]
impl OneProcessor {
    pub fn here() -> OneProcessor {
        OneProcessor {}
    }

    pub fn again(&mut self) {}
}
