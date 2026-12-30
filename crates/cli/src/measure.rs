//! What `vow bench` asks of the system: the instructions that a process executed, where the processor counts them for us, and the
//! time and memory of a program that has ended.

use std::process::{Child, Command, ExitStatus};
use std::time::{Duration, Instant};

/// The instructions so far, and for how many nanoseconds they were to be counted and were.
#[derive(Clone, Copy, Debug)]
pub struct Count([u64; 3]);

impl Count {
    /// The instructions since `before`. `None` if the processor counted something else in between, for which it has only a few places.
    pub fn since(self, before: Count) -> Option<u64> {
        let [n, wanted, counted] = [0, 1, 2].map(|i| self.0[i].saturating_sub(before.0[i]));
        (wanted == counted).then_some(n)
    }
}

/// Counts the instructions of a process outside of the kernel, with its threads.
pub struct Counter(#[cfg(target_os = "linux")] std::fs::File);

#[cfg(target_os = "linux")]
impl Counter {
    /// Of the process `pid` from now on, or, without one, of the programs that this thread starts from now on.
    /// `None` where the system does not say, as in most virtual machines and containers.
    pub fn new(pid: Option<u32>) -> Option<Counter> {
        use std::os::fd::FromRawFd;
        #[cfg(target_arch = "x86_64")]
        const PERF_EVENT_OPEN: i64 = 298;
        #[cfg(target_arch = "aarch64")]
        const PERF_EVENT_OPEN: i64 = 241;
        extern "C" {
            fn syscall(number: i64, ...) -> i64;
        }
        const INHERIT: u64 = 1 << 1;
        const DISABLED: u64 = 1 << 0;
        const NOT_KERNEL: u64 = 1 << 5 | 1 << 6;
        const ENABLE_ON_EXEC: u64 = 1 << 12;
        const CLOSE_ON_EXEC: u64 = 1 << 3;
        let start = if pid.is_some() { 0 } else { DISABLED | ENABLE_ON_EXEC };
        const TIMES: u64 = 1 | 2;
        // The first 64 bytes of `struct perf_event_attr`: the type (hardware) and the size, which event (instructions), two
        // fields for sampling, what a look gives, the flags, and two that stay empty.
        let event: [u64; 8] = [64 << 32, 1, 0, 0, TIMES, INHERIT | NOT_KERNEL | start, 0, 0];
        // SAFETY: the call reads as many bytes of `event` as it says there are, and returns a new file or an error.
        unsafe {
            let fd = syscall(PERF_EVENT_OPEN, event.as_ptr(), i64::from(pid.unwrap_or(0)), -1i64, -1i64, CLOSE_ON_EXEC);
            let fd = i32::try_from(fd).ok().filter(|fd| *fd >= 0)?;
            Some(Counter(std::fs::File::from_raw_fd(fd)))
        }
    }

    pub fn read(&self) -> Option<Count> {
        use std::io::Read;
        let mut bytes = [0u8; 24];
        (&self.0).read_exact(&mut bytes).ok()?;
        let word = |i: usize| bytes[8 * i..].first_chunk().map_or(0, |b| u64::from_ne_bytes(*b));
        Some(Count([word(0), word(1), word(2)]))
    }
}

#[cfg(not(target_os = "linux"))]
impl Counter {
    pub fn new(_pid: Option<u32>) -> Option<Counter> {
        None
    }

    pub fn read(&self) -> Option<Count> {
        None
    }
}

/// What a program took from its start to its end.
#[derive(Clone, Copy, Debug)]
pub struct Took {
    pub wall: Duration,
    /// Of all processors, for the program and for the system on its behalf.
    pub user: Duration,
    pub system: Duration,
    /// The most memory it had at one time, in bytes. `None` where the system does not say: Linux counts what this process had when it
    /// started the program, so only more than that is known ([`peak`] asks in another way).
    pub memory: Option<u64>,
    pub instructions: Option<u64>,
}

/// Runs `command` to its end. The second value is how it ended, if not with the status 0.
pub fn run(command: &mut Command, counter: Option<&Counter>) -> std::io::Result<(Took, Option<String>)> {
    let before = counter.and_then(Counter::read);
    let start = Instant::now();
    let child = command.spawn()?;
    let (ended, Used { user, system, memory }) = wait(child)?;
    let wall = start.elapsed();
    let instructions = before.zip(counter.and_then(Counter::read)).and_then(|(a, b)| b.since(a)).filter(|n| *n > 0);
    let failed = (!ended.success()).then(|| match crate::host::ended(ended) {
        (Some(c), _) => format!("ended with status {c}"),
        (_, Some(s)) => format!("was killed by signal {s}"),
        _ => "ended without a status".into(),
    });
    Ok((Took { wall, user, system, memory, instructions }, failed))
}

/// The times and the memory of a process that has ended, as in [`Took`].
struct Used {
    user: Duration,
    system: Duration,
    memory: Option<u64>,
}

/// The start of `struct rusage`: the fields up to the memory are the same in 64 bits on Linux and macOS but for its unit.
#[cfg(unix)]
#[repr(C)]
#[derive(Default)]
struct Usage {
    user: [i64; 2],
    system: [i64; 2],
    memory: i64,
    others: [i64; 13],
}

#[cfg(unix)]
extern "C" {
    fn wait4(pid: i32, status: *mut i32, options: i32, usage: *mut Usage) -> i32;
}

/// Waits until the child `pid` of this process ends, or stops while this one traces it. The status is that of the system.
#[cfg(unix)]
fn wait_for(pid: u32) -> std::io::Result<(i32, Usage)> {
    let (mut status, mut usage) = (0, Usage::default());
    // SAFETY: the process is a child of this one that nobody else waits for, and the two places are of the types that the call
    // writes.
    while unsafe { wait4(pid as i32, &mut status, 0, &mut usage) } < 0 {
        let e = std::io::Error::last_os_error();
        if e.kind() != std::io::ErrorKind::Interrupted {
            return Err(e);
        }
    }
    Ok((status, usage))
}

/// Waits for the end of `child`.
#[cfg(unix)]
fn wait(child: Child) -> std::io::Result<(ExitStatus, Used)> {
    let (status, usage) = wait_for(child.id())?;
    let _ = usage.others;
    // On macOS the upper half of the second number is padding.
    let time = |[s, us]: [i64; 2]| Duration::from_secs(s.max(0) as u64) + Duration::from_micros((us as i32).max(0) as u64);
    let memory = usage.memory.max(0) as u64 * if cfg!(target_os = "macos") { 1 } else { 1024 };
    #[cfg(target_os = "linux")]
    let memory = Some(memory).filter(|m| most_of("self").is_some_and(|own| *m > own));
    #[cfg(not(target_os = "linux"))]
    let memory = Some(memory);
    let ended = std::os::unix::process::ExitStatusExt::from_raw(status);
    Ok((ended, Used { user: time(usage.user), system: time(usage.system), memory }))
}

#[cfg(target_os = "linux")]
extern "C" {
    /// A look at a child, or a change of it, while it is stopped.
    pub(crate) fn ptrace(request: i64, pid: i64, address: u64, data: u64) -> i64;
}

/// The most memory that the process `pid` had at one time since it began with its program.
#[cfg(target_os = "linux")]
fn most_of(pid: &str) -> Option<u64> {
    let status = std::fs::read_to_string(format!("/proc/{pid}/status")).ok()?;
    let kb = status.lines().find_map(|l| l.strip_prefix("VmHWM:"))?.trim().strip_suffix("kB")?;
    kb.trim().parse::<u64>().ok()?.checked_mul(1024)
}

/// Runs `command` once more for the most memory that it has at one time, without what it starts itself. It stops when it is about to
/// end, and is looked at there, so its time is not that of a run by itself. `None` where the system does not say or allow it.
#[cfg(target_os = "linux")]
pub fn peak(command: &mut Command) -> Option<u64> {
    use std::os::unix::process::CommandExt;
    const TRACE_ME: i64 = 0;
    const GO_ON: i64 = 7;
    const SET_OPTIONS: i64 = 0x4200;
    // It stops at its end, and does not outlive this process.
    const OPTIONS: u64 = 1 << 6 | 1 << 20;
    const TRAP: i32 = 5;
    const AT_ITS_END: i32 = TRAP | 6 << 8;
    // SAFETY: between the start of the process and that of its program this is one call to the system, which needs no memory.
    unsafe {
        command.pre_exec(|| if ptrace(TRACE_ME, 0, 0, 0) < 0 { Err(std::io::Error::last_os_error()) } else { Ok(()) });
    }
    let pid = command.spawn().ok()?.id();
    let (mut most, mut begun) = (None, false);
    loop {
        let (status, _) = wait_for(pid).ok()?;
        if status & 0xff != 0x7f {
            return most;
        }
        let mut signal = (status >> 8 & 0xff) as u64;
        if status >> 8 == AT_ITS_END {
            most = most_of(&pid.to_string());
            signal = 0;
        } else if !begun && status >> 8 == TRAP {
            // The first stop is that at the start of the program.
            begun = true;
            signal = 0;
            // SAFETY: the process is stopped, and this thread traces it. The call reads and writes no memory of this one.
            unsafe { ptrace(SET_OPTIONS, i64::from(pid), 0, OPTIONS) };
        }
        // SAFETY: as above.
        unsafe { ptrace(GO_ON, i64::from(pid), 0, signal) };
    }
}

/// What the end of a run says is the memory of the program here.
#[cfg(not(target_os = "linux"))]
pub fn peak(_command: &mut Command) -> Option<u64> {
    None
}

/// Waits for the end of `child`. What it uses is that of the process alone, without those that it started.
#[cfg(windows)]
fn wait(mut child: Child) -> std::io::Result<(ExitStatus, Used)> {
    use std::os::windows::io::AsRawHandle;
    /// `PROCESS_MEMORY_COUNTERS`: the third field is the most memory that the process had at one time.
    #[repr(C)]
    #[derive(Default)]
    struct Memory {
        size: u32,
        faults: u32,
        most: usize,
        others: [usize; 7],
    }
    #[link(name = "kernel32")]
    extern "system" {
        fn GetProcessTimes(process: *mut std::ffi::c_void, made: *mut u64, ended: *mut u64, system: *mut u64, user: *mut u64) -> i32;
        fn K32GetProcessMemoryInfo(process: *mut std::ffi::c_void, memory: *mut Memory, size: u32) -> i32;
    }
    let status = child.wait()?;
    let size = size_of::<Memory>() as u32;
    let (mut made, mut ended, mut system, mut user) = (0, 0, 0, 0);
    let mut memory = Memory { size, ..Memory::default() };
    // SAFETY: `child` still has the handle of the process, and each call writes the values and the bytes that it is given places
    // for. The times are two words of 32 bits each, the lower one first, which is a number of 64 bits.
    let known = unsafe {
        GetProcessTimes(child.as_raw_handle(), &mut made, &mut ended, &mut system, &mut user) != 0
            && K32GetProcessMemoryInfo(child.as_raw_handle(), &mut memory, size) != 0
    };
    if !known {
        return Err(std::io::Error::last_os_error());
    }
    // In units of 100 ns.
    let time = |n: u64| Duration::from_nanos(n.saturating_mul(100));
    Ok((status, Used { user: time(user), system: time(system), memory: Some(memory.most as u64) }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(windows)]
    #[test]
    fn a_program_is_measured() {
        let cmd = |line: &str| run(Command::new("cmd").args(["/d", "/c", line]).stdout(std::process::Stdio::null()), None).expect("cmd");
        // It waits a second between two of them.
        let (took, failed) = cmd("ping -n 2 127.0.0.1");
        assert!(failed.is_none() && took.wall >= Duration::from_millis(500) && took.wall < Duration::from_secs(20), "{took:?}");
        assert!(
            took.user + took.system < Duration::from_secs(1) && took.memory.is_none_or(|m| (100_000..1 << 30).contains(&m)),
            "{took:?}"
        );
        let (took, _) = cmd("for /l %i in (1,1,300000) do @rem");
        assert!(took.user + took.system > Duration::from_millis(10), "{took:?}");
        assert_eq!(cmd("exit 3").1.as_deref(), Some("ended with status 3"));
    }

    #[cfg(unix)]
    #[test]
    fn a_program_is_measured() {
        let counter = Counter::new(None);
        let (took, failed) = run(Command::new("sh").args(["-c", "sleep 0.05; exit 0"]), counter.as_ref()).expect("sh");
        assert!(failed.is_none() && took.wall >= Duration::from_millis(50) && took.wall < Duration::from_secs(20), "{took:?}");
        assert!(
            took.user + took.system < Duration::from_secs(1) && took.memory.is_none_or(|m| (100_000..1 << 30).contains(&m)),
            "{took:?}"
        );
        if let Some(n) = took.instructions {
            assert!((10_000..100_000_000).contains(&n), "{n}");
        }
        let (_, failed) = run(Command::new("sh").args(["-c", "exit 3"]), None).expect("sh");
        assert_eq!(failed.as_deref(), Some("ended with status 3"));
        let (_, failed) = run(Command::new("sh").args(["-c", "kill -9 $$"]), None).expect("sh");
        assert_eq!(failed.as_deref(), Some("was killed by signal 9"));
    }

    /// The memory of who starts a program is not that of the program: `ls` was said to have the 5 MiB of `vow`.
    #[cfg(target_os = "linux")]
    #[test]
    fn memory_is_that_of_the_program() {
        let sh = |line: &str| {
            let mut c = Command::new("sh");
            c.args(["-c", line]);
            c
        };
        let held = std::hint::black_box(vec![1u8; 64 << 20]);
        let (took, failed) = run(&mut sh("exit 0"), None).expect("sh");
        assert!(failed.is_none() && took.memory.is_none(), "{took:?}");
        let small = peak(&mut sh("exit 0")).expect("a process can be traced");
        assert!((100_000..32 << 20).contains(&small), "{small}");
        // A signal arrives, and the end is seen after it.
        let caught = peak(&mut sh("trap 'exit 0' USR1; kill -USR1 $$; exit 1")).expect("a process can be traced");
        assert!((100_000..32 << 20).contains(&caught), "{caught}");
        let large = peak(&mut sh("x=$(head -c 40000000 /dev/zero | tr '\\0' a); exit 0")).expect("a process can be traced");
        assert!(large > 40_000_000, "{large}");
        assert_eq!(peak(&mut Command::new("/no/such/program")), None);
        drop(held);
    }

    #[cfg(unix)]
    #[test]
    fn the_same_work_takes_the_same_instructions() {
        let Some(counter) = Counter::new(None) else { return };
        let count = |n: &str| {
            let sum = format!("i=0; while [ $i -lt {n} ]; do i=$((i+1)); done");
            // Without a number while another program wants the processor to count, too.
            (0..20).find_map(|_| run(Command::new("sh").args(["-c", &sum]), Some(&counter)).expect("sh").0.instructions)
        };
        let (Some(a), Some(b), Some(c)) = (count("2000"), count("2000"), count("20000")) else { return };
        assert!(a > 0 && a.abs_diff(b) * 20 < a && c > a * 3, "{a} {b} {c}");
    }
}
