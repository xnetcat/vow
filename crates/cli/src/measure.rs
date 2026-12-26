//! What `vow bench` asks of the system: the instructions that a process executed, where the processor counts them for us, and the
//! time and memory of a program that has ended.

use std::process::Command;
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
    /// The most memory it had at one time, in bytes.
    pub memory: u64,
    pub instructions: Option<u64>,
}

/// Runs `command` to its end. The second value is how it ended, if not with the status 0.
pub fn run(command: &mut Command, counter: Option<&Counter>) -> std::io::Result<(Took, Option<String>)> {
    /// The fields of `struct rusage` up to the memory, which are the same in 64 bits on both systems but for the unit.
    #[repr(C)]
    struct Usage {
        user: [i64; 2],
        system: [i64; 2],
        memory: i64,
        others: [i64; 13],
    }
    extern "C" {
        fn wait4(pid: i32, status: *mut i32, options: i32, usage: *mut Usage) -> i32;
    }
    let before = counter.and_then(Counter::read);
    let start = Instant::now();
    let child = command.spawn()?;
    let mut usage = Usage { user: [0; 2], system: [0; 2], memory: 0, others: [0; 13] };
    let mut status = 0;
    // SAFETY: the process is a child of this one that nobody else waits for, and the two places are of the types that the call
    // writes.
    while unsafe { wait4(child.id() as i32, &mut status, 0, &mut usage) } < 0 {
        let e = std::io::Error::last_os_error();
        if e.kind() != std::io::ErrorKind::Interrupted {
            return Err(e);
        }
    }
    let wall = start.elapsed();
    let _ = usage.others;
    // On macOS the upper half of the second number is padding.
    let time = |[s, us]: [i64; 2]| Duration::from_secs(s.max(0) as u64) + Duration::from_micros((us as i32).max(0) as u64);
    let memory = usage.memory.max(0) as u64 * if cfg!(target_os = "macos") { 1 } else { 1024 };
    let instructions = before.zip(counter.and_then(Counter::read)).and_then(|(a, b)| b.since(a)).filter(|n| *n > 0);
    use std::os::unix::process::ExitStatusExt;
    let ended = std::process::ExitStatus::from_raw(status);
    let failed = (!ended.success()).then(|| match (ended.code(), ended.signal()) {
        (Some(c), _) => format!("ended with status {c}"),
        (_, Some(s)) => format!("was killed by signal {s}"),
        _ => "ended without a status".into(),
    });
    Ok((Took { wall, user: time(usage.user), system: time(usage.system), memory, instructions }, failed))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_program_is_measured() {
        let counter = Counter::new(None);
        let (took, failed) = run(Command::new("sh").args(["-c", "sleep 0.05; exit 0"]), counter.as_ref()).expect("sh");
        assert!(failed.is_none() && took.wall >= Duration::from_millis(50) && took.wall < Duration::from_secs(20), "{took:?}");
        assert!(took.user + took.system < Duration::from_secs(1) && took.memory > 100_000 && took.memory < 1 << 30, "{took:?}");
        if let Some(n) = took.instructions {
            assert!((10_000..100_000_000).contains(&n), "{n}");
        }
        let (_, failed) = run(Command::new("sh").args(["-c", "exit 3"]), None).expect("sh");
        assert_eq!(failed.as_deref(), Some("ended with status 3"));
        let (_, failed) = run(Command::new("sh").args(["-c", "kill -9 $$"]), None).expect("sh");
        assert_eq!(failed.as_deref(), Some("was killed by signal 9"));
    }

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
