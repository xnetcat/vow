//! Programs for FreeBSD (docs/internals/freebsd.md). What their files say is looked at on every system, and that Linux gets a message. That they run,
//! `ci/freebsd.py` tries on FreeBSD, with all other tests of programs.

mod common;

use common::{root, s, vow, TempDir};
use std::process::Command;

fn built(file: &str, options: &[&str]) -> (TempDir, Vec<u8>) {
    let dir = TempDir::new("freebsd");
    let (from, to) = (root().join(file), dir.path("program"));
    let out = vow(&[&["build", s(&from), "--target", "freebsd-x86_64", "-o", s(&to)], options].concat());
    assert_eq!(out.status, Some(0), "{file} {options:?}: {}", out.stderr);
    let bytes = std::fs::read(&to).expect("the program");
    (dir, bytes)
}

fn long(b: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(b[at..at + 8].try_into().expect("eight bytes"))
}

fn word(b: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(b[at..at + 4].try_into().expect("four bytes"))
}

/// The kernel refuses a page that can be written and executed when `kern.elf64.allow_wx` is 0, and takes a file for one of FreeBSD by the byte 7 and the note.
#[test]
fn the_file_says_what_the_system_should_know() {
    for file in ["examples/fib.vow", "examples/parallel.vow", "examples/echo_server.vow", "examples/chat.vow"] {
        for options in [&[][..], &["--no-opt"], &["--cpu", "avx2"]] {
            let (_dir, b) = built(file, options);
            let what = format!("{file} {options:?}");
            assert_eq!((&b[..8], b[16], b[18]), (&b"\x7fELF\x02\x01\x01\x09"[..], 2, 62), "{what}");
            let segments: Vec<usize> = (0..usize::from(b[56])).map(|k| long(&b, 32) as usize + 56 * k).collect();
            let mut loaded = Vec::new();
            for at in &segments {
                let (kind, flags) = (word(&b, *at), word(&b, at + 4));
                assert!(flags & 3 != 3, "{what}: a segment can be written and executed");
                if kind == 1 {
                    let (from, to) = (long(&b, at + 16), long(&b, at + 40));
                    // Nothing is where the memory of the program goes.
                    assert!(from + to <= 0x2000_0000, "{what}: {from:#x} + {to:#x}");
                    loaded.push((from, from + to, flags));
                }
                if kind == 4 {
                    let note = long(&b, at + 8) as usize;
                    assert_eq!(&b[note..note + 20], b"\x08\0\0\0\x04\0\0\0\x01\0\0\0FreeBSD\0", "{what}");
                    assert_eq!(word(&b, note + 20), 1_404_000, "{what}");
                }
            }
            assert!(segments.iter().any(|at| word(&b, *at) == 4), "{what}: no note");
            // No file but the program itself is needed: neither a dynamic linker nor a library.
            assert!(segments.iter().all(|at| !matches!(word(&b, *at), 2 | 3)), "{what}");
            assert!(
                loaded.iter().any(|(from, to, flags)| (from..to).contains(&&long(&b, 24)) && flags & 1 == 1),
                "{what}: the entry point"
            );
        }
    }
}

/// The byte for FreeBSD does not keep Linux from starting the file, and its system calls mean something else there.
#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn linux_gets_a_message() {
    for options in [&[][..], &["--no-opt"]] {
        // It would print something, and has a memory and threads.
        let (dir, _) = built("examples/parallel.vow", options);
        let out = common::run_cmd(&mut Command::new(dir.path("program")), common::PATIENCE);
        assert_eq!((out.status, &out.stdout[..], &out.stderr[..]), (Some(126), "", "this program is for FreeBSD\n"), "{options:?}");
    }
}

/// 3,000 threads one after the other, and a file of more than 4 GiB, of which most is a hole. (Windows would write the hole.)
#[cfg(any(target_os = "linux", target_os = "freebsd"))]
#[test]
fn what_another_kernel_does_wrong() {
    let dir = TempDir::new("edges");
    let main = root().join("crates/cli/tests/outside/edges.vow");
    for options in [&[][..], &["--no-opt"]] {
        let mut run = Command::new(common::vow_bin());
        let out = common::run_cmd(run.arg("run").args(options).arg(&main).current_dir(&dir.0), common::PATIENCE);
        let want = "4498500\nmoved: 5368709127\nwritten\nsize: 5368709139\nback: 5368709134\n4 GiB\n";
        assert_eq!((&out.stdout[..], out.status), (want, Some(0)), "{options:?}: {}", out.stderr);
        std::fs::remove_file(dir.path("far")).expect("the file");
    }
}

/// Stopped and continued every few milliseconds, a program waits as long as it should, for a time, a thread, a connection and its input.
/// The kernel ends a call that waits for each of these, and Linux begins some of them again by itself.
#[cfg(any(target_os = "linux", target_os = "freebsd"))]
#[test]
fn a_wait_that_is_disturbed() {
    use std::io::{BufRead, BufReader, Write};
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
    let dir = TempDir::new("waits");
    let (main, program) = (root().join("crates/cli/tests/outside/waits.vow"), dir.path("program"));
    for options in [&[][..], &["--no-opt"]] {
        let out = vow(&[&["build", s(&main), "-o", s(&program)], options].concat());
        assert_eq!(out.status, Some(0), "{}", out.stderr);
        let piped = std::process::Stdio::piped;
        let mut child = Command::new(&program).stdin(piped()).stdout(piped()).spawn().expect("start");
        let id = child.id();
        // How often it is still disturbed in this wait: a time limit of `accept` begins again each time on Linux.
        const TIMES: usize = 20;
        let (times, over) = (AtomicUsize::new(TIMES), AtomicBool::new(false));
        let mut lines = Vec::new();
        std::thread::scope(|scope| {
            // Nobody else gets the number of the process before `wait`.
            scope.spawn(|| {
                while !over.load(SeqCst) {
                    if times.load(SeqCst) > 0 {
                        times.fetch_sub(1, SeqCst);
                        let send = format!("kill -STOP {id} && sleep 0.002; kill -CONT {id}");
                        assert!(Command::new("sh").args(["-c", &send]).status().expect("sh").success());
                    }
                    std::thread::sleep(std::time::Duration::from_millis(5));
                }
            });
            let mut input = child.stdin.take();
            for line in BufReader::new(child.stdout.take().expect("the output")).lines() {
                lines.push(line.expect("a line"));
                times.store(TIMES, SeqCst);
                if lines.len() == 4 {
                    // It waits for this for a while.
                    std::thread::sleep(std::time::Duration::from_millis(100));
                    input.take().expect("the input").write_all(b"the input").expect("write");
                }
            }
            over.store(true, SeqCst);
        });
        assert_eq!(child.wait().expect("the end").code(), Some(0), "{options:?}: {lines:?}");
        assert_eq!(lines, ["begins", "a sleep: true", "a thread: true", "a connection: true", "the input"], "{options:?}");
    }
}

/// A time limit is what the program says. It once was four seconds at most on FreeBSD.
#[cfg(any(target_os = "linux", target_os = "freebsd"))]
#[test]
fn a_long_limit_is_a_long_one() {
    let dir = TempDir::new("long");
    let (main, program) = (root().join("crates/cli/tests/outside/waits.vow"), dir.path("program"));
    let out = vow(&["build", s(&main), "-o", s(&program)]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    let out = common::run_cmd(Command::new(&program).arg("long"), common::PATIENCE);
    assert_eq!((&out.stdout[..], out.status), ("a late connection\n", Some(0)), "{}", out.stderr);
}

/// The memory has one place. Something is there already when the file is made to say so: its piece in front of the memory goes on into it.
#[cfg(target_os = "freebsd")]
#[test]
fn the_place_of_the_memory_is_taken() {
    const MEMORY: u64 = 0x2000_0000;
    for options in [&[][..], &["--no-opt"]] {
        let (dir, mut bytes) = built("examples/parallel.vow", options);
        let program = dir.path("program");
        let before = common::run_cmd(&mut Command::new(&program), common::PATIENCE);
        assert_eq!(before.status, Some(0), "{options:?}: {}", before.stderr);
        let segments = (0..usize::from(bytes[56])).map(|k| long(&bytes, 32) as usize + 56 * k);
        let in_front: Vec<usize> =
            segments.filter(|at| word(&bytes, *at) == 1 && long(&bytes, at + 16) + long(&bytes, at + 40) == MEMORY).collect();
        let [at] = in_front[..] else { panic!("{in_front:?}") };
        let size = long(&bytes, at + 40) + 0x1_0000;
        bytes[at + 40..at + 48].copy_from_slice(&size.to_le_bytes());
        std::fs::write(&program, &bytes).expect("the program");
        let out = common::run_cmd(&mut Command::new(&program), common::PATIENCE);
        assert_eq!((&out.stdout[..], &out.stderr[..], out.status), ("", "out of memory\n", Some(134)), "{options:?}");
    }
}
