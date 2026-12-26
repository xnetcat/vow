//! Programs for Macs with Intel processors on a Mac with an ARM64 one, where Rosetta runs them if it is installed. An Intel
//! Mac needs no tests of its own: there all others run programs for this target.

mod common;
use common::*;

use std::net::TcpListener;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

/// Whether the tests can run, and says so if they cannot.
fn can() -> bool {
    if !rosetta() {
        println!("skipped: this is no ARM64 Mac with Rosetta");
    }
    rosetta()
}

/// Builds `file` without and with the optimiser, runs both with `args` and tests what each did.
fn both(dir: &TempDir, file: &Path, args: &[&str], test: impl Fn(Out)) {
    for options in [&["--no-opt"][..], &[]] {
        let exe = dir.path(&format!("{}{}", file.file_stem().expect("a name").to_string_lossy(), options.len()));
        let out = vow(&[&["build", s(file), "--target", "macos-x86_64", "-o", s(&exe)], options].concat());
        assert_eq!(out.status, Some(0), "{}: {}", file.display(), out.stderr);
        test(run_cmd(Command::new(&exe).args(args), Duration::from_secs(120)));
    }
}

/// The programs with a committed output, among them those with threads and with handlers.
#[test]
fn every_example_with_an_output() {
    if !can() {
        return;
    }
    let mut files: Vec<PathBuf> = vow_files(&root().join("examples"));
    files.extend(["ledger", "workspace"].map(|d| root().join("examples").join(d).join("main.vow")));
    files.retain(|p| p.with_extension("expected").exists());
    assert!(files.len() >= 30, "{files:?}");
    let next = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                while let Some(file) = files.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let expected = std::fs::read_to_string(file.with_extension("expected")).expect("read");
                    let (printed, result) = expected.rsplit_once("main: ").expect("a line with the result of main");
                    let result: i64 = result.trim().parse().expect("a number");
                    both(&TempDir::new("intel"), file, &[], |out| {
                        let want = (Some((result & 0xff) as i32), printed, "");
                        assert_eq!((out.status, &out.stdout[..], &out.stderr[..]), want, "{}", file.display());
                    });
                }
            });
        }
    });
}

/// Files, their attributes and the arguments; what the system refuses has the number that Linux gives it.
#[test]
fn files() {
    if !can() {
        return;
    }
    let dir = TempDir::new("intel");
    let (from, to) = (dir.path("from"), dir.path("to"));
    std::fs::write(&from, (0..300_000).map(|n| (n % 251) as u8).collect::<Vec<_>>()).expect("write");
    let copy = root().join("examples/copy.vow");
    both(&dir, &copy, &[s(&from), s(&to)], |out| {
        assert_eq!((out.status, &out.stderr[..]), (Some(0), ""));
        assert!(std::fs::read(&from).expect("read") == std::fs::read(&to).expect("read"));
        std::fs::remove_file(&to).expect("remove");
    });
    both(&dir, &copy, &[s(&dir.path("none")), s(&to)], |out| {
        assert_eq!(out.status, Some(1));
        assert!(out.stderr.contains("no such file"), "{}", out.stderr);
    });
}

/// The permissions and the owner of an open file. `io.rs` has more of it for the other targets.
#[test]
#[cfg(unix)]
fn permissions() {
    use std::os::unix::fs::MetadataExt;
    if !can() {
        return;
    }
    let dir = TempDir::new("intel");
    let source = root().join("crates/cli/tests/outside/modes.vow");
    // The program makes its files where it was started.
    for options in [&["--no-opt"][..], &[]] {
        let exe = dir.path(&format!("modes{}", options.len()));
        let out = vow(&[&["build", s(&source), "--target", "macos-x86_64", "-o", s(&exe)], options].concat());
        assert_eq!(out.status, Some(0), "{}", out.stderr);
        let here = TempDir::new("intel-modes");
        let out = run_cmd(Command::new(&exe).args(["0", "384", "438", "2541"]).current_dir(&here.0), Duration::from_secs(120));
        assert_eq!(out.status, Some(0), "{}", out.stderr);
        assert!(out.stdout.starts_with("ok 0 ok 0\nok 384 ok 384\nok 438 ok 438\nok 2541 ok "), "{}", out.stdout);
        let mode = |name: &str| here.path(name).metadata().expect("a file").mode() & 0o7777;
        assert_eq!([mode("file0"), mode("file384"), mode("file438")], [0, 0o600, 0o666]);
    }
}

/// Sockets, with a time limit and without: `outside/net.vow` is a server and its client.
#[test]
fn sockets() {
    if !can() {
        return;
    }
    let file = root().join("crates/cli/tests/outside/net.vow");
    let versions = if TcpListener::bind("[::1]:0").is_ok() { &["4", "6"][..] } else { &["4"] };
    for version in versions {
        both(&TempDir::new("intel"), &file, &["talk", version], |out| {
            assert_eq!(out.status, Some(0), "{}", out.stderr);
            assert!(out.stdout.ends_with("server read: hello\nclient read: good bye\nthen the pipe is broken\n"), "{}", out.stdout);
        });
    }
}

/// A stack that is full ends the program with a message, in the first thread and in others.
#[test]
fn a_full_stack() {
    if !can() {
        return;
    }
    // Not a loop in disguise: work is left after each call.
    let deep = "proc deep(n: i64) -> i64 { let d = deep(n + 1); i64.xor(d + n, 5) }";
    let dir = TempDir::new("intel");
    for (name, main) in
        [("first", "proc main() -> i64 { deep(3) }"), ("second", "proc main() -> i64 { par let a = deep(3), b = deep(5); i64.xor(a, b) }")]
    {
        let file = dir.path(&format!("{name}.vow"));
        std::fs::write(&file, format!("{deep}\n{main}\n")).expect("write");
        both(&dir, &file, &[], |out| {
            // No status: a signal ended it.
            assert_eq!((out.status, &out.stdout[..]), (None, ""), "{name}");
            assert_eq!(out.stderr, "stack overflow: the recursion is too deep\n", "{name}");
        });
    }
}

/// A sum that does not fit, after some output.
#[test]
fn a_sum_that_does_not_fit() {
    if !can() {
        return;
    }
    let dir = TempDir::new("intel");
    let file = dir.path("sum.vow");
    std::fs::write(&file, "proc next(n: i64) { print_line(n); print_line(n + 1); }\nproc main() { next(1); next(9223372036854775807); }\n")
        .expect("write");
    both(&dir, &file, &[], |out| {
        assert_eq!((out.status, &out.stdout[..]), (Some(134), "1\n2\n9223372036854775807\n"));
        assert!(out.stderr.ends_with("sum.vow:1:47: the sum does not fit into an `i64`\n"), "{}", out.stderr);
    });
}

/// Programs that start others, and one that holds a terminal and ends in every way: `term.rs` has the same for this machine.
#[test]
fn programs_and_terminals() {
    if !can() {
        return;
    }
    let outside = root().join("crates/cli/tests/outside");
    let dir = TempDir::new("intel");
    let process = |what: &str, want: &str| {
        both(&dir, &outside.join("process.vow"), &[what], |out| {
            assert_eq!((out.status, &out.stdout[..], &out.stderr[..]), (Some(0), want, ""), "{what}");
        });
    };
    let wrong = "error(2)\nerror(13)\nerror(13)\nerror(2)\nerror(2)\nerror(22)\nerror(22)\nerror(22)\nerror(22)\nerror(2)\n";
    process("ends", &format!("exited(0)\nexited(3)\nkilled(9)\n{wrong}"));
    process("stops", "killed(15)\n0\nkilled(9)\n22\nfalse\nstill runs\nkilled(15)\ntrue\nexited(1) [0\n] []\n");
    process("numbers", "0\n3\n22\n22\n22\n22\n");
    process("waits", "error 2\nexited(4)\nstill runs, killed(15)\nstill runs, killed(15)\ntrue\n");
    let held = dir.path("held");
    let out = vow(&["build", s(&outside.join("held.vow")), "--target", "macos-x86_64", "-o", s(&held)]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    both(&dir, &outside.join("pty.vow"), &["ends", s(&held)], |out| {
        let want =
            "close true\nend true\ndeep true\nKILL true\nTERM true\nABRT true\nSEGV true\nHUP true\noutput true\ninput true\nboth true\n\
            screen false, mouse false, cursor true, paste false, wraps true, keys 0\nexited(0)\n";
        assert_eq!((out.status, &out.stdout[..]), (Some(0), want), "{}", out.stderr);
    });
}
