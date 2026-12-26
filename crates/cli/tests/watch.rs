//! `vow check --watch` and `vow test --watch`: a change starts the command once more, and one that makes a running
//! round pointless ends it.

mod common;
use common::*;

use std::io::{BufRead, BufReader};
use std::process::{Child, Command, Stdio};
use std::sync::mpsc::{channel, Receiver};
use std::time::Duration;

use vow_cli::CACHE_DIR_VAR;

/// A command that repeats itself, ended when this goes.
struct Watching {
    child: Child,
    lines: Receiver<String>,
}

impl Watching {
    fn start(dir: &TempDir, args: &[&str]) -> Watching {
        let mut command = Command::new(vow_bin());
        command.args(args).current_dir(&dir.0).env(CACHE_DIR_VAR, dir.path("cache")).stdout(Stdio::piped()).stderr(Stdio::piped());
        let mut child = command.spawn().expect("vow");
        let (send, lines) = channel();
        let streams: [Box<dyn std::io::Read + Send>; 2] =
            [Box::new(child.stdout.take().expect("stdout")), Box::new(child.stderr.take().expect("stderr"))];
        for stream in streams {
            let send = send.clone();
            std::thread::spawn(move || {
                for line in BufReader::new(stream).lines().map_while(Result::ok) {
                    let _ = send.send(line);
                }
            });
        }
        Watching { child, lines }
    }

    /// Reads on up to a line with `text` in it. Returns all lines.
    fn until(&self, text: &str) -> Vec<String> {
        let mut out: Vec<String> = Vec::new();
        while !out.last().is_some_and(|l| l.contains(text)) {
            match self.lines.recv_timeout(Duration::from_secs(60)) {
                Ok(line) => out.push(line),
                Err(e) => panic!("no `{text}` ({e}) in {out:#?}"),
            }
        }
        out
    }
}

impl Drop for Watching {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

fn write(dir: &TempDir, name: &str, text: &str) {
    std::fs::write(dir.path(name), text).expect("write");
}

#[test]
fn a_change_checks_again() {
    let dir = TempDir::new("watch-check");
    write(&dir, "main.vow", "import \"lib.vow\";\nproc main() { io.print_i64(lib.one()); }\n");
    write(&dir, "lib.vow", "fn lib.one() -> i64 { 1 }\n");
    let w = Watching::start(&dir, &["check", "main.vow", "--watch"]);
    w.until("ok: ");
    w.until("watching 2 files");
    // In a file that is imported.
    write(&dir, "lib.vow", "fn lib.one() -> i64 { true }\n");
    let lines = w.until("watching 2 files");
    assert!(lines[0].contains("changed, once more") && lines.iter().any(|l| l.contains("error[")), "{lines:#?}");
    write(&dir, "lib.vow", "fn lib.one() -> i64 { 12 }\n");
    w.until("ok: ");
    // A file that was not there, which another now imports.
    write(&dir, "more.vow", "fn more.two() -> i64 { 2 }\n");
    write(&dir, "lib.vow", "import \"more.vow\";\nfn lib.one() -> i64 { more.two() }\n");
    w.until("watching 3 files");
    write(&dir, "more.vow", "fn more.two() -> i64 { 3 + }\n");
    w.until("error[");
}

#[test]
fn a_change_runs_the_tests_again_and_ends_those_that_run() {
    let dir = TempDir::new("watch-test");
    write(&dir, "t.vow", "fn n() -> i64 { 1 }\nproc test.a() -> Bool { n() == 1 }\nproc test.b() -> Bool { true }\n");
    let w = Watching::start(&dir, &["test", "t.vow", "--watch"]);
    w.until("2 passed, 0 failed");
    write(&dir, "t.vow", "fn n() -> i64 { 2 }\nproc test.a() -> Bool { n() == 1 }\nproc test.b() -> Bool { true }\n");
    let lines = w.until("1 passed, 1 failed, 1 unchanged");
    assert!(lines.iter().any(|l| l == "ran again: test.a: `n` changed"), "{lines:#?}");
    // One that never ends does not keep the next round waiting.
    let forever = "proc on(i: i64) -> i64 { loop (i: i64 = i) -> i64 { if i < 0 { break(i) } else { continue(i64.and(i + 1, 7)) } } }\n";
    write(&dir, "t.vow", &format!("{forever}proc test.a() -> Bool {{ on(1) == 0 }}\n"));
    w.until("changed, once more");
    std::thread::sleep(Duration::from_secs(2));
    write(&dir, "t.vow", "proc test.c() -> Bool { true }\n");
    let lines = w.until("1 passed, 0 failed");
    assert!(!lines.iter().any(|l| l.contains("timed out")), "{lines:#?}");
}

#[test]
fn only_a_file_can_be_watched() {
    let dir = TempDir::new("watch-none");
    let mut c = Command::new(vow_bin());
    let out = run_cmd(c.args(["test", "--watch"]).current_dir(&dir.0), Duration::from_secs(20));
    assert_eq!(out.status, Some(2), "{}", out.stderr);
}
