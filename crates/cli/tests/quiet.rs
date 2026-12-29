//! What a program that had a peak keeps while it waits (`crates/lower/src/rt/rest.rs`), and that it waits no longer for that than it
//! was asked to.

mod common;
use common::*;
use std::io::Write;
use std::process::{Command, Stdio};
use std::time::Duration;

/// A tree of a million blocks of 32 bytes is made and dropped, with 100 strings that stay. Then comes the wait that the argument names. The program says
/// how much memory it has before and after (in KiB, and 0 where there is no `/proc`), and how long it waited, in milliseconds.
const SOURCE: &str = r#"
import "std/chan.vow";
import "std/env.vow";
import "std/fs.vow";
import "std/io.vow";
import "std/net.vow";
import "std/option.vow";
import "std/task.vow";
import "std/text.vow";
import "std/time.vow";
import "std/vec.vow";

type Tree : Own { leaf, node(left: Tree, right: Tree) }
proc make(depth: i64) -> Tree { if depth == 0 { Tree.leaf } else { Tree.node(make(depth - 1), make(depth - 1)) } }
proc count(t: Tree) -> i64 { match t { leaf => 1, node(l, r) => count(l) + count(r) } }

proc peaks(n: i64, kept: vec.Vec(Str)) -> vec.Vec(Str) {
  if n == 0 { kept } else {
    let t = make(20);
    let kept = vec.push(kept, Str.from_i64(count(t)));
    peaks(n - 1, kept)
  }
}

proc rss() -> i64 {
  match fs.read("/proc/self/statm") {
    ok(s) => {
      let parts = text.words(s);
      let pages = text.nth(parts, 1, "0");
      text.drop_list(parts);
      let n = option.or(text.parse_i64(pages), 0);
      Str.drop(pages);
      Str.drop(s);
      n * 4
    },
    error(code) => 0,
  }
}

proc ms() -> i64 { i64.div(time.monotonic(), 1000000, refl(Bool, false)) }

proc done(d: io.Done) { match d { ok => Unit.unit, error(code) => io.eprint_line($"error {code}") } }
proc naps(n: i64) { if n == 0 { Unit.unit } else { done(time.sleep(100000000)); naps(n - 1) } }

proc later(ends: chan.Sender(i64)) -> i64 {
  done(time.sleep(700000000));
  match chan.send(ends, 7) { sent => Unit.unit, refused(x) => Unit.unit };
  chan.close(ends);
  0
}
proc got(from: chan.Receiver(i64)) -> i64 {
  let x = match chan.recv(from) { closed => 0, got(x) => x };
  chan.finish(from, proc(x) => Unit.unit);
  x
}

proc listener() -> net.Listener {
  match net.listen(net.local(0)) { ok(l) => l, error(code) => { io.eprint_line($"error {code}"); listener() } }
}
proc nobody(o: io.Open) { match o { ok(h) => done(io.close(h)), error(code) => Unit.unit } }

proc wait(ref how: Str) {
  match how {
    "sleep" => done(time.sleep(700000000)),
    "naps" => naps(60),
    "read" => match io.read_stdin() { ok(s) => Str.drop(s), error(code) => Unit.unit },
    "chan" => {
      let ends(give, take) = chan.new(i64, 1);
      par let x = later(give), y = got(take);
      if x + y == 7 { Unit.unit } else { io.eprint_line("another number") }
    },
    "token" => {
      let s = task.new();
      if task.sleep(s, 700000000) { Unit.unit } else { io.eprint_line("stopped") };
      task.drop(s)
    },
    "ready" => {
      let s = task.new();
      match io.stdin() {
        ok(h) => {
          match task.ready(s, h, false, 700000000) { ok => io.eprint_line("ready"), error(code) => Unit.unit };
          done(io.close(h))
        },
        error(code) => done(io.Done.error(code)),
      };
      task.drop(s)
    },
SOCKETS    _ => io.eprint_line("there is no such wait"),
  }
}

proc main() -> i64 {
  let ok(args) = env.args() else { error(code) => code };
  let how = text.nth(args, 0, "");
  text.drop_list(args);
  let kept = peaks(3, vec.new());
  let before = rss();
  let begin = ms();
  wait(how);
  let took = ms() - begin;
  let after = rss();
  let kept = peaks(1, kept);
  print_line($"{before} {after} {took} {vec.len(kept)}");
  vec.drain(kept, proc(s) => Str.drop(s));
  Str.drop(how);
  0
}
"#;

/// Two waits that are none, or no long ones. In a program that has them no read is the time for a rest.
const SOCKETS: &str = r#"
    "limit" => { let l = listener(); done(net.set_accept_timeout(l, 100000000)); nobody(net.accept(l)); done(net.close_listener(l)) },
    "now" => { let l = listener(); done(net.set_at_once(l.h, true)); nobody(net.accept_now(l)); done(net.close_listener(l)) },
"#;

#[test]
fn a_quiet_program_gives_its_peak_back() {
    let dir = TempDir::new("quiet");
    for (name, sockets) in [("quiet", ""), ("sockets", SOCKETS)] {
        let source = dir.path(&format!("{name}.vow"));
        std::fs::write(&source, SOURCE.replace("SOCKETS", sockets)).unwrap();
        let out = vow(&["build", s(&source), "-o", s(&dir.path(name))]);
        assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
    }
    /// When the input comes, after the start of the program.
    const READ: u64 = 3_000;
    // Each wait: at least and less than so many milliseconds, and whether the memory goes back.
    let slack = 2_500;
    let waits = [
        ("sleep", 700, true),
        // Each nap is too short for all of it, and after one that was used the next ones are not.
        ("naps", 6_000, true),
        ("read", 500, true),
        ("chan", 700, true),
        ("token", 700, true),
        ("ready", 700, true),
        ("limit", 100, false),
        ("now", 0, false),
    ];
    let one = &|(how, least, gives): (&str, i64, bool)| {
        let exe = dir.path(if gives { "quiet" } else { "sockets" });
        let mut child = Command::new(&exe).arg(how).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
        let mut input = child.stdin.take().unwrap();
        if how == "read" {
            // The peak takes about 0.2 s on a machine with nothing else to do.
            std::thread::sleep(Duration::from_millis(READ));
            input.write_all(b"x").unwrap();
        } else {
            assert!(child.wait().is_ok());
        }
        drop(input);
        let out = child.wait_with_output().unwrap();
        let (stdout, stderr) = (String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(out.status.success() && stderr.is_empty(), "{how}: {stdout}{stderr}");
        let n: Vec<i64> = stdout.split_whitespace().map(|x| x.parse().expect("numbers")).collect();
        let [before, after, took, kept] = n[..] else { panic!("{how}: {stdout}") };
        assert_eq!(kept, 4, "{how}");
        assert!((least..least + slack).contains(&took), "{how} took {took} ms");
        if cfg!(target_os = "linux") {
            assert!(before > 24 << 10, "{how}: a peak of {before} KiB is none");
            assert_eq!(after < 12 << 10, gives, "{how}: of {before} KiB {after} are still there");
        }
    };
    std::thread::scope(|scope| waits.map(|wait| scope.spawn(move || one(wait))).into_iter().for_each(|t| t.join().unwrap()));
}
