//! What a program that had a peak keeps while it waits (`crates/lower/src/rt/rest.rs`), and that it waits no longer for that than it
//! was asked to.

mod common;
use common::*;
use std::io::{BufRead, BufReader, Read, Write};
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

/// A tree of a million blocks of 32 bytes is made and dropped, with 100 strings that stay. Then comes the wait that the argument names. The program says
/// how much memory it has before and after (in KiB, and 0 where there is no `/proc`), and how long it waited, in milliseconds. Of `naps` it also
/// says how long 20 of them took before there was anything to give back.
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

// The number after `name` in the list. It is in KiB there, whatever the size of a page is.
proc after(ref parts: text.List, ref name: Str, i: i64) -> i64 {
  let word = text.nth(parts, i, "");
  let here = word == name;
  let over = Str.len(word) == 0;
  Str.drop(word);
  if here {
    let n = text.nth(parts, i + 1, "0");
    let kib = option.or(text.parse_i64(n), 0);
    Str.drop(n);
    kib
  } else { if over { 0 } else { after(parts, name, i + 1) } }
}
proc rss() -> i64 {
  match fs.read("/proc/self/status") {
    ok(s) => {
      let parts = text.words(s);
      let kib = after(parts, "VmRSS:", 0);
      text.drop_list(parts);
      Str.drop(s);
      kib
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
    "limit" => { let l = listener(); done(net.set_accept_timeout(l, 100000000)); nobody(net.accept(l)); done(net.close_listener(l)) },
    "now" => { let l = listener(); done(net.set_at_once(l.h, true)); nobody(net.accept_now(l)); done(net.close_listener(l)) },
    _ => io.eprint_line("there is no such wait"),
  }
}

proc main() -> i64 {
  let ok(args) = env.args() else { error(code) => code };
  let how = text.nth(args, 0, "");
  text.drop_list(args);
  let begin = ms();
  if how == "naps" { naps(20) } else { Unit.unit };
  let still = ms() - begin;
  let kept = peaks(3, vec.new());
  let before = rss();
  // Whoever started this may wait for it. It is written before anything that waits.
  if how == "read" { print_line("reads now") } else { Unit.unit };
  let begin = ms();
  wait(how);
  let took = ms() - begin;
  let after = rss();
  let kept = peaks(1, kept);
  print_line($"{before} {after} {took} {vec.len(kept)} {still}");
  vec.drain(kept, proc(s) => Str.drop(s));
  Str.drop(how);
  0
}
"#;

/// With less than so many KiB a program has given its peak back.
const SMALL: i64 = 12 << 10;

/// Starts a program with three pipes, one at a time. Otherwise one on macOS can inherit the input of another that starts at the same moment: `read` waited
/// for the end of its input until `naps` ended.
fn started(command: &mut Command) -> Child {
    let _alone = vow_cli::testing::alone();
    command.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap()
}

/// How many KiB of memory a program has, on Linux.
fn resident(id: u32) -> Option<i64> {
    let status = std::fs::read_to_string(format!("/proc/{id}/status")).ok()?;
    status.lines().find_map(|l| l.strip_prefix("VmRSS:")?.trim().strip_suffix(" kB")?.trim().parse().ok())
}

/// The naps of 100 ms after the peak.
const NAPS: i64 = 60;

#[test]
fn a_quiet_program_gives_its_peak_back() {
    let dir = TempDir::new("quiet");
    let exe = built(&dir, "quiet", SOURCE);
    // Each wait: at least and less than so many milliseconds, and whether the memory goes back.
    let slack = 2_500;
    let waits = [
        ("sleep", 700, true),
        // Each nap is too short for all of it, and after one that was used the next ones are not.
        ("naps", 100 * NAPS, true),
        ("read", 500, true),
        ("chan", 700, true),
        ("token", 700, true),
        ("ready", 700, true),
        // To accept a connection may be no wait, or no long one.
        ("limit", 100, false),
        ("now", 0, false),
    ];
    let one = &|(how, least, gives): (&str, i64, bool)| {
        let mut child = started(Command::new(&exe).arg(how));
        let mut input = child.stdin.take();
        let mut output = BufReader::new(child.stdout.take().unwrap());
        // How long it may take beyond `least`.
        let mut slack = slack;
        if how == "read" {
            let mut line = String::new();
            output.read_line(&mut line).unwrap();
            assert_eq!(line.trim_end(), "reads now");
            let begin = Instant::now();
            // The input comes when the memory has gone back, or after a time in which it would have on any machine.
            std::thread::sleep(Duration::from_millis(least as u64));
            while resident(child.id()).is_some_and(|kib| kib >= SMALL) && begin.elapsed() < Duration::from_secs(60) {
                std::thread::sleep(Duration::from_millis(20));
            }
            // It reads to the end of the input, so that is closed here.
            input.take().unwrap().write_all(b"x").unwrap();
            slack += begin.elapsed().as_millis() as i64;
        }
        let mut stdout = String::new();
        output.read_to_string(&mut stdout).unwrap();
        drop(input);
        let out = child.wait_with_output().unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success() && stderr.is_empty(), "{how}: {stdout}{stderr}");
        let n: Vec<i64> = stdout.split_whitespace().map(|x| x.parse().expect("numbers")).collect();
        let [before, after, took, kept, still] = n[..] else { panic!("{how}: {stdout}") };
        assert_eq!(kept, 4, "{how}");
        println!("{how}: {took} ms; 20 naps of 100 ms before the peak: {still} ms");
        // How late a sleep ends is a matter of the system, so what the naps took before there was anything to give back is the measure.
        let late = if how == "naps" { (still - 2_000) * NAPS / 20 * 2 } else { 0 };
        assert!((least..least + slack + late).contains(&took), "{how} took {took} ms, and 20 naps before the peak {still} ms");
        if cfg!(target_os = "linux") {
            assert!(before > 24 << 10, "{how}: a peak of {before} KiB is none");
            assert_eq!(after < SMALL, gives, "{how}: of {before} KiB {after} are still there");
        }
    };
    std::thread::scope(|scope| waits.map(|wait| scope.spawn(move || one(wait))).into_iter().for_each(joined));
}

/// A failed test in a thread without a name says what it says as that of the test itself.
fn joined<T>(t: std::thread::ScopedJoinHandle<T>) -> T {
    t.join().unwrap_or_else(|e| std::panic::resume_unwind(e))
}

fn built(dir: &TempDir, name: &str, text: &str) -> std::path::PathBuf {
    let (source, exe) = (dir.path(&format!("{name}.vow")), dir.path(name));
    std::fs::write(&source, text).unwrap();
    let out = vow(&["build", s(&source), "-o", s(&exe)]);
    assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
    exe
}

/// What the programs below begin with.
const TREES: &str = r#"
import "std/chan.vow";
import "std/env.vow";
import "std/fs.vow";
import "std/io.vow";
import "std/text.vow";
import "std/time.vow";

type Tree : Own { leaf, node(left: Tree, right: Tree) }
proc make(depth: i64) -> Tree { if depth == 0 { Tree.leaf } else { Tree.node(make(depth - 1), make(depth - 1)) } }
proc count(t: Tree) -> i64 { match t { leaf => 1, node(l, r) => count(l) + count(r) } }
proc us(ns: i64) -> i64 { i64.div(ns, 1000, refl(Bool, false)) }
"#;

/// Reads once from a pipe that does not wait, after a peak of 256 MB: the one that the argument names, or standard input. Says what came of it, and
/// after how many microseconds.
#[cfg(unix)]
const AT_ONCE: &str = r#"
proc read(h: io.Handle) {
  let n = count(make(23));
  let begin = time.monotonic();
  let code = match io.read_text_once(h, "", 10) { ok(s, n) => { Str.drop(s); 0 }, error(s, code) => { Str.drop(s); code } };
  let took = time.monotonic() - begin;
  print_line($"{n} {code} {us(took)}");
  match io.close(h) { ok => Unit.unit, error(code) => Unit.unit }
}
proc main() {
  let path = match env.args() { ok(a) => { let p = text.nth(a, 0, ""); text.drop_list(a); p }, error(code) => "" };
  // 2048: it does not wait.
  let o = if Str.len(path) == 0 { io.stdin() } else { fs.open_with(path, 2048, 0) };
  Str.drop(path);
  match o { ok(h) => read(h), error(code) => print_line($"0 {code} 0") }
}
"#;

/// A read that must not wait does not, whoever said that of the file.
#[cfg(unix)]
#[test]
fn a_read_that_must_not_wait_does_not() {
    use std::os::unix::fs::OpenOptionsExt;
    let dir = TempDir::new("at-once");
    let exe = built(&dir, "read", &[TREES, AT_ONCE].concat());
    let pipe = dir.path("pipe");
    assert!(Command::new("mkfifo").arg(&pipe).status().unwrap().success());
    // Somebody could write, so that it is not at its end.
    let _writer = std::fs::File::options().read(true).write(true).open(&pipe).unwrap();
    let nonblock = if cfg!(target_os = "linux") { 0o4000 } else { 4 };
    let input = std::fs::File::options().read(true).custom_flags(nonblock).open(&pipe).unwrap();
    let opened = Command::new(&exe).arg(&pipe).output().unwrap();
    let inherited = Command::new(&exe).stdin(input).output().unwrap();
    for (what, out) in [("opened", opened), ("inherited", inherited)] {
        let stdout = String::from_utf8_lossy(&out.stdout);
        let n: Vec<i64> = stdout.split_whitespace().map(|x| x.parse().expect("numbers")).collect();
        let [8_388_608, 11, took] = n[..] else { panic!("{what}: {stdout}{}", String::from_utf8_lossy(&out.stderr)) };
        assert!(took < 200_000, "{what}: the read took {took} us");
    }
}

/// Two threads free 128 MB each. After that one waits for messages that come after 20 or 110 ms, and one sleeps 2 ms again and again. By how much the latest message and the
/// longest sleep were too late, in microseconds.
const LATE: &str = r#"
proc nap(ns: i64) { match time.sleep(ns) { ok => Unit.unit, error(code) => Unit.unit } }
proc naps(end: i64, most: i64) -> i64 {
  let begin = time.monotonic();
  if end < begin { most } else {
    nap(2000000);
    let late = time.monotonic() - begin - 2000000;
    naps(end, if most < late { late } else { most })
  }
}
proc sends(n: i64, to: chan.Sender(i64)) -> i64 {
  if n == 0 { chan.close(to); 0 } else {
    nap(if i64.rem(n, 3) == 0 { 20000000 } else { 110000000 });
    match chan.send(to, time.monotonic()) { sent => Unit.unit, refused(x) => Unit.unit };
    sends(n - 1, to)
  }
}
proc gets(from: chan.Receiver(i64), most: i64) -> i64 {
  match chan.recv(from) {
    closed => { chan.finish(from, proc(x) => Unit.unit); most },
    got(x) => { let late = time.monotonic() - x; gets(from, if most < late { late } else { most }) },
  }
}
proc main() {
  par let a = count(make(22)), b = count(make(22));
  let ends(give, take) = chan.new(i64, 4);
  par let message = gets(take, 0), sent = sends(18, give), nap = naps(time.monotonic() + 1500000000, 0);
  print_line($"{a + b + sent} {us(message)} {us(nap)}")
}
"#;

/// A rest takes the lock of the heap for a moment at a time, so nobody waits long for it. The machine may be busy with something else, so one good run of five is enough;
/// `rest/tests.rs` in `crates/lower` counts what is done in one portion.
#[test]
fn nobody_waits_for_a_rest() {
    let dir = TempDir::new("late");
    let exe = built(&dir, "late", &[TREES, LATE].concat());
    let mut found = Vec::new();
    for _ in 0..5 {
        let out = Command::new(&exe).output().unwrap();
        let stdout = String::from_utf8_lossy(&out.stdout);
        let n: Vec<i64> = stdout.split_whitespace().map(|x| x.parse().expect("numbers")).collect();
        let [8_388_608, message, nap] = n[..] else { panic!("{stdout}{}", String::from_utf8_lossy(&out.stderr)) };
        println!("the latest message {message} us, the longest nap of 2 ms {nap} us too long");
        if message.max(nap) < 50_000 {
            return;
        }
        found.push((message, nap));
    }
    panic!("the latest message and the longest nap, in microseconds too late: {found:?}");
}

/// The code of a rest is only in programs that wait for something.
#[test]
fn a_program_that_never_waits_has_no_code_for_it() {
    let dir = TempDir::new("no-rest");
    let grows = "import \"std/vec.vow\";
proc fill(n: i64, v: vec.Vec(i64)) -> vec.Vec(i64) { if n == 0 { v } else { fill(n - 1, vec.push(v, n)) } }
proc some() -> i64 { let v = fill(1000, vec.new(i64)); let n = vec.len(v); vec.drop(v); n }
";
    let programs = [
        (false, "proc main() { print_line(\"hello\") }\n".to_string()),
        (false, format!("{grows}proc main() {{ io.print_i64(some()) }}\n")),
        (false, format!("{grows}proc main() {{ par let a = some(), b = some(); io.print_i64(a + b) }}\n")),
        (true, format!("import \"std/time.vow\";\n{grows}proc main() {{ io.print_i64(some()); match time.sleep(1) {{ ok => Unit.unit, error(c) => Unit.unit }} }}\n")),
    ];
    for target in ["linux-x86_64", "linux-arm64"] {
        for (waits, text) in &programs {
            let (source, exe) = (dir.path("p.vow"), dir.path("p"));
            std::fs::write(&source, text).unwrap();
            // So that each function has its name in the file.
            let out = vow(&["build", s(&source), "--target", target, "--no-opt", "--symbols", "-o", s(&exe)]);
            assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
            let file = std::fs::read(&exe).unwrap();
            let has = |name: &str| file.windows(name.len()).any(|w| w == name.as_bytes());
            assert!(has("main"), "{target}: no names");
            for name in ["rt.looking", "rt.worth", "rt.portion", "rt.give_part"] {
                assert_eq!(has(name), *waits, "{target}: {name} in\n{text}");
            }
        }
    }
}

/// Each time after a peak of 64 MB: reads of nothing from standard input, into bytes and into a text, five times, and the shortest of them in microseconds. Then waits for no file, with times that are
/// none: the answer and the time afterwards, without a peak and after one.
#[cfg(unix)]
const NOTHING: &str = r#"
proc least(a: i64, b: i64) -> i64 { if a < b { a } else { b } }
proc bytes(ref h: io.Handle, n: i64, most: i64) -> i64 {
  if n == 0 { most } else {
    let k = count(make(21));
    let begin = time.monotonic();
    match io.read_once(h, Bytes.new(8, 0), 0, 0) { ok(b, k) => Bytes.drop(b), error(b, code) => Bytes.drop(b) };
    let took = time.monotonic() - begin;
    bytes(h, n - 1, least(most, took + k - k))
  }
}
proc texts(ref h: io.Handle, n: i64, most: i64) -> i64 {
  if n == 0 { most } else {
    let k = count(make(21));
    let begin = time.monotonic();
    match io.read_text_once(h, "", 0) { ok(s, k) => Str.drop(s), error(s, code) => Str.drop(s) };
    let took = time.monotonic() - begin;
    texts(h, n - 1, least(most, took + k - k))
  }
}
proc watch(peak: Bool, s: i64, ns: i64) {
  let k = if peak { count(make(21)) } else { 0 };
  let b = word.store(word.store(Bytes.new(16, 0), 0, s), 8, ns);
  let code = match net.watch_once(b, 0) {
    ok(b) => { print_line($"ok {word.load(b, 0)} {word.load(b, 8)}"); Bytes.drop(b); 0 },
    error(b, code) => { print_line($"{code} {word.load(b, 0)} {word.load(b, 8)}"); Bytes.drop(b); k - k },
  };
  Unit.unit
}
proc main() {
  match io.stdin() {
    ok(h) => { print_line($"{us(bytes(h, 5, 1000000000))} {us(texts(h, 5, 1000000000))}"); match io.close(h) { ok => Unit.unit, error(code) => Unit.unit } },
    error(code) => print_line("no input"),
  };
  watch(false, 0, 1000000000);
  watch(true, 0, 1000000000);
  watch(false, 1, -1);
  watch(true, 1, -1);
  watch(false, -1, 5);
  watch(true, -1, 5)
}
"#;

/// A read of 0 bytes does not wait, so there is no rest before it. A time that is none is none after a peak, too, and stays as it was.
#[cfg(unix)]
#[test]
fn what_does_not_wait_or_is_wrong_has_no_rest() {
    let dir = TempDir::new("nothing");
    let exe = built(&dir, "nothing", &["import \"std/crypto/word.vow\";\nimport \"std/net.vow\";\n", TREES, NOTHING].concat());
    // The input stays open, and nothing comes.
    let mut child = started(&mut Command::new(&exe));
    let input = child.stdin.take().unwrap();
    let out = child.wait_with_output().unwrap();
    drop(input);
    let (stdout, stderr) = (String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    let lines: Vec<&str> = stdout.lines().collect();
    assert!(out.status.success() && lines.len() == 7, "{stdout}{stderr}");
    // A rest begins with a wait of 50 ms.
    let took: Vec<i64> = lines[0].split_whitespace().map(|x| x.parse().expect("numbers")).collect();
    assert!(took.iter().all(|us| *us < 45_000), "reads of nothing took {took:?} us");
    for pair in lines[1..].chunks(2) {
        assert_eq!(pair[0], pair[1], "without a peak, and after one");
    }
    assert_eq!(lines[2..].iter().step_by(2).copied().collect::<Vec<_>>(), ["22 0 1000000000", "22 1 -1", "22 -1 5"]);
}
