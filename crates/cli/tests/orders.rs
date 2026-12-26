//! `vow test --schedules` and `--order`: what it says about tests that are wrong in some orders of their threads, what runs that
//! way and what does not, and what it refuses. That all orders are tried and the mistakes found is in
//! `crates/lower/tests/schedule.rs`.

mod common;
use common::*;

use vow_lsp::json::{parse, Value};

const FILE: &str = "crates/cli/tests/orders/threads.vow";

fn test_with(args: &[&str]) -> Out {
    let file = root().join(FILE);
    vow(&[&["test", s(&file)], args].concat())
}

/// A program of its own in a file with this name.
fn test_of(name: &str, src: &str, args: &[&str]) -> Out {
    let dir = TempDir::new(name);
    let file = dir.path("t.vow");
    std::fs::write(&file, src).expect("write");
    let mut out = vow(&[&["test", s(&file)], args].concat());
    for text in [&mut out.stdout, &mut out.stderr] {
        *text = text.replace(s(&file), "t.vow");
    }
    out
}

/// The output without the name of the directory, and without times.
fn said(out: &Out) -> String {
    let text = out.stdout.replace(s(&root().join(FILE)), "threads.vow");
    let timeless = |l: &str| match (l.find(", after "), l.find(" s, with ")) {
        (Some(from), Some(to)) => format!("{}, after T{}", &l[..from], &l[to..]),
        _ => l.to_string(),
    };
    text.lines().map(|l| timeless(l) + "\n").collect()
}

/// The line on which `text` stands in the file, for the `n`th time.
fn line(text: &str, n: usize) -> usize {
    let file = std::fs::read_to_string(root().join(FILE)).expect("read");
    file.lines().enumerate().filter(|(_, l)| l.contains(text)).nth(n).unwrap_or_else(|| panic!("no {text}")).0 + 1
}

#[test]
fn a_deadlock_step_by_step() {
    let out = test_with(&["--schedules", "1000", "--filter", "two_ways"]);
    let (a, b, start) = (line("let a = shared.new", 0), line("let b = shared.new", 0), line("task.start(2, proc(i: i64) => if", 0));
    let (outer, call, inner) =
        (line("shared.use(i64, i64, Unit, from", 0), line("    add(to, n);", 0), line("shared.use(i64, i64, Unit, c", 0));
    let at = format!("(`shared.use` at threads.vow:{inner}, in `add` at threads.vow:{call}, in `shared.use` at threads.vow:{outer})");
    let want = format!(
        "FAIL threads.vow: test.two_ways: a deadlock: both threads wait for ever
       main                  thread 1
    1. starts thread 1       begins
    2. |                     takes cell 2
    3. takes cell 1          |
    4. takes cell 2: waits   |
    5. :                     takes cell 1: waits
       waits for cell 2      waits for cell 1

  cell 1 was made by main (`shared.new` at threads.vow:{a})
  cell 2 was made by main (`shared.new` at threads.vow:{b})
    1. main starts thread 1 (`task.start` at threads.vow:{start})
    2. thread 1 takes cell 2 (`shared.use` at threads.vow:{outer}, in `move` at threads.vow:{start})
    3. main takes cell 1 (`shared.use` at threads.vow:{outer}, in `move` at threads.vow:{start}, in `task.start` at threads.vow:{start})
    4. main takes cell 2 {at}, and has to wait
    5. thread 1 takes cell 1 {at}, and has to wait
  main waits for cell 2, which was taken by thread 1 in step 2 {at}
  thread 1 waits for cell 1, which was taken by main in step 3 {at}
  order 9, after T s, with 1 change of the thread, and none with fewer fails (3 tried)
  again: vow test threads.vow --filter test.two_ways --order 1:1
0 passed, 1 failed, 6 filtered out
"
    );
    assert_eq!((said(&out).as_str(), out.status), (want.as_str(), Some(1)));

    // The same for programs.
    let json = test_with(&["--schedules", "1000", "--filter", "two_ways", "--json"]);
    let doc = parse(&json.stdout).unwrap_or_else(|e| panic!("{e}: {}", json.stdout));
    let failed = doc.get("tests").items()[0].get("orders").get("failed");
    let drawing: Vec<&str> = failed.get("drawing").items().iter().filter_map(Value::as_str).collect();
    let drawn: Vec<&str> = want.lines().skip(1).take(7).map(|l| &l[2..]).collect();
    assert_eq!(drawing, drawn);
    let threads: Vec<_> = failed.get("threads").items().iter().filter_map(Value::as_int).collect();
    assert_eq!(threads, [0, 1]);
    let steps = failed.get("steps").items().iter();
    let steps: Vec<_> = steps
        .map(|s| (s.get("thread").as_int(), s.get("does").as_str().unwrap(), s.get("waits").as_bool().unwrap(), s.get("starts").as_int()))
        .collect();
    let want_steps = [
        (Some(0), "starts thread 1", false, Some(1)),
        (Some(1), "takes cell 2", false, None),
        (Some(0), "takes cell 1", false, None),
        (Some(0), "takes cell 2: waits", true, None),
        (Some(1), "takes cell 1: waits", true, None),
    ];
    assert_eq!(steps, want_steps);

    // The line that it prints does that again, and other numbers are another order.
    let again = said(&test_with(&["--filter", "test.two_ways", "--order", "1:1"]));
    let story = |t: &str| t.lines().filter(|l| !l.contains(" tried)")).map(String::from).collect::<Vec<_>>();
    assert_eq!(story(&again), story(&want));
    let out = test_with(&["--filter", "test.two_ways", "--order", "0"]);
    assert_eq!(
        (said(&out).as_str(), out.status),
        (
            "ok   threads.vow: test.two_ways (this order)\n1 passed, 6 filtered out\n".replace("1 passed,", "1 passed, 0 failed,").as_str(),
            Some(0)
        )
    );
}

/// What runs in many orders, and what as it always does.
#[test]
fn each_test_in_its_way() {
    let out = test_with(&["--schedules", "500", "--cases", "20"]);
    let lines: Vec<String> =
        said(&out).lines().filter(|l| l.starts_with("ok ") || l.starts_with("FAIL")).map(|l| l.replace("threads.vow: test.", "")).collect();
    let want = [
        "FAIL two_ways: a deadlock: both threads wait for ever",
        "ok   one_way (all 4 orders)",
        "FAIL not_closed: a deadlock: both threads wait for ever",
        // Files, but those of a fake.
        "FAIL a_file: returned false",
        "ok   a_file_of_one_thread (the only order)",
        "ok   no_threads",
        "ok   with_a_parameter (20 cases)",
    ];
    assert_eq!(lines, want, "{}", out.stderr);
    // Without the option each runs once, and may find nothing.
    let out = test_with(&["--filter", "one_way", "--no-cache"]);
    assert_eq!(said(&out).lines().next(), Some("ok   threads.vow: test.one_way"));
}

/// The mistakes that people make, of which docs/THREADS.md, section 8, has a table: each is found, in few orders and with as few
/// changes of the thread as it needs.
#[test]
fn six_mistakes() {
    let file = root().join("crates/cli/tests/orders/mistakes.vow");
    let start = std::time::Instant::now();
    let out = vow(&["test", s(&file), "--schedules", "1000", "--json"]);
    assert_eq!(out.status, Some(1), "{}", out.stderr);
    // Not one of them by waiting for the limit of 30 s.
    assert!(start.elapsed() < std::time::Duration::from_secs(29), "{:?}", start.elapsed());
    let want = [
        ("two_cells", "a deadlock: both threads wait for ever", 1),
        ("only_its_reader", "a deadlock: the only thread that is left waits for ever", 0),
        ("not_closed", "a deadlock: both threads wait for ever", 0),
        ("lost_wake_up", "a deadlock: both threads wait for ever", 1),
        ("check_then_act", "returned false", 1),
        ("two_steps", "returned false", 1),
    ];
    let tests: Vec<&str> = out.stdout.split("{\"file\":").skip(1).collect();
    assert_eq!(tests.len(), want.len(), "{}", out.stdout);
    for (text, (name, reason, changes)) in tests.into_iter().zip(want) {
        for part in [format!("\"test.{name}\""), format!("\"reason\":\"{reason}\""), format!("\"changes\":{changes},")] {
            assert!(text.contains(&part), "{name}: no {part}\n{text}");
        }
    }
}

#[test]
fn what_a_program_reads() {
    let out = test_with(&["--schedules", "1000", "--filter", "test.not_closed", "--json"]);
    vow_cli::json::parse(&out.stdout).expect("JSON");
    let text = &out.stdout;
    for part in [
        "\"passed\":0,\"failed\":1",
        "\"reason\":\"a deadlock: both threads wait for ever\"",
        "\"orders\":{\"orders\":1,\"all\":false",
        "\"steps\":[{\"number\":1,\"thread\":0,\"does\":\"starts thread 1\",\"waits\":false,\"starts\":1,\"text\":\"main starts thread 1 (`spawn` at threads.vow:",
        "\"order\":\"0\"",
        "main waits for a value in channel 2; nobody has sent, and it is not closed (`chan.recv` at threads.vow:",
    ] {
        assert!(text.contains(part), "{part}\n{text}");
    }
}

/// `E5070`, with the way there; and nothing of that test runs.
#[test]
fn the_outside_world() {
    let src = "import \"std/task.vow\";
import \"std/fs.vow\";
proc size(ref name: Str) -> i64 { match fs.read(name) { ok(s) => { let n = Str.len(s); Str.drop(s); n }, error(code) => 0 } }
proc test.sizes() -> Bool {
  vec.drop(i64, task.all(i64, 2, 2, proc(i: i64) => size(\"a\")));
  true
}
proc test.signal() -> Bool {
  let s = task.new();
  task.on_signals(s);
  task.drop(s);
  true
}
proc test.apart() -> Bool { size(\"none\") == 0 }
";
    let out = test_of("outside", src, &["--schedules", "10"]);
    assert_eq!(out.status, Some(1));
    for part in [
        "t.vow:3:41: error[E5070]: `test.sizes` cannot run in many orders: it reaches the outside world (read-files) through `fs.open_with`",
        "test.sizes -> size -> fs.read -> fs.open -> fs.open_with",
        "`test.signal` cannot run in many orders: it reaches the outside world (signals or files) through `task.on_signals`",
    ] {
        assert!(out.stderr.contains(part), "{part}\n{}", out.stderr);
    }
    // Without threads there are no orders, so that one may read files.
    assert!(out.stdout.contains("ok   t.vow: test.apart\n"), "{}", out.stdout);
}

/// The time for a test ends the search, one with an order for each thread and no end does not run for ever, and what an order printed
/// is there when it fails.
#[test]
fn limits_and_output() {
    let src = "import \"std/task.vow\";
proc test.long() -> Bool {
  let c = shared.new(i64, 0);
  task.start(4, proc(i: i64) => loop (n: i64 = 40) -> Unit {
    if n == 0 { break(Unit.unit) } else {
      shared.use(i64, Unit, Unit, c, Unit.unit, proc(t: i64, u: Unit) => shared.Did.did(i64, Unit, t + 1, Unit.unit));
      continue(n - 1)
    }
  });
  shared.drop(i64, c, proc(n: i64) => Unit.unit);
  true
}
proc test.endless() -> Bool {
  let c = shared.new(i64, 0);
  task.start(2, proc(i: i64) => loop () -> Unit {
    if shared.read(i64, Unit, i64, c, Unit.unit, proc(ref t: i64, u: Unit) => t) < 0 { break(Unit.unit) } else { continue() }
  });
  shared.drop(i64, c, proc(n: i64) => Unit.unit);
  true
}
proc test.busy() -> Bool {
  task.start(2, proc(i: i64) => loop (n: i64 = 0) -> Unit { if n < 0 { break(Unit.unit) } else { continue(i64.and(n + i, 1023)) } });
  true
}
proc test.says() -> Bool {
  let s = task.new();
  task.start(2, proc(i: i64) => { let n = task.ticket(s); io.print_i64(10 * i + n) });
  let n = task.ticket(s);
  task.drop(s);
  n == 3
}
";
    let out = test_of("limits", src, &["--schedules", "1000000", "--timeout", "2", "--filter", "long"]);
    let line = out.stdout.lines().next().unwrap_or("");
    assert!(line.starts_with("ok   t.vow: test.long (") && line.ends_with(" s, not all)"), "{line}");
    let out = test_of("limits", src, &["--schedules", "3", "--shrink", "0", "--filter", "endless"]);
    assert!(
        out.stdout.starts_with("FAIL t.vow: test.endless: no end after 100000 operations on channels, cells and tokens\n"),
        "{}",
        out.stdout
    );
    assert!(out.stdout.contains("more steps\n") && out.stdout.lines().count() < 80, "{}", out.stdout);
    // One that computes for ever never comes to an operation, so nothing but the clock ends it.
    let start = std::time::Instant::now();
    let out = test_of("limits", src, &["--schedules", "3", "--timeout", "1", "--filter", "busy"]);
    assert!(out.stdout.starts_with("FAIL t.vow: test.busy: timed out after 1 s in the interpreter\n"), "{}", out.stdout);
    assert!(start.elapsed() < std::time::Duration::from_secs(20), "{:?}", start.elapsed());
    let out = test_of("limits", src, &["--schedules", "3", "--filter", "says"]);
    assert!(out.stdout.contains("\n  stdout:\n  | 10\n  | 1\n"), "{}", out.stdout);
}

#[test]
fn options_that_make_no_sense() {
    for (args, message) in [
        (&["--schedules", "0"][..], "--schedules needs a number from 1 to 1000000000, not `0`"),
        (&["--order", "x"], "--order needs what a failed test printed, such as `3:1,7:2`, not `x`"),
        (&["--order", "3:1"], "--order runs one test with threads: name it with --filter"),
        (&["--order", "3:1", "--filter", "no_threads"], "--order runs one test with threads: name it with --filter"),
        (&["--order", "3:1", "--filter", "with_a_parameter"], "--order runs one test with threads: name it with --filter"),
    ] {
        let out = test_with(args);
        assert_eq!(out.status, Some(2), "{args:?}: {}", out.stdout);
        assert!(out.stderr.contains(message), "{args:?}: {}", out.stderr);
    }
}
