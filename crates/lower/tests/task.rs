//! `std/task.vow` in the reference interpreter and in WebAssembly, in many orders of the threads. Every order
//! must give the same result, end, and leave no block behind. (On real threads: `crates/cli/tests/parallel.rs`.)

mod common;
use common::race::End;
use common::*;
use vow_backend::{Exit, Interpreter};
use vow_lower::runtime::{LIVE_BLOCKS, LIVE_BYTES};

const PRELUDE: &str = "
proc free(s: Str) -> Unit { Str.drop(s) }
proc none(x: i64) -> Unit { Unit.unit }
proc line(n: i64) -> Unit { io.print_i64(n) }
";

const LIBRARY: [&str; 10] = [
    "std/option.vow",
    "std/vec.vow",
    "std/chan.vow",
    "std/shared.vow",
    "std/deque.vow",
    "std/text.vow",
    "std/io.vow",
    "std/time.vow",
    "std/random.vow",
    "std/task.vow",
];

fn files(body: &str) -> Vec<&str> {
    LIBRARY.into_iter().chain([body]).collect()
}

fn program(src: &str) -> vow_ir::Program {
    let body = format!("{PRELUDE}{src}");
    let env = check_files(&files(&body)).unwrap_or_else(|d| panic!("check failed: {d:#?}"));
    vow_lower::lower(&env).unwrap_or_else(|d| panic!("lower failed: {d:#?}"))
}

/// The program prints `want` and frees everything in each of `n` orders.
fn in_all_orders(name: &str, n: u64, src: &str, want: &str) {
    let p = program(src);
    for seed in 0..n {
        let mut it = Interpreter::new(&p).expect("valid program");
        it.set_schedule(seed);
        let exit = it.run_main().unwrap_or_else(|e| panic!("{name}, order {seed}: {e}"));
        let (blocks, bytes) = (word(it.memory(), LIVE_BLOCKS), word(it.memory(), LIVE_BYTES));
        let out = String::from_utf8_lossy(it.output()).into_owned();
        assert_eq!((&*out, exit, blocks, bytes), (want, Exit::Return(0), 0, 0), "{name}, order {seed}");
    }
    for (seed, run) in race_runs(&p, n / 2).into_iter().enumerate() {
        assert_eq!(run, (End::Returned(0), want.to_string(), 0, 0), "{name}, order {seed} in WebAssembly");
    }
    in_planned_orders(name, &files(&format!("{PRELUDE}{src}")), 20 * n, want);
}

/// A child is stopped with its parent, also one made later, and a parent not with its child.
#[test]
fn stopping_goes_down() {
    let src = "
proc show(ref s: task.Stop) -> Unit { line(if task.stopped(s) { 1 } else { 0 }) }
proc main() -> i64 {
  let a = task.new();
  let b = task.child(a);
  let c = task.child(b);
  let d = task.child(a);
  let e = task.share(b);
  task.stop(b);
  show(a); show(b); show(c); show(d); show(e);
  // The parent goes first, but its children still belong to it.
  let f = task.share(a);
  task.drop(a);
  task.stop(f);
  task.stop(f);
  show(d);
  let g = task.child(f);
  show(g);
  task.drop(f); task.drop(b); task.drop(e); task.drop(g); task.drop(d); task.drop(c);
  // A token goes that nobody else has, with a child that is still there.
  let p = task.new();
  let q = task.child(p);
  let r = task.child(q);
  task.drop(q);
  task.stop(p);
  task.drop(p);
  show(r);
  task.drop(r);
  0
}";
    in_all_orders("stopping goes down", 4, src, "0\n1\n1\n0\n1\n1\n1\n1\n");
}

/// Everybody who waits is woken, for a token of their own or a child of it, and what was sent is not lost.
#[test]
fn stopping_wakes() {
    let src = "
proc receiver(r: chan.Receiver(Str), s: task.Stop, out: chan.Sender(i64)) -> Unit {
  let n = loop (n: i64 = 0) -> i64 {
    match task.recv(Str, r, s) { got(x) => { Str.drop(x); continue(n + 1) } stopped => break(n), closed => break(n + 1000) }
  };
  chan.finish(Str, r, free);
  task.drop(s);
  let sent = chan.put(i64, out, n);
  chan.close(i64, out)
}
proc sender(c: chan.Sender(Str), s: task.Stop, out: chan.Sender(i64)) -> Unit {
  let n = loop (n: i64 = 0) -> i64 {
    match task.send(Str, c, s, Str.from_i64(n)) { sent => continue(n + 1), stopped(x) => { Str.drop(x); break(n) } refused(x) => { Str.drop(x); break(n) } }
  };
  chan.close(Str, c);
  task.drop(s);
  let sent = chan.put(i64, out, 0 - n);
  chan.close(i64, out)
}
proc sleeper(s: task.Stop, out: chan.Sender(i64)) -> Unit {
  task.wait(s);
  task.drop(s);
  let sent = chan.put(i64, out, 0);
  chan.close(i64, out)
}
proc main() -> i64 {
  let s = task.new();
  let ends(c, r) = chan.new(Str, 1);
  let ends(out, all) = chan.new(i64, 1);
  // Nothing is ever sent into this one.
  let ends(quiet, still) = chan.new(Str, 1);
  spawn receiver(still, task.child(s), chan.clone_sender(i64, out));
  spawn receiver(chan.clone_receiver(Str, r), task.share(s), chan.clone_sender(i64, out));
  spawn receiver(chan.clone_receiver(Str, r), task.child(s), chan.clone_sender(i64, out));
  spawn sender(c, task.child(s), chan.clone_sender(i64, out));
  spawn sleeper(task.child(s), out);
  task.stop(s);
  let n = loop (n: i64 = 0) -> i64 { match chan.recv(i64, all) { closed => break(n), got(x) => continue(n + x) } };
  chan.drop(i64, all);
  // What is left was sent and not received.
  let left = loop (r: chan.Receiver(Str) = r, k: i64 = 0) -> i64 {
    match chan.stop(Str, r) { stopped => break(k), left(x, r) => { Str.drop(x); continue(r, k + 1) } }
  };
  // One of the receivers may have seen that the only sender went.
  let gone = n + left;
  line(if gone == 0 { 0 } else if gone == 1000 { 0 } else if gone == 2000 { 0 } else { gone });
  chan.close(Str, quiet);
  task.drop(s);
  0
}";
    in_all_orders("stopping wakes", 200, src, "0\n");
}

/// One value wakes one thread. When that is the one that is stopped, another must not sleep on beside the value.
#[test]
fn no_value_is_left_behind() {
    let src = "
proc impatient(r: chan.Receiver(i64), s: task.Stop, out: chan.Sender(i64)) -> Unit {
  let n = match task.recv(i64, r, s) { got(x) => x, stopped => 0, closed => 0 };
  chan.drop(i64, r);
  task.drop(s);
  let sent = chan.put(i64, out, n);
  chan.close(i64, out)
}
proc patient(r: chan.Receiver(i64), out: chan.Sender(i64)) -> Unit {
  let n = loop (n: i64 = 0) -> i64 { match chan.recv(i64, r) { closed => break(n), got(x) => if n + x == 7 { break(7) } else { continue(n + x) } } };
  chan.drop(i64, r);
  let sent = chan.put(i64, out, n);
  chan.close(i64, out)
}
proc main() -> i64 {
  let s = task.new();
  let ends(c, r) = chan.new(i64, 2);
  let ends(out, all) = chan.new(i64, 2);
  spawn impatient(chan.clone_receiver(i64, r), task.share(s), chan.clone_sender(i64, out));
  spawn patient(r, out);
  let a = chan.put(i64, c, 7);
  task.stop(s);
  // The value reaches one of the two although the channel stays open: nothing closes it before.
  let first = match chan.recv(i64, all) { got(x) => x, closed => 100 };
  chan.close(i64, c);
  let sum = loop (n: i64 = first) -> i64 { match chan.recv(i64, all) { closed => break(n), got(x) => continue(n + x) } };
  chan.drop(i64, all);
  task.drop(s);
  line(sum);
  0
}";
    in_all_orders("no value is left behind", 400, src, "7\n");
}

/// Waiting ends at a deadline: the interpreter's clock goes on when nobody can run.
#[test]
fn deadlines() {
    let src = "
proc main() -> i64 {
  let s = task.new_for(1000000000000);
  let ends(c, r) = chan.new(i64, 1);
  let start = time.monotonic();
  // An hour passes, and the token is still good.
  line(if task.sleep(s, 100000000000) { 1 } else { 0 });
  let quick = task.child_for(s, 1000000);
  line(match task.recv(i64, r, quick) { stopped => 2, closed => 0, got(x) => x });
  line(if task.stopped(s) { 0 } else { 3 });
  let long = task.child_for(s, 9000000000000000000);
  let full = chan.put(i64, c, 5);
  line(match task.send(i64, c, long, 6) { stopped(x) => x, sent => 0, refused(x) => 0 });
  line(if task.sleep(long, 1) { 0 } else { 4 });
  let took = time.monotonic() - start;
  line(if 1000000000000 <= took { if took < 1010000000000 { 5 } else { took } } else { took });
  line(task.within(i64, 1000000, s, proc(ref s: task.Stop) => { task.wait(s); 6 }));
  task.drop(s); task.drop(quick); task.drop(long);
  chan.close(i64, c);
  chan.drop(i64, r);
  0
}";
    let p = program(src);
    for seed in 0..20 {
        let mut it = Interpreter::new(&p).expect("valid program");
        it.set_schedule(seed);
        let exit = it.run_main().unwrap_or_else(|e| panic!("order {seed}: {e}"));
        let left = word(it.memory(), LIVE_BLOCKS);
        assert_eq!((&*String::from_utf8_lossy(it.output()), exit, left), ("1\n2\n3\n6\n4\n5\n6\n", Exit::Return(0), 0), "order {seed}");
    }
}

/// What the calls borrow is there until all of them have returned.
#[test]
fn threads_borrow() {
    let src = "
proc main() -> i64 {
  let text = Str.from_i64(12345);
  let ends(c, r) = chan.new(i64, 2);
  let sum = shared.new(i64, 0);
  task.start(4, proc(i: i64) => {
    let n = Str.len(text) * (i + 1);
    let u = shared.use(i64, i64, Unit, sum, n, proc(s: i64, n: i64) => shared.Did.did(i64, Unit, s + n, Unit.unit));
    u
  });
  line(shared.read(i64, i64, i64, sum, 0, proc(ref s: i64, k: i64) => s + k));
  Str.drop(text);
  // None, and one, which is this thread.
  task.start(0, proc(i: i64) => line(100));
  task.start(0 - 5, proc(i: i64) => line(100));
  task.start(1, proc(i: i64) => line(i));
  shared.drop(i64, sum, none);
  chan.close(i64, c);
  chan.drop(i64, r);
  0
}";
    in_all_orders("threads borrow", 100, src, "50\n0\n");
}

/// A cell that somebody keeps for long, and one who does not wait that long.
#[test]
fn a_cell_with_a_token() {
    let src = "
proc main() -> i64 {
  let c = shared.new(Str, Str.from_i64(1));
  let s = task.new();
  let ends(go, wait) = chan.new(Unit, 1);
  let ends(back, done) = chan.new(Unit, 1);
  task.start(2, proc(i: i64) => if i == 0 {
    shared.use(Str, Unit, Unit, c, Unit.unit, proc(x: Str, u: Unit) => {
      let sent = chan.put(Unit, go, Unit.unit);
      match chan.recv(Unit, done) { got(u) => u, closed => u }
      shared.Did.did(Str, Unit, x, Unit.unit)
    })
  } else {
    match chan.recv(Unit, wait) { got(u) => u, closed => Unit.unit }
    let quick = task.child(s);
    task.stop(quick);
    match task.use(Str, Str, Unit, c, quick, Str.from_i64(23), proc(x: Str, y: Str) => { Str.drop(x); shared.Did.did(Str, Unit, y, Unit.unit) }) {
      stopped(y) => { line(Str.len(y)); Str.drop(y) }
      used(u) => line(100),
    }
    task.drop(quick);
    let sent = chan.put(Unit, back, Unit.unit);
    match task.read(Str, i64, i64, c, s, 7, proc(ref x: Str, k: i64) => Str.len(x) + k) { stopped(k) => line(100), used(n) => line(n) }
  });
  chan.close(Unit, go); chan.drop(Unit, wait);
  chan.close(Unit, back); chan.drop(Unit, done);
  shared.drop(Str, c, free);
  task.drop(s);
  0
}";
    in_all_orders("a cell with a token", 100, src, "2\n8\n");
}

/// The results are in the order of the numbers, whoever was first, and each call happens once.
#[test]
fn all_in_order() {
    let src = "
proc main() -> i64 {
  let v = task.all(Str, 5, 3, proc(i: i64) => Str.from_i64(10 * i));
  vec.each(Str, v, proc(i: i64, ref x: Str) => { io.print_str(x); io.print_str(\" \") });
  line(vec.len(Str, v));
  vec.free_all(Str, v, fn(s: Str) => Str.drop(s));
  let nil = task.all(Str, 0, 3, proc(i: i64) => Str.from_i64(i));
  line(vec.len(Str, nil));
  vec.free_all(Str, nil, fn(s: Str) => Str.drop(s));
  // A limit that makes no sense is 1.
  let one = task.all(i64, 3, 0 - 7, proc(i: i64) => i);
  line(vec.fold(i64, i64, one, 0, fn(a: i64, ref x: i64) => a * 10 + x));
  let sum = shared.new(i64, 0);
  let s = task.new();
  let whole = task.each(i64, one, 2, s, proc(i: i64, ref x: i64) =>
    shared.use(i64, i64, Unit, sum, i + x, proc(s: i64, n: i64) => shared.Did.did(i64, Unit, s + n, Unit.unit)));
  line(if whole { shared.read(i64, i64, i64, sum, 0, proc(ref s: i64, k: i64) => s + k) } else { 100 });
  task.stop(s);
  line(if task.each(i64, one, 2, s, proc(i: i64, ref x: i64) => line(100)) { 100 } else { 9 });
  task.drop(s);
  shared.drop(i64, sum, none_of);
  vec.drop(i64, one);
  0
}";
    let src = src.replace("none_of", "none");
    in_all_orders("all in order", 60, &src, "0 10 20 30 40 5\n0\n12\n6\n9\n");
}

/// The first error in time stops the others, which wait for something that never comes, and is the result.
#[test]
fn all_ok_and_first_ok() {
    let src = "
proc drop(r: task.Result(Str, Str)) -> Unit { match r { ok(s) => Str.drop(s), error(s) => Str.drop(s) } }
proc show(r: task.Result(vec.Vec(Str), Str)) -> Unit {
  match r {
    ok(v) => { vec.each(Str, v, proc(i: i64, ref x: Str) => io.print_str(x)); line(vec.len(Str, v)); vec.free_all(Str, v, fn(s: Str) => Str.drop(s)) }
    error(e) => { io.print_str(e); line(0); Str.drop(e) }
  }
}
proc main() -> i64 {
  let s = task.new();
  show(task.all_ok(Str, Str, 4, 3, s, proc(i: i64, ref s: task.Stop) => task.Result.ok(Str, Str, Str.from_i64(i)), drop));
  show(task.all_ok(Str, Str, 4, 4, s, proc(i: i64, ref s: task.Stop) =>
    if i == 2 { task.Result.error(Str, Str, \"two\") } else { task.wait(s); task.Result.error(Str, Str, \"stopped\") }, drop));
  line(if task.stopped(s) { 100 } else { 1 });
  // The one that succeeds stops the others; without one it is the first error.
  match task.first_ok(Str, Str, 3, 3, s, proc(i: i64, ref s: task.Stop) =>
    if i == 1 { task.Result.ok(Str, Str, \"one\") } else if i == 0 { task.Result.error(Str, Str, \"bad\") } else { task.wait(s); task.Result.ok(Str, Str, \"late\") }, drop) {
    ok(x) => { io.print_str(x); Str.drop(x) }
    error(x) => { io.print_str(x); Str.drop(x) }
  }
  match task.first_ok(Str, Str, 3, 1, s, proc(i: i64, ref s: task.Stop) => task.Result.error(Str, Str, Str.from_i64(i + 7)), drop) {
    ok(x) => { io.print_str(x); Str.drop(x) }
    error(x) => { io.print_str(x); Str.drop(x) }
  }
  let r = task.race(Str, 4, s, proc(i: i64, ref s: task.Stop) => if i == 3 { \"three\" } else { task.wait(s); \"late\" }, free);
  io.print_str(r);
  Str.drop(r);
  task.drop(s);
  0
}";
    in_all_orders("all ok and first ok", 100, src, "01234\ntwo0\n1\none7three");
}

/// Jobs that add jobs: every number below 2^4 once, from 1 on. And one that is stopped, whose jobs are given back.
#[test]
fn a_queue() {
    let src = "
type Job : Own { job(n: i64, text: Str) } derive (free)
fn job(n: i64) -> Job { Job.job(n, Str.from_i64(n)) }
proc free_job(j: Job) -> Unit { Job.free(j) }
proc main() -> i64 {
  let s = task.new();
  let sum = shared.new(i64, 0);
  let whole = task.jobs(Job, vec.push(Job, vec.new(Job), job(1)), 3, s, proc(j: Job, ref q: task.Queue(Job)) => {
    let n = j.n;
    Job.free(j);
    let u = shared.use(i64, i64, Unit, sum, n, proc(s: i64, n: i64) => shared.Did.did(i64, Unit, s + n, Unit.unit));
    if n < 8 { task.add(Job, q, job(2 * n)); task.add(Job, q, job(2 * n + 1)) }
  }, free_job);
  line(if whole { 1 } else { 0 });
  line(shared.read(i64, i64, i64, sum, 0, proc(ref s: i64, k: i64) => s + k));
  let empty = task.jobs(Job, vec.new(Job), 3, s, proc(j: Job, ref q: task.Queue(Job)) => Job.free(j), free_job);
  line(if empty { 1 } else { 0 });
  let whole = task.jobs(Job, vec.push(Job, vec.new(Job), job(1)), 3, s, proc(j: Job, ref q: task.Queue(Job)) => {
    task.stop(s); task.add(Job, q, job(2)); task.add(Job, q, j)
  }, free_job);
  line(if whole { 1 } else { 0 });
  task.drop(s);
  shared.drop(i64, sum, none);
  0
}";
    in_all_orders("a queue", 100, src, "1\n120\n1\n0\n");
}

/// Tries again after waits that grow, and gives up; beats that are not late, and leaves out what it missed.
#[test]
fn again_and_again() {
    let src = "
proc drop(e: Str) -> Unit { Str.drop(e) }
proc second(ns: i64) -> i64 { i64.div(ns, 1000000000, auto) }
proc main() -> i64 {
  let s = task.new();
  let start = time.monotonic();
  let how = task.Again.again(5, 8000000000, 20000000000);
  match task.retry(i64, Str, s, how, proc(i: i64, ref s: task.Stop) => if i == 3 { task.Result.ok(i64, Str, i) } else { task.Result.error(i64, Str, Str.from_i64(i)) },
    proc(ref e: Str) => true, drop) { ok(n) => line(n), error(e) => { Str.drop(e); line(100) } }
  // Between a half and all of 8 + 16 + 20 seconds.
  let took = second(time.monotonic() - start);
  line(if 21 < took { if took < 46 { 1 } else { took } } else { took });
  match task.retry(i64, Str, s, how, proc(i: i64, ref s: task.Stop) => task.Result.error(i64, Str, Str.from_i64(i)), proc(ref e: Str) => true, drop) {
    ok(n) => line(100), error(e) => { io.print_str(e); line(0); Str.drop(e) }
  }
  match task.retry(i64, Str, s, how, proc(i: i64, ref s: task.Stop) => task.Result.error(i64, Str, Str.from_i64(i)), proc(ref e: Str) => false, drop) {
    ok(n) => line(100), error(e) => { io.print_str(e); line(0); Str.drop(e) }
  }
  let start = time.monotonic();
  let short = task.child_for(s, 100000000000);
  task.every(short, 10000000000, proc(i: i64) => {
    io.print_i64(i);
    let u = if i == 2 { task.sleep(s, 25000000000) } else { true };
    Unit.unit
  });
  line(second(time.monotonic() - start));
  task.drop(short);
  task.stop(s);
  match task.retry(i64, Str, s, how, proc(i: i64, ref s: task.Stop) => task.Result.error(i64, Str, Str.from_i64(i)), proc(ref e: Str) => true, drop) {
    ok(n) => line(100), error(e) => { io.print_str(e); line(0); Str.drop(e) }
  }
  task.drop(s);
  0
}";
    let p = program(src);
    for seed in 0..10 {
        let mut it = Interpreter::new(&p).expect("valid program");
        it.set_schedule(seed);
        let exit = it.run_main().unwrap_or_else(|e| panic!("order {seed}: {e}"));
        let left = word(it.memory(), LIVE_BLOCKS);
        // The beats 3 and 4 came while 2 was running, and are not made up for.
        let want = "3\n1\n40\n00\n0\n1\n2\n5\n6\n7\n8\n100\n00\n";
        assert_eq!((&*String::from_utf8_lossy(it.output()), exit, left), (want, Exit::Return(0), 0), "order {seed}");
    }
}

/// What a group borrows is not kept beyond it, and a token is not given back while somebody has it: the ways to try, each
/// refused when the program is checked or built.
#[test]
fn nothing_borrowed_leaves_a_group() {
    let refused = |body: &str, code: &str| {
        let src = format!(
            "{PRELUDE}
proc call(run: proc(i: i64) -> Unit) -> Unit {{ run(1) }}
proc later(run: proc(i: i64) -> Unit) -> Unit {{ spawn call(run); }}
proc give(s: task.Stop) -> Unit {{ task.drop(s) }}
proc main() -> i64 {{
  let s = Str.concat(\"a\", \"b\");
  let t = task.new();
  {body}
  0
}}"
        );
        let with_fun: Vec<&str> = [&LIBRARY[..], &["std/fun.vow", &src]].concat();
        let found = match check_files(&with_fun) {
            Err(d) => d,
            Ok(env) => vow_lower::lower(&env).err().unwrap_or_else(|| panic!("not refused: {body}")),
        };
        assert!(found.iter().any(|d| d.code == code), "{body}\n{found:#?}");
    };
    let end = "task.drop(t); Str.drop(s);";
    // By a thread that goes on. (What has no body, as `task.threads`, takes no function that borrows; that is what `task.start` is for.)
    refused(&format!("task.start(2, proc(i: i64) => later(proc(k: i64) => io.print_str(s))); {end}"), "E2521");
    refused(&format!("task.start(2, proc(i: i64) => {{ spawn call(proc(k: i64) => io.print_str(s)); }}); {end}"), "E2533");
    refused(&format!("task.threads(2, proc(i: i64) => later(proc(k: i64) => {{ task.stop(t) }})); {end}"), "E2509");
    // In a result.
    refused(
        &format!(
            "let v = task.all(fun.Proc(i64, Unit), 2, 2, proc(i: i64) => fun.new(Unit, i64, Unit, Unit.unit, proc(ref u: Unit, k: i64) => io.print_str(s), proc(u: Unit) => Unit.unit));
  vec.drain(fun.Proc(i64, Unit), v, proc(f: fun.Proc(i64, Unit)) => fun.drop(i64, Unit, f)); {end}"
        ),
        "E2509",
    );
    refused(&format!("let c = task.within(task.Stop, 5, t, proc(ref u: task.Stop) => u); task.drop(c); {end}"), "E2505");
    // Two calls would free the same thing.
    refused(&format!("task.start(2, proc(i: i64) => free(s)); {}", "task.drop(t);"), "E2509");
    refused("task.start(2, proc(i: i64) => task.drop(t)); Str.drop(s);", "E2509");
    // The token goes while another branch, or the group, waits with it.
    refused("par let a = task.wait(t), b = give(t); Str.drop(s);", "E2532");
    refused("let f: proc(i: i64) -> Unit = proc(i: i64) => task.wait(t); give(t); task.start(2, f); Str.drop(s);", "E2520");
    refused(&format!("give(t); task.start(2, proc(i: i64) => task.wait(t)); {end}"), "E2501");
}

/// A thread that waits for a time goes on after it, also when all the others are calls that nobody has begun.
#[test]
fn time_passes_while_calls_wait_to_begin() {
    let src = "
proc nap(ref s: task.Stop, n: i64) -> i64 { if task.sleep(s, n) { n } else { 0 } }
proc main() -> i64 {
  let s = task.new();
  par let a = nap(s, 5), b = nap(s, 7), c = nap(s, 9);
  task.drop(s);
  line(a + b + c);
  0
}";
    in_planned_orders("naps", &files(&format!("{PRELUDE}{src}")), 200, "21\n");
}

/// Threads look at parts of what the one that started them owns, and it frees that when they are done.
#[test]
fn threads_look_at_views() {
    let src = "
type Both : Own { both(a: Str, b: Str) }
fn second(ref b: Both) -> ref Str { b.b }
proc nap(ref s: task.Stop, ref p: text.Part) -> i64 { if task.sleep(s, text.part_len(p)) { text.part_len(p) } else { 0 } }
proc main() -> i64 {
  let x = Both.both(Str.concat(\"ab\", \"c\"), Str.concat(\"one two\", \" three\"));
  let p = text.part(second(x), 4, 13);
  let v = task.all(i64, 4, 2, proc(i: i64) => text.part_len(text.part_of(p, i, 9)) * 10 + (if text.part_byte(p, i) == 'o' { 1 } else { 0 }));
  let n = loop (i: i64 = 0, n: i64 = 0) -> i64 where 0 <= i { if i < vec.len(v) { continue(i + 1, n * 100 + v[i]) } else { break(n) } };
  vec.drop(v);
  line(n);
  let s = task.new();
  par let a = nap(s, p), b = nap(s, text.part_of(p, 0, 3));
  task.drop(s);
  let both(k, l) = x;
  Str.drop(k); Str.drop(l);
  line(a * 10 + b);
  0
}";
    in_all_orders("views", 60, src, "90807160\n93\n");
    // Not when a thread goes on after it.
    let refused = |body: &str, code: &str| {
        let src = format!("{PRELUDE}proc look(ref p: text.Part) -> Unit {{ line(text.part_len(p)) }}\nproc main() -> i64 {{ let x = Str.concat(\"a\", \"b\"); let p = text.whole(x); {body} 0 }}");
        let found = match check_files(&files(&src)) {
            Err(d) => d,
            Ok(env) => vow_lower::lower(&env).err().unwrap_or_else(|| panic!("not refused: {body}")),
        };
        assert!(found.iter().any(|d| d.code == code), "{body}\n{found:#?}");
    };
    refused("spawn look(p); Str.drop(x);", "E2538");
    refused("Str.drop(x); task.start(2, proc(i: i64) => look(p));", "E2501");
    refused("par let a = look(p), b = free(x);", "E2532");
}
