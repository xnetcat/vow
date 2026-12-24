//! Programs in many orders of their threads, each decided completely (`vow_backend::schedule`): the mistakes that
//! people make are found, the same programs without them pass, all orders of small ones are tried, and the same
//! choices are the same run.

mod common;
use common::*;
use std::collections::BTreeSet;
use std::time::Duration;
use vow_backend::schedule::{every_order, explore, replay, End, Explored, Limits, Ran, Settings, What};
use vow_lower::Site;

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

const LIMITS: Limits = Limits { memory: 1 << 28, fuel: 50_000_000, steps: 20_000, time: Duration::from_secs(60) };

fn settings(orders: u64) -> Settings {
    Settings { orders, seed: 0, time: Duration::from_secs(60), shrink: Duration::from_secs(20), limits: LIMITS }
}

struct Lowered {
    program: vow_ir::Program,
    sites: Vec<Site>,
    text: String,
}

/// The number of files before the program: `builtins.vow`, `std.vow`, `eq.vow` and [`LIBRARY`].
const BEFORE: u32 = 3 + LIBRARY.len() as u32;

/// The program whose test is `proc test.it() -> Bool`; it returns 1 when that is true.
fn lowered(src: &str) -> Lowered {
    let files: Vec<&str> = LIBRARY.into_iter().chain([src]).collect();
    let env = check_files(&files).unwrap_or_else(|d| panic!("check failed: {d:#?}"));
    let (program, sites) = vow_lower::lower_schedules(&env, "test.it", 1, 0, &(0..BEFORE).collect::<Vec<_>>())
        .unwrap_or_else(|d| panic!("lower failed: {d:#?}"));
    Lowered { program, sites, text: src.to_string() }
}

fn passes(r: &Ran) -> bool {
    r.end == End::Returned(1)
}

impl Lowered {
    fn explore(&self, orders: u64) -> Explored {
        on_one_processor(|| explore(&self.program, &settings(orders), &passes, &mut || {}).expect("valid program"))
    }

    /// `chan.send 12`: what is called at a place of the program itself, and the line.
    fn place(&self, site: Option<u32>) -> String {
        let s = &self.sites[site.expect("a place") as usize];
        assert!(s.user, "{s:?}");
        format!("{} {}", s.name, self.text[..s.span.start as usize].lines().count())
    }
}

/// It fails in some order, and that order again and again, with no more than `changes` changes.
fn fails(name: &str, src: &str, changes: u32) -> (Lowered, vow_backend::schedule::Failed) {
    let p = lowered(src);
    let r = p.explore(10_000);
    let f = r.failed.unwrap_or_else(|| panic!("{name}: {} orders pass", r.orders));
    println!(
        "{name}: {:?} in order {} after {:?}; {} changes, first {}, {} tried",
        f.ran.end, r.orders, r.elapsed, f.ran.changes, f.first_changes, f.tries
    );
    assert!(f.ran.changes <= changes, "{name}: {} changes", f.ran.changes);
    assert!(f.fewest, "{name}");
    for _ in 0..3 {
        let again = replay(&p.program, &f.ran.tape, LIMITS).expect("valid program");
        assert_eq!((&again.end, &again.steps, &again.output), (&f.ran.end, &f.ran.steps, &f.ran.output), "{name}: the same choices");
    }
    (p, f)
}

/// Every order there is passes.
fn all_pass(name: &str, src: &str) -> u64 {
    let r = lowered(src).explore(100_000);
    println!("{name}: {} orders, all {}, {:?}", r.orders, r.all, r.elapsed);
    if let Some(f) = r.failed {
        panic!("{name}: {:?} with {:?}: {:#?}", f.ran.end, f.ran.tape, f.ran.steps);
    }
    assert!(r.all, "{name}: {} orders are not all", r.orders);
    r.orders
}

const NUMBERS: &str = "
proc nothing(n: i64) -> Unit { Unit.unit }
proc add(ref c: shared.Cell(i64), n: i64) -> Unit {
  shared.use(i64, i64, Unit, c, n, proc(t: i64, n: i64) => shared.Did.did(i64, Unit, t + n, Unit.unit))
}
proc get(ref c: shared.Cell(i64)) -> i64 { shared.read(i64, Unit, i64, c, Unit.unit, proc(ref t: i64, u: Unit) => t) }
proc set(ref c: shared.Cell(i64), n: i64) -> Unit {
  shared.use(i64, i64, Unit, c, n, proc(t: i64, n: i64) => shared.Did.did(i64, Unit, n, Unit.unit))
}
proc last(c: shared.Cell(i64)) -> i64 { let n = get(c); shared.drop(i64, c, nothing); n }
";

fn with_numbers(src: &str) -> String {
    format!("{NUMBERS}{src}")
}

/// Two accounts, and a transfer in each direction, whose thread takes the account it takes from first.
fn transfers(second: &str) -> String {
    with_numbers(&format!(
        "
proc move(ref from: shared.Cell(i64), ref to: shared.Cell(i64), n: i64) -> Unit {{
  shared.use(i64, i64, Unit, from, n, proc(a: i64, n: i64) => {{
    add(to, n);
    shared.Did.did(i64, Unit, a - n, Unit.unit)
  }})
}}
proc test.it() -> Bool {{
  let a = shared.new(i64, 10);
  let b = shared.new(i64, 20);
  task.start(2, proc(i: i64) => if i == 0 {{ move(a, b, 3) }} else {{ {second} }});
  last(a) + last(b) == 30
}}"
    ))
}

#[test]
fn two_cells_in_different_order() {
    let (p, f) = fails("two cells", &transfers("move(b, a, 5)"), 1);
    let End::Deadlock { waiting, free: 0 } = &f.ran.end else { panic!("{:?}", f.ran.end) };
    let places: Vec<(usize, String)> = waiting.iter().map(|w| (w.thread, p.place(w.op.places[0]))).collect();
    let line = |t: &str| p.text.lines().position(|l| l.contains(t)).expect("the line") + 1;
    // The report names the user's lines, in `add` and where the group starts.
    let add = format!("shared.use {}", line("shared.use(i64, i64, Unit, c, n, proc(t: i64, n: i64) => shared.Did.did(i64, Unit, t + n"));
    // The calling thread is one of the group.
    assert_eq!(places, [(0, add.clone()), (1, add)]);
    // Each waits for what the other one has.
    assert_ne!(waiting[0].op.object, waiting[1].op.object);
    all_pass("two cells in one order", &transfers("add(b, -5); add(a, 5)"));
}

#[test]
fn a_channel_that_only_its_reader_empties() {
    let src = |room: i64| {
        format!(
            "
// Every number stands for two smaller ones.
proc work(ref send: chan.Sender(i64), ref come: chan.Receiver(i64), left: i64, sum: i64) -> i64 {{
  if left == 0 {{ sum }} else {{
    match chan.recv(i64, come) {{
      closed => -1,
      got(n) => if n < 1 {{ work(send, come, left - 1, sum + 1) }} else {{
        chan.put(i64, send, n - 1);
        chan.put(i64, send, n - 1);
        work(send, come, left + 1, sum)
      }},
    }}
  }}
}}
proc test.it() -> Bool {{
  let ends(send, come) = chan.new(i64, {room});
  chan.put(i64, send, 3);
  let n = work(send, come, 1, 0);
  chan.close(i64, send);
  chan.drop(i64, come);
  n == 8
}}"
        )
    };
    let (_, f) = fails("its only reader", &src(2), 0);
    assert!(matches!(&f.ran.end, End::Deadlock { waiting, .. } if waiting.len() == 1), "{:?}", f.ran.end);
    assert_eq!(all_pass("enough room", &src(8)), 1);
}

#[test]
fn a_channel_that_nobody_closes() {
    let src = |first: &str, then: &str| {
        format!(
            "
proc sum(come: chan.Receiver(i64), out: chan.Sender(i64)) -> Unit {{
  let n = loop (n: i64 = 0) -> i64 {{ match chan.recv(i64, come) {{ closed => break(n), got(x) => continue(n + x) }} }};
  chan.drop(i64, come);
  chan.put(i64, out, n);
  chan.close(i64, out)
}}
proc test.it() -> Bool {{
  let ends(send, come) = chan.new(i64, 4);
  let ends(out, result) = chan.new(i64, 1);
  spawn sum(come, out);
  chan.put(i64, send, 1);
  chan.put(i64, send, 2);
  {first}
  let ok = match chan.recv(i64, result) {{ closed => false, got(n) => n == 3 }};
  {then}
  chan.drop(i64, result);
  ok
}}"
        )
    };
    let (_, f) = fails("closed too late", &src("", "chan.close(i64, send);"), 0);
    assert!(matches!(&f.ran.end, End::Deadlock { waiting, .. } if waiting.len() == 2), "{:?}", f.ran.end);
    all_pass("closed", &src("chan.close(i64, send);", ""));
}

/// The one that waits says so after it has looked, and the other one only wakes who has said so.
#[test]
fn a_lost_wake_up() {
    let src = |waits: &str| {
        with_numbers(&format!(
            "
proc test.it() -> Bool {{
  let ready = shared.new(i64, 0);
  let sleeps = shared.new(i64, 0);
  let ends(ring, bell) = chan.new(i64, 1);
  task.start(2, proc(i: i64) => if i == 0 {{
    set(ready, 1);
    if get(sleeps) == 1 {{ chan.put(i64, ring, 1); Unit.unit }}
  }} else {{
    {waits}
  }});
  chan.close(i64, ring);
  chan.drop(i64, bell);
  last(ready) + last(sleeps) == 2
}}"
        ))
    };
    let wait = "match chan.recv(i64, bell) { closed => Unit.unit, got(n) => Unit.unit }";
    let (_, f) = fails("a lost wake-up", &src(&format!("if get(ready) == 0 {{ set(sleeps, 1); {wait} }} else {{ set(sleeps, 1) }}")), 1);
    assert!(matches!(f.ran.end, End::Deadlock { .. }), "{:?}", f.ran.end);
    all_pass("a kept wake-up", &src(&format!("set(sleeps, 1); if get(ready) == 0 {{ {wait} }}")));
}

/// Both see that there is room for one.
#[test]
fn check_then_act() {
    let src = |body: &str| {
        with_numbers(&format!(
            "
proc test.it() -> Bool {{
  let seats = shared.new(i64, 1);
  let sold = shared.new(i64, 0);
  task.start(2, proc(i: i64) => {{ {body} }});
  last(seats) + last(sold) == 1
}}"
        ))
    };
    let (_, f) = fails("check then act", &src("if 0 < get(seats) { set(seats, 0); add(sold, 1) }"), 1);
    assert_eq!(f.ran.end, End::Returned(0));
    let one = "let got = shared.use(i64, Unit, Bool, seats, Unit.unit, proc(n: i64, u: Unit) => shared.Did.did(i64, Bool, if 0 < n { n - 1 } else { n }, 0 < n));
      if got { add(sold, 1) }";
    all_pass("check and act", &src(one));
}

#[test]
fn a_counter_in_two_steps() {
    let src = |body: &str| {
        with_numbers(&format!(
            "
proc test.it() -> Bool {{
  let c = shared.new(i64, 0);
  task.start(3, proc(i: i64) => {{ {body} }});
  last(c) == 3
}}"
        ))
    };
    let (p, f) = fails("a counter in two steps", &src("let n = get(c); set(c, n + 1)"), 1);
    assert_eq!(f.ran.end, End::Returned(0));
    // One thread writes between the two steps of another one.
    let does = |s: &vow_backend::schedule::Step| match s.what {
        What::Does(op) if p.sites[op.site.expect("a site") as usize].name == "chan.recv" => Some(s.thread),
        _ => None,
    };
    let takes: Vec<usize> = f.ran.steps.iter().filter_map(does).collect();
    assert!(takes.windows(2).any(|w| w[0] != w[1]) && takes.iter().any(|t| *t != takes[0]), "{takes:?}");
    all_pass("a counter in one step", &src("add(c, 1)"));
}

/// Threads that have nothing to do with each other have one order, and `n` that take the same thing once each `n!`.
#[test]
fn as_many_orders_as_there_are() {
    let apart = "
proc test.it() -> Bool {
  let ends(a, a_come) = chan.new(i64, 1);
  let ends(b, b_come) = chan.new(i64, 1);
  let ends(c, c_come) = chan.new(i64, 1);
  task.start(3, proc(i: i64) => { if i == 0 { chan.put(i64, a, 1) } else if i == 1 { chan.put(i64, b, 1) } else { chan.put(i64, c, 1) }; Unit.unit });
  chan.drop(i64, a_come); chan.drop(i64, b_come); chan.drop(i64, c_come);
  chan.close(i64, a); chan.close(i64, b); chan.close(i64, c);
  true
}";
    assert_eq!(all_pass("apart", apart), 1);
    for (n, orders) in [(2, 2), (3, 6), (4, 24), (5, 120)] {
        let src = format!(
            "
proc test.it() -> Bool {{
  let s = task.new();
  task.start({n}, proc(i: i64) => {{ task.ticket(s); Unit.unit }});
  let n = task.ticket(s);
  task.drop(s);
  n == {n}
}}"
        );
        assert_eq!(all_pass("tickets", &src), orders);
    }
}

/// The time only goes on when all wait, and then as far as it must, so that nothing depends on the machine: a deadline
/// that is shorter is over first, in every order, and two at the same time in both orders.
#[test]
fn made_up_time() {
    let race = |a: i64, b: i64, want: &str| {
        format!(
            "
proc test.it() -> Bool {{
  let s = task.new();
  let begin = time.monotonic();
  let first = task.race(i64, 2, s, proc(i: i64, ref s: task.Stop) => {{ time.sleep(if i == 0 {{ {a} }} else {{ {b} }}); i }}, proc(i: i64) => Unit.unit);
  let took = time.monotonic() - begin;
  task.drop(s);
  {want}
}}"
        )
    };
    all_pass("an hour", &race(3_600_000_000_000, 7_200_000_000_000, "first == 0 && took == 7200000000000"));
    let (_, f) = fails("the same time", &race(1000, 1000, "first == 0"), 1);
    assert_eq!(f.ran.end, End::Returned(0));
}

/// A branch of `par let` that waits for the next one only ends where a processor is free for that.
#[test]
fn branches() {
    let src = |a: &str, b: &str| {
        format!(
            "
proc gives(ref send: chan.Sender(i64), n: i64) -> i64 {{ chan.put(i64, send, n); n }}
proc takes(ref come: chan.Receiver(i64)) -> i64 {{ match chan.recv(i64, come) {{ closed => -1, got(n) => n }} }}
proc test.it() -> Bool {{
  let ends(send, come) = chan.new(i64, 1);
  par let x = {a}, y = {b};
  chan.close(i64, send);
  chan.drop(i64, come);
  x == 7 && y == 7
}}"
        )
    };
    all_pass("a branch gives to a later one", &src("gives(send, 7)", "takes(come)"));
    let (_, f) = fails("a branch waits for a later one", &src("takes(come)", "gives(send, 7)"), 0);
    assert!(matches!(&f.ran.end, End::Deadlock { free: 1, waiting } if waiting.len() == 1), "{:?}", f.ran.end);
}

/// A thread that only asks whether it is to stop lets the others go on, and the time; one that does things for ever does not end.
#[test]
fn threads_that_never_wait() {
    let src = |ask: &str| {
        format!(
            "
proc test.it() -> Bool {{
  let s = task.new();
  let c = chan.new(i64, 1);
  let ends(send, come) = c;
  task.start(2, proc(i: i64) => if i == 0 {{ loop () -> Unit {{ {ask} }} }} else {{ time.sleep(1000000); task.stop(s) }});
  task.drop(s);
  chan.close(i64, send);
  chan.drop(i64, come);
  true
}}"
        )
    };
    let r = lowered(&src("if task.stopped(s) { break(Unit.unit) } else { continue() }")).explore(200);
    assert!(r.failed.is_none() && !r.all, "{r:?}");
    let busy = "chan.put(i64, send, 1); match chan.recv(i64, come) { closed => Unit.unit, got(n) => Unit.unit }; if task.stopped(s) { break(Unit.unit) } else { continue() }";
    let r = lowered(&src(busy)).explore(10);
    assert_eq!(r.failed.map(|f| f.ran.end), Some(End::Endless));
}

/// Programs at random, of two or three threads with a few operations on a cell, a channel, and a token that one may stop: the
/// orders that the search tries have every result that some order has. Leaving one out would make "all orders passed" a lie.
#[test]
fn no_result_is_left_out() {
    let mut state = 0x2545_f491_4f6c_dd1d_u64;
    let mut number = |n: u64| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state >> 11) % n
    };
    // Of the programs with more orders than this nothing is known, and most have more when they have three threads.
    const MOST: u64 = 200;
    let (mut compared, mut several, mut deadlocks, mut runs) = (0, 0, 0, (0, 0));
    for program in 0..25 {
        let threads = if number(4) == 0 { 3 } else { 2 };
        let mut bodies = String::new();
        for t in 0..threads {
            let steps: String = (0..if threads == 2 { 1 + number(3) } else { 1 })
                .map(|k| {
                    let x = 1 + t * 10 + k;
                    match number(10) {
                        0 | 7 => format!("mix(c, {x}); "),
                        1 => format!("let n{k} = get(c); mix(c, n{k} + {x}); "),
                        2 => format!("chan.put(i64, send, {x}); "),
                        8 => format!("mix(d, {x}); "),
                        3 => "mix(c, match task.recv(i64, come, s) { got(x) => x, stopped => 91, closed => 92 }); ".into(),
                        4 => format!("mix(d, task.ticket(s) + {x}); "),
                        5 => "task.stop(s); ".into(),
                        6 => format!("if task.stopped(s) {{ mix(d, {x}) }}; "),
                        _ => format!("mix(d, match task.send(i64, send, s, {x}) {{ sent => 1, stopped(x) => 93, refused(x) => 94 }}); "),
                    }
                })
                .collect();
            bodies.push_str(&format!("if i == {t} {{ {steps}Unit.unit }} else "));
        }
        let src = with_numbers(&format!(
            "
proc mix(ref c: shared.Cell(i64), n: i64) -> Unit {{
  shared.use(i64, i64, Unit, c, n, proc(t: i64, n: i64) => shared.Did.did(i64, Unit, i64.and(t * 7 + n, 65535), Unit.unit))
}}
proc test.it() -> Bool {{
  let c = shared.new(i64, 0);
  let d = shared.new(i64, 0);
  let s = task.new();
  let ends(send, come) = chan.new(i64, 1);
  task.start({threads}, proc(i: i64) => {bodies}{{ Unit.unit }});
  chan.close(i64, send);
  chan.drop(i64, come);
  task.drop(s);
  io.print_i64(last(c) * 100000 + last(d));
  true
}}"
        ));
        let p = lowered(&src);
        let results = |reduced: bool| {
            let (mut found, mut n) = (BTreeSet::new(), 0);
            let mut each = |r: &Ran| {
                n += 1;
                let deadlock = matches!(r.end, End::Deadlock { .. });
                assert!(deadlock || passes(r), "{:?}\n{src}", r.end);
                found.insert((deadlock, String::from_utf8_lossy(&r.output).into_owned()));
            };
            let all = on_one_processor(|| every_order(&p.program, LIMITS, MOST, reduced, &mut each)).expect("a valid program");
            (all, found, n)
        };
        let (all, want, slow) = results(false);
        if !all {
            continue; // Too many to try them all.
        }
        let (all, found, fast) = results(true);
        assert!(all, "program {program}");
        assert_eq!(found, want, "program {program}, {fast} of {slow} orders:\n{src}");
        compared += 1;
        several += usize::from(want.len() > 1);
        deadlocks += usize::from(want.iter().any(|(d, _)| *d));
        runs = (runs.0 + fast, runs.1 + slow);
    }
    println!("{compared} programs, {several} with several results, {deadlocks} with a deadlock; {} of {} orders", runs.0, runs.1);
    assert!(compared >= 12 && several >= 4 && deadlocks >= 2, "{compared} {several} {deadlocks}");
}
