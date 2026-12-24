//! `std/chan.vow` in the reference interpreter, which runs the threads of a program in an
//! order that a seed decides and interrupts them at any memory access. Every order must give
//! the same result, end, and leave no block behind. (The same channels on real threads:
//! `crates/cli/tests/parallel.rs`.)

mod common;
use common::race::{End, Host, Machine};
use common::*;
use vow_backend::{Exit, Interpreter};
use vow_lower::runtime::{LIVE_BLOCKS, LIVE_BYTES};

const PRELUDE: &str = "
proc free(s: Str) -> Unit { Str.drop(s) }
proc say(s: Str) -> Unit { io.print_str(s); Str.drop(s) }
// `n` strings, the numbers from `from` on.
proc give(s: chan.Sender(Str), from: i64, n: i64) -> Unit {
  loop (i: i64 = 0) -> Unit {
    if i < n {
      match chan.send(Str, s, Str.from_i64(from + i)) { sent => Unit.unit, refused(v) => { say(\"refused\"); Str.drop(v) } };
      continue(i + 1)
    } else { break(Unit.unit) }
  };
  chan.close(Str, s)
}
// The length of all that comes.
proc take(ref r: chan.Receiver(Str)) -> i64 {
  loop (n: i64 = 0) -> i64 {
    match chan.recv(Str, r) { closed => break(n), got(s) => { let k = Str.len(s); Str.drop(s); continue(n + k) } }
  }
}
";

fn program(src: &str) -> vow_ir::Program {
    let env = check_files(&["std/chan.vow", &format!("{PRELUDE}{src}")]).unwrap_or_else(|d| panic!("check failed: {d:#?}"));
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
    in_planned_orders(name, &["std/chan.vow", &format!("{PRELUDE}{src}")], n, want);
}

/// Room for less than the threads want to send, for as much, and for more.
#[test]
fn senders_and_receivers() {
    for room in [1, 2, 5, 40] {
        let src = format!(
            "
proc work(r: chan.Receiver(Str), out: chan.Sender(i64)) -> Unit {{
  let n = take(r);
  chan.finish(Str, r, free);
  let sent = chan.put(i64, out, n);
  chan.close(i64, out)
}}
proc main() -> i64 {{
  match chan.new(Str, {room}, auto) {{ ends(s, r) => match chan.new(i64, 1, auto) {{ ends(out, sums) => {{
    spawn work(chan.clone_receiver(Str, r), chan.clone_sender(i64, out));
    spawn work(r, out);
    spawn give(chan.clone_sender(Str, s), 5, 10);
    spawn give(chan.clone_sender(Str, s), 95, 10);
    spawn give(s, 0, 0);
    let n = loop (n: i64 = 0) -> i64 {{ match chan.recv(i64, sums) {{ closed => break(n), got(x) => continue(n + x) }} }};
    chan.drop(i64, sums);
    io.print_i64(n);
    0
  }} }} }}
}}"
        );
        in_all_orders(&format!("room {room}"), 100, &src, "40\n");
    }
}

/// What one sender sends comes out in that order.
#[test]
fn first_in_first_out() {
    for room in [1, 2, 3, 7] {
        let src = format!(
            "
proc main() -> i64 {{
  match chan.new(Str, {room}, auto) {{ ends(s, r) => {{
    spawn give(s, 100, 9);
    loop (k: i64 = 0) -> Unit {{ match chan.recv(Str, r) {{ closed => break(Unit.unit), got(x) => {{ say(x); continue(k) }} }} }};
    chan.finish(Str, r, free);
    0
  }} }}
}}"
        );
        in_all_orders(&format!("room {room}"), 100, &src, "100101102103104105106107108");
    }
}

/// A receiver that goes away frees what is left, and senders that wait for room get their
/// value back.
#[test]
fn the_receiver_goes_first() {
    let src = "
proc give2(s: chan.Sender(Str), told: chan.Sender(i64), n: i64) -> Unit {
  let k = loop (i: i64 = 0) -> i64 {
    match chan.send(Str, s, Str.from_i64(i)) { sent => continue(i + 1), refused(v) => { Str.drop(v); break(i) } }
  };
  // Refused once, refused for ever.
  match chan.send(Str, s, Str.from_i64(1)) { sent => say(\"sent\"), refused(v) => Str.drop(v) };
  chan.close(Str, s);
  let sent = chan.put(i64, told, k);
  chan.close(i64, told)
}
proc rest(r: chan.Receiver(Str), n: i64) -> i64 {
  match chan.stop(Str, r) { stopped => n, left(s, r) => { Str.drop(s); rest(r, n + 1) } }
}
proc main() -> i64 {
  match chan.new(Str, ROOM, auto) { ends(s, r) => match chan.new(i64, 3, auto) { ends(told, sums) => {
    spawn give2(chan.clone_sender(Str, s), chan.clone_sender(i64, told), 3);
    spawn give2(chan.clone_sender(Str, s), chan.clone_sender(i64, told), 3);
    spawn give2(s, told, 3);
    let a = loop (i: i64 = 0) -> i64 {
      if i < 5 { match chan.recv(Str, r) { closed => break(0), got(x) => { Str.drop(x); continue(i + 1) } } } else { break(i) }
    };
    let b = rest(r, 0);
    let n = loop (n: i64 = 0) -> i64 { match chan.recv(i64, sums) { closed => break(n), got(x) => continue(n + x) } };
    chan.drop(i64, sums);
    io.print_i64(n - a - b);
    0
  } } }
}";
    // With room for one, more senders wait than there are calls of `chan.stop`.
    for room in ["1", "2"] {
        in_all_orders(&format!("the receiver goes first, room {room}"), 100, &src.replace("ROOM", room), "0\n");
    }
}

/// Ends that go one after the other, on different threads, in every order: the block is freed once.
#[test]
fn the_last_end_frees_the_channel() {
    let src = "
proc close(s: chan.Sender(Str)) -> Unit { chan.close(Str, s) }
proc stop(r: chan.Receiver(Str), told: chan.Sender(i64)) -> Unit { chan.finish(Str, r, free); chan.close(i64, told) }
proc main() -> i64 {
  match chan.new(i64, 1, auto) { ends(told, all) => {
    loop (i: i64 = 0) -> Unit {
      if i < 3 {
        match chan.new(Str, 2, auto) { ends(s, r) => {
          match chan.send(Str, s, Str.from_i64(i)) { sent => Unit.unit, refused(v) => Str.drop(v) };
          spawn stop(chan.clone_receiver(Str, r), chan.clone_sender(i64, told));
          spawn close(chan.clone_sender(Str, s));
          spawn close(s);
          spawn stop(r, chan.clone_sender(i64, told));
          Unit.unit
        } };
        continue(i + 1)
      } else { break(Unit.unit) }
    };
    chan.close(i64, told);
    match chan.recv(i64, all) { closed => Unit.unit, got(x) => io.print_i64(x) };
    chan.drop(i64, all);
    0
  } }
}";
    let p = program(src);
    for seed in 0..150 {
        let mut it = Interpreter::new(&p).expect("valid program");
        it.set_schedule(seed);
        // The threads that close senders may not be done when `main` is, so what they hold may be left.
        let exit = it.run_main().unwrap_or_else(|e| panic!("order {seed}: {e}"));
        let blocks = word(it.memory(), LIVE_BLOCKS);
        assert_eq!((it.output(), exit), (&b""[..], Exit::Return(0)), "order {seed}");
        assert!((0..=3).contains(&blocks), "order {seed}: {blocks} blocks");
    }
    // Then `rt.settle` reads the records of threads that run. (The plain emitter keeps the functions.)
    let careless: Vec<usize> = (0..p.funcs.len()).filter(|i| p.funcs[*i].name == "rt.uncount_record").collect();
    assert_eq!(careless.len(), 1);
    let modules = [0, 2].map(|i| race_modules(&p).swap_remove(i));
    for seed in 0..100 {
        let mut m = Machine::new(&modules[seed as usize % 2], Host { seed, wakes: seed % 3 == 1, ..Host::default() });
        m.careless = careless.clone();
        assert_eq!((m.main(), &m.output[..]), (End::Returned(0), &b""[..]), "order {seed} in WebAssembly");
    }
}

/// Values of every shape: more than one word, floats, nothing at all, and ends of channels.
#[test]
fn values_of_every_type() {
    let src = "
type P { p(a: i64, b: f64, c: Bool), q }
type O : Own { o(s: Str, n: i64), none }
proc drop(o: O) -> Unit { match o { o(s, n) => { io.print_i64(n + Str.len(s)); Str.drop(s) }, none => io.print_i64(0) } }
proc one(s: chan.Sender(P), t: chan.Sender(O), u: chan.Sender(Unit)) -> Unit {
  let a = chan.put(P, s, P.p(4, 2.5, true));
  let b = chan.put(P, s, P.q);
  chan.close(P, s);
  match chan.send(O, t, O.o(\"four\", 3)) { sent => Unit.unit, refused(v) => drop(v) };
  match chan.send(O, t, O.none) { sent => Unit.unit, refused(v) => drop(v) };
  chan.close(O, t);
  let c = chan.put(Unit, u, Unit.unit);
  chan.close(Unit, u)
}
// Gets the sender it is to use through a channel.
proc answer(r: chan.Receiver(chan.Sender(Str))) -> Unit {
  match chan.recv(chan.Sender(Str), r) {
    closed => Unit.unit,
    got(s) => { match chan.send(Str, s, Str.from_i64(77)) { sent => Unit.unit, refused(v) => Str.drop(v) }; chan.close(Str, s) }
  };
  chan.finish(chan.Sender(Str), r, proc(s: chan.Sender(Str)) => chan.close(Str, s))
}
proc main() -> i64 {
  match chan.new(P, 1, auto) { ends(s, sr) => match chan.new(O, 1, auto) { ends(t, tr) => match chan.new(Unit, 1, auto) { ends(u, ur) => {
    spawn one(s, t, u);
    match chan.recv(P, sr) { closed => Unit.unit, got(p) => match p { p(a, b, c) => { io.print_i64(a); io.print_i64(f64.to_i64(b *. 2.0)) }, q => Unit.unit } };
    match chan.recv(P, sr) { closed => Unit.unit, got(p) => match p { p(a, b, c) => io.print_i64(a), q => io.print_i64(1) } };
    match chan.recv(P, sr) { closed => io.print_i64(2), got(p) => Unit.unit };
    chan.drop(P, sr);
    match chan.recv(O, tr) { closed => Unit.unit, got(o) => drop(o) };
    match chan.recv(O, tr) { closed => Unit.unit, got(o) => drop(o) };
    chan.finish(O, tr, drop);
    match chan.recv(Unit, ur) { closed => Unit.unit, got(o) => io.print_i64(3) };
    chan.drop(Unit, ur)
  } } } };
  match chan.new(chan.Sender(Str), 1, auto) { ends(s, r) => match chan.new(Str, 1, auto) { ends(b, a) => {
    spawn answer(r);
    match chan.send(chan.Sender(Str), s, b) { sent => Unit.unit, refused(v) => chan.close(Str, v) };
    match chan.recv(Str, a) { closed => Unit.unit, got(x) => { say(x) } };
    match chan.recv(Str, a) { closed => Unit.unit, got(x) => { say(x) } };
    chan.finish(Str, a, free);
    chan.close(chan.Sender(Str), s);
    0
  } } }
}";
    let p = program(src);
    for seed in 0..100 {
        let mut it = Interpreter::new(&p).expect("valid program");
        it.set_schedule(seed);
        let exit = it.run_main().unwrap_or_else(|e| panic!("order {seed}: {e}"));
        assert_eq!((String::from_utf8_lossy(it.output()), exit), ("4\n5\n1\n2\n7\n0\n3\n77".into(), Exit::Return(0)), "order {seed}");
    }
}

/// A channel in the branches of a `par let`: both borrow the receiver.
#[test]
fn branches_that_share_an_end() {
    let src = "
proc main() -> i64 {
  match chan.new(Str, 2, auto) { ends(s, r) => {
    spawn give(s, 10, 20);
    par let a = take(r), b = take(r), c = take(r);
    chan.finish(Str, r, free);
    io.print_i64(a + b + c);
    0
  } }
}";
    in_all_orders("branches", 60, src, "40\n");
}

/// Nothing prevents threads that wait for each other; the interpreter says so.
#[test]
fn a_deadlock_is_reported() {
    let src = "
proc other(r: chan.Receiver(Str), t: chan.Sender(Str)) -> Unit { let n = take(r); chan.finish(Str, r, free); chan.close(Str, t) }
proc main() -> i64 {
  match chan.new(Str, 1, auto) { ends(s, r) => match chan.new(Str, 1, auto) { ends(t, u) => {
    spawn other(r, t);
    let n = take(u);
    chan.close(Str, s);
    chan.finish(Str, u, free);
    n
  } } }
}";
    let p = program(src);
    for seed in 0..20 {
        let mut it = Interpreter::new(&p).expect("valid program");
        it.set_schedule(seed);
        let e = it.run_main().expect_err("a deadlock").to_string();
        assert!(e.contains("wait"), "{e}");
    }
    assert!(race_runs(&p, 20).iter().all(|r| r.0 == End::Deadlock));
}
