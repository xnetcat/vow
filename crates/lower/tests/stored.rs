//! `std/fun.vow`: functions that are stored, returned and chosen. Every program runs in the
//! interpreter, natively with and without the optimiser and as WebAssembly, and must leave no block
//! behind.

mod common;
use common::*;

const PRELUDE: &str = "
type E { e }
proc nothing(e: Unit) -> Unit { Unit.unit }
proc free(s: Str) -> Unit { Str.drop(s) }
proc say(s: Str) -> Unit { io.print_str(s); Str.drop(s) }
// Functions of numbers that hold nothing, a number, and a string.
proc plain(which: i64) -> fun.Proc(i64, i64) {
  if which == 0 { fun.new(Unit, i64, i64, Unit.unit, proc(ref e: Unit, a: i64) => a + 1, nothing) }
  else { fun.new(Unit, i64, i64, Unit.unit, proc(ref e: Unit, a: i64) => a * 2, nothing) }
}
proc plus(k: i64) -> fun.Proc(i64, i64) {
  fun.new(i64, i64, i64, k, proc(ref k: i64, a: i64) => a + k, proc(k: i64) => Unit.unit)
}
proc length(s: Str) -> fun.Proc(i64, i64) {
  fun.new(Str, i64, i64, s, proc(ref s: Str, a: i64) => a + Str.len(s), free)
}
proc use(f: fun.Proc(i64, i64), a: i64) -> i64 {
  let r = fun.call(i64, i64, f, a);
  fun.drop(i64, i64, f);
  r
}
";

fn run(src: &str) -> String {
    let (out, code) = run_all_files(&["std/vec.vow", "std/fun.vow", &format!("{PRELUDE}{src}")]);
    assert_eq!(code, 0, "{out}");
    out
}

fn rejected(src: &str, code: &str) {
    let files = ["std/vec.vow", "std/fun.vow", &format!("{PRELUDE}{src}")];
    let d = match check_files(&files) {
        Err(d) => d,
        Ok(env) => vow_lower::lower(&env).err().unwrap_or_else(|| panic!("accepted, expected {code}: {src}")),
    };
    assert!(d.iter().any(|d| d.code == code), "expected {code}: {d:#?}\n{src}");
}

/// Makers that hold nothing, a word and a string meet in one call.
#[test]
fn what_a_function_holds_does_not_show_in_its_type() {
    let out = run("
proc main() -> i64 {
  io.print_i64(use(plain(0), 10));
  io.print_i64(use(plain(1), 10));
  io.print_i64(use(plus(5), 10));
  io.print_i64(use(length(\"four\"), 10));
  0
}");
    assert_eq!(out, "11\n20\n15\n14\n");
}

/// One maker alone, with each kind of thing to hold: there is nothing to choose between.
#[test]
fn one_maker() {
    for (make, want) in [("plain(1)", 14), ("plus(3)", 10), ("length(\"abc\")", 10)] {
        let src = format!("proc main() -> i64 {{ io.print_i64(use({make}, 7)); 0 }}");
        assert_eq!(run(&src), format!("{want}\n"), "{make}");
    }
}

/// Every number of makers up to some, so that each shape of the choice is made, and every one
/// of them is found.
#[test]
fn every_maker_is_found() {
    for n in [1, 2, 3, 4, 5, 8, 13] {
        // Even ones hold nothing, odd ones a number.
        let arms: String = (0..n)
            .map(|k| match k % 2 {
                0 => format!(
                    "if k == {k} {{ fun.new(Unit, i64, i64, Unit.unit, proc(ref e: Unit, a: i64) => a * 100 + {k}, nothing) }} else "
                ),
                _ => format!(
                    "if k == {k} {{ fun.new(i64, i64, i64, k, proc(ref e: i64, a: i64) => a * 100 + e, proc(e: i64) => Unit.unit) }} else "
                ),
            })
            .collect();
        let src = format!(
            "proc pick(k: i64) -> fun.Proc(i64, i64) {{ {arms} {{ plus(0) }} }}
proc main() -> i64 {{
  loop (k: i64 = 0) -> Unit {{ if k < {n} {{ io.print_i64(use(pick(k), k + 1)); continue(k + 1) }} else {{ break(Unit.unit) }} }};
  0
}}"
        );
        let want: String = (0..n).map(|k| format!("{}\n", (k + 1) * 100 + k)).collect();
        assert_eq!(run(&src), want, "{n} makers");
    }
}

/// The type at the call mentions values that are other ones where the function was made. If sets
/// were told apart by the text of their types, the call would not know the maker.
#[test]
fn types_that_mention_values_meet() {
    let out = run("
type Below(n: i64) { below(v: i64, ghost hi: Eq(Bool, v < n, true)) }
proc apply(n: i64, ref f: fun.Proc(Below(n), i64), x: Below(n)) -> i64 { fun.call(Below(n), i64, f, x) }
proc give(m: i64) -> fun.Proc(Below(m + m), i64) {
  fun.new(Unit, Below(m + m), i64, Unit.unit, proc(ref e: Unit, b: Below(m + m)) => { match b { below(v) => v * m } }, nothing)
}
proc back(n: i64, f: fun.Proc(i64, Below(n))) -> i64 {
  let r = fun.call(i64, Below(n), f, 3);
  fun.drop(i64, Below(n), f);
  match r { below(v) => v }
}
proc main() -> i64 {
  let f = give(2);
  io.print_i64(apply(4, f, Below.below(4, 3, auto)));
  io.print_i64(fun.call(Below(4), i64, f, Below.below(4, 2, auto)));
  fun.drop(Below(4), i64, f);
  io.print_i64(back(10, fun.new(Unit, i64, Below(10), Unit.unit,
    proc(ref e: Unit, a: i64) => if a < 10 { Below.below(10, a, auto) } else { Below.below(10, 0, auto) }, nothing)));
  0
}");
    assert_eq!(out, "6\n4\n3\n");
}

/// A function that is generic over the argument and the result finds the makers of the types it is
/// used with.
#[test]
fn generic_callers() {
    let out = run("
proc through(ghost A: Own, ghost R: Own, f: fun.Proc(A, R), a: A) -> R {
  let r = fun.call(A, R, f, a);
  fun.drop(A, R, f);
  r
}
type Both(A: Own, B: Own, C: Own) : Own { both(f: fun.Proc(A, B), g: fun.Proc(B, C)) }
// Afterwards `g`, before it `f`.
proc and_then(ghost A: Own, ghost B: Own, ghost C: Own, f: fun.Proc(A, B), g: fun.Proc(B, C)) -> fun.Proc(A, C) {
  fun.new(Both(A, B, C), A, C, Both.both(A, B, C, f, g),
    proc(ref e: Both(A, B, C), a: A) => { match e { both(f, g) => { let b = fun.call(A, B, f, a); fun.call(B, C, g, b) } } },
    proc(e: Both(A, B, C)) => { match e { both(f, g) => { fun.drop(A, B, f); fun.drop(B, C, g) } } })
}
proc show() -> fun.Proc(i64, Str) { fun.new(Unit, i64, Str, Unit.unit, proc(ref e: Unit, a: i64) => Str.from_i64(a), nothing) }
proc shout() -> fun.Proc(Str, Str) {
  fun.new(Str, Str, Str, \"!\\n\", proc(ref e: Str, s: Str) => Str.concat(s, e), free)
}
proc main() -> i64 {
  say(through(i64, Str, and_then(i64, Str, Str, show(), shout()), 42));
  say(through(i64, Str, and_then(i64, i64, Str, plus(1), and_then(i64, Str, Str, show(), shout())), 42));
  io.print_i64(through(i64, i64, and_then(i64, i64, i64, plus(1), and_then(i64, i64, i64, plain(1), plain(1))), 1));
  0
}");
    assert_eq!(out, "42!\n43!\n8\n");
}

/// What a lambda holds of the variables around it, a function among them, is stored with it.
#[test]
fn captured_variables_and_functions() {
    let out = run("
type Point { point(x: i64, y: f64, on: Bool) }
proc keep(f: proc(a: i64) -> i64, p: Point, ghost T: Own, seen: proc(b: Bool) -> Unit) -> fun.Proc(i64, i64) {
  fun.new(Unit, i64, i64, Unit.unit, proc(ref e: Unit, a: i64) => {
    match p { point(x, y, on) => { seen(on); f(f(a)) + x + f64.to_i64(y) } }
  }, proc(e: Unit) => { match p { point(x, y, on) => io.print_i64(x) } })
}
proc make(k: i64, on: Bool) -> fun.Proc(i64, i64) {
  keep(proc(a: i64) => a * k, Point.point(k, 2.5, on), i64, proc(b: Bool) => { if b { io.print_str(\"on\\n\") } else { io.print_str(\"off\\n\") } })
}
proc main() -> i64 {
  io.print_i64(use(make(3, true), 1));
  io.print_i64(use(make(10, false), 1));
  0
}");
    // 1*3*3 + 3 + 2, 1*10*10 + 10 + 2; `free` prints x before the result is printed.
    assert_eq!(out, "on\n3\n14\noff\n10\n112\n");
}

/// Proofs and units as the environment, the argument and the result: nothing is passed for a
/// proof, and what computes one still runs, once and in order.
#[test]
fn erased_parts() {
    let out = run("
proc proof(n: i64) -> Eq(i64, 1, 1) { io.print_i64(n); refl(i64, 1) }
proc unit(n: i64) -> Unit { io.print_i64(n) }
proc main() -> i64 {
  let f = fun.new(Eq(i64, 1, 1), Eq(i64, 1, 1), Eq(i64, 1, 1), proof(1),
    proc(ref e: Eq(i64, 1, 1), a: Eq(i64, 1, 1)) => { io.print_i64(3); a }, proc(e: Eq(i64, 1, 1)) => io.print_i64(5));
  let r = fun.call(Eq(i64, 1, 1), Eq(i64, 1, 1), f, proof(2));
  io.print_i64(4);
  fun.drop(Eq(i64, 1, 1), Eq(i64, 1, 1), f);
  let g = fun.new(Unit, Unit, Unit, unit(6), proc(ref e: Unit, a: Unit) => io.print_i64(8), proc(e: Unit) => io.print_i64(9));
  fun.call(Unit, Unit, g, unit(7));
  fun.drop(Unit, Unit, g);
  let h = fun.once(E, E, E, E.e, proc(e: E, a: E) => { io.print_i64(10); a }, proc(e: E) => Unit.unit);
  match fun.run(E, E, h, E.e) { e => 0 }
}");
    assert_eq!(out, (1..=10).map(|n| format!("{n}\n")).collect::<String>());
}

/// A `fun.Once` gives its environment away. One that is never called gives it to `free`.
#[test]
fn once() {
    let out = run("
type Two : Own { two(a: Str, b: Str) }
proc free_two(t: Two) -> Unit { match t { two(a, b) => { io.print_str(\"freed \"); say(a); Str.drop(b) } } }
proc make(a: Str, b: Str) -> fun.Once(Str, Str) {
  fun.once(Two, Str, Str, Two.two(a, b), proc(t: Two, x: Str) => { match t { two(a, b) => {
    let s = Str.concat(a, b);
    let r = Str.concat(s, x);
    Str.drop(b);
    Str.drop(x);
    r
  } } }, free_two)
}
proc main() -> i64 {
  say(fun.run(Str, Str, make(\"a\", \"b\"), \"c\\n\"));
  fun.drop_once(Str, Str, make(\"d\\n\", \"e\"));
  // The two kinds are different types, with sets of their own.
  let p = fun.new(Str, Str, Str, \"p\", proc(ref e: Str, x: Str) => { Str.drop(x); Str.clone(e) }, free);
  say(fun.call(Str, Str, p, \"x\"));
  say(fun.call(Str, Str, p, \"\\n\"));
  io.print_str(\"\\n\");
  fun.drop(Str, Str, p);
  0
}");
    assert_eq!(out, "abc\nfreed d\npp\n");
}

/// A state is a function to the next one, and a type contains itself through it.
#[test]
fn a_machine_made_of_functions() {
    let out = run("
type State : Own { state(f: fun.Once(i64, State)), done(sum: i64) }
proc add(sum: i64, left: i64) -> State {
  if left == 0 { State.done(sum) } else {
    State.state(fun.once(Unit, i64, State, Unit.unit, proc(e: Unit, x: i64) => add(sum + x, left - 1), nothing))
  }
}
proc drive(s: State) -> i64 {
  loop (s: State = s, x: i64 = 1) -> i64 { match s { done(sum) => break(sum), state(f) => continue(fun.run(i64, State, f, x), x + 1) } }
}
proc main() -> i64 { io.print_i64(drive(add(0, 100000))); 0 }");
    assert_eq!(out, "5000050000\n");
}

/// Functions in a vector, in a data type, in a function, and one that makes others.
#[test]
fn stored_everywhere() {
    let out = run("
type Row : Own { row(name: Str, f: fun.Proc(i64, i64)) }
type Table : Own { table(all: vec.Vec(Row), other: fun.Proc(i64, i64)) }
proc drop_row(r: Row) -> Unit { match r { row(name, f) => { Str.drop(name); fun.drop(i64, i64, f) } } }
proc drop_table(t: Table) -> Unit {
  match t { table(all, other) => {
    fun.drop(i64, i64, other);
    loop (v: vec.Vec(Row) = all) -> Unit {
      if 0 < vec.len(Row, v) { let removed(rest, r) = vec.take_last(Row, v); drop_row(r); continue(rest) }
      else { vec.free(Row, v); break(Unit.unit) }
    }
  } }
}
proc look(ref t: Table, ref name: Str, a: i64) -> i64 {
  let n = vec.len(Row, t.all);
  loop (i: i64 = 0, ghost lo: Eq(Bool, 0 <= i, true) = auto) -> i64 {
    if i < n with h {
      if Str.eq(vec.at(Row, t.all, i, lo, h).name, name) { break(fun.call(i64, i64, vec.at(Row, t.all, i, lo, h).f, a)) }
      else { continue(i + 1, auto) }
    } else { break(fun.call(i64, i64, t.other, a)) }
  }
}
proc maker() -> fun.Proc(i64, fun.Proc(i64, i64)) {
  fun.new(Unit, i64, fun.Proc(i64, i64), Unit.unit, proc(ref e: Unit, k: i64) => plus(k), nothing)
}
proc main() -> i64 {
  let m = maker();
  let v = vec.push(Row, vec.push(Row, vec.new(Row), Row.row(\"len\", length(\"12345\"))), Row.row(\"ten\", fun.call(i64, fun.Proc(i64, i64), m, 10)));
  fun.drop(i64, fun.Proc(i64, i64), m);
  let t = Table.table(v, plain(1));
  io.print_i64(look(t, \"len\", 1));
  io.print_i64(look(t, \"ten\", 1));
  io.print_i64(look(t, \"none\", 1));
  drop_table(t);
  0
}");
    assert_eq!(out, "6\n11\n2\n");
}

/// Two calls of one function at the same time, and functions that go through a channel to other
/// threads. (Not for WebAssembly, so not on every target.)
#[test]
fn threads() {
    let src = format!(
        "{PRELUDE}
type Job : Own {{ job(f: fun.Once(i64, i64), reply: chan.Sender(Job)), done(n: i64) }}
proc drop_job(j: Job) -> Unit {{ match j {{ done(n) => Unit.unit, job(f, reply) => {{ fun.drop_once(i64, i64, f); chan.close(Job, reply) }} }} }}
proc send(s: chan.Sender(Job), j: Job) -> Unit {{
  match chan.send(Job, s, j) {{ sent => Unit.unit, refused(j) => drop_job(j) }};
  chan.close(Job, s)
}}
proc work(r: chan.Receiver(Job), over: chan.Sender(Job)) -> Unit {{
  loop (r: chan.Receiver(Job) = r) -> Unit {{
    match chan.recv(Job, r) {{
      closed => {{ chan.finish(Job, r, drop_job); break(Unit.unit) }},
      got(j) => {{ match j {{ done(n) => Unit.unit, job(f, reply) => {{ send(reply, Job.done(fun.run(i64, i64, f, 1))) }} }}; continue(r) }}
    }}
  }};
  chan.close(Job, over)
}}
proc ask(ref f: fun.Proc(i64, i64), a: i64) -> i64 {{ fun.call(i64, i64, f, a) }}
proc add(k: i64) -> fun.Once(i64, i64) {{
  fun.once(Str, i64, i64, \"abc\", proc(e: Str, a: i64) => {{ let n = Str.len(e); Str.drop(e); a + k + n }}, free)
}}
proc main() -> i64 {{
  let f = length(\"1234567890\");
  par let a = ask(f, 1), b = ask(f, 2), c = ask(f, 3);
  io.print_i64(a + b + c);
  fun.drop(i64, i64, f);
  match chan.new(Job, 1, auto) {{ ends(s, r) => match chan.new(Job, 4, auto) {{ ends(out, answers) => match chan.new(Job, 1, auto) {{ ends(over, ended) => {{
    spawn work(r, over);
    send(chan.clone_sender(Job, s), Job.job(add(10), chan.clone_sender(Job, out)));
    send(s, Job.job(add(20), out));
    let n = loop (n: i64 = 0) -> i64 {{
      match chan.recv(Job, answers) {{ closed => break(n), got(j) => {{ match j {{ done(k) => continue(n + k), job(f, reply) => {{ drop_job(Job.job(f, reply)); continue(n) }} }} }} }}
    }};
    chan.finish(Job, answers, drop_job);
    // Nothing is freed for a thread that still runs when `main` returns.
    match chan.recv(Job, ended) {{ closed => Unit.unit, got(j) => drop_job(j) }};
    chan.finish(Job, ended, drop_job);
    io.print_i64(n);
    0
  }} }} }} }}
}}"
    );
    let env = check_files(&["std/chan.vow", "std/fun.vow", &src]).unwrap_or_else(|d| panic!("{d:#?}"));
    let p = vow_lower::lower(&env).unwrap_or_else(|d| panic!("{d:#?}"));
    for seed in 0..200 {
        let mut it = vow_backend::Interpreter::new(&p).expect("valid");
        it.set_schedule(seed);
        assert_eq!(it.run_main().unwrap_or_else(|e| panic!("order {seed}: {e}")), vow_backend::Exit::Return(0));
        assert_eq!(String::from_utf8_lossy(it.output()), "36\n38\n", "order {seed}");
        assert_eq!(word(it.memory(), vow_lower::runtime::LIVE_BLOCKS), 0, "order {seed}");
    }
    let o = native_with(&p, &vow_backend::Options::default());
    assert_eq!((String::from_utf8_lossy(&o.output).into_owned(), o.exit), ("36\n38\n".into(), vow_backend::Exit::Return(0)));
}

/// A call that is compiled although nothing in the program makes such a function.
#[test]
fn a_call_that_no_maker_reaches() {
    let out = run("
type Slot : Own { empty, full(f: fun.Proc(Str, i64)) }
proc ask(ref s: Slot) -> i64 { match s { empty => 7, full(f) => fun.call(Str, i64, f, \"\") } }
proc drop_slot(s: Slot) -> Unit { match s { empty => Unit.unit, full(f) => fun.drop(Str, i64, f) } }
proc keep(f: fun.Proc(Str, i64)) -> Slot { Slot.full(f) }
proc absent(n: i64) -> fun.Proc(Str, i64) { absent(n) }
proc maybe(n: i64) -> Slot { if n == 1 { keep(absent(n)) } else { Slot.empty } }
proc main() -> i64 { let s = maybe(0); io.print_i64(ask(s)); drop_slot(s); 0 }");
    assert_eq!(out, "7\n");
}

/// Ownership: what a stored function holds is owned once, and the function itself is.
#[test]
fn ownership() {
    let holds = "proc main() -> i64 { let s = \"x\"; let f = fun.new(Unit, i64, i64, Unit.unit, proc(ref e: Unit, a: i64) => Str.len(s), nothing); Str.drop(s); use(f, 1) }";
    rejected(holds, "E2509");
    rejected(
        "proc f(ref s: Str) -> fun.Proc(i64, i64) { fun.new(Unit, i64, i64, Unit.unit, proc(ref e: Unit, a: i64) => Str.len(s), nothing) }",
        "E2509",
    );
    // The environment is only lent to a call, and freed by neither it nor a second drop.
    let env = |call: &str| {
        format!("proc f(s: Str) -> fun.Proc(i64, Str) {{ fun.new(Str, i64, Str, s, proc(ref e: Str, a: i64) => {call}, free) }}")
    };
    rejected(&env("e"), "E2505");
    rejected(&env("{ Str.drop(e); \"\" }"), "E2505");
    rejected(
        "proc f(s: Str) -> fun.Proc(i64, i64) { fun.new(Str, i64, i64, s, proc(ref e: Str, a: i64) => a, proc(e: Str) => Unit.unit) }",
        "E2503",
    );
    rejected("proc f(s: Str) -> fun.Proc(i64, i64) { let g = length(s); Str.drop(s); g }", "E2502");
    // An owned environment where a lent one is asked for, and the reverse.
    rejected(
        "proc f(s: Str) -> fun.Proc(i64, i64) { fun.new(Str, i64, i64, s, proc(e: Str, a: i64) => { Str.drop(e); a }, free) }",
        "E2023",
    );
    rejected("proc f(s: Str) -> fun.Once(i64, i64) { fun.once(Str, i64, i64, s, proc(ref e: Str, a: i64) => a, free) }", "E2023");
    // Forgotten, dropped twice, called after the drop, run twice, lent and given away at once.
    let once = "proc o() -> fun.Once(i64, i64) { fun.once(Unit, i64, i64, Unit.unit, proc(e: Unit, a: i64) => a, nothing) }";
    for (body, code) in [
        ("let f = plus(1); 0", "E2503"),
        ("let f = plus(1); fun.drop(i64, i64, f); fun.drop(i64, i64, f); 0", "E2502"),
        ("let f = plus(1); fun.drop(i64, i64, f); fun.call(i64, i64, f, 1)", "E2501"),
        ("let f = o(); let a = fun.run(i64, i64, f, 1); fun.run(i64, i64, f, a)", "E2502"),
        ("let f = o(); fun.run(i64, i64, f, 1); fun.drop_once(i64, i64, f); 0", "E2502"),
        ("let f = o(); 0", "E2503"),
        // The result of the argument uses up the function that is called with it.
        ("let f = plus(1); fun.call(i64, i64, f, { fun.drop(i64, i64, f); 1 })", "E2501"),
        // The other kind.
        ("let f = o(); let a = fun.call(i64, i64, f, 1); fun.drop_once(i64, i64, f); a", "E2002"),
        ("let f = plus(1); fun.run(i64, i64, f, 1)", "E2002"),
    ] {
        rejected(&format!("{once}\nproc main() -> i64 {{ {body} }}"), code);
    }
    // An argument of another type, although it looks the same at run time.
    rejected("proc main() -> i64 { let f = plus(1); let a = fun.call(Str, i64, f, \"\"); fun.drop(i64, i64, f); a }", "E2002");
    rejected("proc main() -> i64 { let f = plus(1); let a = fun.call(i64, Bool, f, 1); fun.drop(i64, i64, f); 0 }", "E2002");
}

/// A program that would need endless functions, through its types and through what they hold.
#[test]
fn endless_makers() {
    rejected(
        "type Pair(T: Own) : Own { pair(a: T, b: i64) }
proc grow(ghost T: Own, make: proc(u: Unit) -> T, free: proc(x: T) -> Unit, n: i64) -> Unit {
  let f = fun.new(T, i64, i64, make(Unit.unit), proc(ref e: T, a: i64) => a, free);
  io.print_i64(fun.call(i64, i64, f, n));
  fun.drop(i64, i64, f);
  if n == 0 { Unit.unit } else {
    grow(Pair(T), proc(u: Unit) => Pair.pair(T, make(u), 2), proc(p: Pair(T)) => { match p { pair(a, b) => free(a) } }, n - 1)
  }
}
proc main() -> i64 { grow(i64, proc(u: Unit) => 1, proc(x: i64) => Unit.unit, 3); 0 }",
        "E3013",
    );
    rejected(
        "proc grow(f: proc(a: i64) -> i64, n: i64) -> fun.Proc(i64, i64) {
  if n == 0 { fun.new(Unit, i64, i64, Unit.unit, proc(ref e: Unit, a: i64) => f(a), nothing) } else { grow(proc(a: i64) => f(f(a)), n - 1) }
}
proc main() -> i64 { io.print_i64(use(grow(proc(a: i64) => a + 1, 3), 0)); 0 }",
        "E3013",
    );
}

/// A type that is not known at run time, and more to hold than the backends allow.
#[test]
fn limits() {
    rejected(
        "fn pick(b: Bool) -> Type { match b { true => i64, false => Bool } }
proc f(b: Bool, g: fun.Proc(pick(b), i64), x: pick(b)) -> i64 { let r = fun.call(pick(b), i64, g, x); fun.drop(pick(b), i64, g); r }
proc main() -> i64 { f(true, plus(1), 1) }",
        "E3007",
    );
    // Two values that are each within the limit, one as the environment and one as a variable
    // around the lambda.
    let program = |depth: u32| {
        let mut src = String::from("type T0 { t(a: i64) }\n");
        let mut make = String::from("let x0 = T0.t(1);");
        for i in 1..=depth {
            src += &format!("type T{i} {{ t(a: T{0}, b: T{0}) }}\n", i - 1);
            make += &format!(" let x{i} = T{i}.t(x{0}, x{0});", i - 1);
        }
        format!(
            "{src}proc main() -> i64 {{ {make}
  io.print_i64(use(fun.new(T{depth}, i64, i64, x{depth}, proc(ref e: T{depth}, a: i64) => {{ match x{depth} {{ t(p, q) => a }} }}, proc(e: T{depth}) => Unit.unit), 1)); 0 }}"
        )
    };
    let depth = vow_backend::limits::MAX_VALUE_SLOTS.ilog2() - 1;
    assert_eq!(run(&program(depth - 1)), "1\n");
    rejected(&program(depth), "E3012");
}

/// The host keeps a stored function between calls, as any other linear value.
#[test]
fn a_host_holds_one() {
    let src = format!(
        "{PRELUDE}
export proc counter(s: Str) -> fun.Proc(i64, i64) {{ length(s) }}
export proc ask(ref f: fun.Proc(i64, i64), a: i64) -> i64 {{ fun.call(i64, i64, f, a) }}
export proc end(f: fun.Proc(i64, i64)) -> Unit {{ fun.drop(i64, i64, f) }}
proc main() -> i64 {{ 0 }}"
    );
    let env = check_files(&["std/fun.vow", &src]).unwrap_or_else(|d| panic!("{d:#?}"));
    let p = vow_lower::lower(&env).unwrap_or_else(|d| panic!("{d:#?}"));
    let mut it = vow_backend::Interpreter::new(&p).expect("valid");
    let mut call = |name: &str, args: &[i64]| match it.call_export(name, args) {
        Ok(vow_backend::Exit::Return(v)) => v,
        other => panic!("{name}: {other:?}"),
    };
    let empty = call(vow_lower::HOST_STR_NEW, &[0]);
    let f = call("counter", &[empty]);
    assert_eq!((call("ask", &[f, 1]), call("ask", &[f, 2])), (1, 2));
    call("end", &[f]);
    assert_eq!(word(it.memory(), vow_lower::runtime::LIVE_BLOCKS), 0);
}
