//! `std/shared.vow` in the reference interpreter, which runs the threads of a program in an order that a
//! seed decides and interrupts them at any memory access: in every order nobody sees a value that
//! somebody else is working on, no change is lost and no block stays behind.

mod common;
use common::race::End;
use common::*;
use vow_backend::{Exit, Interpreter};
use vow_lower::runtime::{LIVE_BLOCKS, LIVE_BYTES};

const FILES: [&str; 2] = ["std/chan.vow", "std/shared.vow"];

fn program(src: &str) -> vow_ir::Program {
    let env = check_files(&[FILES[0], FILES[1], src]).unwrap_or_else(|d| panic!("check failed: {d:#?}"));
    vow_lower::lower(&env).unwrap_or_else(|d| panic!("lower failed: {d:#?}"))
}

/// The program prints `want` and frees everything in each of `n` orders, and as WebAssembly on a machine that
/// sees every race.
fn in_all_orders(n: u64, src: &str, want: &str) {
    let p = program(src);
    for seed in 0..n {
        let mut it = Interpreter::new(&p).expect("valid program");
        it.set_schedule(seed);
        let exit = it.run_main().unwrap_or_else(|e| panic!("order {seed}: {e}"));
        let (blocks, bytes) = (word(it.memory(), LIVE_BLOCKS), word(it.memory(), LIVE_BYTES));
        let out = String::from_utf8_lossy(it.output()).into_owned();
        assert_eq!((&*out, exit, blocks, bytes), (want, Exit::Return(0), 0, 0), "order {seed}");
    }
    for (seed, run) in race_runs(&p, n / 8).into_iter().enumerate() {
        assert_eq!(run, (End::Returned(0), want.to_string(), 0, 0), "order {seed} in WebAssembly");
    }
    in_planned_orders("a cell", &[FILES[0], FILES[1], src], n, want);
}

/// The first error of the program; nothing when it is accepted.
fn refused(src: &str) -> String {
    check_files(&[FILES[0], FILES[1], src]).err().map_or(String::new(), |d| d[0].code.to_string())
}

/// Changes in two steps, with work in between: a change that was lost, or a half done one that somebody
/// saw, would show.
#[test]
fn what_happens_in_a_cell_happens_at_once() {
    in_all_orders(
        200,
        "
type Two : Own { two(a: Str, b: Str) }
proc free(t: Two) -> Unit { match t { two(a, b) => { Str.drop(a); Str.drop(b) } } }
proc work(c: shared.Cell(Two), wrong: chan.Sender(i64), left: i64) -> Unit {
  if left > 0 {
    let d = shared.use(Two, i64, i64, c, left, proc(t: Two, k: i64) => {
      match t { two(a, b) => {
        let d = Str.len(a) - Str.len(b);
        let a = Str.push(a, 'a');
        let b = Str.push(b, 'b');
        shared.Did.did(Two, i64, Two.two(a, b), d)
      } }
    });
    let e = shared.read(Two, Unit, i64, c, Unit.unit, proc(ref t: Two, u: Unit) => Str.len(t.a) - Str.len(t.b));
    let sent = if d == 0 && e == 0 { true } else { chan.put(i64, wrong, d + e) };
    work(c, wrong, left - 1)
  } else { shared.drop(Two, c, free); chan.close(i64, wrong) }
}
proc main() -> i64 {
  let c = shared.new(Two, Two.two(\"\", \"\"));
  let ends(wrong, all) = chan.new(i64, 1, auto);
  spawn work(shared.clone(Two, c), chan.clone_sender(i64, wrong), 3);
  spawn work(shared.clone(Two, c), chan.clone_sender(i64, wrong), 4);
  spawn work(shared.clone(Two, c), wrong, 5);
  let n = loop (n: i64 = 0) -> i64 { match chan.recv(i64, all) { closed => break(n), got(k) => continue(n + 1) } };
  chan.drop(i64, all);
  io.print_i64(n);
  io.print_i64(shared.read(Two, i64, i64, c, 100, proc(ref t: Two, k: i64) => Str.len(t.a) * k + Str.len(t.b)));
  shared.drop(Two, c, free);
  0
}",
        "0\n1212\n",
    );
}

/// The value is freed once, by whoever gives the last handle back, also when that is while another
/// thread has the value, or when nobody ever used it.
#[test]
fn the_last_handle_frees_the_value() {
    in_all_orders(
        200,
        "
proc free(s: Str) -> Unit { io.print_str(s); Str.drop(s) }
proc once(c: shared.Cell(Str)) -> Unit {
  let u = shared.use(Str, Unit, Unit, c, Unit.unit, proc(s: Str, u: Unit) => shared.Did.did(Str, Unit, Str.push(s, 'x'), u));
  shared.drop(Str, c, free)
}
proc give(c: shared.Cell(Str)) -> Unit { shared.drop(Str, c, free) }
proc main() -> i64 {
  let c = shared.new(Str, \"_\");
  par let u = give(shared.clone(Str, c)), v = once(shared.clone(Str, c)), w = once(c);
  let unused = shared.new(Str, \".\");
  shared.drop(Str, unused, free);
  0
}
",
        "_xx.",
    );
}

/// Two cells, taken in the same order by everybody: the shape that cannot deadlock. The outer function
/// gets the inner cell as its argument.
#[test]
fn a_cell_inside_of_another() {
    in_all_orders(
        200,
        "
type Move : Own { move(n: i64, to: shared.Cell(i64)) }
proc transfer(from: shared.Cell(i64), to: shared.Cell(i64), n: i64) -> Unit {
  shared.use(i64, Move, Unit, from, Move.move(n, to), proc(have: i64, m: Move) => {
    match m { move(n, to) => {
      let u = shared.use(i64, i64, Unit, to, n, proc(have: i64, n: i64) => shared.Did.did(i64, Unit, have + n, Unit.unit));
      shared.drop(i64, to, proc(n: i64) => Unit.unit);
      shared.Did.did(i64, Unit, have - n, Unit.unit)
    } }
  });
  shared.drop(i64, from, proc(n: i64) => Unit.unit)
}
proc main() -> i64 {
  let a = shared.new(i64, 100);
  let b = shared.new(i64, 0);
  par let u = transfer(shared.clone(i64, a), shared.clone(i64, b), 30), v = transfer(shared.clone(i64, a), shared.clone(i64, b), 12);
  io.print_i64(shared.use(i64, Unit, i64, a, Unit.unit, proc(n: i64, u: Unit) => shared.Did.did(i64, i64, n, n)));
  io.print_i64(shared.use(i64, Unit, i64, b, Unit.unit, proc(n: i64, u: Unit) => shared.Did.did(i64, i64, n, n)));
  shared.drop(i64, a, proc(n: i64) => Unit.unit);
  shared.drop(i64, b, proc(n: i64) => Unit.unit);
  0
}",
        "58\n42\n",
    );
}

/// The rule about deadlock: a cell used inside of its own use waits for itself, through a handle in the
/// argument or through the cell itself. The interpreter sees that no thread can go on.
#[test]
fn a_cell_in_its_own_use_waits_for_ever() {
    let p = program(
        "
proc main() -> i64 {
  let c = shared.new(i64, 1);
  let n = shared.use(i64, shared.Cell(i64), i64, c, shared.clone(i64, c), proc(n: i64, c: shared.Cell(i64)) => {
    let m = shared.read(i64, Unit, i64, c, Unit.unit, proc(ref n: i64, u: Unit) => n);
    shared.drop(i64, c, proc(n: i64) => Unit.unit);
    shared.Did.did(i64, i64, n, m)
  });
  shared.drop(i64, c, proc(n: i64) => Unit.unit);
  n
}",
    );
    waits_for_ever(&p);
    let p = program(
        "
proc main() -> i64 {
  let c = shared.new(i64, 1);
  let n = shared.use(i64, Unit, i64, c, Unit.unit, proc(n: i64, u: Unit) => {
    let m = shared.read(i64, Unit, i64, c, u, proc(ref n: i64, u: Unit) => n);
    shared.Did.did(i64, i64, n, m)
  });
  shared.drop(i64, c, proc(n: i64) => Unit.unit);
  n
}",
    );
    waits_for_ever(&p);
}

fn waits_for_ever(p: &vow_ir::Program) {
    let mut it = Interpreter::new(p).expect("valid program");
    let e = it.run_main().expect_err("goes on");
    assert!(e.to_string().contains("wait"), "{e}");
    assert!(race_runs(p, 20).iter().all(|r| r.0 == End::Deadlock));
}

/// What the types rule out: to keep the value, to lose it, to give two back, to consume another linear
/// value from inside, and to use a handle after it was given back.
#[test]
fn what_a_cell_does_not_allow() {
    let main = |body: &str| {
        format!(
            "
proc id(s: Str) -> Unit {{ Str.drop(s) }}
proc main() -> i64 {{ let c = shared.new(Str, \"a\"); let t = \"b\"; {body} shared.drop(Str, c, id); Str.drop(t); 0 }}"
        )
    };
    let did = "shared.Did.did(Str, Unit, s, u)";
    check_files(&[FILES[0], FILES[1], &main(&format!("shared.use(Str, Unit, Unit, c, Unit.unit, proc(s: Str, u: Unit) => {did});"))])
        .expect("the right one");
    let cases = [
        (
            "let s = shared.use(Str, Unit, Str, c, Unit.unit, proc(s: Str, u: Unit) => shared.Did.did(Str, Str, s, s)); Str.drop(s);",
            "E2502",
        ),
        ("shared.use(Str, Unit, Unit, c, Unit.unit, proc(s: Str, u: Unit) => shared.Did.did(Str, Unit, \"x\", u));", "E2503"),
        ("shared.read(Str, Unit, Str, c, Unit.unit, proc(ref s: Str, u: Unit) => s);", "E2505"),
        ("shared.use(Str, Unit, Unit, c, Unit.unit, proc(s: Str, u: Unit) => { Str.drop(t); shared.Did.did(Str, Unit, s, u) });", "E2509"),
        ("shared.drop(Str, c, id);", "E2502"),
        ("let cell(back, out) = c;", "E2502"),
    ];
    let wrong: Vec<_> = cases.iter().map(|(body, code)| (body, code, refused(&main(body)))).filter(|(_, code, got)| *code != got).collect();
    assert!(wrong.is_empty(), "{wrong:#?}");
}
