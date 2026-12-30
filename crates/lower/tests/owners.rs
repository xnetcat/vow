//! `std/arc.vow` and `std/box.vow` in the reference interpreter and in WebAssembly, `arc` in many orders of the threads. Every order must give
//! the same result, end, and leave no block behind. (On real threads: `crates/cli/tests/owners.rs`.)

mod common;
use common::race::End;
use common::*;
use vow_backend::{Exit, Interpreter};
use vow_lower::runtime::{LIVE_BLOCKS, LIVE_BYTES};

const PRELUDE: &str = "
type Pair { pair(a: i64, b: u8, on: Bool) }
type Words : Own { words(all: vec.Vec(Str), more: i64) }
type Tree : Own { leaf(n: i64), node(l: arc.Arc(Tree), r: arc.Arc(Tree)) }
fn words(ref s: Str) -> Words { Words.words(vec.push(vec.push(vec.new(Str), Str.clone(s)), \"two\"), 7) }
proc gone(w: Words) { match w { words(all, more) => vec.free_all(all, Str.drop) } }
fn count(ref w: Words) -> i64 { vec.len(w.all) + w.more }
proc free(t: Tree) { match t { leaf(n) => Unit.unit, node(l, r) => { arc.free(l, free); arc.free(r, free); } } }
proc full(d: i64) -> Tree {
  if d <= 0 { Tree.leaf(1) } else { let half = arc.new(full(d - 1)); let other = arc.clone(half); Tree.node(half, other) }
}
proc sum(ref t: Tree) -> i64 { match t { leaf(n) => n, node(l, r) => sum(arc.at(l)) + sum(arc.at(r)) } }
proc total(r: chan.Receiver(i64)) -> i64 {
  let n = loop (n: i64 = 0) -> i64 { match chan.recv(r) { got(x) => continue(n + x), closed => break(n) } };
  chan.drop(r);
  n
}
";

const LIBRARY: [&str; 8] =
    ["std/option.vow", "std/vec.vow", "std/table/key.vow", "std/u8.vow", "std/chan.vow", "std/shared.vow", "std/arc.vow", "std/box.vow"];

fn files(body: &str) -> Vec<&str> {
    LIBRARY.into_iter().chain([body]).collect()
}

/// The program prints `want` and frees everything in each of `n` orders.
fn in_all_orders(name: &str, n: u64, src: &str, want: &str) {
    let body = format!("{PRELUDE}{src}");
    let env = check_files(&files(&body)).unwrap_or_else(|d| panic!("check failed: {d:#?}"));
    let p = vow_lower::lower(&env).unwrap_or_else(|d| panic!("lower failed: {d:#?}"));
    for seed in 0..n {
        let mut it = Interpreter::new(&p).expect("valid program");
        it.set_schedule(seed);
        let exit = it.run_main().unwrap_or_else(|e| panic!("{name}, order {seed}: {e}"));
        let (blocks, bytes) = (word(it.memory(), LIVE_BLOCKS), word(it.memory(), LIVE_BYTES));
        let out = String::from_utf8_lossy(it.output()).into_owned();
        assert_eq!((&*out, exit, blocks, bytes), (want, Exit::Return(0), 0, 0), "{name}, order {seed}");
    }
    if !src.contains("spawn") {
        assert_eq!(run_all_files(&files(&body)), (want.to_string(), 0), "{name}");
        return;
    }
    for (seed, run) in race_runs(&p, n / 2).into_iter().enumerate() {
        assert_eq!(run, (End::Returned(0), want.to_string(), 0, 0), "{name}, order {seed} in WebAssembly");
    }
    in_planned_orders(name, &files(&body), 20 * n, want);
}

/// Without a thread: every kind of value, handles in handles, and a large value.
#[test]
fn values_of_every_kind() {
    let src = "
proc main() -> i64 {
  let a = arc.new(5);
  let b = arc.clone(a);
  io.print_i64(arc.at(a) + arc.at(b));
  arc.drop(a);
  io.print_i64(match arc.release(b) { shared => 0, last(n) => n });
  let p = arc.new(Pair.pair(1, 200, true));
  io.print_i64(if arc.at(p).on { arc.at(p).b } else { 0 });
  arc.drop(p);
  let f = arc.new(0.5);
  io.print_i64(f64.to_i64(arc.at(f) *. 8.0));
  arc.drop(f);
  let u = arc.new(Unit.unit);
  let v = arc.clone(u);
  arc.drop(u);
  arc.drop(v);
  let w = arc.new(words(\"one\"));
  let hs = vec.push(vec.push(vec.new(arc.Arc(Words)), arc.clone(w)), arc.clone(w));
  let outer = arc.new(hs);
  io.print_i64(match arc.release(w) { shared => 1, last(w) => { gone(w); 0 } });
  arc.free(outer, proc(hs) => vec.drain(hs, proc(h) => { io.print_i64(count(arc.at(h))); arc.free(h, gone); }));
  let t = full(6);
  io.print_i64(sum(t));
  free(t);
  let x = box.new(words(\"one\"));
  let y = box.clone(x, fn(ref w) => words(\"more\"));
  io.print_i64(count(box.at(x)) + count(box.at(y)));
  let x = box.update(x, fn(w) => match w { words(all, more) => Words.words(all, more + 1) });
  let w = box.take(x);
  io.print_i64(count(w));
  gone(w);
  box.free_with(y, gone);
  let n = box.new(9);
  io.print_i64(box.at(n) + box.take(n));
  0
}";
    let src = src.replace("io.print_i64(box.at(n) + box.take(n));", "let m = box.at(n); io.print_i64(m + box.take(n));");
    in_all_orders("values", 2, &src, "10\n5\n200\n4\n1\n9\n9\n64\n18\n10\n18\n");
}

/// The last handle is given back by whoever comes last, and that one frees the value.
#[test]
fn threads_give_back_their_handles() {
    let src = "
proc counted(a: arc.Arc(Words), out: chan.Sender(i64)) {
  let more = arc.clone(a);
  chan.put(out, count(arc.at(a)));
  arc.free(a, gone);
  chan.put(out, count(arc.at(more)));
  arc.free(more, gone);
  chan.close(out);
}
proc main() -> i64 {
  let ends(to, from) = chan.new(i64, 2);
  let a = arc.new(words(\"one\"));
  spawn counted(arc.clone(a), chan.clone_sender(to));
  spawn counted(arc.clone(a), chan.clone_sender(to));
  spawn counted(a, to);
  io.print_i64(total(from));
  0
}";
    in_all_orders("threads", 60, src, "54\n");
}

/// Exactly one thread finds that its handle was the last one.
#[test]
fn one_handle_is_the_last() {
    let src = "
proc last(a: arc.Arc(Str), out: chan.Sender(i64)) {
  chan.put(out, match arc.release(a) { shared => 0, last(s) => { let n = Str.len(s); Str.drop(s); n } });
  chan.close(out);
}
proc main() -> i64 {
  let ends(to, from) = chan.new(i64, 3);
  let a = arc.new(\"four\");
  spawn last(arc.clone(a), chan.clone_sender(to));
  spawn last(arc.clone(a), chan.clone_sender(to));
  spawn last(a, to);
  io.print_i64(total(from));
  0
}";
    in_all_orders("the last", 60, src, "4\n");
}

/// What a thread wrote into a cell in the value is there for the one that frees it, and what is lent to the calls of a `par let` too.
#[test]
fn a_cell_in_the_value() {
    let src = "
proc add(a: arc.Arc(shared.Cell(i64)), n: i64, out: chan.Sender(i64)) {
  shared.use(i64, i64, Unit, arc.at(a), n, proc(s: i64, n: i64) => shared.Did.did(i64, Unit, s + n, Unit.unit));
  arc.free(a, proc(c) => shared.drop(c, proc(s: i64) => Unit.unit));
  chan.close(out);
}
proc main() -> i64 {
  let ends(to, from) = chan.new(i64, 1);
  let a = arc.new(shared.new(i64, 1));
  spawn add(arc.clone(a), 20, chan.clone_sender(to));
  spawn add(arc.clone(a), 300, to);
  total(from);
  io.print_i64(shared.read(i64, i64, i64, arc.at(a), 0, proc(ref s: i64, n: i64) => s));
  arc.free(a, proc(c) => shared.drop(c, proc(s: i64) => Unit.unit));
  let t = full(4);
  par let x = sum(t),
      y = sum(t);
  io.print_i64(x + y);
  free(t);
  0
}";
    let src = src.replace("proc(ref s: i64, n: i64) => s", "proc(s: i64, n: i64) => s");
    in_all_orders("a cell", 40, &src, "321\n32\n");
}

/// A constructor with a box in it is as large as one with a number (docs/COOKBOOK.md, `report.vow`).
#[test]
fn a_box_makes_the_other_constructors_small() {
    for (field, value, bytes) in
        [("Report", "Report.report(1, 2, 3, 4, 5)", 48), ("box.Box(Report)", "box.new(Report.report(1, 2, 3, 4, 5))", 16)]
    {
        let body = format!(
            "
type Report {{ report(year: i64, first: i64, second: i64, third: i64, fourth: i64) }}
type Line : Own {{ number(n: i64), year(all: {field}) }}
proc main() -> i64 {{
  let v = loop (i: i64 = 0, v: vec.Vec(Line) = vec.new(Line)) -> vec.Vec(Line) {{
    if i < 1000 {{ continue(i + 1, vec.push(v, Line.number(i))) }} else {{ break(vec.push(v, Line.year({value}))) }}
  }};
  let n = vec.len(v);
  // There is no such block, and the program ends with the vector in its memory.
  let b = Bytes.new(1152921504606846976, 0);
  Bytes.drop(b);
  vec.free_all(v, fn(l) => match l {{ number(n) => Unit.unit, year(all) => {{ let r = {taken}; Unit.unit }} }});
  n
}}",
            taken = if field == "Report" { "all" } else { "box.take(all)" }
        );
        let env = check_files(&files(&body)).unwrap_or_else(|d| panic!("check failed: {d:#?}"));
        let p = vow_lower::lower(&env).unwrap_or_else(|d| panic!("lower failed: {d:#?}"));
        let mut it = Interpreter::new(&p).expect("valid program");
        assert!(matches!(it.run_main(), Ok(Exit::Abort(_))), "{field}");
        // The vector has room for 1024 elements.
        let each = word(it.memory(), LIVE_BYTES) / 1024;
        assert_eq!(each, bytes, "{field}");
    }
}
