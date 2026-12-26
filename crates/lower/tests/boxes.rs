//! Who owns the block of a field that is kept behind a pointer (docs/LANGUAGE.md 9.3): the value that has the
//! field, whatever is in the block. What is in there may be copied (`x: Tag(D)`), and then the
//! variable of a pattern looks the same in a `match` that takes the value and in one that borrows it.
//!
//! Every program runs in the interpreter, natively with and without the optimiser and as
//! WebAssembly, must leave no block behind, and is compiled for both ARM64 systems.

mod common;
use common::*;
use vow_backend::{Exit, Options, Target};

fn run_with(std: &[&str], src: &str) -> String {
    let src = format!("{TYPES}{src}");
    let mut files = std.to_vec();
    files.push(&src);
    let (out, code) = run_all_files(&files);
    assert_eq!(code, 0, "{out}");
    let env = check_files(&files).expect("checked before");
    for target in [Target::Arm64Linux, Target::Arm64Macos] {
        let p = vow_lower::lower_for(&env, target).unwrap_or_else(|d| panic!("{target:?}: {d:#?}"));
        for optimize in [false, true] {
            vow_backend::emit_native(&p, &Options { optimize, ..Options::default() }, target).unwrap_or_else(|e| panic!("{target:?}: {e}"));
        }
    }
    out
}

fn run(src: &str) -> String {
    run_with(&[], src)
}

/// `Tag(T)` says nothing about a `T` but its name, so it may be copied and still have the linear
/// type itself as its argument. `Big` takes blocks of the same sizes, to be given a block that was
/// freed too early.
const TYPES: &str = "
type Tag(T: Own) { tag(n: i64) } derive (eq, show)
type Wide(T: Own) { wide(a: i64, b: i64, c: Bool) }
";

/// Borrowed again and again, with allocations between, and freed once.
#[test]
fn a_borrowing_match_leaves_the_block() {
    let out = run("
type D : Own { d(x: Tag(D), s: Str) }
fn look(ref d: D) -> i64 { match d { d(x, s) => match x { tag(n) => n * 10 + Str.len(s) } } }
fn drop(d: D) -> Unit { match d { d(x, s) => Str.drop(s) } }
proc main() -> i64 {
  let a = D.d(Tag.tag(D, 41), \"abc\");
  io.print_i64(look(a));
  let b = D.d(Tag.tag(D, 42), \"wxyz\");
  io.print_i64(look(a) + look(a));
  io.print_i64(look(b));
  drop(a);
  let c = D.d(Tag.tag(D, 43), \"\");
  io.print_i64(look(b));
  io.print_i64(look(c));
  drop(b); drop(c);
  0
}");
    assert_eq!(out, "413\n826\n424\n424\n430\n");
}

/// Blocks that were freed three times went to three values at once.
#[test]
fn no_two_values_share_a_block() {
    let out = run("
type D : Own { d(x: Tag(D)) }
fn look(ref d: D) -> i64 { match d { d(x) => match x { tag(n) => n } } }
fn drop(d: D) -> Unit { match d { d(x) => Unit.unit } }
proc main() -> i64 {
  let a = D.d(Tag.tag(D, 41));
  let n = look(a) + look(a);
  drop(a);
  let p = D.d(Tag.tag(D, 1));
  let q = D.d(Tag.tag(D, 2));
  let r = D.d(Tag.tag(D, 3));
  io.print_i64(look(p) * 100 + look(q) * 10 + look(r));
  match p { d(x) => match x { tag(n) => io.print_i64(n) } };
  match q { d(x) => match x { tag(n) => io.print_i64(n) } };
  match r { d(x) => match x { tag(n) => io.print_i64(n) } };
  io.print_i64(n);
  0
}");
    assert_eq!(out, "123\n1\n2\n3\n82\n");
}

/// What is proved about a value stays true of it: an index in its bounds, and two results that are equal.
#[test]
fn proofs_about_what_is_in_the_block_hold() {
    let out = run("
type Ix(T: Own) { ix(pad: i64, i: i64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < 4, true)) }
type D : Own { d(x: Ix(D), a: Array(i64, 4)) }
type Any(T: Own) { any(a: i64, b: i64) }
type C : Own { c(x: Any(C)) }
fn at(ref d: D) -> i64 { match d { d(x, a) => match x { ix(pad, i, lo, hi) => Array.get(i64, 4, a, i, lo, hi) } } }
type E : Own { e(x: Tag(E)) }
fn look(ref e: E) -> i64 { match e { e(x) => match x { tag(n) => n } } }
proc main() -> i64 {
  let a = D.d(Ix.ix(D, 1, 1, auto, auto), Array.new(i64, 4, 7));
  io.print_i64(at(a));
  let c = C.c(Any.any(C, 1099511627776, 1099511627776));
  io.print_i64(at(a));
  match c { c(x) => Unit.unit };
  match a { d(x, a) => Array.drop(i64, 4, a) };
  let e = E.e(Tag.tag(E, 41));
  let p = look(e);
  let f = E.e(Tag.tag(E, 1));
  let q = look(e);
  match e { e(x) => Unit.unit };
  match f { e(x) => Unit.unit };
  if p == q with h { io.print_str(\"equal\\n\"); 0 } else {
    ghost let f: Eq(Bool, true, false) = auto;
    io.print_str(\"unreachable code runs\\n\"); 1
  }
}");
    assert_eq!(out, "7\n7\nequal\n");
}

/// `a.x.n` borrows `a`, whether it is owned or borrowed itself; of a value that nobody has a name
/// for, it takes the value.
#[test]
fn field_access() {
    let out = run("
type D : Own { d(x: Tag(D), w: Wide(D), s: Str) }
type E : Own { e(x: Tag(E), n: i64) }
type In : Own { in(d: D, t: Tag(In)) }
fn sum(ref d: D) -> i64 { d.x.n + d.w.b + (if d.w.c { 1000 } else { 0 }) + Str.len(d.s) }
fn deep(ref i: In) -> i64 { i.d.x.n + i.t.n + sum(i.d) }
fn drop(d: D) -> Unit { match d { d(x, w, s) => Str.drop(s) } }
fn made(n: i64) -> E { E.e(Tag.tag(E, n), n + 1) }
proc main() -> i64 {
  let a = D.d(Tag.tag(D, 41), Wide.wide(D, 1, 2, true), \"abc\");
  io.print_i64(a.x.n);
  let b = D.d(Tag.tag(D, 52), Wide.wide(D, 3, 4, false), \"xyzw\");
  io.print_i64(a.x.n + a.w.a);
  io.print_i64(sum(a) + sum(b));
  let x = a.x;
  let w = b.w;
  let k = a.x.n;
  drop(a);
  let c = D.d(Tag.tag(D, 63), Wide.wide(D, 5, 6, true), \"\");
  io.print_i64(match x { tag(n) => n } + k + w.b);
  let i = In.in(b, Tag.tag(In, 7));
  io.print_i64(deep(i));
  io.print_i64(deep(i) + c.x.n);
  match i { in(d, t) => { io.print_i64(t.n + d.x.n); drop(d) } };
  drop(c);
  io.print_i64(made(5).x.n);
  io.print_i64(made(6).n);
  0
}");
    // sum(a) = 41 + 2 + 1000 + 3, sum(b) = 52 + 4 + 0 + 4.
    assert_eq!(out, "41\n42\n1106\n86\n119\n182\n59\n5\n7\n");
}

/// Every way to take a value, with the variable for the block's content used, unused, in `_`, moved on
/// and in a loop.
#[test]
fn taking_the_value_frees_the_block_once() {
    let out = run("
type D : Own { none, one(x: Tag(D)), two(x: Tag(D), next: D, y: Wide(D)) }
fn size(ref d: D) -> i64 { match d { two(x, next, y) => 1 + size(next), _ => 0 } }
fn is_one(d: D) -> Bool { match d { one(x) => true, none => false, two(x, next, y) => is_one(next) } }
fn next_of(d: D) -> D { match d { two(x, next, y) => next, none => D.none, one(x) => D.one(x) } }
fn bump(d: D) -> D {
  match d { none => D.none, one(x) => D.one(Tag.tag(D, x.n + 1)), two(x, next, y) => D.two(Tag.tag(D, x.n + 1), bump(next), y) }
}
fn sum(d: D, s: i64) -> i64 { match d { none => s, one(x) => s + x.n, two(x, next, y) => sum(next, s * 10 + x.n + y.a) } }
proc build(n: i64) -> D {
  loop (i: i64 = 0, d: D = D.one(Tag.tag(D, 9))) -> D {
    if i < n { continue(i + 1, D.two(Tag.tag(D, i), d, Wide.wide(D, 1, 2, true))) } else { break(d) }
  }
}
type S : Own { s(x: Tag(S), y: Tag(S)) }
proc main() -> i64 {
  let d = bump(build(3));
  io.print_i64(size(d) * 100 + size(d));
  let e = next_of(d);
  io.print_i64(sum(e, 0));
  io.print_i64(if is_one(build(4)) { 1 } else { 0 });
  let unused = is_one(build(2));
  let s = S.s(Tag.tag(S, 5), Tag.tag(S, 6));
  let s(x, y) = s;
  let t = S.s(y, x);
  io.print_i64(t.x.n * 10 + t.y.n);
  match t { s(_, y) => io.print_i64(y.n) };
  match S.s(x, x) { _ => Unit.unit };
  0
}");
    // 2, 1 and 9, bumped and without the first: ((0 + 2 + 1) * 10 + 1 + 1), and 10 of the end.
    assert_eq!(out, "303\n42\n1\n65\n5\n");
}

/// The functions that `derive` writes borrow and take values in every way there is.
#[test]
fn derived_functions() {
    let out = run_with(
        &["std/vec.vow", "std/list.vow"],
        "
type D : Own { nil, d(x: Tag(D), next: D), many(all: vec.Vec(Tag(D)), kids: list.List(D), t: Tag(Tag(D))) } derive (free, clone, eq, show)
proc main() -> i64 {
  let a = D.d(Tag.tag(D, 1), D.d(Tag.tag(D, 2), D.nil));
  let all = vec.push(Tag(D), vec.push(Tag(D), vec.new(Tag(D)), Tag.tag(D, 5)), Tag.tag(D, 6));
  let b = D.many(all, list.List.cons(D, a, list.List.nil(D)), Tag.tag(Tag(D), 7));
  let c = D.clone(b);
  let x = D.eq(b, c); let y = D.eq(b, c); let z = D.eq(c, c);
  io.print_i64(if x && y && z { 1 } else { 0 });
  std.print_line(D.show(b));
  D.free(b);
  std.print_line(D.show(c));
  std.print_line(D.show(c));
  D.free(c);
  0
}",
    );
    let shown = "many([tag(5), tag(6)], [d(tag(1), d(tag(2), nil))], tag(7))";
    assert_eq!(out, format!("1\n{shown}\n{shown}\n{shown}\n"));
}

/// Containers in containers. Values of `D(i64)` and `D(Pt)` have the same layout, a pointer, and blocks of
/// different sizes.
#[test]
fn nested_twice_and_at_several_types() {
    let out = run_with(&["std/vec.vow"], "
type Pt { pt(x: i64, y: i64, z: i64) }
type Sel(T: Own, A: Type) { sel(a: A, n: i64) }
type Opt(A: Type) { no, yes(a: A) }
type D(A: Type) : Own { d(x: Sel(D(A), A)) }
fn num(ghost A: Type, ref d: D(A)) -> i64 { match d { d(x) => match x { sel(a, n) => n } } }
fn get(ghost A: Type, ref d: D(A)) -> A { d.x.a }
fn drop(ghost A: Type, d: D(A)) -> A { match d { d(x) => x.a } }
type In : Own { in(x: Sel(Sel(In, i64), Opt(Tag(In))), y: Opt(Sel(In, Tag(In))), v: vec.Vec(Opt(Tag(In)))) }
fn total(ref i: In) -> i64 {
  match i { in(x, y, v) => (match x.a { no => 0, yes(t) => t.n }) + x.n + (match y { no => 0, yes(s) => s.a.n * s.n }) + vec.len(Opt(Tag(In)), v) }
}
proc main() -> i64 {
  let a = D.d(i64, Sel.sel(D(i64), i64, 1, 2));
  let b = D.d(Pt, Sel.sel(D(Pt), Pt, Pt.pt(3, 4, 5), 6));
  let c = D.d(Opt(Pt), Sel.sel(D(Opt(Pt)), Opt(Pt), Opt.yes(Pt, Pt.pt(7, 8, 9)), 10));
  io.print_i64(num(i64, a) + num(Pt, b) * 10 + num(Opt(Pt), c) * 100);
  io.print_i64(get(i64, a) + get(Pt, b).y * 10 + (match get(Opt(Pt), c) { no => 0, yes(p) => p.z * 100 }));
  io.print_i64(num(i64, a) + num(Pt, b) * 10 + num(Opt(Pt), c) * 100);
  io.print_i64(drop(i64, a) + drop(Pt, b).z + (match drop(Opt(Pt), c) { no => 0, yes(p) => p.x }));
  let v = vec.push(Opt(Tag(In)), vec.new(Opt(Tag(In))), Opt.yes(Tag(In), Tag.tag(In, 1)));
  let i = In.in(Sel.sel(Sel(In, i64), Opt(Tag(In)), Opt.yes(Tag(In), Tag.tag(In, 11)), 12), Opt.yes(Sel(In, Tag(In)), Sel.sel(In, Tag(In), Tag.tag(In, 13), 14)), v);
  io.print_i64(total(i));
  io.print_i64(total(i));
  match i { in(x, y, v) => { vec.drop(Opt(Tag(In)), v); io.print_i64(x.n) } };
  0
}");
    // 11 + 12 + 13 * 14 + 1.
    assert_eq!(out, "1062\n941\n1062\n13\n206\n206\n12\n");
}

/// In a group, in a stored function (what it holds, what it is given and what it returns), in `par let`, and
/// in a value that a container of the library holds.
#[test]
fn through_groups_and_stored_functions() {
    let out = run_with(&["std/vec.vow", "std/fun.vow"], "
type D : Own { nil, d(x: Tag(D), next: D) } derive (free, clone, eq, show)
rec {
  proc ping(n: i64, d: D) -> D { if n == 0 { d } else { pong(d, n - 1) } }
  proc pong(d: D, n: i64) -> D { let k = seen(d); let c = D.clone(d); D.free(d); ping(n, D.d(Tag.tag(D, k), c)) }
  proc seen(ref d: D) -> i64 { match d { nil => 0, d(x, next) => { let k = seen(next); x.n + k } } }
}
// It holds one, and returns another.
type S : Own { stop, s(x: Tag(S), f: fun.Proc(i64, S)) }
proc make(k: i64) -> S {
  S.s(Tag.tag(S, k), fun.new(i64, i64, S, k, proc(ref k: i64, a: i64) => if a == 0 { S.stop } else { make(k + a) }, proc(k: i64) => Unit.unit))
}
proc drop_s(s: S) -> Unit { match s { stop => Unit.unit, s(x, f) => fun.drop(i64, S, f) } }
proc ask(ref f: fun.Proc(i64, Str), n: i64) -> Str { fun.call(i64, Str, f, n) }
proc main() -> i64 {
  let d = ping(3, D.d(Tag.tag(D, 1), D.nil));
  std.print_line(D.show(d));
  let f = fun.new(D, i64, Str, D.clone(d), proc(ref e: D, n: i64) => { let k = seen(e); if n == k { D.show(e) } else { Str.from_i64(k) } }, proc(e: D) => D.free(e));
  par let p = ask(f, 8), q = ask(f, 1), r = ask(f, 8);
  std.print_line(p); std.print_line(q); std.print_line(r);
  let once = fun.once(D, D, Bool, D.clone(d), proc(e: D, x: D) => { let r = D.eq(e, x); D.free(e); D.free(x); r }, proc(e: D) => D.free(e));
  let unused = fun.once(D, D, Bool, D.clone(d), proc(e: D, x: D) => { D.free(e); D.free(x); false }, proc(e: D) => D.free(e));
  let same = fun.run(D, Bool, once, d);
  fun.drop_once(D, Bool, unused);
  fun.drop(i64, Str, f);
  let a = make(7);
  match a { stop => Unit.unit, s(x, f) => {
    let b = fun.call(i64, S, f, 5);
    fun.drop(i64, S, f);
    match b { stop => Unit.unit, s(y, g) => { io.print_i64(x.n * 100 + y.n); let e = fun.call(i64, S, g, 0); drop_s(e); fun.drop(i64, S, g) } }
  } };
  if same { 0 } else { 1 }
}");
    let shown = "d(tag(4), d(tag(2), d(tag(1), d(tag(1), nil))))";
    assert_eq!(out, format!("{shown}\n{shown}\n8\n{shown}\n712\n"));
}

/// A program with threads, on a machine that sees every race and in the interpreter, in several orders.
#[test]
fn across_threads() {
    let src = format!("{TYPES}{}", "
type Msg : Own { ask(id: Tag(Msg), reply: chan.Sender(Msg)), done(id: Tag(Msg), next: Msg), end }
proc drop_msg(m: Msg) -> Unit { match m { ask(id, r) => chan.close(Msg, r), done(id, next) => drop_msg(next), end => Unit.unit } }
fn id(ref m: Msg) -> i64 { match m { ask(i, r) => i.n, done(i, next) => i.n + id(next), end => 0 } }
proc give(ref s: chan.Sender(Msg), m: Msg) -> Unit { match chan.send(Msg, s, m) { sent => Unit.unit, refused(m) => drop_msg(m) } }
// Answers with the number that it reads twice, before and after it makes the answer. `over` is closed when
// nothing is left to do, which `main` waits for.
proc serve(r: chan.Receiver(Msg), over: chan.Sender(Msg)) -> Unit {
  match chan.recv(Msg, r) {
    closed => { chan.finish(Msg, r, drop_msg); chan.close(Msg, over) },
    got(m) => {
      let n = id(m);
      let e = Msg.done(Tag.tag(Msg, n), Msg.done(Tag.tag(Msg, 100), Msg.end));
      let k = id(m);
      match m {
        ask(i, reply) => { give(reply, if n == k && i.n == k { e } else { drop_msg(e); Msg.end }); chan.close(Msg, reply) },
        done(i, next) => { drop_msg(next); drop_msg(e) },
        end => drop_msg(e),
      };
      serve(r, over)
    },
  }
}
proc client(s: chan.Sender(Msg), reply: chan.Sender(Msg), n: i64) -> Unit {
  let m = Msg.ask(Tag.tag(Msg, n), reply);
  let k = id(m);
  give(s, m);
  give(s, Msg.done(Tag.tag(Msg, k), Msg.end));
  chan.close(Msg, s)
}
proc total(ref r: chan.Receiver(Msg), n: i64) -> i64 { match chan.recv(Msg, r) { closed => n, got(m) => { let k = id(m); drop_msg(m); total(r, n + k) } } }
proc main() -> i64 {
  let ends(s, r) = chan.new(Msg, 2, auto);
  let ends(back, all) = chan.new(Msg, 1, auto);
  spawn serve(r, chan.clone_sender(Msg, back));
  spawn client(chan.clone_sender(Msg, s), chan.clone_sender(Msg, back), 3);
  spawn client(s, back, 4);
  let n = total(all, 0);
  chan.finish(Msg, all, drop_msg);
  io.print_i64(n);
  0
}");
    let env = check_files(&["std/chan.vow", &src]).unwrap_or_else(|d| panic!("{d:#?}"));
    let p = vow_lower::lower(&env).expect("lowers");
    for seed in 0..40 {
        let mut it = vow_backend::Interpreter::new(&p).expect("valid program");
        it.set_schedule(seed);
        assert_eq!(it.run_main().expect("runs"), Exit::Return(0), "seed {seed}");
        assert_eq!(it.output(), b"207\n", "seed {seed}");
        assert_eq!(word(it.memory(), vow_lower::runtime::LIVE_BLOCKS), 0, "seed {seed}");
    }
    for (seed, run) in race_runs(&p, 40).into_iter().enumerate() {
        assert_eq!(run, (race::End::Returned(0), "207\n".to_string(), 0, 0), "order {seed} in WebAssembly");
    }
}

/// The host has a value of such a type as the address of a block of its own.
#[test]
fn values_of_the_host() {
    let p = lower(&format!(
        "{TYPES}{}",
        "
type D : Own { d(x: Tag(D), n: i64) }
export proc make(n: i64) -> D { D.d(Tag.tag(D, n), n + 1) }
export proc look(ref d: D) -> i64 { d.x.n * 10 + d.n }
export proc bump(d: D) -> D { match d { d(x, n) => D.d(Tag.tag(D, x.n + n), n) } }
export proc take(d: D) -> i64 { match d { d(x, n) => x.n } }
proc main() -> i64 { 0 }"
    ));
    // Without a second value, all blocks of a size have one of two addresses; the calls below find
    // them by the results of `make` and `bump`.
    let first = wasm_session(&p, &[("make", vec![4])]).exits[0].code();
    let calls = [("make", vec![4]), ("look", vec![first]), ("look", vec![first])];
    let s = wasm_session(&p, &calls);
    assert_eq!(s.exits[1..], [Exit::Return(45), Exit::Return(45)]);
    let calls = [("make", vec![4]), ("look", vec![first]), ("bump", vec![first])];
    let second = wasm_session(&p, &calls).exits[2].code();
    let calls = [
        ("make", vec![4]),
        ("look", vec![first]),
        ("bump", vec![first]),
        ("look", vec![second]),
        ("look", vec![second]),
        ("take", vec![second]),
    ];
    let s = wasm_session(&p, &calls);
    assert_eq!(s.exits[3..], [Exit::Return(95), Exit::Return(95), Exit::Return(9)]);
    assert_eq!((s.live_blocks, s.live_bytes), (0, 0));
}

/// A value that may be copied has no field with a block: there would be nobody to free it.
#[test]
fn copyable_types_have_no_such_field() {
    for src in [
        "type D { e, d(x: Tag(D)) } proc main() -> i64 { let d = D.d(Tag.tag(D, 1)); 0 }",
        "type D { e, d(x: D) } proc main() -> i64 { let d = D.d(D.e); 0 }",
        "type C(T: Type) { c(n: i64) } type D { d(x: C(C(D))) } type E : Own { e(x: D, y: Tag(E)) }
         proc main() -> i64 { let e = E.e(D.d(C.c(C(D), 1)), Tag.tag(E, 2)); match e { e(x, y) => y.n } }",
    ] {
        rejects(&format!("{TYPES}{src}"), "E3005");
    }
}

/// The code that loads a value looks for its constructor in a tree: 1,200 constructors in one chain of comparisons
/// nested deeper than the backends allow.
#[test]
fn values_with_many_constructors_are_loaded() {
    // `c0`, `c1(..)`, .. with numbers and strings, and the same in a tree of comparisons.
    fn pick(from: i64, to: i64) -> String {
        if to - from == 1 {
            return match from % 3 {
                0 => format!("Many.c{from}"),
                1 => format!("Many.c{from}(n * 2)"),
                _ => format!("Many.c{from}(\"x\", n * 3)"),
            };
        }
        let middle = (from + to) / 2;
        format!("if n < {middle} {{ {} }} else {{ {} }}", pick(from, middle), pick(middle, to))
    }
    for count in [2, 3, 16, 17, 32, 33, 49, 1200] {
        let of = |f: &dyn Fn(i64) -> String| (0..count).map(f).collect::<String>();
        let list = of(&|k| [format!("c{k}, "), format!("c{k}(a: i64), "), format!("c{k}(s: Str, a: i64), ")][(k % 3) as usize].clone());
        let values = of(&|k| {
            [format!("c{k} => {k}, "), format!("c{k}(a) => a + {k}, "), format!("c{k}(s, a) => a + Str.len(s) + {k}, ")][(k % 3) as usize]
                .clone()
        });
        let frees = of(&|k| {
            [format!("c{k} => Unit.unit, "), format!("c{k}(_) => Unit.unit, "), format!("c{k}(s, _) => Str.drop(s), ")][(k % 3) as usize]
                .clone()
        });
        let out = run_with(
            &["std/vec.vow"],
            &format!(
                "type Many : Own {{ {list} }}
fn many(n: i64) -> Many {{ {} }}
fn value(ref x: Many) -> i64 {{ match x {{ {values} }} }}
fn free(x: Many) -> Unit {{ match x {{ {frees} }} }}
proc main() -> i64 {{
  let start: vec.Vec(Many) = vec.new();
  let v = for n in 0..{count} with v: vec.Vec(Many) = start {{ vec.push(v, many(n)) }};
  let wrong = for n in 0..vec.len(v) with wrong: i64 = 0 {{
let m = i64.rem(n, 3);
    let want = n + (if m == 0 {{ 0 }} else if m == 1 {{ n * 2 }} else {{ n * 3 + 1 }});
    if value(v[n]) == want {{ wrong }} else {{ wrong + 1 }}
  }};
  io.print_i64(vec.len(v));
  io.print_i64(wrong);
  vec.free_all(v, free);
  0
}}",
                pick(0, count)
            ),
        );
        assert_eq!(out, format!("{count}\n0\n"));
    }
}
