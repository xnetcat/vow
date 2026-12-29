//! `par let` and `spawn` (docs/THREADS.md): the rules, each attacked, and programs that
//! run on threads.

mod common;
use common::*;
use std::time::Duration;

/// Declarations the programs below share.
const PRELUDE: &str = "
type Two : Own { two(a: Str, b: Str) }
proc one() -> i64 { 1 }
proc add(a: i64, b: i64) -> i64 { a + b }
fn twice(n: i64) -> i64 { n + n }
proc len(ref s: Str) -> i64 { Str.len(s) }
proc len2(ref s: Str, ref t: Str) -> i64 { Str.len(s) + Str.len(t) }
proc done(s: Str) -> Unit { io.print_str(s); Str.drop(s) }
proc make(n: i64) -> Str { Str.from_i64(n) }
proc nothing() -> Unit { Unit.unit }
proc say(n: i64) -> Unit { io.print_i64(n) }
";

/// Checks `PRELUDE` followed by `src`, with both checkers.
fn check(src: &str) -> vow_cli::Checked {
    vow_cli::check_program(vow_cli::new_checker(false, true), "t.vow", &format!("{PRELUDE}{src}"))
}

/// The codes of the diagnostics of `PRELUDE` followed by `src`.
fn codes(src: &str) -> Vec<String> {
    check(src).diags.iter().map(|d| d.code.to_string()).collect()
}

/// `body` as the body of a `proc` that returns an `i64`.
fn body(body: &str) -> Vec<String> {
    codes(&format!("proc t() -> i64 {{ {body} }}"))
}

const OK: &[&str] = &[];

#[test]
fn what_a_branch_may_be() {
    assert_eq!(body("par let a = one(), b = add(1, 2); a + b"), OK);
    assert_eq!(body("par let a = one(), b = twice(2), c: i64 = one(); a + b + c"), OK);
    assert_eq!(codes("fn t(n: i64) -> i64 { par let a = twice(n), b = twice(n + 1); a + b }"), OK);
    // A function that is an argument.
    assert_eq!(codes("proc t(f: proc(n: i64) -> i64) -> i64 { par let a = f(1), b = f(2); a + b }"), OK);
    // Results of any type, erased ones and none at all.
    assert_eq!(body("par let s = make(1), u = nothing(); Str.drop(s); 0"), OK);
    for call in ["1", "1 + 2", "Two.two(\"a\", \"b\")", "Str.from_i64(1)", "if true { one() } else { one() }", "{ one() }"] {
        assert_eq!(body(&format!("par let a = one(), b = {call}; 0")).first().map(String::as_str), Some("E2530"), "{call}");
        assert_eq!(body(&format!("par let b = {call}, a = one(); 0")).first().map(String::as_str), Some("E2530"), "{call}");
    }
    // A computed argument for a `ref` parameter is bound first, so this is a `let` around a call.
    let lends = "fn at(ghost T: Own, ref x: T, g: (ref x: T) -> i64) -> i64 { g(x) }
        proc t(a: i64) -> i64 { par let x = at(i64, a + 1, fn(ref x: i64) => x), y = at(i64, a, fn(ref x: i64) => x); x + y }";
    assert_eq!(codes(lends), ["E2530"]);
    assert_eq!(codes(&lends.replace("{ par let x = at(i64, a + 1", "{ let b = a + 1; par let x = at(i64, b")), OK);
    // Not a call with all arguments.
    assert!(!body("par let a = one(), b = add(1); 0").is_empty());
    // A `fn` that is no `proc` cannot call one in a branch either.
    assert_eq!(codes("fn t() -> i64 { par let a = one(), b = twice(1); a + b }"), ["E1010"]);
    // One branch is not a `par let`.
    assert!(!body("par let a = one(); a").is_empty());
}

#[test]
fn a_branch_does_not_mention_an_earlier_result() {
    assert_eq!(body("par let a = one(), b = twice(a); b"), ["E2531"]);
    assert_eq!(body("par let a = one(), b = one(), c = add(b, 1); c"), ["E2531"]);
    // Not in an argument that is hoisted in front of the statement, nor below a binder.
    assert_eq!(body("par let a = one(), b = twice(add(a, 1)); b"), ["E2531"]);
    assert_eq!(body("par let a = one(), b = twice({ let c = a; c }); b"), ["E2531"]);
    // A variable outside of the same name does not make it right.
    assert_eq!(body("let a = 5; par let a = one(), b = twice(a); b"), ["E2531"]);
    // Nor in a type, or in a ghost argument.
    let refl = "proc r(n: i64, ghost m: i64) -> i64 { n }";
    assert_eq!(codes(&format!("{refl} proc t() -> i64 {{ par let a = one(), b = r(1, a); b }}")), ["E2531"]);
    // Another variable with that name is not the result.
    assert_eq!(body("par let a = one(), b = twice({ let a = 2; a }); a + b"), OK);
    // The first branch may use what it hides.
    assert_eq!(body("let a = 5; par let a = twice(a), b = one(); a + b"), OK);
}

/// Nor by a proof that nobody wrote: a proc that never returns can have any result type, and
/// the other branch is running already.
#[test]
fn a_branch_that_needs_a_proof_from_another() {
    for src in [
        "proc lie(n: i64) -> Eq(Bool, true, false) { lie(n + 1) }
         proc run(f: proc(x: i64) -> i64) -> i64 { f(1) }
         proc t() -> i64 { par let h = lie(0), y = run(proc(x: i64) => i64.div(x, 0)); y }",
        "proc spin(n: i64) -> Eq(Bool, 100000000000 < 4, true) { spin(n + 1) }
         proc get(ref a: Array(i64, 4), i: i64, ghost lo: Eq(Bool, 0 <= i, true), ghost hi: Eq(Bool, i < 4, true)) -> i64 { Array.get(i64, 4, a, i) }
         proc t() -> i64 {
           let a = Array.new(i64, 4, 1);
           par let h = spin(0), y = get(a, 100000000000);
           Array.drop(i64, 4, a);
           y
         }",
        "proc lie(n: i64) -> Eq(Bool, true, false) { lie(n + 1) }
         proc unreachable(ghost h: Eq(Bool, true, false)) -> i64 { 1 }
         proc t() -> i64 { par let h = lie(0), a = one(), u = unreachable(); a + u }",
        "proc mk(n: i64) -> Array(i64, n) { mk(n) }
         proc size(n: i64, ghost h: Eq(Bool, 0 <= n, true)) -> i64 { n }
         proc t(n: i64) -> i64 { par let a = mk(n), y = size(n); Array.drop(i64, n, a); y }",
    ] {
        let out = check(src);
        let found = &out.diags;
        assert_eq!(found.iter().map(|d| d.code).collect::<Vec<_>>(), ["E2035"], "{src}");
        assert!(found[0].notes.iter().any(|n| n.contains("run at the same time")), "{src}: {:?}", found[0].notes);
        // One after the other, the same program is right.
        let (before, after) = src.split_once("par let ").expect("a par let");
        let (branches, rest) = after.split_once("; ").or_else(|| after.split_once(";\n")).expect("its end");
        let one_by_one = format!("{before}let {}; {rest}", branches.replace("), ", "); let "));
        assert_eq!(codes(&one_by_one), [""; 0], "{one_by_one}");
    }
}

#[test]
fn what_one_branch_borrows_no_other_consumes() {
    let with = |s: &str| body(&format!("let s = make(1); let t = make(2); {s}"));
    let drop = "Str.drop(s); Str.drop(t); n + m";
    assert_eq!(with(&format!("par let n = len(s), m = len(t); {drop}")), OK);
    // The same one, borrowed twice.
    assert_eq!(with(&format!("par let n = len(s), m = len2(s, s); {drop}")), OK);
    assert_eq!(with("par let n = len(s), u = done(s); Str.drop(t); n"), ["E2532"]);
    // In either order: the one that frees may be first.
    assert_eq!(with("par let u = done(s), n = len(s); Str.drop(t); n").len(), 1);
    // Three branches, and two that consume.
    assert_eq!(with("par let n = len(t), m = len(s), u = done(s); Str.drop(t); n"), ["E2532"]);
    assert_eq!(with("par let u = done(s), v = done(s); Str.drop(t); 0"), ["E2502"]);
    // One branch does both.
    let both = "proc both(ref a: Str, b: Str) -> i64 { let n = Str.len(a); Str.drop(b); n }";
    assert!(!codes(&format!("{both} proc t() -> i64 {{ let s = make(1); par let n = both(s, s), m = one(); n }}")).is_empty());
    assert_eq!(
        codes(&format!(
            "{both} proc t() -> i64 {{ let s = make(1); let t = make(2); par let n = both(s, t), m = len(s); Str.drop(s); n + m }}"
        )),
        OK
    );
    // A place is a borrow of its root.
    let two = "proc free(p: Two) -> Unit { match p { two(a, b) => { Str.drop(a); Str.drop(b) } } }";
    let t = |s: &str| codes(&format!("{two} proc t() -> i64 {{ let p = Two.two(make(1), make(2)); {s} }}"));
    assert_eq!(t("par let n = len(p.a), m = len(p.b); free(p); n + m"), OK);
    assert_eq!(t("par let n = len(p.a), u = free(p); n"), ["E2532"]);
    // A place in an argument that is copied is read before the branches start.
    let v = "par let n = twice(Str.len(s)), u = done(s); Str.drop(t); n";
    assert_eq!(with(v), OK);
}

/// A call in an argument is made before any branch starts, also one that consumes what another
/// branch borrows. And in loops, in proofs, and on the parts of a value.
#[test]
fn branches_among_other_statements() {
    let eat = "proc eat(s: Str) -> i64 { let n = Str.len(s); Str.drop(s); n } proc id(s: Str) -> Str { s }";
    let t = |s: &str| codes(&format!("{eat} proc t() -> i64 {{ {s} }}"));
    assert_eq!(t("let s = make(1); par let a = len(s), b = twice(eat(s)); a + b"), ["E2501"]);
    assert_eq!(t("let s = make(1); par let a = twice(eat(s)), b = len(s); a + b"), ["E2501"]);
    // The variable of a loop: `continue` consumes it, after the statement.
    let turn = |s: &str| t(&format!("loop (i: i64 = 0, s: Str = make(1)) -> i64 {{ if i < 9 {{ {s} }} else {{ break(eat(s)) }} }}"));
    assert_eq!(turn("par let a = len(s), b = one(); continue(i + a + b, s)"), OK);
    assert_eq!(turn("par let a = one(), t = id(s); continue(i + a, t)"), OK);
    assert_eq!(turn("par let a = len(s), t = id(s); continue(i + a, t)"), ["E2532"]);
    // Both parts of a value that was taken apart, one of them consumed.
    let parts = "match Two.two(make(1), make(22)) { two(x, y) => { par let a = len(x), b = eat(y); Str.drop(x); a + b } }";
    assert_eq!(t(parts), OK);
    // A part cannot be consumed while it belongs to the whole, as in a `let`.
    assert_eq!(t("let p = Two.two(make(1), make(22)); par let a = len(p.a), b = eat(p.b); a + b"), ["E2050"]);
    // What a branch gives must be consumed.
    assert_eq!(t("par let s = make(3), n = one(); n"), ["E2503"]);
    // In a proof the statement is the `let`s that it means.
    let g = "fn g(n: i64) -> i64 { par let a = twice(n), b = twice(n); a + b }";
    assert_eq!(codes(&format!("{g} fn t() -> Eq(i64, g(3), 12) {{ refl(i64, 12) }}")), OK);
    assert!(!codes(&format!("{g} fn t() -> Eq(i64, g(3), 13) {{ refl(i64, 13) }}")).is_empty());
}

#[test]
fn what_may_be_spawned() {
    let t = |s: &str| body(&format!("let s = make(1); {s}"));
    assert_eq!(t("spawn done(s); 0"), OK);
    assert_eq!(t("spawn say(3); Str.drop(s); 0"), OK);
    // Consumed: it cannot be used again, and it need not be freed.
    assert_eq!(t("spawn done(s); Str.drop(s); 0"), ["E2502"]);
    // No borrows.
    assert_eq!(
        codes("proc show(ref s: Str) -> Unit { io.print_str(s) } proc t() -> i64 { let s = make(1); spawn show(s); Str.drop(s); 0 }"),
        ["E2533"]
    );
    // The result must be nothing.
    assert!(!t("spawn one(); Str.drop(s); 0").is_empty());
    // A call, of a proc with a body.
    for call in ["Str.drop(s)", "io.print_i64(1)"] {
        assert_eq!(t(&format!("spawn {call}; 0")).first().map(String::as_str), Some("E2530"), "{call}");
    }
    // Not in a `fn`.
    assert!(!codes("fn t() -> i64 { spawn say(1); 0 }").is_empty());
}

/// The words are names everywhere else.
#[test]
fn the_new_words_are_not_reserved() {
    assert_eq!(body("let par = 1; let spawn = 2; par + spawn"), OK);
    assert_eq!(codes("proc par(n: i64) -> i64 { n } proc spawn() -> i64 { par(1) } proc t() -> i64 { spawn() }"), OK);
}

/// Whether a WebAssembly module has threads, which its host must then run: when it reaches a `spawn` or a channel, and
/// for a `par let` only when that is asked for.
#[test]
fn which_modules_have_threads() {
    let threads = |src: &str, threads: bool| {
        let c = vow_cli::check_program(vow_cli::new_checker(false, true), "t.vow", &format!("import \"std/chan.vow\";{PRELUDE}{src}"));
        assert!(c.ok(), "{:?}", c.diags);
        let options = vow_backend::Options { threads, ..Default::default() };
        let module = vow_cli::build(&c, vow_cli::Target::Wasm, &options).expect("build");
        let has = |part: &[u8]| module.windows(part.len()).any(|w| w == part);
        assert_eq!(has(b"vow.threads"), has(b"\x03vow\x06memory"), "{src}");
        has(b"vow.threads")
    };
    let par =
        "proc fib(n: i64) -> i64 { if n < 2 { n } else { par let a = fib(n - 1), b = fib(n - 2); a + b } } proc main() -> i64 { fib(9) }";
    let make = "match chan.new(i64, 1, auto) { ends(s, r) => { chan.close(i64, s); chan.drop(i64, r); 0 } }";
    for (src, by_itself, asked) in [
        ("proc main() -> i64 { spawn say(1); 0 }".to_string(), true, true),
        ("proc f() -> Unit { spawn say(1); Unit.unit } proc main() -> i64 { 0 }".into(), false, false),
        ("export proc f() -> i64 { spawn say(1); 0 } proc main() -> i64 { 0 }".into(), true, true),
        (par.into(), false, true),
        (format!("proc main() -> i64 {{ {make} }}"), true, true),
        (format!("proc f() -> i64 {{ {make} }} proc main() -> i64 {{ 0 }}"), false, false),
        ("proc main() -> i64 { io.print_i64(one()); 0 }".into(), false, false),
    ] {
        assert_eq!((threads(&src, false), threads(&src, true)), (by_itself, asked), "{src}");
    }
}

/// Cells, and a server whose threads share one, are there on every native target.
#[test]
fn cells_on_every_native_target() {
    let build = |src: &str| {
        let src = format!("import \"std/shared.vow\"; import \"std/http.vow\"; proc none(n: i64) -> Unit {{ Unit.unit }} {src}");
        let c = vow_cli::check_program(vow_cli::new_checker(false, true), "t.vow", &src);
        assert!(c.ok(), "{:?}", c.diags);
        for target in [vow_cli::Target::LinuxX86_64, vow_cli::Target::LinuxArm64, vow_cli::Target::MacosArm64, vow_cli::Target::MacosX86_64]
        {
            let built = vow_cli::build(&c, target, &Default::default());
            assert!(built.is_ok(), "{target:?}: {:?}", built.err());
        }
    };
    build("proc main() -> i64 { shared.drop(i64, shared.new(i64, 1), none); 0 }");
    build("
proc answer(n: i64, w: http.Waiting, q: http.Request) -> http.Turn(i64) { http.drop_request(q); http.Turn.stop(i64, n, http.respond(w, http.text(200, \"\"))) }
proc main() -> i64 {
  let ok(l) = net.listen(net.local(0)) else { error(code) => code };
  let n = 1;
  match http.serve_with(i64, i64, l, 2, http.limits(), n, proc(ref n: i64) => n, answer, none) { ok => 0, error(code) => code }
}");
}

/// A page may not wait, whichever way it gets there: in a cell, in a function that is stored, in a proc of a group. In a
/// `spawn` all of them may.
#[test]
fn what_a_page_may_not_reach() {
    let parts = "
import \"std/shared.vow\";
import \"std/fun.vow\";
proc get(ref c: shared.Cell(i64)) -> i64 { shared.read(i64, Unit, i64, c, Unit.unit, proc(ref n: i64, u: Unit) => n) }
proc none(n: i64) -> Unit { Unit.unit }
proc cell() -> i64 { let c = shared.new(i64, 3); let n = get(c); shared.drop(i64, c, none); n }
proc waits(r: chan.Receiver(i64)) -> fun.Once(Unit, i64) {
  fun.once(chan.Receiver(i64), Unit, i64, r, proc(r: chan.Receiver(i64), u: Unit) => {
    let n = match chan.recv(i64, r) { closed => 0, got(n) => n };
    chan.drop(i64, r);
    n
  }, proc(r: chan.Receiver(i64)) => chan.drop(i64, r))
}
proc give(s: chan.Sender(i64)) -> Unit { let sent = chan.put(i64, s, 3); chan.close(i64, s) }
proc stored() -> i64 {
  let ends(s, r) = chan.new(i64, 1);
  spawn give(s);
  fun.run(Unit, i64, waits(r), Unit.unit)
}
rec {
  proc down(ref r: chan.Receiver(i64), n: i64) -> i64 { if n == 0 { 0 } else { 1 + last(r, n - 1) } }
  proc last(ref r: chan.Receiver(i64), n: i64) -> i64 {
    if n == 0 { match chan.recv(i64, r) { closed => 0, got(n) => n } } else { 1 + down(r, n - 1) }
  }
}
proc grouped() -> i64 {
  let ends(s, r) = chan.new(i64, 1);
  spawn give(s);
  let n = down(r, 1);
  chan.drop(i64, r);
  n
}
proc there(s: chan.Sender(i64)) -> Unit { let sent = chan.put(i64, s, cell() + stored() + grouped()); chan.close(i64, s) }
proc apart() -> i64 { let ends(s, r) = chan.new(i64, 1); spawn there(s); chan.drop(i64, r); 0 }
";
    let page = |body: &str| {
        let c =
            vow_cli::check_program(vow_cli::new_checker(false, true), "t.vow", &format!("{parts}export proc step() -> i64 {{ {body} }}"));
        assert!(c.ok(), "{:?}", c.diags);
        vow_lower::lower_page(c.checker.env(), false).map(|_| ()).map_err(|d| d[0].code.to_string())
    };
    for body in ["cell()", "stored()", "grouped()"] {
        assert_eq!(page(body), Err("E3060".into()), "{body}");
    }
    assert_eq!(page("apart()"), Ok(()));
    // `shared.drop` may give back the last handle, but does not wait.
    assert_eq!(page("let ends(s, r) = chan.new(i64, 1); spawn give(s); chan.drop(i64, r); 0"), Ok(()));
}

/// Builds and runs `src` in both modes, and compares with what is expected.
fn runs(name: &str, src: &str, status: i32, stdout: &str) {
    let dir = TempDir::new(name);
    let file = dir.path("p.vow");
    std::fs::write(&file, src).expect("write");
    for mode in [&[][..], &["--no-opt"]] {
        let exe = dir.path("p");
        let out = vow(&[&["build", s(&file), "--target", native(), "-o", s(&exe)], mode].concat());
        assert_eq!(out.status, Some(0), "{name}: {}", out.stderr);
        let out = run_cmd(&mut std::process::Command::new(&exe), Duration::from_secs(60));
        assert!(!out.timed_out, "{name} {mode:?} hangs");
        assert_eq!((out.status, &*out.stdout), (Some(status), stdout), "{name} {mode:?}: {}", out.stderr);
    }
}

#[test]
fn results_of_every_kind() {
    let src = format!(
        "{PRELUDE}
type P {{ p(a: i64, b: f64, c: Bool) }}
fn mk(n: i64) -> P {{ P.p(n, 1.5, n < 3) }}
proc f(p: P, x: f64, b: Bool) -> f64 {{ match p {{ p(a, y, c) => if b {{ x +. y }} else {{ 0.0 }} }} }}
proc main() -> i64 {{
  par let p = mk(2), u = nothing(), s = make(42), x = f(mk(1), 2.25, true);
  io.print_str(s);
  Str.drop(s);
  match p {{ p(a, y, c) => if c {{ io.print_i64(a) }} else {{ Unit.unit }} }};
  io.print_i64(f64.to_i64(x *. 100.0));
  0
}}"
    );
    runs("par-results", &src, 0, "422\n375\n");
}

/// Threads that start threads, with arguments that are functions.
#[test]
fn threads_that_start_threads() {
    let src = format!(
        "import \"std/chan.vow\";
{PRELUDE}
proc call(f: proc(n: i64) -> i64, s: chan.Sender(i64), n: i64) -> Unit {{
  if n < 1 {{ chan.close(i64, s) }} else {{
    let sent = chan.put(i64, s, f(n));
    spawn call(f, s, n - 1);
    Unit.unit
  }}
}}
proc main() -> i64 {{
  let k = 7;
  match chan.new(i64, 2, auto) {{ ends(s, r) => {{
    spawn call(proc(n: i64) => n * k, s, 200);
    let n = loop (n: i64 = 0) -> i64 {{ match chan.recv(i64, r) {{ closed => break(n), got(x) => continue(n + x) }} }};
    chan.drop(i64, r);
    io.print_i64(n);
    0
  }} }}
}}"
    );
    runs("spawn-chain", &src, 0, &format!("{}\n", 7 * 200 * 201 / 2));
}

/// A new thread gets the fields of a value of a type with one constructor, and makes the value again (`rt/record.rs`): in the order of the arguments, also
/// within each other, beside values of other types, and with a field that is a type with two constructors or has no words.
#[test]
fn values_that_a_thread_is_started_with() {
    let src = "import \"std/chan.vow\";
type Mark { mark }
type Side { left(n: i64), right(x: f64, b: Bool) }
type Pair : Own { pair(name: Str, side: Side) }
type All : Own { all(a: i64, m: Mark, p: Pair, x: f64, s: chan.Sender(i64)) }
proc number(side: Side) -> i64 { match side { left(n) => n, right(x, b) => if b { f64.to_i64(x *. 100.0) } else { 0 } } }
proc tell(ref s: chan.Sender(i64), n: i64) { match chan.send(s, n) { sent => Unit.unit, refused(n) => Unit.unit } }
proc later(before: i64, v: All, one: Side, p: Pair, after: f64) {
  let all(a, m, inner, x, s) = v;
  let pair(name, side) = inner;
  let pair(other, two) = p;
  tell(s, before);
  tell(s, a);
  tell(s, Str.len(name));
  tell(s, number(side));
  tell(s, f64.to_i64(x *. 10.0));
  tell(s, number(one));
  tell(s, Str.len(other));
  tell(s, number(two));
  tell(s, f64.to_i64(after));
  Str.drop(name);
  Str.drop(other);
  chan.close(s)
}
proc said(n: i64) -> i64 { io.print_i64(n); n }
proc main() {
  let ends(s, r) = chan.new(i64, 2);
  spawn later(
    said(1), All.all(said(2), Mark.mark, Pair.pair(Str.from_i64(said(300)), Side.right(1.25, true)), 4.5, s), Side.left(said(6)),
    Pair.pair(Str.from_i64(said(7000)), Side.left(said(8))), 9.0
  );
  let sum = loop (at: i64 = 0) -> i64 { match chan.recv(r) { closed => break(at), got(n) => { io.print_i64(n); continue(at + 1) } } };
  io.print_i64(sum);
  chan.finish(r, proc(x) => Unit.unit)
}
";
    runs("spawn-values", src, 0, "1\n2\n300\n6\n7000\n8\n1\n2\n3\n125\n45\n6\n4\n8\n9\n9\n");
}

/// Types with one constructor, each around the last one, 150 deep: passed as a whole, since the words of all of them would be too many locals (`rt/record.rs`). A smaller one beside it is not.
#[test]
fn a_thread_that_is_started_with_a_deep_value() {
    let mut types =
        String::from("type T0 { t0(n: i64) }\nproc in0(x: T0) -> i64 { match x { t0(n) => n } }\nproc of0(n: i64) -> T0 { T0.t0(n) }\n");
    for k in 1..150 {
        let j = k - 1;
        types += &format!("type T{k} {{ t{k}(x: T{j}) }}\nproc in{k}(x: T{k}) -> i64 {{ match x {{ t{k}(y) => in{j}(y) }} }}\nproc of{k}(n: i64) -> T{k} {{ T{k}.t{k}(of{j}(n)) }}\n");
    }
    let src = format!(
        "import \"std/chan.vow\";
{types}
proc later(s: chan.Sender(i64), a: T9, x: T149, b: T9) {{
  match chan.send(s, in9(a) + in149(x) + in9(b)) {{ sent => Unit.unit, refused(n) => Unit.unit }};
  chan.close(s)
}}
proc main() {{
  let ends(s, r) = chan.new(i64, 1);
  spawn later(s, of9(1), of149(20), of9(300));
  match chan.recv(r) {{ closed => Unit.unit, got(n) => io.print_i64(n) }};
  chan.finish(r, proc(x) => Unit.unit)
}}
"
    );
    runs("spawn-deep", &src, 0, "321\n");
}
