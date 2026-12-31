//! `std/box.vow` and `std/arc.vow` (docs/LIBRARY.md, docs/THREADS.md 4) in programs: natively, without the optimiser and in Node, on real
//! threads, derived, and what is refused. (Orders of the threads and what is left in memory: `crates/lower/tests/owners.rs`.)

mod common;
use common::*;

const DERIVED: &str = r#"
import "std/arc.vow";
import "std/box.vow";
import "std/hash.vow";
import "std/vec.vow";

type Words : Own { words(all: vec.Vec(Str), n: i64) } derive (free, show, clone, eq, cmp, hash)
type Team : Own { none, team(name: Str, words: arc.Arc(Words), more: box.Box(Words)) } derive (free, clone, eq, cmp, show)
// Both kinds may stand in a type that contains itself.
type Tree : Own { leaf, node(l: arc.Arc(Tree), v: i64, r: arc.Arc(Tree)) }
type Chain : Own { stop, link(v: i64, next: box.Box(Chain)) }

proc full(d: i64) -> Tree {
  if d <= 0 {
    Tree.leaf
  } else {
    let half = arc.new(full(d - 1));
    let other = arc.clone(half);
    Tree.node(half, d, other)
  }
}
proc sum(ref t: Tree) -> i64 { match t { leaf => 0, node(l, v, r) => sum(arc.at(l)) + v + sum(arc.at(r)) } }
proc free(t: Tree) { match t { leaf => Unit.unit, node(l, v, r) => { arc.free(l, free); arc.free(r, free); } } }
proc length(ref c: Chain) -> i64 { match c { stop => 0, link(v, next) => 1 + length(box.at(next)) } }
proc undo(c: Chain) {
  loop (c: Chain = c) -> Unit { match c { stop => break(Unit.unit), link(v, next) => continue(box.take(next)) } }
}

proc main() {
  let a = arc.new(Words.words(vec.push(vec.push(vec.new(Str), "one"), "two"), 40));
  let team = Team.team("x", arc.clone(a), box.new(Words.words(vec.new(Str), 1)));
  let same = Team.clone(team);
  print_line($"{team} {Team.eq(team, same)} {Team.cmp(team, Team.none)}");
  Team.free(team);
  print_line($"{same}");
  Team.free(same);
  // The handle of `a` is the last one, so the words are taken out and changed.
  match arc.release(a) {
    shared => print_line("shared"),
    last(w) => match w { words(all, n) => { let w = Words.words(vec.push(all, "three"), n + 1); print_line($"{w}"); Words.free(w); } },
  }
  // 21 nodes, and 2^20 ways through them.
  let t = full(20);
  print_line(sum(t));
  free(t);
  let c = for i in 0..1000 with c: Chain = Chain.stop { Chain.link(i, box.new(c)) };
  print_line(length(c));
  undo(c);
}
"#;

#[test]
fn derived_and_in_types_that_contain_themselves() {
    let out = everywhere("owners-derived", DERIVED);
    let want = "team(\"x\", words([\"one\", \"two\"], 40), words([], 1)) true 1
team(\"x\", words([\"one\", \"two\"], 40), words([], 1))
words([\"one\", \"two\", \"three\"], 41)
2097130
1000
";
    assert_eq!(out.stdout, want);
}

/// Eight threads make and give back handles of the same few values as fast as they can. A count that is wrong once ends in a value that is freed
/// twice, or in one that is changed while others read it.
const THREADS: &str = r#"
import "std/arc.vow";
import "std/chan.vow";
import "std/vec.vow";

type Words : Own { words(all: vec.Vec(i64), n: i64) } derive (free)

proc right(ref w: Words) -> Bool {
  let n = vec.len(w.all);
  let same = for i in 0..n with all: Bool = true { all && w.all[i] == w.n };
  n == 9 && same
}
proc made(n: i64) -> Words { Words.words(for i in 0..9 with v: vec.Vec(i64) = vec.new() { vec.push(v, n) }, n) }

proc turn(a: arc.Arc(Words), out: chan.Sender(i64)) {
  let bad = for i in 0..20000 with bad: i64 = 0 {
    let b = arc.clone(a);
    let c = arc.clone(b);
    arc.free(b, Words.free);
    let ok = right(arc.at(c));
    arc.free(c, Words.free);
    if ok { bad } else { bad + 1 }
  };
  let last = match arc.release(a) {
    shared => 0,
    last(w) => { let ok = right(w); Words.free(w); if ok { 1 } else { 1000000 } },
  };
  chan.put(out, bad * 1000 + last);
  chan.close(out);
}

proc once(k: i64) -> i64 {
  let ends(out, all) = chan.new(i64, 8);
  let a = arc.new(made(k));
  for i in 0..7 { spawn turn(arc.clone(a), chan.clone_sender(out)); };
  spawn turn(a, out);
  let sum = loop (sum: i64 = 0) -> i64 { match chan.recv(all) { got(n) => continue(sum + n), closed => break(sum) } };
  chan.drop(all);
  sum
}

proc main() {
  // In each round exactly one thread has the last handle.
  print_line(for k in 0..20 with sum: i64 = 0 { sum + once(k) });
}
"#;

#[test]
fn on_real_threads() {
    let dir = TempDir::new("owners-threads");
    let main = dir.path("main.vow");
    std::fs::write(&main, THREADS).expect("write");
    for more in [&[][..], &["--no-opt"][..]] {
        let out = vow(&[&["run", s(&main)], more].concat());
        assert_eq!((&*out.stdout, out.status), ("20\n", Some(0)), "{more:?}: {}", out.stderr);
    }
    for target in ["linux-arm64", "macos-arm64", "windows-x86_64", "windows-arm64", "freebsd-x86_64", "linux-x86_64"] {
        let out = vow(&["build", s(&main), "--target", target, "-o", s(&dir.path("out"))]);
        assert_eq!(out.status, Some(0), "{target}: {}", out.stderr);
    }
}

fn check(line: &str) -> Out {
    let dir = TempDir::new("owners-check");
    let main = dir.path("main.vow");
    let text = format!(
        "import \"std/arc.vow\";\nimport \"std/box.vow\";\nimport \"std/vec.vow\";\nfn say(s: Str) -> Unit {{ Str.drop(s) }}\n{line}\nproc main() {{ print_line(1); }}\n"
    );
    std::fs::write(&main, text).expect("write");
    vow(&["check", s(&main)])
}

#[test]
fn what_is_refused() {
    for line in [
        "proc f(a: arc.Arc(Str)) -> i64 { let n = Str.len(arc.at(a)); arc.free(a, say); n }",
        "fn f(ref a: arc.Arc(Str)) -> ref Str { arc.at(a) }",
        "fn f(b: box.Box(Str)) -> Str { box.take(b) }",
        "type T : Own { t(all: vec.Vec(arc.Arc(T))) }",
        "type T : Own { t(next: box.Box(T)), end }",
        // In the logic a handle is its value.
        "fn f(ghost a: arc.Arc(i64)) -> Eq(i64, arc.at(arc.clone(a)), arc.at(a)) { refl(i64, arc.at(arc.clone(a))) }\n",
    ] {
        let out = check(line);
        // The last one is not known to the kernel, and nothing says that it is.
        let known = !line.contains("ghost a");
        assert_eq!(out.status, Some(i32::from(!known)), "{line}\n{}", out.stderr);
    }
    for (line, code) in [
        // Given back, and then used, given back again or lent.
        ("proc f(a: arc.Arc(Str)) -> i64 { arc.free(a, say); Str.len(arc.at(a)) }", "E2501"),
        ("proc f(a: arc.Arc(Str)) { arc.free(a, say); arc.free(a, say); }", "E2502"),
        ("proc f(a: arc.Arc(Str)) { let b = arc.at(a); arc.free(a, say); print_line(b); }", "E2510"),
        ("fn f(b: box.Box(Str)) -> i64 { let s = box.at(b); say(box.take(b)); Str.len(s) }", "E2510"),
        ("fn f(b: box.Box(Str)) -> i64 { say(box.take(b)); say(box.take(b)); 1 }", "E2502"),
        // Forgotten, and so is the value of the last handle.
        ("proc f(a: arc.Arc(Str)) -> i64 { 1 }", "E2503"),
        ("proc f(a: arc.Arc(Str)) { let b = arc.clone(a); arc.free(a, say); }", "E2503"),
        ("proc f(a: arc.Arc(Str)) { match arc.release(a) { shared => Unit.unit, last(s) => Unit.unit } }", "E2503"),
        ("proc f(a: arc.Arc(Str)) { arc.drop(a); }", "E2002"),
        ("fn f(b: box.Box(Str)) -> i64 { 1 }", "E2503"),
        // The value belongs to all owners: nobody takes, changes or frees what is lent.
        ("proc f(a: arc.Arc(Str)) -> Str { let s = arc.at(a); arc.free(a, say); s }", "E2505"),
        ("proc f(ref a: arc.Arc(Str)) -> Str { arc.at(a) }", "E2050"),
        ("proc f(ref a: arc.Arc(Str)) { Str.drop(arc.at(a)); }", "E2050"),
        ("fn f(ref a: arc.Arc(vec.Vec(i64))) -> vec.Vec(i64) { vec.push(arc.at(a), 1) }", "E2050"),
        ("fn f(ref b: box.Box(Str)) -> Str { box.take(b) }", "E2505"),
        // A handle that is lent cannot be given back or kept, and one more takes `arc.clone`.
        ("proc f(ref a: arc.Arc(Str)) { arc.free(a, say); }", "E2505"),
        ("fn f(a: arc.Arc(Str)) -> vec.Vec(arc.Arc(Str)) { vec.push(vec.push(vec.new(arc.Arc(Str)), a), a) }", "E2502"),
        ("proc g(a: arc.Arc(Str)) { arc.free(a, say); }\nproc f(ref a: arc.Arc(Str)) { spawn g(a); }", "E2505"),
        // Whether other handles exist is no number of a `fn`.
        ("fn f(a: arc.Arc(Str)) -> i64 { match arc.release(a) { shared => 0, last(s) => { Str.drop(s); 1 } } }", "E1010"),
        // A type whose values would be a paradox, through a handle or a block.
        ("type Bad : Own { bad(f: arc.Arc((x: Bad) -> i64)) }", "E2010"),
        ("type Bad { bad(ghost f: (ghost x: arc.Arc(Bad)) -> i64) }", "E2010"),
        ("type Bad { bad(ghost f: (ghost x: box.Box(Bad)) -> i64) }", "E2010"),
        // Nobody else makes a handle.
        ("fn f() -> arc.Arc(i64) { arc.Arc.arc(1) }", "E1001"),
        ("fn f(x: i64) -> arc.Arc(i64) { x }", "E2002"),
        ("const A: arc.Arc(i64) = arc.new(1);", "E0127"),
    ] {
        let out = check(line);
        assert_eq!(out.status, Some(1), "{line}\n{}", out.stdout);
        assert!(out.stderr.contains(&format!("error[{code}")), "{line}\n{}", out.stderr);
        assert!(!out.stderr.contains("internal"), "{line}\n{}", out.stderr);
    }
}
