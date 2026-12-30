//! `vow test` remembers what passed. A test that is not run although it could end differently now is
//! the worst that can happen, so these tests try to make that happen: a change anywhere in what a test
//! reaches, of the compiler, the options or the limits, a result that depends on something outside of the
//! program, entries that are damaged, and several processes at once.

mod common;
use common::*;

use std::collections::{BTreeSet, HashMap};
use std::path::Path;
use std::process::Command;
use std::time::Duration;

use vow_core::Overflow;

use vow_cli::remember::{Contents, Key, Passed, Store, HASHES};
use vow_cli::{build_test, check_tests, load, new_checker, Target, CACHE_DIR_VAR, FIRST_USER_FILE};

/// `vow test ARGS` in `dir`, which has a cache of its own.
fn test_in(dir: &TempDir, args: &[&str]) -> Out {
    run_cmd(&mut in_dir(dir, args), Duration::from_secs(120))
}

fn in_dir(dir: &TempDir, args: &[&str]) -> Command {
    let mut c = Command::new(vow_bin());
    c.arg("test").args(args).current_dir(&dir.0).env(CACHE_DIR_VAR, dir.path("cache"));
    c
}

fn write(dir: &TempDir, name: &str, text: &str) {
    std::fs::write(dir.path(name), text).expect("write");
}

/// What `vow test` says about each test: `ran`, `unchanged` or why it failed.
fn said(out: &Out) -> Vec<String> {
    let line = |l: &str| {
        let Some(name) = l.strip_prefix("ok   ") else { return l.to_string() };
        name.strip_suffix(" (unchanged)").map_or_else(|| format!("{name} ran"), |n| format!("{n} unchanged"))
    };
    out.stdout.lines().filter(|l| l.starts_with("ok ") || l.starts_with("FAIL")).map(line).collect()
}

/// A test, the key of its result and its program.
type Test = (String, Option<Key>, Vec<u8>);

/// The tests in `text`; `None` if it has errors. Sums wrap around, so that no line of the text is in the program.
fn keys_and_programs(path: &str, text: &str) -> Option<Vec<Test>> {
    under(Overflow::Wrap, path, text)
}

fn under(overflow: Overflow, path: &str, text: &str) -> Option<Vec<Test>> {
    let mut loaded = load::load(path, Some(text.to_string()), FIRST_USER_FILE).expect("a program");
    for f in loaded.files.iter_mut().filter(|f| !f.library) {
        f.package = Some(load::FilePackage { name: String::new(), dir: ".".into(), dependency: false, overflow });
    }
    let checked = check_tests(new_checker(false, false), &loaded);
    if !checked.ok() {
        return None;
    }
    let contents = Contents::new(&checked, &loaded);
    let names = checked.user_decls.iter().flat_map(|d| d.names()).filter(|n| n.starts_with("test."));
    let one = |n: &vow_core::Name| {
        let program = build_test(&checked, Target::LinuxX86_64, n, (0, 1), &Default::default()).expect("a program");
        (n.to_string(), contents.key(n, false, "").ok().map(|u| u.key), program)
    };
    Some(names.map(one).collect())
}

const RICH: &str = r#"import "std/vec.vow";
type Shape: Type { dot, square(side: i64), pair(a: i64, b: i64) }
type Rank: Type { low, high } derive(eq)
type Tree: Own { leaf, node(l: Tree, x: i64, r: Tree) }
type Wide: Type { wide(p: i64, q: i64, on: Bool) } derive(show)
fn five() -> i64 { 5 }
fn area(s: Shape) -> i64 { match s { dot => 1, square(side) => side * side, pair(a, b) => a * five() + b } }
fn twice(f: (x: i64) -> i64, x: i64) -> i64 { f(f(x)) }
fn text_of(r: Rank) -> Str { match r { low => "low", high => "high!" } }
fn half(x: f64) -> f64 { x *. 0.5 }
fn small(i: i64, ghost h: Eq(Bool, i < 9, true)) -> i64 { i + 3 }
proc sum(t: Tree) -> i64 { match t { leaf => 0, node(l, x, r) => sum(l) + x + sum(r) } }
proc count(n: i64) -> i64 {
  loop (i: i64 = 0, s: i64 = 7) -> i64 { if i < n { continue(i + 1, s + i * 2) } else { break(s) } }
}
fn unused(a: i64) -> i64 { a + 1000 }
proc test.shapes() -> Bool { area(Shape.square(4)) + area(Shape.pair(2, 6)) == 32 }
proc test.loops() -> Bool { io.print_i64(count(10)); count(3) == 13 }
proc test.lambda() -> Bool { let k = 11; twice(fn(x: i64) => x * 3 + k, 1) == 53 }
proc test.texts() -> Bool { let s = text_of(Rank.high); let r = Str.len(s) == 5; let u = Str.drop(s); r }
proc test.floats() -> Bool { half(3.0) <. 2.25 }
proc test.tree() -> Bool { sum(Tree.node(Tree.leaf, 8, Tree.leaf)) == 8 }
proc test.derived() -> Bool { let s = Wide.show(Wide.wide(3, 41, true)); let r = Str.len(s) == 17; let u = Str.drop(s); r && Rank.eq(Rank.low, Rank.low) }
proc test.proof() -> Bool { small(4, refl(Bool, true)) == 7 }
proc test.vectors() -> Bool {
  let v = vec.push(i64, vec.push(i64, vec.new(i64), 21), 22);
  let r = vec.len(i64, v) == 2;
  let u = vec.drop(i64, v);
  r
}
"#;

/// Every place where `text` can be changed a little: another number, operator, name of a function or
/// constructor, text, or order.
fn changed(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let bytes = text.as_bytes();
    let mut at = 0;
    while at < bytes.len() {
        let start = at;
        if bytes[at].is_ascii_digit() && !(at > 0 && (bytes[at - 1].is_ascii_alphanumeric() || bytes[at - 1] == b'_')) {
            while at < bytes.len() && bytes[at].is_ascii_digit() {
                at += 1;
            }
            let n: i64 = text[start..at].parse().expect("a number");
            for m in [n + 1, 0] {
                out.push(format!("{}{m}{}", &text[..start], &text[at..]));
            }
            continue;
        }
        at += 1;
    }
    let others = [
        (" + ", " - "),
        (" * ", " + "),
        (" < ", " <= "),
        (" == ", " < "),
        ("Rank.high", "Rank.low"),
        ("Rank.low, ", "Rank.high, "),
        ("\"low\"", "\"lo\""),
        ("high!", "high?"),
        ("five()", "1"),
        ("{ low, high }", "{ high, low }"),
        ("{ dot, square(side: i64)", "{ square(side: i64), dot"),
        ("a: i64, b: i64", "b: i64, a: i64"),
        ("{ leaf, node", "{ extra(n: i64), leaf, node"),
        ("sum(l) + x", "x + sum(l)"),
        ("p: i64, q: i64", "q: i64, p: i64"),
        ("on: Bool", "off: Bool"),
        ("break(s)", "break(i)"),
        ("f(f(x))", "f(x)"),
        ("ghost h: Eq(Bool, i < 9", "h: Eq(Bool, i < 9"),
    ];
    for (from, to) in others {
        out.extend(text.match_indices(from).map(|(i, _)| format!("{}{to}{}", &text[..i], &text[i + from.len()..])));
    }
    let lines: Vec<&str> = text.lines().collect();
    for i in 1..lines.len() {
        let mut other = lines.clone();
        other.swap(i - 1, i);
        out.push(other.join("\n"));
        if !lines[i].contains("proc test.") {
            other = lines.clone();
            other.remove(i);
            out.push(other.join("\n"));
        }
    }
    out
}

/// The heart of it: two tests with one key have one program, whatever was changed between them.
#[test]
fn equal_keys_mean_equal_programs() {
    std::env::set_var(CACHE_DIR_VAR, cache_dir());
    let variants = changed(RICH);
    let first = keys_and_programs("t.vow", RICH).expect("the program is right");
    let mut programs: HashMap<Key, (Vec<u8>, String)> = HashMap::new();
    for (name, key, program) in &first {
        programs.insert(key.unwrap_or_else(|| panic!("{name} is remembered")), (program.clone(), name.clone()));
    }
    let (mut right, mut same, mut other) = (0, 0, 0);
    for v in &variants {
        let Some(tests) = keys_and_programs("t.vow", v) else { continue };
        right += 1;
        for (name, key, program) in tests {
            let (_, before, was) = first.iter().find(|(n, ..)| *n == name).expect("the test was there before");
            let key = key.expect("still reaches nothing");
            if key == before.expect("a key") {
                same += 1;
            } else {
                other += 1;
            }
            assert!(program == *was || Some(key) != *before, "{name} has another program and the same key in\n{v}");
            let (known, by) = programs.entry(key).or_insert_with(|| (program.clone(), name.clone()));
            assert!(*known == program && *by == name, "one key for two programs, `{by}` and `{name}` in\n{v}");
        }
    }
    println!("{} variants, {right} right; keys: {same} the same, {other} others", variants.len());
    assert!(right > 60 && same > 300 && other > 60, "{right} {same} {other}");
}

/// What a sum does that does not fit is part of the key, for each test that has one it could happen to.
#[test]
fn what_a_sum_does_is_part_of_the_key() {
    std::env::set_var(CACHE_DIR_VAR, cache_dir());
    let [wraps, stops] = [Overflow::Wrap, Overflow::Trap].map(|o| under(o, "t.vow", RICH).expect("the program is right"));
    let other: Vec<&str> = wraps.iter().zip(&stops).filter(|(a, b)| a.1 != b.1).map(|(a, _)| &*a.0).collect();
    for ((name, _, a), (_, _, b)) in wraps.iter().zip(&stops) {
        assert!(a == b || other.contains(&&**name), "{name} has another program and the same key");
    }
    assert!(other.contains(&"test.loops") && other.contains(&"test.shapes"), "{other:?}");
    assert!(!other.contains(&"test.floats"), "{other:?}");
}

/// Tests whose result depends on something outside of the program run each time, however deep that is.
const OUTSIDE: &str = r#"import "std/fs.vow";
import "std/env.vow";
import "std/time.vow";
import "std/random.vow";
import "std/hash.vow";
import "std/map.vow";
import "std/table.vow";
import "std/vec.vow";
import "std/html.vow";
import "std/net.vow";
import "std/ui/draw.vow";
import "std/ui/parts.vow";
type Row : Own { row(id: i64) } derive (free)
fn Row.show(ref r: Row) -> html.Node(i64) { html.el(i64, "li") }
fn Row.stamp(ref r: Row) -> i64 { r.id }
type Rows : Own { rows(id: i64) } derive (free)
type P: Type { p(a: i64, b: Bool) } derive(eq, hash)
type Q: Type { q(p: P, n: i64) } derive(eq, hash)
fn P.word(x: P) -> i64 { P.hash(x) }
proc fib(n: i64) -> i64 { if n < 2 { n } else { par let a = fib(n - 1), b = fib(n - 2); a + b } }
proc quiet(n: i64) -> Unit { let m = n; }
proc test.file() -> Bool { match fs.read("note.txt") { ok(s) => { let r = Str.eq(s, "yes"); let u = Str.drop(s); r }, error(_) => false } }
proc test.stat() -> Bool { fs.exists("note.txt") }
proc test.variable() -> Bool { match env.var("NOTE") { value(s) => { let u = Str.drop(s); true }, missing => true, error(_) => true } }
proc test.arguments() -> Bool { match env.args() { ok(names) => { let u = text.drop_list(names); true }, error(_) => false } }
proc test.clock() -> Bool { time.now() != 0 }
proc test.chance() -> Bool { match random.seed() { ok(n) => n == n, error(_) => true } }
proc test.input() -> Bool { match io.stdin() { ok(f) => { let u = io.close(f); true }, error(_) => true } }
proc test.threads() -> Bool { fib(9) == 34 }
proc test.thread() -> Bool { spawn quiet(4); true }
proc test.a_hash() -> Bool { i64.and(P.word(P.p(3, true)), 1) >= 0 }
proc test.text_hash() -> Bool { table.hash_str("a") != 0 }
proc test.nested_hash() -> Bool { Q.hash(Q.q(P.p(1, false), 2)) != 0 }
fn key(ghost K: Own, ref k: K) -> i64 where K: table.Key { table.Key.hash(k) }
proc test.key_hash() -> Bool { table.Key.hash("a") != 0 }
proc test.any_key_hash() -> Bool { key(3) != key(4) }
proc test.index() -> Bool {
  match map.set(i64, map.new(i64), "k", 1) { table(keys, values, index, _) => { let r = vec.len(i64, index) > 0; let u = vec.free_all(Str, keys, Str.drop); let u = vec.drop(i64, values); let u = vec.drop(i64, index); r } }
}
proc test.key() -> Bool { let e = html.key_text(i64, html.el(i64, "li"), "k"); let s = html.render(i64, e); let r = Str.len(s) > 0; let u = Str.drop(s); let u = html.free(i64, e); r }
proc test.picture_key() -> Bool { let d = draw.local(i64, draw.new(i64), "menu", 0, fn(d, slot) => d); let r = vec.len(draw.Local, d.back.locals) == 1; draw.free(i64, d); r }
proc slots(p: parts.Page(Rows, i64, Row, Row.stamp, Row.show)) -> i64 {
  match p { unchecked(page, index) => { let n = vec.len(index); vec.drop(index); match page { page(state, shown, msgs, pending, next) => { Rows.free(state); Str.drop(shown); vec.drop(msgs); vec.free_all(pending, fn(x) => match x { pending(id, repeats, name, answer) => Str.drop(name) }); n } } } }
}
proc test.parts_index() -> Bool {
  slots(parts.Page.unchecked(Rows, i64, Row, Row.stamp, Row.show, ui.Page.page(Rows.rows(1), "", vec.new(i64), vec.new(ui.Pending(i64)), 0), vec.new(parts.Entry))) == 0
}
proc test.part() -> Bool { let e = parts.Entry.entry(1, 2, 3); e.at == 2 }
proc test.picture() -> Bool { let d = draw.local(i64, draw.new(i64), "menu", 0, fn(d, slot) => draw.text(i64, d, "a")); let r = 0 < Str.len(d.body); draw.free(i64, d); r }
proc test.parts() -> Bool {
  let s = Rows.rows(1);
  let e = parts.whole(s, Row.show, fn(ref s: Rows, keep: (e: html.Node(i64), ref p: Row) -> html.Node(i64)) => { let r = Row.row(s.id); let e = keep(html.el(i64, "ul"), r); Row.free(r); e });
  Rows.free(s);
  let r = 0 < Str.len(e.body);
  html.free(e);
  r
}
proc test.map() -> Bool { let m = map.set(i64, map.new(i64), "k", 1); let r = map.len(i64, m) == 1; let u = map.free(i64, m, fn(x: i64) => Unit.unit); r }
"#;

#[test]
fn what_depends_on_the_outside_always_runs() {
    let dir = TempDir::new("remembered-outside");
    write(&dir, "t.vow", OUTSIDE);
    write(&dir, "note.txt", "yes");
    let first = test_in(&dir, &["t.vow"]);
    assert_eq!(first.status, Some(0), "{}{}", first.stdout, first.stderr);
    let mut want = said(&first);
    assert_eq!(want.len(), 22);
    // Those that keep a hash inside of a map or a picture and do not look at it have nothing outside.
    for (line, name) in want[19..].iter_mut().zip(["picture", "parts", "map"]) {
        assert!(line.starts_with(&format!("t.vow: test.{name}:")) || line.starts_with(&format!("t.vow: test.{name} ")), "{line}");
        *line = line.replace(" ran", " unchanged");
    }
    let second = test_in(&dir, &["t.vow"]);
    assert_eq!(said(&second), want);
    // It is not only said.
    write(&dir, "note.txt", "no");
    assert_eq!(said(&test_in(&dir, &["t.vow"]))[0], "FAIL t.vow: test.file: returned false");
    std::fs::remove_file(dir.path("note.txt")).expect("remove");
    assert_eq!(said(&test_in(&dir, &["t.vow"]))[1], "FAIL t.vow: test.stat: returned false");
}

/// Some operations have no kind in `vow effects`, because they do nothing to anything: they only ask. What they say can be another thing the next time.
/// The ciphers of the library ask what the processor can do and give the same either way, so tests with them are remembered.
#[test]
fn what_only_asks_the_system_always_runs() {
    let dir = TempDir::new("remembered-asks");
    let text = r#"import "std/process.vow";
import "std/pty.vow";
import "std/term.vow";
import "std/crypto/hard.vow";
import "std/crypto/sha2.vow";
proc mine() -> i64 { process.id() }
proc test.number() -> Bool { mine() >= 0 }
proc test.processor() -> Bool { let has = hard.has(1); has || !has }
proc test.pair() -> Bool { match pty.open(80, 24) { ok(outside, inside) => { io.close(outside); io.close(inside); true }, error(_) => true } }
proc test.starts() -> Bool { match process.run(process.command("true")) { exited(n) => n == 0, _ => true } }
proc test.digest() -> Bool { let s = sha2.of(256, "abc"); let n = Str.len(s); Str.drop(s); n > 0 }
proc test.plain() -> Bool { 1 + 1 == 2 }
"#;
    write(&dir, "t.vow", text);
    let first = test_in(&dir, &["t.vow"]);
    assert_eq!(first.status, Some(0), "{}{}", first.stdout, first.stderr);
    let mut want = said(&first);
    for (line, name) in want[4..].iter_mut().zip(["digest", "plain"]) {
        assert!(line.contains(&format!("test.{name} ")), "{line}");
        *line = line.replace(" ran", " unchanged");
    }
    let second = test_in(&dir, &["t.vow"]);
    assert_eq!(said(&second), want);
    let why = "it asks the system or the processor something that can be answered in another way each time";
    assert!(second.stdout.lines().any(|l| l.starts_with("always runs: ") && l.ends_with(why)), "{}", second.stdout);
}

/// `std/model.vow` keeps the hashes that it asks for to itself, so what it finds does not depend on them, but
/// only when values that are equal have equal hashes. `derive` sees to that; whoever writes `eq` or `hash` by hand may not.
const MODELS: &str = r#"import "std/model.vow";
import "std/hash.vow";
type Part { part(x: i64, y: i64) } derive (eq, hash, show)
type P { p(a: i64, b: Part) } derive (eq, hash, show, free)
type Hand { hand(x: i64, y: i64) } derive (hash, show)
fn Hand.eq(a: Hand, b: Hand) -> Bool { a.x == b.x }
type Q { q(a: Hand) } derive (eq, hash, show, free)
type Coarse { coarse(x: i64) } derive (eq, show, free)
fn Coarse.hash(c: Coarse) -> i64 { i64.and(table.mix(c.x), 1) }
fn up(s: P, out: model.Steps(P)) -> model.Steps(P) { model.step(P, out, "up", P.p(i64.and(s.a + 1, 7), s.b)) }
fn turn(s: Q, out: model.Steps(Q)) -> model.Steps(Q) { model.step(Q, out, "turn", Q.q(Hand.hand(1, i64.and(s.a.y + 1, 7)))) }
fn go(s: Coarse, out: model.Steps(Coarse)) -> model.Steps(Coarse) { model.step(Coarse, out, "go", s) }
fn start() -> P { P.p(0, Part.part(1, 2)) }
proc test.derived() -> Bool { model.check(P, P.eq, P.hash, P.show, P.free, start(), up, fn(s: P) => s.a < 8, model.at_most(100)) }
proc test.reaches() -> Bool { model.reaches(P, P.eq, P.hash, P.show, P.free, start(), up, fn(s: P) => s.a == 7, model.at_most(100)) }
proc test.numbers() -> Bool {
  model.check(i64, table.same, table.mix, Str.from_i64, table.done, 0,
    fn(s: i64, out: model.Steps(i64)) => model.step(i64, out, "up", i64.and(s + 1, 3)), fn(s: i64) => s < 4, model.at_most(9))
}
proc test.eq_in_place() -> Bool { model.check(P, fn(a: P, b: P) => a.a == b.a, P.hash, P.show, P.free, start(), up, fn(s: P) => s.a < 8, model.at_most(100)) }
proc test.hash_in_place() -> Bool { model.check(P, P.eq, fn(s: P) => P.hash(s), P.show, P.free, start(), up, fn(s: P) => s.a < 8, model.at_most(100)) }
proc test.eq_by_hand() -> Bool { model.check(Q, Q.eq, Q.hash, Q.show, Q.free, Q.q(Hand.hand(1, 0)), turn, fn(s: Q) => true, model.at_most(100)) }
proc test.hash_by_hand() -> Bool {
  model.check(Coarse, Coarse.eq, Coarse.hash, Coarse.show, Coarse.free, Coarse.coarse(1), go, fn(s: Coarse) => true, model.at_most(100))
}
proc test.hash_in_next() -> Bool {
  model.check(P, P.eq, P.hash, P.show, P.free, start(),
    fn(s: P, out: model.Steps(P)) => model.step(P, out, "odd", P.p(i64.and(P.hash(s), 1), s.b)), fn(s: P) => true, model.at_most(100))
}
"#;

#[test]
fn a_model_is_remembered_when_its_hash_cannot_matter() {
    let dir = TempDir::new("remembered-models");
    write(&dir, "t.vow", &MODELS.replace("import \"std/hash.vow\";", "import \"std/hash.vow\";\nimport \"std/table.vow\";"));
    let first = test_in(&dir, &["t.vow"]);
    assert_eq!(first.status, Some(0), "{}{}", first.stdout, first.stderr);
    let unchanged = |l: &String| l.strip_suffix(" unchanged").map(String::from);
    let same: Vec<String> = said(&test_in(&dir, &["t.vow"])).iter().filter_map(unchanged).collect();
    assert_eq!(same, ["derived", "reaches", "numbers"].map(|n| format!("t.vow: test.{n}")));
}

const DEEP: &str = r#"import "std/gen.vow";
import "lib.vow";
// How many there are.
fn below(i: i64, n: i64, ghost h: Eq(Bool, i < n, true)) -> i64 { i }
proc test.deep() -> Bool { io.print_str("seen\n"); lib.two(3) == 9 }
proc test.proof() -> Bool { below(3, 7, auto) == 3 }
proc test.sums(a: i64, b: i64) -> Bool { a +% b == b +% a }
proc other() -> i64 { 1 }
"#;
const LIB: &str = "fn lib.one() -> i64 { 6 }\nfn lib.two(x: i64) -> i64 { x + lib.one() }\n";

#[test]
fn only_what_changed_runs() {
    let dir = TempDir::new("remembered-changed");
    write(&dir, "t.vow", DEEP);
    write(&dir, "lib.vow", LIB);
    let expect = |what: &str, args: &[&str], want: [&str; 3]| {
        let out = test_in(&dir, args);
        let want: Vec<String> = ["deep", "proof", "sums"]
            .iter()
            .zip(want)
            .map(|(n, w)| {
                let cases = if *n == "sums" { " (200 cases)" } else { "" };
                match w {
                    "ran" | "unchanged" => format!("t.vow: test.{n}{cases} {w}"),
                    w => format!("FAIL t.vow: test.{n}: {w}"),
                }
            })
            .collect();
        assert_eq!(said(&out), want, "{what}: {}{}", out.stdout, out.stderr);
        out
    };
    let (ran, same) = ("ran", "unchanged");
    expect("first", &["t.vow"], [ran; 3]);
    let out = expect("again", &["t.vow"], [same; 3]);
    assert!(out.stdout.ends_with("3 passed, 0 failed, 3 unchanged\n"), "{}", out.stdout);
    let out = test_in(&dir, &["t.vow", "--json"]);
    let row = "[j.unchanged, j.tests.map(t => t.unchanged).join('+'), j.tests[0].stdout.trim(), j.tests[2].property.cases].join()";
    assert_eq!(node_json(&out.stdout, row), "3,true+true+true,seen,200");
    // A comment, another place in the file, a declaration that no test reaches, and one more test.
    write(&dir, "t.vow", &DEEP.replace("How many", "\n// How few").replace("{ 1 }", "{ 2 }"));
    expect("comment", &["t.vow"], [same; 3]);
    write(&dir, "t.vow", DEEP);
    // A number two calls below, in another file.
    write(&dir, "lib.vow", &LIB.replace("{ 6 }", "{ 5 }"));
    expect("literal", &["t.vow"], ["returned false", same, same]);
    expect("a failure is not remembered", &["t.vow"], ["returned false", same, same]);
    write(&dir, "lib.vow", LIB);
    expect("as it was", &["t.vow"], [same; 3]);
    // Only the statement of a proof, which leaves nothing in the program.
    write(&dir, "t.vow", &DEEP.replace("i < n, true", "i <= n, true"));
    expect("proof", &["t.vow"], [same, ran, same]);
    write(&dir, "t.vow", DEEP);
    // `--rerun` runs all and remembers it; `--no-cache` looks nowhere and leaves nothing.
    expect("rerun", &["--rerun", "t.vow"], [ran; 3]);
    expect("no cache", &["--no-cache", "t.vow"], [ran; 3]);
    let entries = || std::fs::read_dir(dir.path("cache").join("tests-1")).expect("entries").count();
    let before = entries();
    write(&dir, "lib.vow", &format!("{LIB}\nfn lib.three() -> i64 {{ 3 }}\n"));
    write(&dir, "t.vow", &DEEP.replace("== 9", "== lib.three() * 3"));
    expect("changed, no cache", &["--no-cache", "t.vow"], [ran; 3]);
    assert_eq!(entries(), before);
    expect("changed", &["t.vow"], [ran, same, same]);
    write(&dir, "t.vow", DEEP);
    // Each of these can decide how a test ends. How many cases, only of one with parameters.
    expect("options", &["--no-opt", "t.vow"], [ran; 3]);
    expect("options again", &["--no-opt", "t.vow"], [same; 3]);
    expect("memory", &["--memory", "300", "t.vow"], [ran; 3]);
    expect("time", &["--timeout", "9", "t.vow"], [ran; 3]);
    expect("seed", &["--seed", "4", "t.vow"], [same, same, ran]);
    let out = test_in(&dir, &["--cases", "30", "t.vow"]);
    assert_eq!(said(&out)[2], "t.vow: test.sums (30 cases) ran", "{}", out.stdout);
    // macOS refuses every limit for the data, and Windows has none of these.
    let limits: &[&str] = if cfg!(windows) {
        &[]
    } else if cfg!(target_os = "macos") {
        &["-s 4096", "-t 100"]
    } else {
        &["-s 4096", "-t 100", "-d 4000000"]
    };
    for limit in limits {
        let mut c = Command::new("sh");
        c.args(["-c", &format!("ulimit {limit}; exec \"$0\" test t.vow"), vow_bin()]);
        let out = run_cmd(c.current_dir(&dir.0).env(CACHE_DIR_VAR, dir.path("cache")), Duration::from_secs(120));
        assert!(out.stdout.ends_with("3 passed, 0 failed\n"), "ulimit {limit}: {}{}", out.stdout, out.stderr);
    }
}

/// Two files each have a `test.x`, and the declarations differ only in what one of them reaches.
#[test]
fn tests_with_one_name_are_told_apart() {
    let dir = TempDir::new("remembered-names");
    write(&dir, "a.vow", "fn n() -> i64 { 1 }\nproc test.x() -> Bool { n() == 1 }\n");
    write(&dir, "b.vow", "fn n() -> i64 { 2 }\nproc test.x() -> Bool { n() == 1 }\n");
    // The same as in `a.vow` to the letter: nothing tells the two apart, and nothing has to.
    write(&dir, "c.vow", "// Elsewhere.\nfn n() -> i64 { 1 }\nproc test.x() -> Bool { n() == 1 }\n");
    let bad = "FAIL b.vow: test.x: returned false";
    assert_eq!(said(&test_in(&dir, &["a.vow", "b.vow"])), ["a.vow: test.x ran", bad]);
    assert_eq!(said(&test_in(&dir, &["b.vow", "a.vow"])), [bad, "a.vow: test.x unchanged"]);
    assert_eq!(said(&test_in(&dir, &["c.vow", "b.vow"])), ["c.vow: test.x unchanged", bad]);
}

/// An entry that is damaged, cut, empty, of another test or no file at all is as good as none.
#[test]
fn damaged_entries_are_not_believed() {
    let dir = TempDir::new("remembered-damaged");
    write(&dir, "t.vow", "proc test.x() -> Bool { true }\nproc test.y() -> Bool { 1 < 2 }\n");
    let ran = ["t.vow: test.x ran", "t.vow: test.y ran"];
    let same = ["t.vow: test.x unchanged", "t.vow: test.y unchanged"];
    assert_eq!(said(&test_in(&dir, &["t.vow"])), ran);
    let store = dir.path("cache").join("tests-1");
    let mut entries: Vec<_> = std::fs::read_dir(&store).expect("entries").map(|e| e.expect("entry").path()).collect();
    entries.sort();
    let good: Vec<Vec<u8>> = entries.iter().map(|e| std::fs::read(e).expect("read")).collect();
    assert_eq!(good.len(), 2);
    let flipped = |g: &[u8]| {
        let mut g = g.to_vec();
        let middle = g.len() / 2;
        g[middle] ^= 4;
        g
    };
    let damages: [(&str, [Vec<u8>; 2]); 4] = [
        ("flipped", [flipped(&good[0]), flipped(&good[1])]),
        ("cut", [good[0][..40].to_vec(), good[1][..good[1].len() - 1].to_vec()]),
        ("empty", [vec![], vec![]]),
        ("swapped", [good[1].clone(), good[0].clone()]),
    ];
    for (what, files) in damages {
        assert_eq!(said(&test_in(&dir, &["t.vow"])), same, "before {what}");
        for (path, bytes) in entries.iter().zip(files) {
            std::fs::write(path, bytes).expect("write");
        }
        assert_eq!(said(&test_in(&dir, &["t.vow"])), ran, "{what}");
        assert!(entries.iter().zip(&good).all(|(e, g)| std::fs::read(e).expect("read") == *g), "repaired after {what}");
    }
    for e in &entries {
        std::fs::remove_file(e).expect("remove");
        std::fs::create_dir(e).expect("a directory instead");
    }
    for _ in 0..2 {
        assert_eq!(said(&test_in(&dir, &["t.vow"])), ran, "a directory");
    }
    // The directory itself is a file: nothing is remembered, and everything works.
    std::fs::remove_dir_all(&store).expect("remove");
    std::fs::write(&store, "x").expect("write");
    for _ in 0..2 {
        assert_eq!(said(&test_in(&dir, &["t.vow"])), ran, "no store");
    }
}

/// Several processes use one directory, some of them with a program in which a test fails.
#[test]
fn several_processes_at_once() {
    let dir = TempDir::new("remembered-many");
    let program = |n: i64| {
        let tests: String = (0..6).map(|i| format!("proc test.t{i}() -> Bool {{ n() + {i} < {} }}\n", i + 2)).collect();
        format!("fn n() -> i64 {{ {n} }}\n{tests}")
    };
    write(&dir, "good.vow", &program(1));
    write(&dir, "bad.vow", &program(2));
    let (good, bad): (Vec<Out>, Vec<Out>) = std::thread::scope(|s| {
        let one = |file: &'static str, rerun: bool| {
            let dir = &dir;
            s.spawn(move || test_in(dir, &[file, "--rerun"][..if rerun { 2 } else { 1 }]))
        };
        let started: Vec<_> = (0..4).map(|i| (one("good.vow", i % 2 == 0), one("bad.vow", i % 2 == 1))).collect();
        started.into_iter().map(|(g, b)| (g.join().expect("good"), b.join().expect("bad"))).unzip()
    });
    for g in &good {
        assert!(g.status == Some(0) && g.stdout.contains("6 passed, 0 failed"), "{}{}", g.stdout, g.stderr);
    }
    for b in &bad {
        assert!(b.status == Some(1) && b.stdout.contains("0 passed, 6 failed"), "{}{}", b.stdout, b.stderr);
    }
    assert!(test_in(&dir, &["good.vow"]).stdout.ends_with("6 passed, 0 failed, 6 unchanged\n"));
    assert!(test_in(&dir, &["bad.vow"]).stdout.ends_with("0 passed, 6 failed\n"));
    let names = std::fs::read_dir(dir.path("cache").join("tests-1")).expect("entries").map(|e| e.expect("entry").file_name());
    assert!(names.into_iter().all(|n| n.len() == 64), "no file is left half written");
}

/// A test that ended both ways is not to be believed: the failure removes the entry.
#[test]
fn a_failure_removes_the_entry() {
    let dir = TempDir::new("remembered-store");
    let store = Store::open(&dir.path("cache")).expect("a store");
    let (key, other) = ([1; 32], [2; 32]);
    let passed = Passed { stdout: "a".into(), stderr: String::new(), cases: None };
    store.put(&key, &passed);
    store.put(&other, &passed);
    assert_eq!((store.get(&key).as_ref(), store.get(&other).as_ref()), (Some(&passed), Some(&passed)));
    store.forget(&key);
    store.forget(&key);
    assert_eq!((store.get(&key), store.get(&other).is_some()), (None, true));
}

/// The key covers the compiler: every source that is compiled into `vow` is below a directory that
/// `build.rs` reads.
#[test]
fn the_fingerprint_covers_what_is_compiled_in() {
    fn sources(dir: &Path, out: &mut Vec<std::path::PathBuf>) {
        for e in std::fs::read_dir(dir).expect("a directory") {
            let p = e.expect("entry").path();
            if p.is_dir() {
                sources(&p, out);
            } else if p.extension().is_some_and(|x| x == "rs") {
                out.push(p);
            }
        }
    }
    let script = std::fs::read_to_string(root().join("crates/cli/build.rs")).expect("read");
    let mut files = Vec::new();
    for c in std::fs::read_dir(root().join("crates")).expect("crates") {
        sources(&c.expect("crate").path().join("src"), &mut files);
    }
    let mut dirs = BTreeSet::new();
    for file in files {
        let text = std::fs::read_to_string(&file).expect("read");
        for (at, _) in text.match_indices("include_str!(\"").chain(text.match_indices("include_bytes!(\"")) {
            let path = text[at..].split('"').nth(1).expect("a path");
            let full = vow_cli::disk::canonicalize(file.parent().expect("a directory").join(path))
                .unwrap_or_else(|e| panic!("{}: {path}: {e}", file.display()));
            let rel = full.strip_prefix(root()).expect("in the repository").to_path_buf();
            let first = rel.components().next().expect("a part").as_os_str().to_string_lossy().into_owned();
            assert!(
                first != "crates" || rel.components().nth(2).is_some_and(|c| c.as_os_str() == "src"),
                "{} is not covered",
                rel.display()
            );
            dirs.insert(first);
        }
    }
    dirs.remove("crates");
    println!("{dirs:?}");
    assert!(dirs.contains("std"));
    for d in dirs {
        assert!(script.contains(&format!("root.join(\"{d}\")")), "build.rs does not read `{d}`");
    }
    let print = vow_cli::remember::COMPILER;
    assert!(print.len() == 16 && print.bytes().all(|b| b.is_ascii_hexdigit()), "{print}");
}

/// The functions of the library that use a hash, one of `HASHES`. Each of these keeps it to itself: what it gives
/// back does not depend on the secret. One that is new here has to be looked at; if its result has
/// the hash in it, it belongs into `HASHES`.
#[test]
fn hashes_do_not_leave_the_library_unseen() {
    use vow_cli::effects::{function, mentions, Mention};
    std::env::set_var(CACHE_DIR_VAR, cache_dir());
    let modules = vow_cli::STD_MODULES.iter().map(|m| format!("import \"std/{}\";\n", m.0)).collect::<String>();
    let loaded = load::load("t.vow", Some(modules), FIRST_USER_FILE).expect("a program");
    let checked = check_tests(new_checker(false, false), &loaded);
    assert!(checked.ok(), "{:?}", checked.diags.first());
    let is_hash = |n: &str| HASHES.iter().any(|h| n.starts_with(h));
    let mut using = BTreeSet::new();
    for d in checked.checker.env().decls() {
        for f in d.fns() {
            mentions(function(d, &f.name).expect("itself"), &mut |m, _| match m {
                Mention::Global(n, _) if is_hash(n) && !is_hash(&f.name) => drop(using.insert(f.name.to_string())),
                Mention::Opened(ty, ..) if &**ty == "table.Table" => drop(using.insert(f.name.to_string())),
                _ => {}
            });
        }
    }
    // The maps and sets look for a slot, compare keys there, and go through the entries in the order in which they came.
    // A model is a table of states, and is remembered only with a derived hash.
    let maps = ["table.", "map.", "intmap.", "set.", "intset.", "model."];
    using.retain(|n| !maps.iter().any(|m| n.starts_with(m)));
    // JSON objects go through the entries of a map. `ui` has a table like those of the maps for keyed children. The
    // fakes and `md` take an entry by its number, which is the one of its turn. `draw` names its parts and locals by the hash of a
    // text, and `dom` finds the class of a look by one; both only compare them, and who opens one of `HOLDERS` is noticed.
    // `parts.find` gives where a part begins in the page and the number of its first message. Both were counted along the page (`parts.collect`), and the stamp that
    // comes with them is the one that was asked for. In `parts.index` only the slots depend on the secret, and only `parts.find` looks into them. The stamps are in the frames of
    // the page, which the browser never gets: it gets operations, and a server sends `parts.whole`, which has no stamps. Which parts are kept does not change what is shown.
    let ui = [
        "dom.class",
        "dom.grown",
        "draw.each_in",
        "draw.fill_index",
        "draw.local",
        "draw.look_up",
        "draw.part",
        "parts.find",
        "parts.index",
    ];
    let others = [
        "fake.crashed",
        "fake.env.var",
        "fake.files.read",
        "fake.files.sync",
        "json.of_map",
        "md.link_node",
        "md.size_of",
        "ui.look_up",
        "ui.plan",
    ];
    // `lru` is a map with a list through its entries. `each` goes along the list, from the entry used last to the oldest. `find` gives the number of an
    // entry, which is that of its turn, and `take` looks for a slot to give it to `table.take`. `put` changes the value of an entry by its number.
    let lru = ["lru.each", "lru.find", "lru.put", "lru.take"];
    // This hash is seen, but it has no secret: it takes the rounds of `table.sip` with the seed of the filter as the key, as a filter can be
    // saved. `test.same_everywhere` in `std/bloom.vow` has the bits of one.
    let bloom = ["bloom.hash"];
    // The pages of a database are found by their number. `tree_page` changes the note that a page was looked at. `under_head` reads page 1.
    // The writers sort the numbers first (`sqlite.keys`). `make_room` counts pages: the proof that a difference of two numbers of entries fits
    // looks into the table.
    let sqlite = ["find_row", "make_room", "page", "poke", "see", "tree_page", "under_head", "write_journal", "write_log", "write_pages"]
        .map(|n| format!("sqlite.{n}"));
    let mut seen = [&ui[..], &others[..], &lru[..], &bloom[..], &sqlite.each_ref().map(String::as_str)[..]].concat();
    seen.sort_unstable();
    assert_eq!(using.iter().map(String::as_str).collect::<Vec<_>>(), seen);
}

/// What ran although there was a run before is told with the reason, in the text and in the JSON.
#[test]
fn the_reason_why_a_test_runs_is_told() {
    let dir = TempDir::new("remembered-why");
    write(&dir, "t.vow", DEEP);
    write(&dir, "lib.vow", LIB);
    let told = |args: &[&str]| -> Vec<String> {
        let out = test_in(&dir, args);
        out.stdout.lines().filter(|l| l.starts_with("ran again") || l.starts_with("always")).map(String::from).collect()
    };
    let json = |args: &[&str]| {
        let out = test_in(&dir, &[args, &["--json", "t.vow"]].concat());
        node_json(&out.stdout, "j.tests.map(t => [t.why, ...t.because].join(':')).join()")
    };
    assert_eq!(told(&["t.vow"]), [""; 0], "nothing ran before");
    assert_eq!(told(&["t.vow"]), [""; 0], "nothing ran");
    assert_eq!(json(&[]), "unchanged,unchanged,unchanged");
    write(&dir, "lib.vow", &LIB.replace("{ 6 }", "{ 5 }"));
    assert_eq!(told(&["t.vow"]), ["ran again: test.deep: `lib.one` changed"]);
    assert_eq!(told(&["t.vow"]), ["ran again: test.deep: the last time it failed"]);
    assert_eq!(json(&[]), "failed,unchanged,unchanged");
    write(&dir, "lib.vow", &LIB.replace("{ 6 }", "{ 7 - 1 }"));
    // It failed the last time, which says more than what changed.
    assert_eq!(json(&[]), "failed,unchanged,unchanged");
    write(&dir, "lib.vow", &LIB.replace("{ 6 }", "{ 8 - 2 }"));
    assert_eq!(json(&[]), "changed:lib.one,unchanged,unchanged");
    write(&dir, "lib.vow", LIB);
    test_in(&dir, &["t.vow"]);
    let conditions = "ran again: test.deep and 2 more: the compiler, the options or the limits are others";
    assert_eq!(told(&["--no-opt", "t.vow"]), [conditions]);
    assert_eq!(json(&["--rerun"]), "asked,asked,asked");
    assert_eq!(json(&["--no-cache"]), "asked,asked,asked");
    write(&dir, "f.vow", "import \"std/fs.vow\";\nproc test.x() -> Bool { fs.exists(\"f.vow\") }\nproc test.y() -> Bool { true }\n");
    test_in(&dir, &["f.vow"]);
    // What is damaged is as good as nothing.
    for entry in std::fs::read_dir(dir.path("cache").join("last-1")).expect("entries") {
        let path = entry.expect("entry").path();
        let mut bytes = std::fs::read(&path).expect("read");
        bytes[20] ^= 1;
        std::fs::write(&path, bytes).expect("write");
    }
    write(&dir, "lib.vow", &LIB.replace("{ 6 }", "{ 9 - 3 }"));
    assert_eq!(json(&[]), "new,unchanged,unchanged");
    assert_eq!(told(&["f.vow"]), ["always runs: test.x: it reaches read-files"]);
}

/// The tests of a file share an executable. Each finds what it finds in one of its own: the same files, no arguments, an empty
/// input, memory that nobody used. How one of them ends is nothing to the others.
#[test]
fn tests_that_share_a_program_do_not_meet() {
    let dir = TempDir::new("remembered-shared");
    let mut text = String::from(
        r#"import "std/env.vow";
import "std/fs.vow";
import "std/gen.vow";
proc deep(n: i64) -> i64 { deep(n + 1) + deep(n + 2) }
proc count(l: text.List, n: i64) -> i64 { match l { nil => n, cons(s, l) => { Str.drop(s); count(l, n + 1) } } }
proc test.arguments() -> Bool { match env.args() { ok(a) => count(a, 0) == 0, error(_) => false } }
proc test.number() -> Bool { match fs.list("/dev/fd") { ok(a) => count(a, 0) == 4, error(_) => false } }
proc test.input() -> Bool { match io.read_stdin() { ok(s) => { let n = Str.len(s); Str.drop(s); n == 0 }, error(_) => false } }
proc test.wrong() -> Bool { io.print_str("mine\n"); false }
proc test.overflows() -> Bool { deep(0) == 1 }
proc test.property(x: i64) -> Bool { x == x }
proc test.other(x: i64) -> Bool { x < 5 }
proc deepest(n: i64) -> i64 { n }
proc two() -> i64 { par let a = deepest(3), b = deepest(4); a + b }
proc test.threads() -> Bool { two() == 7 }
"#,
    );
    if cfg!(windows) {
        // There the number comes in a variable, and nothing shows the files of a process.
        let count = r#"match fs.list("/dev/fd") { ok(a) => count(a, 0) == 4, error(_) => false }"#;
        assert!(text.contains(count));
        text = text.replace(
            count,
            r#"match env.var("VOW_TEST_NUMBER") { missing => true, value(s) => { Str.drop(s); false }, error(_) => false }"#,
        );
    }
    // As many as one choice after the other would nest too deep for.
    text.extend((0..150).map(|i| format!("proc test.n{i}() -> Bool {{ io.print_i64({i}); {i} >= 0 }}\n")));
    write(&dir, "t.vow", &text);
    let out = test_in(&dir, &["t.vow", "--json"]);
    let look = "j.errors.map(e => e.diagnostics.map(d => d.message)).join() + j.tests.filter(t => !t.name.startsWith('test.n') || t.name == 'test.number').map(t => t.name.slice(5) + '=' + (t.reason ?? 'ok')).join()";
    let ends = "arguments=ok,number=ok,input=ok,wrong=returned false,overflows=stack overflow,\
                property=ok,other=returned false,threads=ok";
    assert_eq!(node_json(&out.stdout, look), ends, "{}", out.stderr);
    let own = "j.tests.filter(t => t.name.match(/n[0-9]+$/)).every((t, i) => t.ok && t.stdout == i + '\\n') + ',' + j.tests.length";
    assert_eq!(node_json(&out.stdout, own), "true,158");
}
