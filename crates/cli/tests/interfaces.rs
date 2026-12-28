//! Interfaces (docs/LANGUAGE.md 5.14) as a program on disk has them: between files and packages, what is
//! said of a law that does not hold, and that an instance that changes is not remembered as it was.

mod common;
use common::*;
use std::process::Command;

fn write(dir: &TempDir, files: &[(&str, &str)]) {
    for (name, text) in files {
        let path = dir.path(name);
        std::fs::create_dir_all(path.parent().expect("a directory")).expect("mkdir");
        std::fs::write(path, text).expect("write");
    }
}

/// What `vow check` says of `text`.
fn check(text: &str) -> String {
    let dir = TempDir::new("interfaces");
    write(&dir, &[("main.vow", text)]);
    vow(&["check", s(&dir.path("main.vow"))]).stderr
}

fn refused(text: &str, code: &str, says: &[&str]) {
    let out = check(text);
    assert!(out.contains(code) && out.contains("1 error(s)"), "expected one {code}:\n{out}");
    for says in says {
        assert!(out.contains(says), "expected {says:?}:\n{out}");
    }
}

const RANK: &str = "interface rank.Rank(T: Own) {
  fn le(ref a: T, ref b: T) -> Bool;
  law le_total(a: T, b: T) -> le(a, b) || le(b, a);
}
fn rank.least(ghost T: Type, a: T, b: T) -> T where T: rank.Rank { if rank.Rank.le(a, b) { a } else { b } }
";

/// An instance stands in the file of its interface or in that of its type, and whoever sees the type and the function has it.
#[test]
fn instances_between_files() {
    let dir = TempDir::new("instance-files");
    write(&dir, &[
        ("rank.vow", &format!("{RANK}instance rank.Rank(i64) {{ fn le(a, b) {{ a <= b }} }}\n")),
        ("seat.vow", "import \"./rank.vow\";\ntype seat.Seat { at(row: i64) }\ninstance rank.Rank(seat.Seat) { fn le(a, b) { a.row <= b.row } }\n"),
        ("bare.vow", "type bare.Bare { at(row: i64) }\n"),
        ("mid.vow", "import \"./rank.vow\";\nimport \"./seat.vow\";\nfn mid.first(a: i64, b: i64) -> i64 { rank.least(seat.Seat.at(a), seat.Seat.at(b)).row }\n"),
        ("main.vow", "import \"./mid.vow\";\nproc main() -> i64 { mid.first(9, 4) + 1 }\n"),
        ("orphan.vow", "import \"./rank.vow\";\nimport \"./bare.vow\";\ninstance rank.Rank(bare.Bare) { fn le(a, b) { true } }\nproc main() -> i64 { 0 }\n"),
        ("number.vow", "import \"./rank.vow\";\ninstance rank.Rank(Bool) { fn le(a, b) { true } }\nproc main() -> i64 { 0 }\n"),
        ("blind.vow", "fn blind.f(T: Type, a: T) -> Bool where T: rank.Rank { true }\n"),
        ("unseen.vow", "import \"./rank.vow\";\nimport \"./blind.vow\";\nproc main() -> i64 { 0 }\n"),
        ("none.vow", "import \"./rank.vow\";\nimport \"./bare.vow\";\nproc main() -> i64 { rank.least(bare.Bare.at(1), bare.Bare.at(2)).row }\n"),
    ]);
    let run = |name: &str| vow(&["run", s(&dir.path(name))]);
    assert_eq!(run("main.vow").status, Some(5));
    for (name, code) in [("unseen.vow", "E1121"), ("orphan.vow", "E1124"), ("number.vow", "E1124"), ("none.vow", "E1128")] {
        let out = run(name);
        assert_eq!(out.status, Some(125), "{name}");
        assert!(out.stderr.contains(code) && out.stderr.contains("1 error(s)"), "{name}: {}", out.stderr);
    }
}

/// In a package the names of all declarations start with its name; the functions of an instance have that of the type.
#[test]
fn instances_between_packages() {
    let dir = TempDir::new("instance-packages");
    write(&dir, &[
        ("rank/vow.pkg", "package rank\nversion 1.0.0\n"),
        ("rank/rank.vow", &format!("{RANK}instance rank.Rank(i64) {{ fn le(a, b) {{ a <= b }} }}\n")),
        ("app/vow.pkg", "package app\nversion 1.0.0\ndep rank path \"../rank\"\n"),
        ("app/seat.vow", "import \"pkg:rank/rank.vow\";\ntype app.Seat { at(row: i64) }\ninstance rank.Rank(app.Seat) { fn le(a, b) { b.row <= a.row } }\n"),
        ("app/main.vow", "import \"pkg:rank/rank.vow\";\nimport \"./seat.vow\";\nproc main() -> i64 { rank.least(app.Seat.at(3), app.Seat.at(7)).row + rank.least(1, 2) }\n"),
    ]);
    let fetched = Command::new(vow_bin()).arg("fetch").current_dir(dir.path("app")).output().expect("vow fetch");
    assert!(fetched.status.success(), "{}", String::from_utf8_lossy(&fetched.stderr));
    let out = vow(&["run", s(&dir.path("app/main.vow"))]);
    assert_eq!(out.status, Some(8), "{}", out.stderr);
}

/// The message about a law says which law of which instance it is, where `le` is, and for which values it is false.
#[test]
fn a_law_that_does_not_hold() {
    let i = "interface Rank(T: Own) { fn le(ref a: T, ref b: T) -> Bool; law le_total(a: T, b: T) -> le(a, b) || le(b, a); }\n";
    refused(&format!("{i}instance Rank(i64) {{ fn le(a, b) {{ a < b }} }}"), "E2035", &["le_total", "Rank(i64)"]);
    // A proof that proves something else, and one that ends in an endless recursion.
    refused(&format!("{i}instance Rank(i64) {{ fn le(a, b) {{ a < b }} law le_total(a, b) {{ Unit.unit }} }}"), "E2002", &[]);
    let list = "type L { n, c(t: L) }\n";
    let out = check(&format!("{i}{list}instance Rank(L) {{ fn le(a, b) {{ false }} law le_total(a, b) {{ le_total(a, b) }} }}"));
    assert!(out.contains("error[E"), "{out}");
}

/// No instance, for a type and for any type, and what a function that asks for one is given by hand has to fit.
#[test]
fn an_instance_that_is_missing() {
    let i = "interface Rank(T: Own) { fn le(ref a: T, ref b: T) -> Bool; law le_total(a: T, b: T) -> le(a, b) || le(b, a); }
type S { s }
fn m(ghost T: Type, a: T, b: T) -> T where T: Rank { if Rank.le(a, b) { a } else { b } }\n";
    refused(&format!("{i}fn f(a: S) -> S {{ m(a, a) }}"), "E1128", &["instance Rank(S)"]);
    refused(&format!("{i}fn f(T: Type, a: T) -> T {{ m(a, a) }}"), "E1128", &["where T: Rank"]);
    refused(&format!("{i}fn f(T: Type, a: T) -> Bool {{ Rank.le(a, a) }}"), "E1128", &["where T: Rank"]);
    let ge = "instance Rank(i64) { fn le(a, b) { a <= b } }\nfn ge(a: i64, b: i64) -> Bool { b <= a }\nfn no(a: i64, b: i64) -> Bool { false }\n";
    let by_hand = |le: &str| {
        format!(
            "{i}{ge}fn f(a: i64) -> i64 {{ m(i64, {le}, fn(ghost a: i64, ghost b: i64) => auto, a, 3) }}\nproc main() -> i64 {{ f(1) }}"
        )
    };
    let dir = TempDir::new("by-hand");
    write(&dir, &[("main.vow", &by_hand("ge"))]);
    assert_eq!(vow(&["run", s(&dir.path("main.vow"))]).status, Some(3));
    refused(&by_hand("no"), "E2035", &[]);
}

/// What the cache remembers of a proof depends on the instance: one that changes in another file is checked again.
#[test]
fn an_instance_that_changes_is_checked_again() {
    let dir = TempDir::new("instance-cache");
    let rank = |le: &str| format!("{RANK}instance rank.Rank(i64) {{ fn le(a, b) {{ {le} }} }}\n");
    let main = "import \"./rank.vow\";\nfn f(a: i64) -> rank.Rank.le(a, a) { auto }\nproc main() -> i64 { rank.least(4, 6) }\n";
    let main = main.replace("-> rank.Rank.le(a, a)", "-> Eq(Bool, rank.Rank.le(a, 3), a <= 3)");
    write(&dir, &[("rank.vow", &rank("a <= b")), ("main.vow", &main)]);
    let run = || vow(&["run", s(&dir.path("main.vow"))]);
    assert_eq!((run().status, run().status), (Some(4), Some(4)));
    // Still an order, but `f` is false of it now.
    write(&dir, &[("rank.vow", &rank("b <= a"))]);
    let out = run();
    assert!(out.status == Some(125) && out.stderr.contains("main.vow:2"), "{}", out.stderr);
    // No order at all.
    write(&dir, &[("rank.vow", &rank("a < b"))]);
    let out = run();
    assert!(out.status == Some(125) && out.stderr.contains("rank.vow:6"), "{}", out.stderr);
    write(&dir, &[("rank.vow", &rank("a <= b"))]);
    assert_eq!(run().status, Some(4));
}

/// A function that asks for an instance is compiled for each type: nothing is looked up or passed when the program runs.
#[test]
fn an_instance_costs_nothing() {
    let dir = TempDir::new("instance-cost");
    let loop_ = |least: &str| {
        format!("proc main() -> i64 {{ loop (i: i64 = 0, m: i64 = 9) -> i64 {{ if i < 1000 {{ continue(i + 1, {least}) }} else {{ break(m) }} }} }}\n")
    };
    let with = format!("{RANK}instance rank.Rank(i64) {{ fn le(a, b) {{ a <= b }} }}\n{}", loop_("rank.least(m, i * 7)"));
    let plain = loop_("{ let n = i * 7; if m <= n { m } else { n } }");
    write(&dir, &[("with.vow", &with), ("plain.vow", &plain)]);
    let size = |name: &str| {
        let wasm = dir.path(&format!("{name}.wasm"));
        let out = vow(&["build", s(&dir.path(&format!("{name}.vow"))), "-o", s(&wasm)]);
        assert_eq!(out.status, Some(0), "{}", out.stderr);
        std::fs::metadata(wasm).expect("a module").len()
    };
    assert_eq!(size("with"), size("plain"));
}

/// `vow expand` shows what a function takes for its `where`, what an instance has, and what each call gets.
#[test]
fn expand_shows_what_is_filled_in() {
    let dir = TempDir::new("instance-expand");
    let text = format!("{RANK}instance rank.Rank(i64) {{ fn le(a, b) {{ a <= b }} }}\nproc main() -> i64 {{ rank.least(4, 6) }}\n");
    write(&dir, &[("main.vow", &text)]);
    let out = vow(&["expand", s(&dir.path("main.vow"))]);
    for line in [
        "//   T.rank.Rank.le: T -> T -> Bool",
        "//   ghost T.rank.Rank.le_total: (ghost a: T) -> (ghost b: T) -> ",
        "// the instance has `i64.rank.Rank.le(a: i64, b: i64) -> Bool`",
        "main.vow:7:22 takes `i64.rank.Rank.le`, `i64.rank.Rank.le_total`",
    ] {
        assert!(out.stdout.contains(line), "expected {line:?}:\n{}{}", out.stdout, out.stderr);
    }
}

/// `a[i]` in full has a proof for each condition of `D.at`, so none where it has none, and what is written checks.
#[test]
fn expand_counts_the_conditions_of_an_element() {
    let types = "type A { a(x: i64) }
type B { b(x: i64) }
fn A.at(s: A, i: i64) -> i64 { i }
fn B.at(s: B, i: i64) -> i64 where 0 <= i, i < 9, s.x < 5 { i }
";
    let dir = TempDir::new("instance-element");
    write(&dir, &[("main.vow", &format!("{types}fn f(s: A) -> i64 {{ s[2] }}\nfn g(s: B) -> i64 where s.x < 5 {{ s[2] }}\n"))]);
    let out = vow(&["expand", s(&dir.path("main.vow"))]).stdout;
    let lines: Vec<&str> = out.lines().filter(|l| l.starts_with("fn f") || l.starts_with("fn g")).collect();
    assert_eq!(
        lines,
        ["fn f(s: A) -> i64 { A.at(s, 2) }", "fn g(s: B, ghost _: Eq(Bool, s.x < 5, true)) -> i64 { B.at(s, 2, auto, auto, auto) }",],
        "{out}"
    );
    let whole = format!("{types}{}\nproc main() -> i64 {{ f(A.a(1)) }}\n", lines.join("\n"));
    assert!(!check(&whole).contains("error"), "{}", check(&whole));
}

/// Each line after the types is refused, with this message.
fn each_refused(types: &str, lines: &[(&str, &str, &str)]) {
    for (line, code, says) in lines {
        refused(&format!("{types}{line}\n"), code, &[says]);
    }
}

/// An operator, a text, `for` and `a[i]` need what the type says about them (3.7, 5.14).
#[test]
fn operators_without_an_instance() {
    each_refused(
        "import \"std/i128.vow\";
import \"std/u64.vow\";
type N { n(x: i64) }
type M { m(x: i64) }
instance std.Add(M) { fn add(a, b) { M.m(a.x + b.x) } }
instance std.Ord(M) { fn le(a, b) { a.x <= b.x } }
type B { b(n: i64) }
fn B.at(x: B, i: i64) -> i64 where 0 <= i, i < 3 { i }
fn B.len(x: B) -> Bool { true }
type C { c }
fn C.at(x: C, i: i64) -> i64 where 0 <= i, i < 3 { i }
fn C.len(x: C) -> i64 { 4 }
",
        &[
            ("fn f(a: N, b: N) -> N { a + b }", "E2002", "`instance std.Add(N) { .. }`"),
            ("fn f(a: N, b: N) -> Bool { a < b }", "E2002", "`instance std.Ord(N) { .. }`"),
            ("fn f(a: N, b: N) -> N { a + b + b }", "E2002", "`instance std.Add(N) { .. }`"),
            ("fn f(a: u64, b: i64) -> Bool { b < a }", "E2002", "`u64.of(n)` makes one of a number"),
            ("fn f(a: i128) -> i128 { 1 - a }", "E2002", "`i128.of(n)` makes one of a number"),
            ("fn f(ghost T: Type, a: T, b: T) -> Bool { a < b }", "E2002", "`where T: std.Ord`"),
            ("fn f(ghost T: Type, a: T, b: T) -> Bool { a == b }", "E1100", "`where T: std.Equal`"),
            ("fn f(ghost T: Type, a: T) -> Str { $\"{a}\" }", "E2073", "`where T: std.Show`"),
            ("fn f(a: M, b: M) -> Bool { a == b }", "E1100", "do not compare"),
            ("fn f(a: M) -> Bool { a < 3 }", "E2002", "expected: M"),
            ("fn f(a: M) -> Bool { 3 < a }", "E2002", "expected: i64"),
            ("fn f(a: M) -> M { a + a + 1 + a }", "E2002", "argument 2 is for the parameter `b: M` of `M.std.Add.add(a: M, b: M) -> M`"),
            ("fn f(a: M) -> M { 1 + a }", "E2002", "the first operand is a number, so this one has to be a number, too"),
            ("const K: M = M.m(1) + M.m(2);", "E1105", "in a `const` an operator is for numbers"),
            ("fn f(a: M, b: M) -> a < b where a <= b { auto }", "E20", ""),
            ("fn f(x: N) -> i64 { x[0] }", "E2072", "`fn N.at(a: .., i: i64) -> .. where 0 <= i, i < ..`"),
            ("proc f(x: N) -> i64 { for y in x with s: i64 = 0 { s } }", "E2072", "`fn N.len(a: ..) -> i64`"),
            ("fn f(ghost T: Type, x: T) -> i64 { x[0] }", "E2072", "actual: T"),
            ("fn f(x: B) -> i64 { x[3] }", "E2035", "i < 3"),
            ("proc f(x: B) -> i64 { for y in x with s: i64 = 0 { y } }", "E2072", "`B.len` does not give"),
            ("proc f(x: C) -> i64 { for y in x with s: i64 = 0 { y } }", "E2035", "i < 3"),
        ],
    );
}

/// `+` calls the instance whatever the package says of sums that do not fit, and what the instance computes is for its own file to say.
/// That of `i64` is in the library: it computes the sum or ends the program.
#[test]
fn operators_in_a_package_that_says_what_a_sum_is() {
    let main = |plus: &str, last: &str| {
        format!(
            "import \"std/u8.vow\";
type V {{ at(x: i64) }} derive (eq, show)
instance std.Equal(V) by derive
instance std.Add(V) {{ fn add(a, b) {{ V.at(a.x {plus} b.x) }} }}
fn total(ghost T: Type, a: T, b: T, c: T) -> T where T: std.Add {{ a + b + c }}
fn small(a: u8, b: u8) -> i64 {{ a + b + 1 }}
fn is(a: V) -> a + V.at(1) == V.at(a.x +% 1) {{ auto }}
fn wraps(a: V, b: V) -> a +% b == a + b {{ auto }}
proc main() {{ let v = V.at(4); print_line($\"{{v + v + v}} {{total(v, v, v).x}} {{total(1, 2, 3)}} {{small(200, 255)}}\"); {last} }}\n"
        )
    };
    let most = "9223372036854775807";
    let big = format!("print_line($\"{{total({most}, 0, 0)}} {{total({most}, 1, 0)}}\");");
    let big_v = format!("print_line($\"{{V.at({most}) + V.at(1)}}\");");
    let of = |says: &str, text: &str| {
        let dir = TempDir::new("interfaces-overflow");
        let manifest = format!("package p\nversion 1.0.0\nallow output\noverflow {says}\n");
        write(&dir, &[("vow.pkg", &manifest), ("main.vow", text)]);
        let out = vow(&["run", s(&dir.path("main.vow"))]);
        (out.status, out.stdout, out.stderr)
    };
    let good = "at(12) 12 6 456\n";
    for says in ["wrap", "trap", "prove"] {
        let (status, out, err) = of(says, &main("+%", &big));
        assert_eq!((status, &*out), (Some(134), good), "{says}: {err}");
        assert!(err.contains("std/operators.vow:") && err.contains("the sum does not fit into an `i64`"), "{says}: {err}");
    }
    let (status, out, err) = of("wrap", &main("+", &big_v));
    assert_eq!((status, &*out), (Some(0), &*format!("{good}at(-9223372036854775808)\n")), "{err}");
    let (status, out, err) = of("trap", &main("+", &big_v));
    assert_eq!((status, &*out), (Some(134), good));
    assert!(err.contains("main.vow:4:43: the sum does not fit"), "{err}");
    let (status, _, err) = of("prove", &main("+", ""));
    assert!(status == Some(125) && err.contains("main.vow:4:43: error[E1150]"), "{err}");
}

/// What threads owe each other is found in a function with conditions too, whose hidden parameters stand between those of the channels.
#[test]
fn an_order_of_channels_beside_an_instance() {
    let text = |turn: &str| {
        format!(
            "import \"std/order.vow\";
type N {{ of(n: i64) }}
instance std.Add(N) {{ fn add(a, b) {{ N.of(a.n + b.n) }} }}
proc take(ghost T: Type, one: T, s: order.Sender(T, 1, 0, {turn}), r: order.Receiver(T, 1, 0, {turn}), turn: order.Turn({turn})) -> T where T: std.Add {{
  let sum = match order.recv(r, turn) {{ got(x) => x + one, closed => one }};
  match order.stop(r, order.close(s, turn), proc(x) => Unit.unit) {{ turn => Unit.unit }}
  sum
}}
proc eat(ghost T: Type, one: T, ref l: order.Lock(T, 0)) -> i64 where T: std.Add {{
  order.run(0, proc(u, turn) => order.use(turn, l, 0, proc(x, u, turn) => order.Did.did(x + one, 7, turn)))
}}
proc main() -> i64 {{
  let l: order.Lock(N, 0) = order.new(N, 0, N.of(1));
  let n = eat(N.of(2), l) + eat(N.of(3), l);
  order.drop(l, proc(x) => print_line($\"{{x.n}}\"));
  n - 14
}}\n"
        )
    };
    refused(&text("9"), "E2035", &["`order.recv(r, ..)` waits at level 1"]);
    let alone = text("9");
    let (from, to) = (alone.find("proc take").expect("the start"), alone.find("proc eat").expect("the end"));
    assert_eq!(runs(&format!("{}{}", &alone[..from], &alone[to..])), "6\n");
}

/// Where an instance is there or would not help, the message does not ask for one, and it speaks of what the program says.
#[test]
fn messages_name_the_way_out() {
    let types = "type V { v(x: i64) }
instance std.Ord(V) by derive
instance std.Show(V) { fn show(a) { \"v\" } }
type P = V where 0 < self.x
type S : Own { s(x: i64) }
fn S.len(ref s: S) -> i64 { 3 }
fn S.at(ref s: S, i: i64) -> V { V.v(i) }
type D : Own { d(t: Str) }
type E : Own { e(x: i64) }
fn E.len(ref s: E) -> i64 { 3 }
fn E.at(ref s: E, i: i64) -> D { D.d(Str.from_i64(i)) }
fn low(a: V, b: V) -> i64 where a <= b { 1 }
";
    each_refused(
        types,
        &[
            ("fn f(a: V) -> Bool { 3 < a }", "E2002", "the first operand is a number, so this one has to be a number, too"),
            ("fn f(a: V) -> V { -a }", "E2002", "the first operand is a number"),
            ("type W { w(v: V) } derive (show)", "E1041", "`instance std.Show(V) by derive`, which takes it"),
            (
                "proc f(ref s: E) -> i64 { for x in s with n: i64 = 0 { n + Str.len(x.t) } }",
                "E1101",
                "a new value of the owned type `D` in each round",
            ),
            ("proc f(ref s: S) -> i64 { for x in s with t: i64 = 0 { t + low(V.v(5), x) } }", "E2035", "goal: 5 <= round\n"),
            ("instance std.Ord(P) by derive", "E1123", "`V` has this instance, and `P` uses it: leave this one out"),
            ("instance std.Mul(P) { fn mul(a, b) { a } }", "E1123", "write `instance std.Mul(V) { .. }`, which `P` uses, too"),
            ("fn f(ghost T: Type, x: T) -> i64 where T: std.Equal { 1 }\nfn g(p: P) -> i64 { f(p) }", "E1128", "std.Equal(V)"),
        ],
    );
}

/// `by derive` says once what is missing, and does not make a second order.
#[test]
fn what_cannot_be_derived() {
    each_refused(
        "",
        &[
            ("type S { of(n: i64, f: f64) }\ninstance std.Ord(S) by derive", "E1128", "no instance `std.Ord(f64)`"),
            ("type W(A: Type) { of(a: A) }\ninstance std.Ord(W(A: Type)) by derive", "E1128", "`where A: std.Ord`"),
            ("type L { nil, cons(h: i64, t: L) } derive (eq)\ninstance std.Ord(L) by derive", "E1129", "cannot derive `std.Ord(L)`"),
            (
                "type Q { of(n: i64) }\nfn Q.le(a: Q, b: Q) -> Bool { b.n <= a.n }\ninstance std.Ord(Q) by derive",
                "E1129",
                "`Q` has an order already",
            ),
            ("type Q { of(n: i64) }\ninstance std.Equal(Q) by derive", "E1129", ""),
            ("type Q { of(n: i64) }\ninstance std.Add(Q) by derive", "E1129", ""),
        ],
    );
}

/// For an interface of a program `by derive` takes the functions that the type has under the names of the members, and the laws are proved for them.
#[test]
fn derived_for_an_interface_of_a_program() {
    let interface = "interface Size(T: Type) { fn size(a: T) -> i64; law size_low(a: T) -> 0 <= size(a); }\ntype Box { of(n: i64) }\n";
    let dir = TempDir::new("instance-derive");
    let good = format!("{interface}fn Box.size(b: Box) -> i64 {{ if 0 <= b.n {{ b.n }} else {{ 0 }} }}\ninstance Size(Box) by derive\nproc main() -> i64 {{ Size.size(Box.of(7)) }}\n");
    write(&dir, &[("main.vow", &good)]);
    let out = vow(&["run", s(&dir.path("main.vow"))]);
    assert_eq!(out.status, Some(7), "{}", out.stderr);
    refused(&format!("{interface}fn Box.size(b: Box) -> i64 {{ b.n }}\ninstance Size(Box) by derive\n"), "E20", &["size_low"]);
    refused(&format!("{interface}instance Size(Box) by derive\n"), "E1129", &["size"]);
}

/// What a refinement of a refinement, and types of it, give at run time.
#[test]
fn a_refinement_runs_with_the_instances_of_its_values() {
    let text = "type V { v(x: i64) } derive (eq)
instance std.Ord(V) by derive
instance std.Equal(V) by derive
instance std.Show(V) { fn show(a) { $\"v{a.x}\" } }
type P = V where 0 < self.x derive (eq)
type Q = P where true derive (eq)
fn first(ghost T: Own, ref p: T, ref q: T) -> Bool where T: std.Ord { p <= q }
fn same(ghost T: Own, ref p: T, ref q: T) -> Bool where T: std.Equal { p == q }
fn text(ghost T: Own, ref p: T) -> Str where T: std.Show { $\"<{p}>\" }
type W { w(p: P, n: i64), z(q: Q) } derive (eq)
instance std.Ord(W) by derive
instance std.Equal(W) by derive
type Two(A: Own) : Own { two(a: A, b: A) }
instance std.Ord(Two(A: Own)) where A: std.Ord by derive
fn big(ref a: Two(Q), ref b: Two(Q)) -> Bool { first(a, b) }
proc main() {
  let p: P = V.v(3); let q: P = V.v(4); let r: Q = p; let s: Q = q;
  print_line($\"{first(p, q)} {first(q, p)} {same(r, r)} {same(r, s)} {std.Ord.le(q, p)} {text(r)} {p} {W.w(p, 1) < W.z(r)}\");
  let a = Two.two(r, s); let b = Two.two(r, r);
  print_line($\"{big(a, b)} {big(b, a)} {std.Ord.le(b, a)}\");
  match a { two(_, _) => {} } match b { two(_, _) => {} }
}
";
    assert_eq!(runs(text), "true false true false false <v3> v3 true\nfalse true true\n");
}

/// A field that is a refinement and that the condition of its constructor names: the proofs read the value in it and do not take it apart.
#[test]
fn a_condition_about_a_refined_field() {
    let text = "type M = i64 where 0 < self derive (eq)
type S : Own = Str where 0 < Str.len(self) derive (eq)
type N = M where self < 90 derive (eq)
type T { t(m: M) where 0 < m.self } derive (eq)
type U : Own { u(m: M, n: N, s: S) where m.self < n && Str.len(s.self) < 9, v(n: N, k: i64) where n.self < k, none } derive (eq)
type E {} derive (eq)
type F { f, g(m: M) where m < 3 } derive (eq)
instance std.Ord(T) by derive instance std.Equal(T) by derive
instance std.Ord(U) by derive instance std.Equal(U) by derive
instance std.Ord(E) by derive instance std.Equal(E) by derive
instance std.Ord(F) by derive instance std.Equal(F) by derive
fn le(ghost T: Own, ref p: T, ref q: T) -> Bool where T: std.Ord { p <= q }
fn eq(ghost T: Own, ref p: T, ref q: T) -> Bool where T: std.Equal { p == q }
fn law(ghost a: U, ghost b: U) -> le(a, b) || le(b, a) { ghost let l = std.Ord.le_total(a, b); auto }
fn none(e: E) -> Eq(Bool, eq(e, e), false) { match e {} }
proc main() {
  let p = T.t(3);
  let q = T.t(4);
  let a = U.u(2, 5, \"a\");
  let b = U.u(2, 5, \"b\");
  let c = U.v(5, 6);
  print_line($\"{p < q} {q <= p} {eq(p, p)} {eq(p, q)} {le(a, b)} {le(b, a)} {eq(a, a)} {eq(a, b)} {le(b, c)} {le(c, U.none)} {F.g(1) < F.g(2)}\");
  match a { u(_, _, s) => Str.drop(s), _ => {} }
  match b { u(_, _, s) => Str.drop(s), _ => {} }
  match c { u(_, _, s) => Str.drop(s), _ => {} }
}
";
    assert_eq!(runs(text), "true false true false true false true false true true true\n");
}

/// The `eq` that `derive` writes for a refinement compares as the operator does, so the laws hold for a type around it as well.
#[test]
fn the_equality_of_a_type_around_a_refinement() {
    let text = "type P = i64 where 0 < self derive (eq)
type Q = P where self < 9 derive (eq)
type Box(A: Type) { box(x: A) } derive (eq)
instance std.Equal(Box(A: Type)) where A: std.Equal by derive
type D { d(b: Box(P), c: Box(Box(Q))), e } derive (eq)
instance std.Equal(D) by derive
fn same(p: P, q: P) -> Eq(Bool, P.eq(p, q), p == q) { auto }
fn eq(ghost T: Own, ref p: T, ref q: T) -> Bool where T: std.Equal { p == q }
fn d(n: P, m: Q) -> D { D.d(Box.box(n), Box.box(Box.box(m))) }
proc main() { print_line($\"{eq(d(1, 2), d(1, 2))} {eq(d(1, 2), d(1, 3))} {d(2, 2) == d(1, 2)} {eq(d(1, 2), D.e)}\"); }
";
    assert_eq!(runs(text), "true false false false\n");
}

const SIZE: &str = "interface Size(T: Own) { fn size(u: Unit) -> i64; }\nfn sized(ghost T: Own, ref x: T) -> i64 where T: Size { Size.size(T, Unit.unit) }\n";

/// Runs `files`, of which the first is the program: what it prints, or its errors.
fn run(files: &[(&str, &str)]) -> Result<String, String> {
    let dir = TempDir::new("interfaces-run");
    write(&dir, files);
    let out = vow(&["run", s(&dir.path(files[0].0))]);
    if out.status == Some(0) {
        Ok(out.stdout)
    } else {
        Err(out.stderr)
    }
}

fn runs(text: &str) -> String {
    run(&[("main.vow", text)]).unwrap_or_else(|e| panic!("{e}\n{text}"))
}

/// A type parameter without `ghost` is the error, not the function for its condition, which stands behind it.
#[test]
fn a_type_that_is_no_ghost() {
    let of = |ty: &str, bound: &str, body: &str| {
        let text = format!("{SIZE}instance Size(i64) {{ fn size(u) {{ 8 }} }}\nproc g({ty}: T) -> i64{bound} {{ {body} }}\nproc main() -> i64 {{ g(i64, 5) - 8 }}\n");
        run(&[("main.vow", &text)])
    };
    let bounded = |ty: &str| of(ty, " where T: Size", "Size.size(T, Unit.unit)");
    for (ty, kind) in [("T: Type, x", "Type"), ("T: Own, ref x", "Own")] {
        for err in [of(ty, "", "8"), bounded(ty)].map(|r| r.expect_err("a type at run time")) {
            assert!(err.contains("main.vow:4:8: error[E3006]: parameter `T` of `g` has a universe type"), "{err}");
            assert!(
                err.contains(&format!("= type: {kind}"))
                    && err.contains(&format!("hint: write `ghost T: {kind}`"))
                    && err.contains("1 error(s)"),
                "{err}"
            );
        }
    }
    assert_eq!(bounded("ghost T: Type, x"), Ok(String::new()));
}

/// `A.B.C.size` can be the member of `B.C` for `A` and that of `C` for `A.B`. Only the instance that is written is one.
#[test]
fn names_with_dots_are_no_instance_of_another_type() {
    let text = |instance: &str, call: &str| {
        format!(
            "type A {{ a }}\ntype A.B {{ b }}\ninterface B.C(T: Own) {{ fn size(u: Unit) -> i64; }}\ninterface C(T: Own) {{ fn size(u: Unit) -> i64; }}
{instance} {{ fn size(u) {{ 1 }} }}\nfn f(ghost T: Own, ref x: T) -> i64 where T: C {{ C.size(T, Unit.unit) }}\nfn g(ghost T: Own, ref x: T) -> i64 where T: B.C {{ B.C.size(T, Unit.unit) }}
proc main() {{ print_line({call}); }}\n"
        )
    };
    refused(&text("instance B.C(A)", "f(A.B.b)"), "E1128", &["C(A.B)"]);
    refused(&text("instance C(A.B)", "g(A.a)"), "E1128", &["B.C(A)"]);
    refused(&text("instance B.C(A)", "C.size(A.B, Unit.unit)"), "E1128", &["C(A.B)"]);
    assert_eq!(runs(&text("instance B.C(A)", "g(A.a)")), "1\n");
    assert_eq!(runs(&text("instance C(A.B)", "f(A.B.b)")), "1\n");
}

/// A function, a proc or a constructor with the name of a member is no instance, wherever it is declared.
#[test]
fn a_name_alone_is_no_instance() {
    let main = "proc main() { print_line(sized(Seat.at(1))); }\n";
    let seat = "type Seat { at(row: i64) }\n";
    let by_name = "fn Seat.Size.size(u: Unit) -> i64 { 7 }\n";
    refused(&format!("{seat}{by_name}{SIZE}{main}"), "E1128", &["Size(Seat)"]);
    refused(&format!("{SIZE}{seat}{by_name}{main}"), "E1128", &["Size(Seat)"]);
    let tag = "type Seat.Tag { mk(u: Unit) }\ninterface Tag(T: Own) { fn mk(u: Unit) -> Seat.Tag; }\nfn tag(ghost T: Own, ref x: T) -> Seat.Tag where T: Tag { Tag.mk(T, Unit.unit) }\n";
    refused(&format!("{seat}{tag}proc main() {{ let t = tag(Seat.at(1)); print_line(1); }}\n"), "E1128", &["Tag(Seat)"]);
    // From a third file, with the imports in both orders.
    let third = format!("import \"./seat.vow\";\n{by_name}");
    for imports in ["import \"./size.vow\";\nimport \"./third.vow\";\n", "import \"./third.vow\";\nimport \"./size.vow\";\n"] {
        let main = format!("{imports}import \"./seat.vow\";\n{main}");
        let out = run(&[("main.vow", &main), ("size.vow", SIZE), ("seat.vow", seat), ("third.vow", &third)]).expect_err("no instance");
        assert!(out.contains("E1128") && out.contains("1 error(s)"), "{out}");
    }
    // It can still be called by its own name.
    assert_eq!(runs(&format!("{seat}{by_name}{SIZE}proc main() {{ print_line(Seat.Size.size(Unit.unit)); }}\n")), "7\n");
}

const NESTED: &str = "interface Rank(T: Own) {
  fn le(ref a: T, ref b: T) -> Bool;
  law refl(a: T) -> le(a, a);
  law tot(a: T, b: T) -> le(a, b) || le(b, a);
  fn lt(ref a: T, ref b: T) -> Bool { !le(b, a) }
}
type P(A: Type, B: Type) { p(a: A, b: B) }
instance Rank(i64) { fn le(p, q) { p <= q } }
instance Rank(P(A: Type, B: Type)) where A: Rank, B: Rank {
  fn le(p, q) { if Rank.le(p.a, q.a) { if Rank.le(q.a, p.a) { Rank.le(p.b, q.b) } else { true } } else { false } }
  law refl(x) { Rank.refl(x.a); Rank.refl(x.b); auto }
  law tot(p, q) { Rank.tot(p.a, q.a); Rank.tot(p.b, q.b); Rank.refl(p.a); auto }
}
fn least(ghost T: Type, a: T, b: T) -> T where T: Rank { if Rank.le(a, b) { a } else { b } }
";

/// The instance of a type in a type runs, called directly and through a function that asks for it, and is the order that it says.
#[test]
fn instances_of_nested_types_run() {
    let text = format!(
        "{NESTED}proc main() {{
  let x = P.p(P.p(1, 2), 3);
  let y = P.p(P.p(1, 1), 9);
  if Rank.le(x, x) && Rank.lt(y, x) && !Rank.le(x, y) {{ print_line(\"yes\"); }} else {{ print_line(\"no\"); }}
  print_line(least(x, y).b);
  print_line(least(P.p(4, P.p(5, x)), P.p(4, P.p(5, y))).b.b.b);
}}\n"
    );
    assert_eq!(runs(&text), "yes\n9\n9\n");
    // The same on several threads: an instance is a function without anything of its own.
    let text = format!(
        "{NESTED}fn most(n: i64) -> i64 decreases n {{ if n < 1 {{ 0 }} else {{ least(P.p(1, P.p(n, 2)), P.p(1, P.p(3, n))).b.a + most(n - 1) }} }}
proc work(n: i64) -> i64 {{ most(n) }}
proc main() {{ par let a = work(1000), b = work(1000), c = work(1000); print_line($\"{{a == b}} {{b == c}} {{a}}\"); }}\n"
    );
    assert_eq!(runs(&text), "true true 2997\n");
}

/// What a function of an instance asks for comes with its laws, whether the member is written or the interface has it.
#[test]
fn a_function_of_an_instance_has_the_laws_of_its_bounds() {
    let i = "interface Rank(T: Own) { fn le(ref a: T, ref b: T) -> Bool; law tot(a: T, b: T) -> le(a, b) || le(b, a); fn lt(ref a: T, ref b: T) -> Bool { !le(b, a) } }
instance Rank(i64) { fn le(p, q) { p <= q } }
type B(A: Own) : Own { b(a: A) }\n";
    let b = |lt: &str| {
        format!("{i}instance Rank(B(A: Own)) where A: Rank {{ fn le(p, q) {{ Rank.le(p.a, q.a) }} law tot(p, q) {{ Rank.tot(p.a, q.a); auto }} {lt} }}
proc main() {{ let x = B.b(1); let y = B.b(2); if Rank.lt(x, y) {{ print_line(\"less\"); }} else {{ print_line(\"not\"); }} match x {{ b(_) => {{}} }}; match y {{ b(_) => {{}} }} }}\n")
    };
    assert_eq!(runs(&b("")), "less\n");
    assert_eq!(runs(&b("fn lt(p, q) { Rank.lt(p.a, q.a) }")), "less\n");
    // A law can be used in the function itself.
    assert_eq!(runs(&b("fn lt(p, q) { ghost let h = Rank.tot(p.a, q.a); Rank.lt(p.a, q.a) }")), "less\n");
}

/// Types in types up to a limit, and then the message names the interface, the type and how deep it is.
#[test]
fn a_type_that_is_nested_too_deep() {
    let (mut ty, mut value) = ("i64".to_string(), "1".to_string());
    for _ in 0..60 {
        (ty, value) = (format!("P(i64, {ty})"), format!("P.p(1, {value})"));
    }
    let last = format!("fn f(x: {ty}) -> {ty} {{ least(x, {value}) }}\n");
    // Each function of the pair takes one of each half, so 60 levels are no work to speak of.
    let out = check(&format!("{NESTED}{last}"));
    assert!(out.is_empty(), "{out}");
    // Here each needs two functions of the same half, and these two each.
    let both = NESTED
        .replace(
            "{ if Rank.le(p.a, q.a) { if Rank.le(q.a, p.a) { Rank.le(p.b, q.b) } else { true } } else { false } }",
            "{ Rank.le(p.b, q.b) && Rank.lt(p.b, q.b) }\n  fn lt(p, q) { Rank.lt(p.b, q.b) || Rank.le(p.b, q.b) }",
        )
        .lines()
        .filter(|l| !l.contains("law "))
        .collect::<Vec<_>>()
        .join("\n");
    refused(&format!("{both}\n{last}"), "E2025", &["`Rank`", "nested 60 deep", "P(i64, P(i64"]);
}

/// The last condition can have a comma behind it, like everywhere.
#[test]
fn a_comma_behind_the_last_condition() {
    let text = "interface Same(T: Own) { fn eq(ref a: T, ref b: T) -> Bool; }
interface I(T: Own) where T: Same, { fn f(ref x: T, y: i64) -> i64; law l(x: T) -> Same.eq(x, x) where Same.eq(x, x),; }
type P(A: Type) { at(row: A) }
instance Same(i64) { fn eq(a, b) { a == b } }
instance I(i64) { fn f(x, y) { x + y } }
instance Same(P(A: Type)) where A: Same, { fn eq(a, b) { Same.eq(a.row, b.row) } }
fn g(ghost T: Type, x: T) -> i64 where T: Same, { if Same.eq(x, x) { 1 } else { 0 } }
fn h(x: i64, y: i64) -> i64 where 0 <= x, h: x <= y, decreases y { y }
proc main() { print_line(I.f(1, 2) + g(P.at(3)) + h(1, 2)); }\n";
    assert_eq!(runs(text), "6\n");
}

/// The order of the arguments never says which instance is meant.
#[test]
fn arguments_with_two_instances() {
    let i = "type M = i64 where 0 <= self
interface Rank(T: Own) { fn le(ref a: T, ref b: T) -> Bool; }
instance Rank(i64) { fn le(a, b) { a <= b } }
instance Rank(M) { fn le(a, b) { b <= a } }
fn least(ghost T: Type, a: T, b: T) -> T where T: Rank { if Rank.le(a, b) { a } else { b } }\n";
    let main = |body: &str| format!("{i}proc main() {{ let m: M = 3; {body} }}\n");
    for call in [
        "least(m, 2)",
        "least(2, m)",
        "least(m, if m == 3 { 2 } else { 1 })",
        "least(if m == 3 { m } else { m }, 2)",
        "least(2, { let k = m; k })",
        "least(m + 1, m)",
    ] {
        refused(&main(&format!("print_line({call});")), "E1127", &["`M`", "`i64`", "least(M, ..)"]);
    }
    for call in ["Rank.le(m, 2)", "Rank.le(2, m)"] {
        refused(&main(&format!("if {call} {{ print_line(1); }} else {{}}")), "E1127", &["`M`", "`i64`"]);
    }
    // With the type there is one meaning, and so there is when no argument is another type.
    let text = main("print_line(least(M, m, 2)); print_line(least(M, 2, m)); print_line(least(i64, 2, m)); print_line(least(i64, m, 2)); print_line(least(m, m)); let k: M = least(2, m); print_line(k); print_line(least(m + 1, 2));");
    assert_eq!(runs(&text), "3\n3\n2\n2\n3\n3\n2\n");
    // Without an instance of its own a refinement is a value of what it refines.
    let one = i.replace("instance Rank(M) { fn le(a, b) { b <= a } }\n", "");
    assert_eq!(runs(&format!("{one}proc main() {{ let m: M = 3; print_line(least(2, m)); }}\n")), "2\n");
}

/// A part of an argument can be of another type than the whole argument: in a function, in a call, in a constructor. The
/// answer is the same in both orders, and one with a type in front of it is taken.
#[test]
fn two_instances_inside_of_arguments() {
    let i = "import \"std/option.vow\";
interface Rank(T: Own) { fn le(ref a: T, ref b: T) -> Bool; }
instance Rank(i64) { fn le(a, b) { a <= b } }
type M = i64 where 0 <= self
instance Rank(M) { fn le(a, b) { b <= a } }
type Pair(A: Type, B: Type) { p(a: A, b: B) }
instance Rank(Pair(A: Type, B: Type)) where A: Rank, B: Rank { fn le(a, b) { Rank.le(a.a, b.a) } }
type Opt(A: Type) { none, some(a: A) }
instance Rank(Opt(A: Type)) where A: Rank { fn le(a, b) { match a { none => true, some(x) => match b { none => false, some(y) => Rank.le(x, y) } } } }
type L(A: Type) { nil, cons(a: A, r: L(A)) }
fn id(ghost T: Type, x: T) -> T { x }
fn first(ghost T: Type, l: L(T), d: T) -> T where T: Rank { match l { nil => d, cons(a, _) => if Rank.le(a, d) { a } else { d } } }
fn head(ghost T: Type, l: L(T)) -> L(T) where T: Rank { l }
fn least(ghost T: Type, a: T, b: T) -> T where T: Rank { if Rank.le(a, b) { a } else { b } }
fn lazy(ghost T: Type, a: T, f: (u: Unit) -> T) -> T where T: Rank { if Rank.le(a, f(Unit.unit)) { a } else { f(Unit.unit) } }
fn all(ghost T: Type, a: T, f: (x: T) -> Bool) -> Bool where T: Rank { f(a) && Rank.le(a, a) }
fn next(m: M) -> M { if m < 9 { m + 1 } else { m } }
fn size(ghost T: Type, l: L(T)) -> i64 { 1 }\n";
    let refused = [
        "lazy(m, fn(u: Unit) => 5)",
        "lazy(5, fn(u: Unit) => m)",
        "lazy(m, fn(u: Unit) => if c { 5 } else { id(6) })",
        "least(m, id(5))",
        "least(id(5), m)",
        "least(m, id(id(5)))",
        "least(Pair.p(m, 1), Pair.p(5, 1))",
        "least(Opt.some(m), Opt.some(5))",
        "first(L.cons(5, L.nil()), m)",
        "first(L.cons(m, L.nil()), 5)",
        "head(L.cons(m, L.cons(5, L.nil())))",
        "least(if c { 5 } else { m }, m)",
        "least(m, { let x = 5; x })",
        "least(m, least(m, 5))",
        "Rank.le(m, id(5))",
        "Rank.le(id(5), m)",
    ];
    let accepted = [
        "least(m, next(5))",
        "least(M, m, 5)",
        "least(i64, 5, m)",
        "lazy(M, m, fn(u: Unit) => 5)",
        "lazy(i64, 5, fn(u: Unit) => m)",
        "least(n, size(L.cons(m, L.nil())))",
        "all(m, fn(x: M) => x <= 5)",
        "least(m, least(M, m, 5))",
        "least(m, { let x: M = 5; x })",
        "least(Pair.p(m, 1), Pair.p(m, 5))",
        "head(L.cons(5, L.nil()))",
    ];
    let mut text = i.to_string();
    let first = i.lines().count() + 1;
    for call in refused.iter().chain(&accepted) {
        text += &format!("fn t{}(m: M, n: i64, c: Bool) -> i64 {{ let r = {call}; 1 }}\n", text.lines().count() + 1);
    }
    let out = check(&text);
    let at = |code: &str| -> Vec<usize> {
        let line = |l: &str| l.split_once(&format!(": error[{code}]")).and_then(|(at, _)| at.rsplit(':').nth(1)?.parse().ok());
        out.lines().filter_map(line).collect()
    };
    let wanted: Vec<usize> = (first..first + refused.len()).collect();
    assert_eq!(at("E1127"), wanted, "{out}");
    assert!(out.contains(&format!("{} error(s)", refused.len())), "{out}");
}

/// By hand a function of one's own can be given, but not that of the instance of another type.
#[test]
fn the_function_of_another_instance_by_hand() {
    let i = format!("{SIZE}type A {{ a }}\ntype B {{ b }}\ninstance Size(A) {{ fn size(u) {{ 1 }} }}\ninstance Size(B) {{ fn size(u) {{ 2 }} }}\nfn mine(u: Unit) -> i64 {{ 3 }}\n");
    refused(&format!("{i}proc main() {{ print_line(sized(A, B.Size.size, A.a)); }}\n"), "E1128", &["`B.Size.size`", "`A`"]);
    refused(&format!("{i}proc main() {{ print_line(sized(A, fn(u: Unit) => B.Size.size(u), A.a)); }}\n"), "E1128", &["`B.Size.size`"]);
    refused(
        &format!("{i}fn f(ghost T: Own, ghost U: Own, ref x: T) -> i64 where T: Size, U: Size {{ sized(T, U.Size.size, x) }}\n"),
        "error",
        &[],
    );
    assert_eq!(runs(&format!("{i}proc main() {{ print_line(sized(A, mine, A.a)); print_line(sized(A, A.Size.size, A.a)); }}\n")), "3\n1\n");
}

/// A parameter of an instance with the name of the type hides nothing in the types, and `_` is no name in an interface.
#[test]
fn names_of_parameters() {
    let text = "interface I(T: Own) { fn f(ref x: T, ref y: T) -> i64; law l(x: T, y: T) -> f(x, y) == f(y, x); }
type seat { at(row: i64) }
instance I(seat) { fn f(seat, y) { seat.row + y.row } law l(seat, f) { auto } }
proc main() { print_line(I.f(seat.at(1), seat.at(2))); }\n";
    assert_eq!(runs(text), "3\n");
    refused("interface I(T: Own) { fn f(ref _: T, y: i64) -> i64; }\n", "E1120", &["needs a name", "`f`"]);
}

/// The laws of a nested type are remembered with all that they rest on: one that changes in another file is checked again.
#[test]
fn a_law_inside_of_a_type_that_changes_is_checked_again() {
    let dir = TempDir::new("instance-cache-nested");
    let rank = "interface r.Rank(T: Own) { fn le(ref a: T, ref b: T) -> Bool; law refl(a: T) -> le(a, a); }
type r.P(A: Type, B: Type) { p(a: A, b: B) }
instance r.Rank(r.P(A: Type, B: Type)) where A: r.Rank, B: r.Rank {
  fn le(p, q) { r.Rank.le(p.a, q.a) && r.Rank.le(p.b, q.b) } law refl(x) { r.Rank.refl(x.a); r.Rank.refl(x.b); auto }
}\n";
    let seat = |le: &str| {
        format!("import \"./rank.vow\";\ntype r.Seat {{ at(row: i64) }}\ninstance r.Rank(r.Seat) {{ fn le(a, b) {{ {le} }} }}\n")
    };
    let main = "import \"./rank.vow\";\nimport \"./seat.vow\";
fn f(x: r.P(r.P(r.Seat, r.Seat), r.Seat)) -> r.Rank.le(x, x) { r.Rank.refl(x); auto }
fn g(u: Unit) -> r.Rank.le(r.P.p(r.Seat.at(1), r.Seat.at(1)), r.P.p(r.Seat.at(2), r.Seat.at(2))) { auto }
proc main() -> i64 { 4 }\n";
    write(&dir, &[("rank.vow", rank), ("seat.vow", &seat("a.row <= b.row")), ("main.vow", main)]);
    let run = || vow(&["run", s(&dir.path("main.vow"))]);
    assert_eq!((run().status, run().status), (Some(4), Some(4)), "{}", run().stderr);
    // All of it is remembered, the laws in short as well.
    let again = vow(&["check", s(&dir.path("main.vow"))]).stdout;
    assert!(again.contains(" 0 re-checked by the second checker"), "{again}");
    write(&dir, &[("seat.vow", &seat("b.row <= a.row"))]);
    let out = run();
    assert!(out.status == Some(125) && out.stderr.contains("main.vow:4"), "{}", out.stderr);
    write(&dir, &[("seat.vow", &seat("a.row < b.row"))]);
    let out = run();
    assert!(out.status == Some(125) && out.stderr.contains("seat.vow:3"), "{}", out.stderr);
}

/// As many arguments as there are members to ask for: a call is by hand only when it gives them all.
#[test]
fn a_type_that_no_argument_shows() {
    let text = "interface S(T: Own) { fn a(u: Unit) -> i64; fn b(u: Unit) -> i64; }
type A { a }
instance S(A) { fn a(u) { 1 } fn b(u) { 2 } }
fn f(ghost T: Own, u: Unit) -> i64 where T: S { S.a(T, u) * 10 + S.b(T, u) }
fn three(u: Unit) -> i64 { 3 }
proc main() { print_line(f(A, Unit.unit)); print_line(f(A, three, three, Unit.unit)); }\n";
    assert_eq!(runs(text), "12\n33\n");
}

/// The member of an instance for two values is not that for the two the other way round.
#[test]
fn a_member_depends_on_its_arguments() {
    let text = "interface Rank(T: Own) { fn le(ref a: T, ref b: T) -> Bool; }
type O { n, s }
instance Rank(O) { fn le(a, b) { match a { n => true, s => match b { n => false, s => true } } } }
fn swap(a: O, b: O) -> Eq(Bool, Rank.le(a, b), Rank.le(b, a)) { refl(Bool, Rank.le(a, b)) }
fn bad(u: Unit) -> Eq(Bool, true, false) { swap(O.n, O.s) }\n";
    refused(text, "E2002", &["main.vow:4"]);
}

/// A name inside of an interface is its member, also one that comes too late, and never something outside.
#[test]
fn a_member_that_comes_too_late() {
    let b = "fn b(ghost T: Own, ref x: T) -> i64 { 7 }\n";
    for text in [
        "interface S(T: Own) { law l(x: T) -> b(x) == 7; fn b(ref x: T) -> i64; }\n",
        "interface S(T: Own) { fn a(ref x: T) -> i64 { b(x) } fn b(ref x: T) -> i64; }\n",
        "interface S(T: Own) { fn a(ref x: T) -> i64; fn b(ref x: T) -> i64; }\ninstance S(i64) { fn a(x) { b(x) } fn b(x) { x } }\n",
    ] {
        for before in ["", b] {
            refused(&format!("{before}{text}"), "E1120", &["`b` is a member of `S`", "declare `b` before"]);
        }
    }
    // A parameter hides it, and one that is there already is meant.
    let text = "interface S(T: Own) { fn a(ref x: T) -> i64; fn c(ref x: T, b: i64) -> i64 { b } fn b(ref x: T) -> i64 { a(x) } }
instance S(i64) { fn a(b) { b } }
proc main() { print_line(S.b(4) + S.c(1, 2)); }\n";
    assert_eq!(runs(&format!("{b}{text}")), "6\n");
}

/// A type in front of a member that is computed is not compared with the text, and `vow check` says so.
#[test]
fn a_type_in_front_that_is_computed() {
    let dir = TempDir::new("instance-computed");
    let text = "interface S(T: Own) { fn s(u: Unit) -> i64; }
type A { a }
type B { b }
type L(T: Type) { l(x: T) }
instance S(A) { fn s(u) { 1 } }
instance S(B) { fn s(u) { 2 } }
instance S(L(T: Type)) where T: S { fn s(u) { S.s(T, u) } }
fn G() -> Type { B }
fn f(u: Unit) -> Eq(i64, S.s(G(), u), 2) { refl(i64, 2) }
fn g(u: Unit) -> Eq(i64, S.s(L(G()), u), 2) { refl(i64, 2) }
fn h(u: Unit) -> Eq(i64, S.s(B, u), 2) { refl(i64, 2) }\n";
    write(&dir, &[("main.vow", text)]);
    let out = vow(&["check", s(&dir.path("main.vow"))]);
    let not: Vec<&str> = out.stdout.lines().filter(|l| l.contains("not compared")).collect();
    assert!(not.len() == 2 && not[0].contains("`f`") && not[1].contains("`g`"), "{}{}", out.stdout, out.stderr);
}

/// What `vow expand` writes for the types that a call leaves out stands in their places, also behind the members of the first.
#[test]
fn expand_writes_each_type_in_its_place() {
    let dir = TempDir::new("instance-expand-two");
    let text = "interface Size(T: Own) { fn one(ref x: T) -> i64; fn size(ref x: T) -> i64; }
type A { a }
type B { b }
type P(X: Own, Y: Own) : Own { p(x: X, y: Y) }
instance Size(A) { fn one(x) { 1 } fn size(x) { 1 } }
instance Size(B) { fn one(x) { 1 } fn size(x) { 2 } }
instance Size(P(X: Own, Y: Own)) where X: Size, Y: Size { fn one(p) { 1 } fn size(p) { Size.size(p.x) + Size.size(p.y) } }
fn both(ghost T: Own, ghost U: Own, ref x: T, ref y: U) -> i64 where T: Size, U: Size { Size.size(x) + Size.size(y) }
fn f(a: A, b: B, ref p: P(A, B)) -> i64 { both(a, b) + P.Size.size(p) }\n";
    write(&dir, &[("main.vow", text)]);
    let out = vow(&["expand", s(&dir.path("main.vow"))]);
    for line in [
        "both(A, B, a, b) + P.Size.size(A, B, p)",
        // What a function of an instance does not use it does not get.
        "`P.Size.one(ghost X: Own, ghost Y: Own, p: P(X, Y)) -> i64`",
        "`P.Size.size(ghost X: Own, X.Size.size: (ref x: X) -> i64, ghost Y: Own, Y.Size.size: (ref x: Y) -> i64, p: P(X, Y)) -> i64`",
    ] {
        assert!(out.stdout.contains(line), "expected {line:?}:\n{}{}", out.stdout, out.stderr);
    }
}

/// What a member uses it gets, however it uses it: in a default, for another type, in a call of itself, or only through `auto`.
#[test]
fn a_member_gets_what_it_uses() {
    let text = "interface Rank(T: Own) {
  fn le(ref a: T, ref b: T) -> Bool;
  fn lt(ref a: T, ref b: T) -> Bool { !le(b, a) }
  fn gt(ref a: T, ref b: T) -> Bool { lt(b, a) }
  law refl(a: T) -> le(a, a);
  law irrefl(a: T) -> !gt(a, a);
}
fn Rank.le.default(ghost T: Type, a: T) -> i64 where T: Rank { if Rank.le(a, a) { 10 } else { 0 } }
type P(A: Type, B: Type) { p(a: A, b: B) }
type L(A: Type) { nil, cons(a: A, r: L(A)) }
instance Rank(i64) { fn le(p, q) { p <= q } }
instance Rank(P(A: Type, B: Type)) where A: Rank, B: Rank {
  fn le(p, q) { Rank.lt(p.a, q.a) || Rank.le(p.a, q.a) && Rank.le(p.b, q.b) }
  law refl(p) { Rank.refl(p.a); Rank.refl(p.b); auto }
  law irrefl(p) { refl(p); auto }
}
instance Rank(L(A: Type)) where A: Rank {
  fn le(a, b) { match a { nil => true, cons(x, xs) => match b { nil => false, cons(y, ys) => Rank.le(P.p(x, 1), P.p(y, 1)) && le(xs, ys) } } }
  law refl(a) { match a { nil => auto, cons(x, xs) => { ghost let i = Rank.refl(P.p(x, 1)); ghost let h = refl(xs); auto } } }
  law irrefl(a) { refl(a); auto }
}
fn lists(u: Unit) -> Rank.gt(L.cons(2, L.nil()), L.cons(1, L.cons(3, L.nil()))) { auto }
proc main() {
  let l = P.p(P.p(1, 2), P.p(3, 4));
  let k = P.p(P.p(1, 2), P.p(3, 5));
  print_line($\"{Rank.le(l, k)} {Rank.gt(k, l)} {Rank.lt(k, l)} {P.Rank.lt(l, k)} {Rank.le.default(l)}\");
}\n";
    assert_eq!(runs(text), "true true false true 10\n");
}

/// Two parameters of the same name would be one: in the head of an instance, in a member of it, and in one of an interface.
#[test]
fn a_name_twice() {
    let pair = "type Pair(A: Type, B: Type) { pair(a: A, b: B) }\ninterface I(T: Type) { fn n(x: T) -> Bool; law all(a: T, b: T) -> Eq(T, a, b); }\n";
    let twice = |text: &str, code: &str, at: &str, name: &str| {
        refused(text, code, &[&format!("main.vow:{at}: error[{code}]"), &format!("`{name}` again")]);
    };
    twice(&format!("{pair}instance I(Pair(A: Type, A: Type)) {{ fn n(x) {{ true }} law all(x, y) {{ auto }} }}\nfn m() -> Bool {{ I.n(Pair.pair(2, true)) }}\n"), "E1123", "3:26", "A");
    // The law is false, and `x` is itself.
    twice(&format!("{pair}instance I(i64) {{ fn n(x) {{ true }} law all(x, x) {{ auto }} }}\n"), "E1126", "3:47", "x");
    twice("interface L(T: Type) { fn less(a: T, a: T) -> Bool; }\n", "E1120", "1:38", "a");
    twice("interface L(T: Type) { law same(a: T, h: a == a, h: a == a) -> a == a; }\n", "E1120", "1:50", "h");
    // What has no name can come again.
    let none = "interface N(T: Type) { fn n(x: T, y: T) -> Bool where 0 <= 1, 0 <= 2; }\ninstance N(i64) { fn n(_, _) { true } }\nproc main() -> i64 { if N.n(1, 2) { 0 } else { 1 } }\n";
    assert_eq!(runs(none), "");
}

/// An interface for `T: Type` is for values that may be copied, whether it is asked for or given.
#[test]
fn an_instance_for_a_type_that_is_owned() {
    let head = "type Handle : Own { h(n: i64) }\ntype Row(A: Own) : Own { r(a: A) }\ninterface I(T: Type) { fn test(x: T) -> i64; fn two(x: T) -> i64 { I.test(x) + I.test(x) } }\ninterface J(T: Type) { fn one(x: T) -> i64; }\n";
    let says = |of: &str| [format!("found `{of}`"), "`I` is an interface for types whose values may be copied".into(), "hint: ".into()];
    for (instance, of) in [
        ("I(Handle) { fn test(x) { match x { h(n) => n } } }", "Handle"),
        ("I(Row(A: Own)) { fn test(x) { 1 } }", "Row"),
        ("I(Str) { fn test(x) { 1 } }", "Str"),
        ("I(Array(T: Type, n: i64)) { fn test(x) { 1 } }", "Array"),
    ] {
        let says = says(of);
        refused(&format!("{head}instance {instance}\n"), "E1123", &says.each_ref().map(|s| &**s));
    }
    refused(
        &format!(
            "{head}instance J(Handle) {{ fn one(x) {{ match x {{ h(n) => n }} }} }}\nproc main() -> i64 {{ J.one(Handle, Handle.h(7)) }}\n"
        ),
        "E1123",
        &["5:12"],
    );
}

/// Only `by derive` ends the conditions of an instance. `by` is a name like any other, also behind a comma.
#[test]
fn a_variable_with_the_name_by() {
    let text = "fn f(by: i64) -> i64 where true, by in 0..10 { by }
fn g(by: i64) -> i64 where by in 0..10, by < 9, { by }
fn h(derive: i64, by: i64) -> i64 where true, by == derive { by }
fn k(by: Bool, n: i64) -> i64 where 0 <= n, by && true, by: 0 <= n { n }
proc main() -> i64 { f(3) + g(2) + h(1, 1) + k(true, 4) - 10 }
";
    assert_eq!(runs(text), "");
}

/// What stands behind a broken interface or instance is there.
#[test]
fn what_follows_a_broken_interface() {
    let after = "const NEXT: i64 = 7;
rec { proc a(n: i64) -> i64 { if n < 1 { 0 } else { b(n - 1) } } proc b(n: i64) -> i64 { a(n) } }
const LATER: i64 = NEXT;
rec { export proc c(n: i64) -> i64 { if n < 1 { 0 } else { c(n - 1) } } }
bench \"one\" { 1 }
proc main() -> i64 { a(LATER) + c(NEXT) }
";
    for broken in ["interface Broken(T: Own);", "interface Broken(T: Own", "interface Broken(T: Own) { fn f(x: T) -> }", "instance Broken;"]
    {
        for after in [after, &after[after.find("rec").expect("a group")..].replace("NEXT", "3")] {
            let out = check(&format!("import \"std/bench.vow\";\n{broken}\n{after}"));
            assert!(out.contains("main.vow:") && out.contains("E0100") && out.contains("1 error(s)"), "{broken}\n{out}");
        }
    }
}

/// What a call in a group takes is said once.
#[test]
fn expand_of_a_group() {
    let dir = TempDir::new("expand-group");
    let text = "interface Rank(T: Own) { fn le(ref a: T, ref b: T) -> Bool; }
instance Rank(i64) { fn le(a, b) { a <= b } }
rec {
  proc a(n: i64) -> i64 { if Rank.le(n, 0) { 0 } else { b(n - 1) } }
  proc b(n: i64) -> i64 { if Rank.le(n, 1) { 1 } else { a(n - 1) } }
}
proc main() -> i64 { a(3) }
";
    write(&dir, &[("main.vow", text)]);
    let out = vow(&["expand", s(&dir.path("main.vow"))]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    for at in ["4:30", "5:30"] {
        let line = format!("main.vow:{at} takes `i64.Rank.le`");
        assert_eq!(out.stdout.matches(&line).count(), 1, "{line}\n{}", out.stdout);
    }
}
