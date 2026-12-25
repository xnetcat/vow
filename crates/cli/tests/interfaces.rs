//! Interfaces (docs/LANGUAGE.md 5.12) as a program on disk has them: between files and packages, what is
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
    let plain = loop_("if m <= i * 7 { m } else { i * 7 }");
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

/// Each line after the types is refused, with this message.
fn each_refused(types: &str, lines: &[(&str, &str, &str)]) {
    for (line, code, says) in lines {
        refused(&format!("{types}{line}\n"), code, &[says]);
    }
}

/// An operator, a text, `for` and `a[i]` need what the type says about them (3.7, 5.12).
#[test]
fn operators_without_an_instance() {
    each_refused(
        "type N { n(x: i64) }
type M { m(x: i64) }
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
            ("fn f(ghost T: Type, a: T, b: T) -> Bool { a < b }", "E2002", "`where T: std.Ord`"),
            ("fn f(ghost T: Type, a: T, b: T) -> Bool { a == b }", "E1100", "`where T: std.Equal`"),
            ("fn f(ghost T: Type, a: T) -> Str { $\"{a}\" }", "E2073", "`where T: std.Show`"),
            ("fn f(a: M, b: M) -> Bool { a == b }", "E1100", "do not compare"),
            ("fn f(a: M) -> Bool { a < 3 }", "E2002", "expected: M"),
            ("fn f(a: M) -> Bool { 3 < a }", "E2002", "expected: i64"),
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
