//! Renaming in programs of several files: what depends on a name without writing it goes along or is
//! named in the refusal, and what is accepted changes nothing but names.

#[path = "../../lsp/tests/support/mod.rs"]
mod support;

use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};
use std::process::Command;

use support::{at_once, directory, fresh, Random};
use vow_cli::commands::lsp::Driver;
use vow_lsp::engine::Engine;
use vow_lsp::names::{Names, SiteKind};
use vow_lsp::rename::Refused;
use vow_lsp::session::Session;

type Texts = BTreeMap<String, String>;

fn write(dir: &Path, files: &Texts) {
    for (name, text) in files {
        let path = dir.join(name);
        std::fs::create_dir_all(path.parent().expect("a directory")).expect("a directory");
        std::fs::write(path, text).expect("a file");
    }
}

/// Names of files as the tests write them.
fn slashes(text: String) -> String {
    if cfg!(windows) {
        text.replace('\\', "/")
    } else {
        text
    }
}

/// The files of `dir` with byte `at` of `active` renamed to `new`, or why not.
fn rename(dir: &Path, files: &Texts, active: &str, at: usize, new: &str) -> Result<Texts, String> {
    let mut session = Session::new(Engine::new(Box::new(Driver), None, true));
    session.folders = vec![dir.to_path_buf()];
    let path = dir.join(active);
    session.engine.set_text(&path, &path.to_string_lossy(), files[active].as_str().into());
    let edits = session.rename(&path, at, new, &|| false).map_err(|e| match e {
        Refused::Because(why) => slashes(why),
        Refused::Stopped => panic!("nobody stopped it"),
    })?;
    let mut out = files.clone();
    for f in edits {
        let name = f.canon.strip_prefix(dir).expect("a file of the workspace").to_string_lossy().into_owned();
        let name = slashes(name);
        assert_eq!(*f.names.text, *files[&name]);
        out.insert(name, f.apply());
    }
    Ok(out)
}

/// The codes of what `vow check` says of each file.
fn codes(dir: &Path, files: &Texts) -> BTreeMap<String, Vec<String>> {
    let one = |name: &String| {
        let path = dir.join(name);
        (name.clone(), fresh(&path, &path.to_string_lossy(), &HashMap::new(), false).into_iter().map(|d| d.code).collect())
    };
    files.keys().filter(|f| f.ends_with(".vow")).map(one).collect()
}

/// `files`, in each of which `|` may be the cursor, and what becomes of them: the names that change, old and new, or
/// a part of the refusal.
struct Case {
    what: &'static str,
    files: &'static [(&'static str, &'static str)],
    new: &'static str,
    expected: Result<&'static [(&'static str, &'static str)], &'static str>,
}

const TAG: &str = "type Tag { red, green }\nfn Tag.|eq(a: Tag, b: Tag) -> Bool { true }\n";
const OWN: &str = "type T : Own { ok(s: Str), none }
proc T.|free(x: T) -> Unit { io.print_i64(1); match x { ok(s) => Str.drop(s), none => {} } }
type R { ok(n: i64), error(code: i64) }
proc r(n: i64) -> R { R.error(n) }
";
const LIST: &str = "type L { nil, cons(h: i64, t: L) }
fn put(l: L, x: i64) -> L { match l { nil => L.cons(x, L.nil), cons(h, t) => L.cons(h, put(t, x)) } }
fn total(l: L) -> i64 { match l { nil => 3, cons(h, t) => total(t) } }
fn total_put(l: L, x: i64) -> Eq(Bool, 0 <= total(put(l, x)), true) { match l { nil => auto, cons(h, t) => total_put(t, x) } }
";
const USES_LAW: &str = "import \"a.vow\";\nfn use(l: L, x: i64) -> Eq(Bool, 0 - 1 < total(put(l, x)), true) { auto }\n";
const SERVICE: &str = "proc real(x: i64) -> i64 { x }\nservice S { get(x: i64) -> i64 = real }\n";
const MINE: &str = "proc mine.get(k: i64, x: i64) -> i64 { k + x }\n";
const PROVIDES: &str = "import \"s.vow\";\nimport \"m.vow\";\nproc main() -> i64 { provide S = mine(3) { S.get(4) } }\n";
/// It writes a function, one for each constructor, and one that shows the name of the type.
const WRITES: &str = "import \"std/derive.vow\";
proc w.derive(ref d: derive.Data) -> derive.Made {
  let all = for c in d.ctors with s: Str = \"\" { std.append(s, $\"fn {d.name}.is_{c.name}(x: {d.name}) -> Bool {{ match x {{ {c.name} => true, _ => false }} }}\\n\") };
  derive.Made.made(\"\", std.append(all, $\"fn {d.name}.size(by: i64) -> i64 {{ by }}\\nfn {d.name}.name() -> Str {{ \\\"{d.name}\\\" }}\\n\"))
}
";
const MANIFEST: &str = "package geom\nversion 0.1.0\n";

const RANK: &str = "interface Rank(T: Own) {
  fn le(ref a: T, ref b: T) -> Bool;
  law le_refl(a: T) -> le(a, a);
  fn ge(ref a: T, ref b: T) -> Bool { le(b, a) }
}
interface Both(T: Own) where T: Rank {}
instance Rank(i64) { fn le(a, b) { a <= b } }
fn least(ghost T: Type, a: T, b: T) -> T where T: Rank { if Rank.le(a, b) { a } else { b } }
";
const SEAT: &str = "import \"rank.vow\";
type Seat { at(row: i64) }
type Pair(A: Own, B: Own) : Own { of(a: A, b: B) }
instance Rank(Seat) { fn le(a, b) { a.row <= b.row } law le_refl(a) { auto } }
instance Rank(Pair(A: Own, B: Own)) where A: Rank, B: Rank {
  fn le(x, y) { Rank.le(x.a, y.a) && Rank.le(x.b, y.b) }
  law le_refl(x) { Rank.le_refl(x.a); Rank.le_refl(x.b); auto }
}
fn f(a: Seat, b: Seat) -> Bool { Seat.Rank.le(least(a, b), b) && Rank.ge(a, b) && i64.Rank.le(1, 2) }
";

/// An interface, its members and the types with an instance: a program declares `Seat.Rank.le` without writing it.
#[test]
fn interfaces_and_instances() {
    let dir = directory("rename-interfaces");
    let files: Texts = [("rank.vow", RANK), ("seat.vow", SEAT)].map(|(n, t)| (n.to_string(), t.to_string())).into();
    write(&dir, &files);
    assert!(codes(&dir, &files).values().all(Vec::is_empty), "{:?}", codes(&dir, &files));
    // Where the name is, and what each file has to be then.
    let at = |file: &str, before: &str| files[file].find(before).expect("the place") + before.len();
    let words = |text: &str, old: &str, new: &str| {
        let tokens = |s: &str| s.split_inclusive(|c: char| !c.is_alphanumeric() && c != '_').map(str::to_string).collect::<Vec<_>>();
        tokens(text)
            .into_iter()
            .map(|t| if t.trim_end_matches(|c: char| !c.is_alphanumeric() && c != '_') == old { t.replacen(old, new, 1) } else { t })
            .collect::<String>()
    };
    for (file, before, old, new) in [
        ("rank.vow", "interface ", "Rank", "Order"),
        ("seat.vow", "instance ", "Rank", "Order"),
        ("seat.vow", "Bool { Seat.", "Rank", "Order"),
        ("rank.vow", "  fn ", "le", "up"),
        ("seat.vow", "Bool { Seat.Rank.", "le", "up"),
        ("seat.vow", "&& i64.Rank.", "le", "up"),
        ("rank.vow", "  law ", "le_refl", "le_same"),
        ("rank.vow", "a);\n  fn ", "ge", "down"),
        ("seat.vow", "type ", "Seat", "Chair"),
        ("seat.vow", "instance Rank(", "Seat", "Chair"),
        ("seat.vow", "Bool { ", "Seat", "Chair"),
        ("seat.vow", "i64) }\ntype ", "Pair", "Two"),
    ] {
        let what = format!("`{old}` as `{new}` in {file} behind {before:?}");
        let out = rename(&dir, &files, file, at(file, before), new).unwrap_or_else(|why| panic!("{what}: {why}"));
        let expected: Texts = files.iter().map(|(n, t)| (n.clone(), words(t, old, new))).collect();
        assert_eq!(out, expected, "{what}");
        write(&dir, &out);
        assert!(codes(&dir, &out).values().all(Vec::is_empty), "{what}: {:?}", codes(&dir, &out));
        write(&dir, &files);
    }
    // Each part of `Seat.Rank.le` leads to where it is declared.
    let mut session = Session::new(Engine::new(Box::new(Driver), None, true));
    let path = dir.join("seat.vow");
    session.engine.set_text(&path, &path.to_string_lossy(), files["seat.vow"].as_str().into());
    for (before, file, declared) in
        [("Bool { ", "seat.vow", "type "), ("Bool { Seat.", "rank.vow", "interface "), ("Bool { Seat.Rank.", "rank.vow", "  fn ")]
    {
        let found = session.definition(&path, at("seat.vow", before), &|| false).unwrap_or_else(|_| panic!("nobody stopped it"));
        let found: Vec<_> = found.iter().map(|p| (p.canon.clone(), p.range.start)).collect();
        assert_eq!(found, [(dir.join(file), at(file, declared))], "behind {before:?}");
    }
    // A name that is taken: the function of an instance would be another one of the program.
    let why = rename(&dir, &files, "rank.vow", at("rank.vow", "  fn "), "ge").expect_err("two members with one name");
    assert!(why.contains("ge"), "{why}");
}

/// In an instance the last part of a name is enough for a member of an interface of another file: for one that the interface
/// has a body for, and for one that the instance writes further down. Another function of that name is not meant.
#[test]
fn short_names_of_an_imported_interface() {
    let dir = directory("rename-short");
    let head = "interface Rank(T: Own) {
  fn one(ref x: T) -> i64;
  fn two(ref x: T) -> i64 { one(x) }
  fn three(ref x: T) -> i64;
}
";
    let seat = "import \"rank.vow\";
type Seat { at(row: i64) }
fn Rank.four(x: i64) -> i64 { x }
fn four(x: i64) -> i64 { x }
instance Rank(Seat) { fn three(x) { one(x) + two(x) + four(1) } fn one(x) { x.row } }
fn two(x: i64) -> i64 { x }
";
    let files: Texts = [("rank.vow", head), ("seat.vow", seat)].map(|(n, t)| (n.to_string(), t.to_string())).into();
    write(&dir, &files);
    assert!(codes(&dir, &files).values().all(Vec::is_empty), "{:?}", codes(&dir, &files));
    let at = |file: &str, before: &str| files[file].find(before).expect("the place") + before.len();
    let mut session = Session::new(Engine::new(Box::new(Driver), None, true));
    let path = dir.join("seat.vow");
    session.engine.set_text(&path, &path.to_string_lossy(), files["seat.vow"].as_str().into());
    for (before, file, declared) in [
        ("fn three(x) { ", "rank.vow", "  fn "),
        ("fn three(x) { one(x) + ", "rank.vow", ";\n  fn "),
        ("two(x) + ", "seat.vow", "fn Rank.four(x: i64) -> i64 { x }\nfn "),
    ] {
        let found = session.definition(&path, at("seat.vow", before), &|| false).unwrap_or_else(|_| panic!("nobody stopped it"));
        let found: Vec<_> = found.iter().map(|p| (p.canon.clone(), p.range.start)).collect();
        assert_eq!(found, [(dir.join(file), at(file, declared))], "behind {before:?}");
    }
    for (file, before, new, seat) in [
        ("rank.vow", ";\n  fn ", "second", seat.replace(" two(x) ", " second(x) ")),
        ("rank.vow", "  fn ", "first", seat.replace(" one(x) ", " first(x) ")),
        ("seat.vow", "row }}\nfn ".replace("}}", "} }").as_str(), "other", seat.replace("fn two(", "fn other(")),
    ] {
        let out = rename(&dir, &files, file, at(file, before), new).unwrap_or_else(|why| panic!("{new}: {why}"));
        assert_eq!(out["seat.vow"], seat, "{new}");
        write(&dir, &out);
        assert!(codes(&dir, &out).values().all(Vec::is_empty), "{new}: {:?}", codes(&dir, &out));
        write(&dir, &files);
    }
}

/// The names that no file writes where they are needed (`?`, `auto`, `derive`, `provide`), and those
/// that somebody outside knows.
#[test]
fn what_is_found_by_its_name() {
    let cases = [
        Case {
            what: "a function that `?` calls is not called any more",
            files: &[("a.vow", OWN), ("b.vow", "import \"a.vow\";\nproc g(x: T) -> R { let k = r(9)?; T.free(x); R.ok(k) }\n")],
            new: "T.kill",
            expected: Err("`?` finds `T.free` by its name: with the change `g` does something else"),
        },
        Case {
            what: "or is missing",
            files: &[("a.vow", "type T : Own { t(s: Str) }\nfn T.|free(x: T) -> Unit { match x { t(s) => Str.drop(s) } }\ntype R { ok(n: i64), error(code: i64) }\nproc g(x: T, r: R) -> R { let k = r?; T.free(x); R.ok(k) }\n")],
            new: "T.kill",
            expected: Err("there is no `T.free`"),
        },
        Case {
            what: "or a new one is called",
            files: &[("a.vow", "type T : Own { ok(s: Str), none }\nproc T.|kill(x: T) -> Unit { io.print_i64(1); match x { ok(s) => Str.drop(s), none => {} } }\ntype R { ok(n: i64), error(code: i64) }\nproc g(x: T, r: R) -> R { let k = r?; T.kill(x); R.ok(k) }\n")],
            new: "T.free",
            expected: Err("`?` finds `T.free` by its name: with the change `g` does something else"),
        },
        Case {
            what: "nobody needs it",
            files: &[("a.vow", OWN), ("b.vow", "import \"a.vow\";\nproc g(x: T) -> Unit { T.free(x) }\n")],
            new: "T.kill",
            expected: Ok(&[("T.free", "T.kill")]),
        },
        Case {
            what: "a parameter takes along its name in the calls of every file",
            files: &[
                ("a.vow", "fn f(from: i64, |take: i64) -> i64 { from - take }\nfn g() -> i64 { f(3, take = 1) }\n"),
                ("b.vow", "import \"a.vow\";\nfn h(take: i64) -> i64 { f(from = take, take = f(take, take = take)) }\n"),
            ],
            new: "less",
            expected: Ok(&[
                (", take: i64", ", less: i64"),
                ("from - take", "from - less"),
                (" take = 1", " less = 1"),
                (", take = f(", ", less = f("),
                (", take = take", ", less = take"),
            ]),
        },
        Case {
            what: "also from one of these calls",
            files: &[
                ("a.vow", "import \"b.vow\";\nfn h() -> i64 { f(from = 1, |take = 2) }\n"),
                ("b.vow", "fn f(from: i64, take: i64) -> i64 { from - take }\n"),
            ],
            new: "less",
            expected: Ok(&[("take", "less")]),
        },
        Case {
            what: "a parameter of C that comes back, before arguments and as a field",
            files: &[
                ("vow.pkg", "package m\nversion 0.1.0\nffi\nlink c macos \"/usr/lib/libSystem.B.dylib\" linux \"libc.so.6\"\n"),
                ("a.vow", "extern \"C\" proc m.abs(|n: c.inout(i64), k: c.int) -> c.int where n < k = \"c\" \"abs\";\nproc f() -> i64 { let r = m.abs(n = 3, k = 4); r.n + r.result }\n"),
                ("b.vow", "import \"a.vow\";\nproc g(n: i64) -> i64 where n < 9 { m.abs(n = n, k = 9).n }\n"),
            ],
            new: "size",
            expected: Ok(&[("n: c.inout", "size: c.inout"), ("n < k", "size < k"), ("(n = 3", "(size = 3"), ("r.n", "r.size"), ("k = 9).n", "k = 9).size"), ("(n = n", "(size = n")]),
        },
        Case {
            what: "one that does not come back",
            files: &[
                ("vow.pkg", "package m\nversion 0.1.0\nffi\nlink c macos \"/usr/lib/libSystem.B.dylib\" linux \"libc.so.6\"\n"),
                ("a.vow", "extern \"C\" proc m.abs(n: c.inout(i64), |k: c.int) -> c.int where n < k = \"c\" \"abs\";\nproc f() -> i64 { m.abs(n = 3, k = 4).n }\n"),
            ],
            new: "size",
            expected: Ok(&[("k: c.int", "size: c.int"), ("n < k", "n < size"), ("k = 4", "size = 4")]),
        },
        Case {
            what: "a constant, also before the names of fields",
            files: &[
                ("a.vow", "type P : Own { p(name: Str, n: i64) }\nconst |home.EARTH: P = P.p(\"e\", 1);\nconst N: i64 = 2;\n"),
                ("b.vow", "import \"a.vow\";\nfn f() -> i64 { home.EARTH.n + Str.len(home.EARTH.name) + N }\n"),
            ],
            new: "home.EARTHS",
            expected: Ok(&[("home.EARTH", "home.EARTHS")]),
        },
        Case {
            what: "a field that is read from a constant",
            files: &[("a.vow", "type P : Own { p(name: Str, |n: i64) }\nconst E: P = P.p(\"e\", 1);\nfn f() -> i64 { E.n }\n")],
            new: "size",
            expected: Ok(&[("n: i64", "size: i64"), ("E.n", "E.size")]),
        },
        Case {
            what: "the function that `==` calls",
            files: &[("a.vow", "type T { t(n: i64) }\nfn T.|eq(a: T, b: T) -> Bool { a.n == b.n }\nfn g(a: T) -> Bool { a == T.t(1) }\n")],
            new: "T.same",
            expected: Err("`==` finds `T.eq` by its name"),
        },
        Case {
            what: "a function takes along the words of its message",
            files: &[("a.vow", "fn |even(n: i64) -> Bool { n == 2 }\nfn even.says(n: i64) -> Str { \"even\" }\nfn g(n: i64) -> i64 where even(n) { n }\n")],
            new: "is_two",
            expected: Ok(&[("fn even(", "fn is_two("), ("even.says", "is_two.says"), ("where even(", "where is_two(")]),
        },
        Case {
            what: "which are nothing under another name",
            files: &[("a.vow", "fn even(n: i64) -> Bool { n == 2 }\nfn even.|says(n: i64) -> Str { \"even\" }\nfn g(n: i64) -> i64 where even(n) { n }\n")],
            new: "even.words",
            expected: Err("finds `even.says` by its name"),
        },
        Case {
            what: "a comment behind the dot of a name",
            files: &[("a.vow", "fn a.|b() -> i64 { 1 }\nfn g() -> i64 { a. // K1\n  b() }\n")],
            new: "a.c",
            expected: Err("a comment stands inside of the name in line 2"),
        },
        Case {
            what: "and one beside it",
            files: &[("a.vow", "fn a.|b() -> i64 { 1 }\r\nfn g() -> i64 { a.b // \u{1f600}\r\n  () } // \u{e9}\r\n")],
            new: "a.c",
            expected: Ok(&[("fn a.b", "fn a.c"), ("{ a.b", "{ a.c")]),
        },
        Case {
            what: "a keyword is no name",
            files: &[("a.vow", "fn |b() -> i64 { 1 }\n")],
            new: "match",
            expected: Err("`match` is no name"),
        },
        Case {
            what: "a name of the library, imported or not",
            files: &[("a.vow", "fn |b() -> i64 { 1 }\n")],
            new: "vec.len",
            expected: Err("`vec.len` is a name of the library"),
        },
        Case {
            what: "a variable of that name hides it in another file",
            files: &[("a.vow", "fn |b() -> i64 { 1 }\n"), ("b.vow", "import \"a.vow\";\nfn g(c: i64) -> i64 { b() + c }\n")],
            new: "c",
            expected: Err("`c`"),
        },
        Case {
            what: "a constructor that a `derive` writes about",
            files: &[
                ("a.vow", "type T { |red, blue(n: i64) } derive (show, eq, json)\nfn f(t: T) -> i64 { match t { red => 1, blue(n) => n } }\n"),
                ("b.vow", "import \"a.vow\";\nfn g() -> Bool { T.red == T.blue(2) }\n"),
            ],
            new: "green",
            expected: Ok(&[("red, blue(n: i64)", "green, blue(n: i64)"), ("red =>", "green =>"), ("T.red", "T.green")]),
        },
        Case {
            what: "a type takes along what is written for it by hand",
            files: &[("a.vow", "type |T : Own { ok(s: Str), none }\nproc T.free(x: T) -> Unit { io.print_i64(1); match x { ok(s) => Str.drop(s), none => {} } }\nfn T.other(n: i64) -> i64 { n }\ntype R { ok(n: i64), error(code: i64) }\nproc g(x: T, r: R) -> R { let k = r?; T.free(x); R.ok(k) }\n")],
            new: "V",
            expected: Ok(&[("type T ", "type V "), ("T.free", "V.free"), ("x: T", "x: V")]),
        },
        Case {
            what: "but not a type whose name starts with its name, nor what is derived for that",
            files: &[("a.vow", "type |T { a, b } derive (eq)\ntype T.eq_kind { ok(n: i64), late } derive (eq)\nfn f(x: T.eq_kind, t: T) -> Bool { if T.eq(t, T.a) { T.eq_kind.eq(x, T.eq_kind.late) } else { false } }\n")],
            new: "V",
            expected: Ok(&[("type T ", "type V "), ("t: T)", "t: V)"), ("T.eq(t, T.a)", "V.eq(t, V.a)")]),
        },
        Case {
            what: "a constructor that `?` passes on",
            files: &[
                ("a.vow", "type E { ok(n: i64), |error(code: i64) }\n"),
                ("b.vow", "import \"a.vow\";\ntype R { ok(n: i64), error(code: i64) }\nproc g(e: E) -> R { let k = e?; R.ok(k) }\n"),
            ],
            new: "failed",
            expected: Err("`?` goes by the names of constructors"),
        },
        Case {
            what: "a constructor that is a success for `?`",
            files: &[("a.vow", "type E { ok(n: i64), error(code: i64) }\ntype R { |ok(n: i64), error(code: i64) }\nproc g(e: E) -> R { let k = e?; R.ok(k) }\nproc h(r: R) -> E { let k = r?; E.ok(k) }\n")],
            new: "done",
            expected: Err("`?` goes by the names of constructors"),
        },
        Case {
            what: "the result of a `?` may call its success as it wants",
            files: &[("a.vow", "type E { ok(n: i64), error(code: i64) }\ntype R { |ok(n: i64), error(code: i64) }\nproc g(e: E) -> R { let k = e?; R.ok(k) }\n")],
            new: "done",
            expected: Ok(&[("R { ok", "R { done"), ("R.ok", "R.done")]),
        },
        Case {
            what: "a function for a `derive` in another file",
            files: &[("a.vow", TAG), ("b.vow", "import \"a.vow\";\ntype N { n(t: Tag) } derive (eq)\n")],
            new: "Tag.same",
            expected: Err("`derive (eq)` finds `Tag.eq` by its name: with the name `Tag.same` there is an error in `"),
        },
        Case { what: "without the `derive`", files: &[("a.vow", TAG)], new: "Tag.same", expected: Ok(&[("Tag.eq", "Tag.same")]) },
        Case {
            what: "a text with values",
            files: &[("a.vow", "type W { w(n: i64) }\nfn W.|show(x: W) -> Str { let n = x.n; $\"[{n}]\" }\nfn it(x: W) -> Str { $\"<{x}>\" }\n")],
            new: "W.text",
            expected: Err("a text with values finds `W.show` by its name"),
        },
        Case {
            what: "a generator for a test",
            files: &[(
                "a.vow",
                "import \"std/gen.vow\";\ntype W { w(n: i64) } derive (free, show)\nproc W.|gen(t: gen.Tape) -> gen.Of(W) { gen.Of.made(W.w(1), t) }\nproc test.w(x: W) -> Bool { true }\n",
            )],
            new: "W.made",
            expected: Err("`vow test` finds `W.gen` by its name"),
        },
        Case {
            what: "a function with a law about what another one makes",
            files: &[("a.vow", LIST), ("b.vow", "import \"a.vow\";\nfn use(l: L, x: i64) -> Eq(Bool, 0 - 1 < |total(put(l, x)), true) { auto }\n")],
            new: "sum",
            expected: Ok(&[("total", "sum")]),
        },
        Case {
            what: "the other one",
            files: &[("a.vow", LIST), ("b.vow", "import \"a.vow\";\nfn use(l: L, x: i64) -> Eq(Bool, 0 - 1 < total(|put(l, x)), true) { auto }\n")],
            new: "bag.add",
            expected: Ok(&[("total_put", "total_add"), (" put(", " bag.add("), ("(put(", "(bag.add(")]),
        },
        Case {
            what: "the law alone",
            files: &[("a.vow", LIST), ("b.vow", USES_LAW), ("c.vow", "import \"a.vow\";\nfn c(l: L) -> Eq(Bool, 0 <= total(put(l, 1)), true) { |total_put(l, 1) }\n")],
            new: "total_is_positive",
            expected: Err("`auto` finds `total_put` as a law of `total` by its name: with the change `use` does something else"),
        },
        Case {
            what: "the law alone, which is needed",
            files: &[
                ("a.vow", "axiom size: (x: i64) -> i64;\naxiom size_is: (x: i64) -> 0 <= size(x);\n"),
                ("b.vow", "import \"a.vow\";\nfn use(x: i64) -> 0 - 1 < size(x) { auto }\n"),
                ("c.vow", "import \"a.vow\";\nfn c(x: i64) -> 0 <= size(x) { |size_is(x) }\n"),
            ],
            new: "bound",
            expected: Err("the change would add or take away such a law"),
        },
        Case {
            what: "the law alone, which nobody needs",
            files: &[("a.vow", LIST), ("b.vow", "import \"a.vow\";\nfn b(l: L) -> Eq(Bool, 0 <= total(put(l, 1)), true) { |total_put(l, 1) }\n")],
            new: "total.positive",
            expected: Ok(&[("total_put", "total.positive")]),
        },
        Case {
            what: "what a `provide` gives, by the module",
            files: &[("s.vow", SERVICE), ("m.vow", "proc mine.|get(k: i64, x: i64) -> i64 { k + x }\n"), ("main.vow", PROVIDES)],
            new: "mine.fetch",
            expected: Ok(&[("get", "fetch")]),
        },
        Case {
            what: "what a `provide` gives, by the service",
            files: &[("s.vow", "proc real(x: i64) -> i64 { x }\nservice S { |get(x: i64) -> i64 = real }\n"), ("m.vow", MINE), ("main.vow", PROVIDES)],
            new: "fetch",
            expected: Ok(&[("get", "fetch")]),
        },
        Case {
            what: "what a `provide` gives, to another module",
            files: &[("s.vow", SERVICE), ("m.vow", "proc mine.|get(k: i64, x: i64) -> i64 { k + x }\n"), ("main.vow", PROVIDES)],
            new: "yours.get",
            expected: Err("`provide S = mine` finds `mine.get` by its name, so it can only become another `mine.*`"),
        },
        Case {
            what: "what a `provide` gives, when the name is taken there",
            files: &[("s.vow", SERVICE), ("m.vow", "proc mine.|get(k: i64, x: i64) -> i64 { k + x }\nproc S.fetch() -> i64 { 1 }\n"), ("main.vow", PROVIDES)],
            new: "mine.fetch",
            expected: Err("`S.fetch` is declared already"),
        },
        Case { what: "the start of a program", files: &[("a.vow", "proc |main() -> i64 { 0 }\n")], new: "start", expected: Err("a program starts at `main`") },
        Case { what: "another start", files: &[("a.vow", "proc |start() -> i64 { 0 }\n")], new: "main", expected: Err("a program starts at `main`") },
        Case { what: "a test", files: &[("a.vow", "proc test.|one() -> Bool { true }\n")], new: "one", expected: Err("`test.one` would be a test no longer") },
        Case { what: "another test", files: &[("a.vow", "proc |one() -> Bool { true }\n")], new: "test.one", expected: Err("`test.one` would be a test") },
        Case { what: "a test that stays one", files: &[("a.vow", "proc test.|one() -> Bool { true }\n")], new: "test.two", expected: Ok(&[("test.one", "test.two")]) },
        Case { what: "what other languages call", files: &[("a.vow", "export proc |twice(n: i64) -> i64 { n + n }\n")], new: "double", expected: Err("`twice` is exported") },
        Case {
            what: "the names of a package",
            files: &[("vow.pkg", MANIFEST), ("geom.vow", "fn geom.|area(x: i64) -> i64 { x }\n"), ("main.vow", "import \"geom.vow\";\nproc main() -> i64 { geom.area(1) }\n")],
            new: "shape.area",
            expected: Err("`geom.area` belongs to package `geom`"),
        },
        Case {
            what: "the names of a package that no file imports yet",
            files: &[("vow.pkg", MANIFEST), ("geom.vow", "fn geom.|area(x: i64) -> i64 { x }\n")],
            new: "shape.area",
            expected: Err("`geom.area` belongs to package `geom`"),
        },
        Case {
            what: "an import that is not finished",
            files: &[("a.vow", "fn |foo(x: i64) -> i64 { x }\n"), ("b.vow", "import \"a.vow\"\nproc main() -> i64 { foo(1) }\n")],
            new: "bar",
            expected: Err("b.vow` may use this name, and its program does not load"),
        },
        Case {
            what: "an import of a file that is not there, in a file between",
            files: &[("a.vow", "fn |foo(x: i64) -> i64 { x }\n"), ("b.vow", "import \"a.vow\";\nimport \"gone.vow\";\n"), ("c.vow", "import \"b.vow\";\nimport \"a.vow\";\nproc main() -> i64 { foo(1) }\n")],
            new: "bar",
            expected: Err("c.vow` may use this name, and its program does not load"),
        },
        Case {
            what: "a broken import in a file that has the word only in a comment",
            files: &[("a.vow", "fn |foo(x: i64) -> i64 { x }\n"), ("b.vow", "import \"a.vow\"\n// foo\nproc main() -> i64 { 1 }\n")],
            new: "bar",
            expected: Ok(&[("fn foo", "fn bar")]),
        },
        Case {
            what: "a package without its lock",
            files: &[
                ("geom/vow.pkg", MANIFEST),
                ("geom/geom.vow", "fn geom.|area(x: i64) -> i64 { x }\n"),
                ("app/vow.pkg", "package app\nversion 0.1.0\ndep geom path \"../geom\"\n"),
                ("app/main.vow", "import \"pkg:geom/geom.vow\";\nproc main() -> i64 { geom.area(1) }\n"),
            ],
            new: "geom.size",
            expected: Err("app/main.vow` may use this name, and its program does not load"),
        },
        Case {
            what: "a package with its lock",
            files: &[
                ("geom/vow.pkg", MANIFEST),
                ("geom/geom.vow", "fn geom.|area(x: i64) -> i64 { x }\n"),
                ("app/vow.pkg", "package app\nversion 0.1.0\ndep geom path \"../geom\"\n"),
                ("app/vow.lock", "// Written by `vow fetch`. Do not edit.\nlock 1\npath geom \"../geom\" version 0.1.0 deps\n"),
                ("app/main.vow", "import \"pkg:geom/geom.vow\";\nproc main() -> i64 { geom.area(1) }\n"),
            ],
            new: "geom.size",
            expected: Ok(&[("geom.area", "geom.size")]),
        },
        Case {
            what: "a file that only a third one brings together with the declaration",
            files: &[("a.vow", "fn |foo(x: i64) -> i64 { x }\n"), ("b.vow", "fn bar(x: i64) -> i64 { x }\n"), ("c.vow", "import \"a.vow\";\nimport \"b.vow\";\n")],
            new: "bar",
            expected: Err("`bar` is declared already"),
        },
        Case {
            what: "to a name of the library, which no file imports",
            files: &[("a.vow", "fn |size(n: i64) -> i64 { n }\nproc main() -> i64 { size(0) }\n")],
            new: "heap.len",
            expected: Err("`heap.len` is a name of the library, declared in std/heap.vow"),
        },
        Case {
            what: "to one that begins like it",
            files: &[("a.vow", "fn |size(n: i64) -> i64 { n }\nproc main() -> i64 { size(0) }\n")],
            new: "heap.weight",
            expected: Ok(&[("size", "heap.weight")]),
        },
        Case {
            what: "a field that a constant is called like",
            files: &[("a.vow", "const server.port: i64 = 80;\n"), ("b.vow", "import \"a.vow\";\ntype S { s(|port: i64) }\nfn f(server: S) -> i64 { server.port }\nfn g() -> i64 { server.port }\n")],
            new: "door",
            expected: Ok(&[("s(port", "s(door"), ("S) -> i64 { server.port", "S) -> i64 { server.door")]),
        },
        Case {
            what: "a constant that a field is called like",
            files: &[("a.vow", "const |server.port: i64 = 80;\n"), ("b.vow", "import \"a.vow\";\ntype S { s(port: i64) }\nfn f(server: S) -> i64 { server.port }\nfn g() -> i64 { server.port }\n")],
            new: "server.door",
            expected: Ok(&[("const server.port", "const server.door"), ("g() -> i64 { server.port", "g() -> i64 { server.door")]),
        },
        Case {
            what: "a variable that would hide a constant",
            files: &[("a.vow", "const server.port: i64 = 80;\nfn f(|x: i64) -> i64 { x + server.port }\n")],
            new: "server",
            expected: Err("`server` means something else in `f`"),
        },
        Case {
            what: "a type takes along what a `derive` of the program makes for it",
            files: &[("w.vow", WRITES), ("a.vow", "import \"w.vow\";\ntype |Shop { open, shut } derive (eq, w)\n"), ("b.vow", "import \"a.vow\";\nfn f(n: i64) -> i64 { Shop.size(by = n) }\nfn g(x: Shop) -> Bool { Shop.is_open(x) }\n")],
            new: "Store",
            expected: Ok(&[("Shop", "Store")]),
        },
        Case {
            what: "from where that is used",
            files: &[("w.vow", WRITES), ("a.vow", "import \"w.vow\";\ntype Shop { open, shut } derive (eq, w)\n"), ("b.vow", "import \"a.vow\";\nfn f(n: i64) -> i64 { |Shop.size(by = n) }\nfn g(x: Shop) -> Bool { Shop.is_open(x) }\n")],
            new: "Store",
            expected: Ok(&[("Shop", "Store")]),
        },
        Case {
            what: "a function that a `derive` of the program makes",
            files: &[("w.vow", WRITES), ("a.vow", "import \"w.vow\";\ntype Shop { open, shut } derive (eq, w)\n"), ("b.vow", "import \"a.vow\";\nfn f(n: i64) -> i64 { Shop.|size(by = n) }\nfn g(x: Shop) -> Bool { Shop.is_open(x) }\n")],
            new: "length",
            expected: Err("`derive (w)` of `Shop` writes `size`: its name comes from there"),
        },
        Case {
            what: "its parameter",
            files: &[("w.vow", WRITES), ("a.vow", "import \"w.vow\";\ntype Shop { open, shut } derive (eq, w)\n"), ("b.vow", "import \"a.vow\";\nfn f(n: i64) -> i64 { Shop.size(|by = n) }\nfn g(x: Shop) -> Bool { Shop.is_open(x) }\n")],
            new: "times",
            expected: Err("`derive (w)` of `Shop` writes `by`: its name comes from there"),
        },
        Case {
            what: "a constructor that names such a function",
            files: &[("w.vow", WRITES), ("a.vow", "import \"w.vow\";\ntype Shop { |open, shut } derive (eq, w)\n"), ("b.vow", "import \"a.vow\";\nfn f(n: i64) -> i64 { Shop.size(by = n) }\nfn g(x: Shop) -> Bool { Shop.is_open(x) }\n")],
            new: "busy",
            expected: Err("with the name `busy` `derive (w)` of `Shop` would write `Shop.is_busy` instead of `Shop.is_open`"),
        },
        Case {
            what: "a constructor whose function nobody uses",
            files: &[("w.vow", WRITES), ("a.vow", "import \"w.vow\";\ntype Shop { open, |shut } derive (eq, w)\n"), ("b.vow", "import \"a.vow\";\nfn f(n: i64) -> i64 { Shop.size(by = n) }\nfn g(x: Shop) -> Bool { Shop.is_open(x) }\n")],
            new: "closed",
            expected: Err("with the name `closed` `derive (w)` of `Shop` would write `Shop.is_closed` instead of `Shop.is_shut`"),
        },
        Case {
            what: "a constant that a pattern would name",
            files: &[("a.vow", "const |LIM: i64 = 80;\ntype P { p(x: i64) }\nfn f(q: P) -> i64 { let p(a) = q; a }\n")],
            new: "a",
            expected: Err("a pattern does not compare with a constant"),
        },
        Case {
            what: "a lemma that `auto` is told to use or to leave out",
            files: &[
                ("a.vow", "type L { nil, cons(n: i64, r: L) }\nfn len(l: L) -> i64 { match l { nil => 0, cons(n, r) => 1 +% len(r) } }\nfn app(a: L, b: L) -> L { match a { nil => b, cons(n, r) => L.cons(n, app(r, b)) } }\nfn |joined(a: L, b: L) -> Eq(i64, len(app(a, b)), len(a) +% len(b)) { auto }\n"),
                ("b.vow", "import \"a.vow\";\nfn two(a: L, b: L) -> Eq(i64, len(app(app(a, b), b)), len(a) +% len(b) +% len(b)) { auto(joined) }\nfn one(a: L) -> Eq(i64, len(L.cons(1, a)), 1 +% len(a)) { auto(!joined) }\n"),
            ],
            new: "both",
            expected: Ok(&[("joined", "both")]),
        },
        Case {
            what: "from the place in `auto`",
            files: &[
                ("a.vow", "type L { nil, cons(n: i64, r: L) }\nfn len(l: L) -> i64 { match l { nil => 0, cons(n, r) => 1 +% len(r) } }\nfn app(a: L, b: L) -> L { match a { nil => b, cons(n, r) => L.cons(n, app(r, b)) } }\nfn joined(a: L, b: L) -> Eq(i64, len(app(a, b)), len(a) +% len(b)) { auto }\n"),
                ("b.vow", "import \"a.vow\";\nfn two(a: L, b: L) -> Eq(i64, len(app(app(a, b), b)), len(a) +% len(b) +% len(b)) { auto(|joined) }\n"),
            ],
            new: "both",
            expected: Ok(&[("joined", "both")]),
        },
    ];
    at_once(&cases, |i, case| {
        let dir = directory(&format!("found-{i}"));
        let mut place = None;
        let mut files = Texts::new();
        for (name, text) in case.files {
            if let Some(at) = text.find('|') {
                place = Some((*name, at));
            }
            files.insert(name.to_string(), text.replacen('|', "", 1));
        }
        let (active, at) = place.expect("a cursor");
        write(&dir, &files);
        let before = codes(&dir, &files);
        let found = rename(&dir, &files, active, at, case.new);
        match (&found, &case.expected) {
            (Ok(found), Ok(names)) => {
                let expected: Texts = files
                    .iter()
                    .map(|(f, t)| {
                        (
                            f.clone(),
                            if f.ends_with(".vow") { names.iter().fold(t.clone(), |t, (old, new)| t.replace(old, new)) } else { t.clone() },
                        )
                    })
                    .collect();
                assert_eq!(found, &expected, "{}", case.what);
                write(&dir, found);
                assert_eq!(codes(&dir, found), before, "{}", case.what);
            }
            (Err(why), Err(part)) => assert!(why.contains(part), "{}: {why}", case.what),
            _ => panic!("{}: {found:?}", case.what),
        }
    });
}

/// Pieces of programs in which something is found by its name. `$x` are names that are chosen at
/// random, `$x!` is the last part of one. Each has declarations, others that use them, and statements.
const PIECES: [[&str; 3]; 9] = [
    [
        "type $T : Own { ok(s: Str), none }
proc $T.free(x: $T) -> Unit { io.print_i64(41); match x { ok(s) => Str.drop(s), none => {} } }
type $R { ok(n: i64), error(code: i64) }
proc $r(n: i64) -> $R { if 0 < n { $R.ok(n) } else { $R.error(9) } }
",
        "proc $p(v: $T, n: i64) -> $R { let k = $r(n)?; $T.free(v); $R.ok(k) }
",
        "  match $p($T.ok(\"a\"), 0) { ok(n) => io.print_i64(n), error(c) => io.print_i64(c) };
  match $p($T.none, 3) { ok(n) => io.print_i64(n), error(c) => io.print_i64(c) };
",
    ],
    [
        "type $E { some(n: i64), gone, error(code: i64) }
fn $e(n: i64) -> $E { if n < 1 { $E.gone } else { if n < 2 { $E.error(n) } else { $E.some(n) } } }
",
        "type $Q { ok(n: i64), error(code: i64), gone, late }
proc $q(n: i64) -> $Q { let k = $e(n)?; if k < 3 { $Q.late } else { $Q.ok(k) } }
",
        "  match $q(0) { ok(n) => io.print_i64(n), gone => io.print_i64(50), error(c) => io.print_i64(c), late => io.print_i64(51) };
  match $q(1) { ok(n) => io.print_i64(n), gone => io.print_i64(50), error(c) => io.print_i64(c), late => io.print_i64(51) };
  match $q(7) { ok(n) => io.print_i64(n), gone => io.print_i64(50), error(c) => io.print_i64(c), late => io.print_i64(51) };
",
    ],
    [
        "type $G { red, green }
fn $G.eq(a: $G, b: $G) -> Bool { match a { red => match b { red => true, green => false }, green => false } }
type $K { k(g: $G, n: i64) } derive (eq)
",
        "type $N { n(k: $K, m: i64) } derive (eq)
",
        "  if $N.eq($N.n($K.k($G.green, 1), 2), $N.n($K.k($G.green, 1), 2)) { io.print_i64(1) } else { io.print_i64(0) };
",
    ],
    [
        "type $L { nil, cons(h: i64, t: $L) }
fn $u(l: $L, x: i64) -> $L { match l { nil => $L.cons(x, $L.nil), cons(h, t) => $L.cons(h, $u(t, x)) } }
fn $t(l: $L) -> i64 { match l { nil => 3, cons(h, t) => $t(t) } }
fn $t_$u!(l: $L, x: i64) -> Eq(Bool, 0 <= $t($u(l, x)), true) { match l { nil => auto, cons(h, t) => $t_$u!(t, x) } }
",
        "fn $w(l: $L, x: i64) -> Eq(Bool, 0 - 1 < $t($u(l, x)), true) { auto }
",
        "",
    ],
    [
        "type $M { nil, cons(h: i64, t: $M) }
fn $s(l: $M) -> i64 { match l { nil => 0, cons(h, t) => $s(t) } }
fn $s_nonneg(l: $M) -> Eq(Bool, 0 <= $s(l), true) { match l { nil => auto, cons(h, t) => $s_nonneg(t) } }
",
        "fn $z(l: $M) -> Eq(Bool, 0 - 1 < $s(l), true) { auto }
",
        "",
    ],
    [
        "proc $a(x: i64) -> i64 { x }
proc $b(x: i64) -> i64 { x * 2 }
service $S { $o!(x: i64) -> i64 = $a, $i!(x: i64) -> i64 = $b }
",
        "proc $m.$o!(k: i64, x: i64) -> i64 { k + x }
proc $m.$i!(k: i64, x: i64) -> i64 { k * x }
proc $n(x: i64) -> i64 needs $S { $S.$o!(x) - $S.$i!(x) }
",
        "  io.print_i64($n(4));
  provide $S = $m(3) { io.print_i64($n(4)) };
",
    ],
    [
        "type $W { w(n: i64) }
fn $W.show(x: $W) -> Str { let n = x.n; $\"[{n}]\" }
fn $x(x: $W) -> Str { $\"<{x}>\" }
",
        "type $V { v(w: $W, n: i64) }
fn $y(v: $V) -> i64 { v.w.n + v.n }
",
        "  let text = $x($W.w(8));
  io.print_str(text);
  Str.drop(text);
  io.print_i64($y($V.v($W.w(3), 4)));
",
    ],
    [
        "fn $c(n: i64) -> i64 decreases n { if 0 < n { 1 + $c(n - 1) } else { 0 } }
rec {
  proc $d(n: i64) -> i64 { if n < 1 { 5 } else { $f(n - 1) } }
  proc $f(n: i64) -> i64 { if n < 1 { 6 } else { $d(n - 1) } }
}
",
        "fn $g(n: i64) -> Eq(i64, $c(n), if 0 < n { 1 + $c(n - 1) } else { 0 }) { $c.unfold(n) }
",
        "  io.print_i64($c(3) + $d(5));
",
    ],
    [
        "rec {
  fn $h(n: i64) -> i64 decreases n { if n < 1 { 5 } else { $i(n - 1) } }
  fn $i(n: i64) -> i64 decreases n { if n < 1 { 6 } else { $h(n - 1) } }
}
",
        "fn $j(n: i64) -> Eq(i64, $i(n), if n < 1 { 6 } else { $h(n - 1) }) { $i.unfold(n) }
",
        "  io.print_i64($h(4));
",
    ],
];

const LASTS: [&str; 14] = ["get", "put", "total", "size", "free", "eq", "same", "kill", "show", "of", "T", "Tag", "Box", "Row"];
const MODULES: [&str; 4] = ["own", "bag", "geo.own", "tag"];

/// `piece` with a name for each `$x`: one of `names`, or a new one that starts with `package`.
fn filled(piece: &str, names: &mut BTreeMap<char, String>, package: &str, taken: &mut Vec<String>, r: &mut Random) -> String {
    let mut out = String::new();
    let mut rest = piece;
    while let Some(i) = rest.find('$') {
        out.push_str(&rest[..i]);
        rest = &rest[i + 1..];
        let Some(name) = rest.chars().next().filter(char::is_ascii_alphabetic) else {
            out.push('$');
            continue;
        };
        rest = &rest[1..];
        while !names.contains_key(&name) {
            let end = r.pick(&LASTS);
            let new = format!("{package}{}.{end}", r.pick(&MODULES));
            // The last parts are other ones too: operations have only these.
            if !taken.contains(&new) && names.values().all(|n| n.rsplit('.').next() != Some(end)) {
                taken.push(new.clone());
                names.insert(name, new);
            }
        }
        let full = &names[&name];
        match rest.strip_prefix('!') {
            Some(after) => {
                rest = after;
                out.push_str(full.rsplit('.').next().expect("a name"));
            }
            None => out.push_str(full),
        }
    }
    out + rest
}

/// A program of some files, in one package, in two or in none.
fn program(r: &mut Random) -> Texts {
    let packages = r.below(3);
    let (first, second) = [("", ""), ("geom.", "geom."), ("geom.", "app.")][packages];
    let (mut a, mut b, mut main) = (String::new(), String::new(), String::new());
    let mut taken = Vec::new();
    for _ in 0..3 {
        let piece = r.pick(&PIECES);
        let mut names = BTreeMap::new();
        a.push_str(&filled(piece[0], &mut names, first, &mut taken, r));
        // What uses it can be in the same file or in another one.
        let same = r.below(3) == 0;
        let text = filled(piece[1], &mut names, if same { first } else { second }, &mut taken, r);
        if same { &mut a } else { &mut b }.push_str(&text);
        main.push_str(&filled(piece[2], &mut names, "", &mut taken, r));
    }
    let needs: Vec<&str> = a.lines().filter_map(|l| l.strip_prefix("service ")?.split(' ').next()).collect();
    let needs = if needs.is_empty() { String::new() } else { format!(" needs {}", needs.join(", ")) };
    let main = format!("proc main() -> i64{needs} {{\n{main}  0\n}}\n");
    let file = |name: &str, text: String| (name.to_string(), text);
    let files = match packages {
        2 => vec![
            file("geom/vow.pkg", MANIFEST.into()),
            file("geom/a.vow", a),
            file("app/vow.pkg", "package app\nversion 0.1.0\ndep geom path \"../geom\"\n".into()),
            file("app/vow.lock", "// Written by `vow fetch`. Do not edit.\nlock 1\npath geom \"../geom\" version 0.1.0 deps\n".into()),
            file("app/b.vow", format!("import \"pkg:geom/a.vow\";\n{b}")),
            file("app/main.vow", format!("import \"pkg:geom/a.vow\";\nimport \"b.vow\";\n{main}")),
        ],
        n => {
            let mut all = vec![
                file("a.vow", a),
                file("b.vow", format!("import \"a.vow\";\n{b}")),
                file("main.vow", format!("import \"a.vow\";\nimport \"b.vow\";\n{main}")),
            ];
            all.extend((n == 1).then(|| file("vow.pkg", MANIFEST.into())));
            all
        }
    };
    files.into_iter().collect()
}

/// What the program prints, and how it ends.
fn run(path: PathBuf) -> (String, Option<i32>) {
    let out =
        Command::new(env!("CARGO_BIN_EXE_vow")).env("VOW_CACHE_DIR", "/dev/null/none").arg("run").arg(path).output().expect("vow runs");
    (String::from_utf8(out.stdout).expect("text"), out.status.code())
}

/// Random programs, and random names in them that get another name, one after the other: such as nobody has, such
/// as something finds, and such as are taken. What is accepted is done, and the program is checked and run.
#[test]
fn what_is_accepted_changes_nothing() {
    let threads: Vec<usize> = (0..4).collect();
    let counts = std::sync::Mutex::new((0, 0, 0, Vec::new()));
    let seeds = std::env::var("VOW_TEST_RENAMES").ok().and_then(|n| n.parse().ok()).unwrap_or(5);
    at_once(&threads, |_, thread| {
        let dir = directory(&format!("generated-{thread}"));
        for seed in 0..seeds {
            let r = &mut Random::new((seed * threads.len() + thread) as u64 + 1);
            let mut files = program(r);
            let _ = std::fs::remove_dir_all(&dir);
            write(&dir, &files);
            let start = codes(&dir, &files);
            assert!(start.values().all(Vec::is_empty), "{start:?}\n{files:#?}");
            let main = files.keys().find(|f| f.ends_with("main.vow")).expect("a program").clone();
            let printed = run(dir.join(&main));
            assert_eq!(printed.1, Some(0), "{files:#?}");
            for _ in 0..10 {
                let sources: BTreeMap<&String, Names> =
                    files.iter().filter(|f| f.0.ends_with(".vow")).map(|(f, t)| (f, Names::of(t.as_str().into()))).collect();
                let all: Vec<(String, SiteKind)> =
                    sources.values().flat_map(|n| n.sites.iter().map(|s| (s.name.clone(), s.kind))).collect();
                let sites: Vec<_> = sources
                    .iter()
                    .flat_map(|(f, n)| n.sites.iter().map(move |s| (*f, s)))
                    .filter(|(_, s)| !matches!(s.kind, SiteKind::Derived { .. }))
                    .collect();
                let of = |kind: SiteKind| all.iter().filter(|s| s.1 == kind).map(|s| s.0.as_str()).collect::<Vec<_>>();
                let last = |n: &str| n.rsplit('.').next().expect("a name").to_string();
                let (mut active, site) = *r.pick(&sites);
                let names = &sources[active];
                let (mut at, new, usual) = if r.below(4) == 0 && !names.binders.is_empty() {
                    (r.pick(&names.binders).at.start, r.pick(&["fresh", "n", "x", "k", "s"]).to_string(), false)
                } else if site.kind.is_member() {
                    let usual = r.below(2) == 0;
                    (
                        site.at.start,
                        if usual {
                            "fresh".to_string()
                        } else {
                            r.pick(&["ok", "error", "some", "gone", "none", "get", "put", "nil"]).to_string()
                        },
                        usual,
                    )
                } else {
                    let (module, _) = site.name.rsplit_once('.').unwrap_or(("", ""));
                    let any = |r: &mut Random| r.pick(&all).0.clone();
                    let new = match r.below(8) {
                        0..=2 => format!("{module}.fresh"),
                        3 => format!("{module}.{}", r.pick(&LASTS)),
                        4 if !of(SiteKind::Type).is_empty() => {
                            format!("{}.{}", r.pick(&of(SiteKind::Type)), r.pick(&["free", "eq", "show", "gen", "free_with"]))
                        }
                        5 => format!("{}_{}", any(r), last(&any(r))),
                        6 => format!("{}{}", any(r), r.pick(&["_nonneg", "_is"])),
                        _ => r.pick(&["main", "test.fresh", "zoo.fresh", "json.fresh", "geom.fresh"]).to_string(),
                    };
                    (site.at.start, new.trim_start_matches('.').to_string(), new.ends_with(".fresh") && new.starts_with(module))
                };
                // From a place that names it, in any file.
                let uses = sources.iter().filter_map(|(f, n)| Some((*f, n.uses.iter().find(|u| u.path == site.name)?.at().start)));
                let uses: Vec<(&String, usize)> = uses.collect();
                if at == site.at.start && !uses.is_empty() && r.below(2) == 0 {
                    (active, at) = *r.pick(&uses);
                }
                match rename(&dir, &files, active, at, &new) {
                    Err(why) => {
                        // A name that nobody has is no trouble, but where something finds the old one.
                        let known = ["by its name", "goes by the names", "starts at `main`", "belongs to package"];
                        assert!(
                            !usual || known.iter().any(|k| why.contains(k)) || why.contains("already"),
                            "{new} at {at} of {active}: {why}\n{files:#?}"
                        );
                        let mut c = counts.lock().expect("a count");
                        c.1 += 1;
                        c.3.push(why);
                    }
                    Ok(with) => {
                        write(&dir, &with);
                        assert_eq!(codes(&dir, &with), start, "{new} at {at} of {active} in {files:#?}\nis\n{with:#?}");
                        assert_eq!(run(dir.join(&main)), printed, "{new} at {at} of {active} in {files:#?}\nis\n{with:#?}");
                        counts.lock().expect("a count").0 += 1;
                        files = with;
                    }
                }
            }
            counts.lock().expect("a count").2 += 1;
        }
    });
    let (done, refused, programs, whys) = counts.into_inner().expect("a count");
    if std::env::var_os("VOW_TEST_RENAMES").is_some() {
        println!("{programs} programs, {done} accepted, {refused} refused\n{}", whys.join("\n"));
    }
    assert!(done > refused && refused > 0, "{done} accepted, {refused} refused");
}

/// `by Rank.before` on a parameter is a use of the member: a call that leaves the argument out does not write it.
#[test]
fn what_a_parameter_leaves_to_an_instance() {
    let dir = directory("rename-by");
    let rank = "interface Rank(T: Own) { fn before(ref a: T, ref b: T) -> Bool; }
instance Rank(i64) { fn before(a, b) { a <= b } }
";
    let main = "import \"rank.vow\";
fn first(ghost T: Own, ref a: T, ref b: T, le: (ref a: T, ref b: T) -> Bool by Rank.before) -> Bool { le(a, b) }
proc main() { print_line(first(1, 2)); print_line(first(1, 2, fn(a, b) => b <= a)); }
";
    let files: Texts = [("rank.vow", rank), ("main.vow", main)].map(|(n, t)| (n.to_string(), t.to_string())).into();
    write(&dir, &files);
    let printed = run(dir.join("main.vow"));
    assert_eq!(printed.0, "true\nfalse\n");
    for (file, before, old, new) in [
        ("rank.vow", "{ fn ", "before", "ahead"),
        ("main.vow", "by Rank.", "before", "ahead"),
        ("main.vow", "by ", "Rank", "Order"),
        ("rank.vow", "interface ", "Rank", "Order"),
    ] {
        let at = files[file].find(before).expect("the place") + before.len();
        let out = rename(&dir, &files, file, at, new).unwrap_or_else(|why| panic!("{new} from {file}: {why}"));
        let expected: Texts = files.iter().map(|(n, t)| (n.clone(), t.replace(old, new))).collect();
        assert_eq!(out, expected, "{new} from {file}");
        write(&dir, &out);
        assert_eq!(run(dir.join("main.vow")), printed, "{new} from {file}");
        write(&dir, &files);
    }
}
