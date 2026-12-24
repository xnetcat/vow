//! `vow query`: what an agent without an editor asks for.

use std::path::{Path, PathBuf};
use std::process::Command;

use vow_lsp::json::Value;

const TEXT: &str = "import \"std/list.vow\";

// A number that is not negative.
type Size { mk(n: i64, ghost ok: Eq(Bool, 0 <= n, true)) }

// é: the next one.
fn Size.next(s: Size, ghost h: Eq(Bool, s.n < 9, true)) -> Size {
  let m = s.n + 1;
  Size.mk(m, ?)
}

proc sizes(ref l: list.List(i64), s: Size) -> i64 {
  match s.n < 5 with e {
    true => Size.n(s),
    false => list.len(i64, l) + s.n,
  }
}
";

fn file(name: &str, text: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("query");
    std::fs::create_dir_all(&dir).expect("a directory");
    let path = dir.join(name);
    std::fs::write(&path, text).expect("a file");
    path
}

/// The status, the output and the errors of `vow query` in the directory of the files.
fn query(args: &[&str]) -> (i32, String, String) {
    let mut c = Command::new(env!("CARGO_BIN_EXE_vow"));
    c.arg("query").args(args).current_dir(Path::new(env!("CARGO_TARGET_TMPDIR")).join("query")).env("VOW_CACHE_DIR", "/dev/null/none");
    let out = c.output().expect("vow runs");
    let text = |b: Vec<u8>| String::from_utf8(b).expect("text");
    (out.status.code().expect("a status"), text(out.stdout), text(out.stderr))
}

fn json(args: &[&str]) -> Value {
    let (status, out, errors) = query(args);
    assert_eq!((status, &*errors), (0, ""), "{args:?}");
    assert!(out.ends_with('\n') && !out.trim_end().contains('\n'), "one line: {out}");
    vow_lsp::json::parse(&out).expect("JSON")
}

#[test]
fn a_hole_has_a_goal_and_a_scope() {
    file("hole.vow", TEXT);
    let (status, out, _) = query(&["hole.vow", "--at", "9:14"]);
    let expected = "hole.vow:9:14: `?`
goal: 0 <= s.n + 1
scope:
  s: Size
  ghost h: s.n < 9
  m: i64
";
    assert_eq!((status, &*out), (0, expected));
    let found = json(&["hole.vow", "--json", "--at", "9:14"]);
    assert_eq!(found.get("goal").as_str(), Some("Eq(Bool, 0 <= s.n + 1, true)"));
    assert!(found.get("type").is_null());
    let scope: Vec<_> = found.get("scope").items().iter().map(|v| ["name", "mult", "type"].map(|k| v.get(k).as_str().expect("a text"))).collect();
    assert_eq!(scope, [["s", "many", "Size"], ["h", "ghost", "Eq(Bool, s.n < 9, true)"], ["m", "many", "i64"]]);
}

#[test]
fn a_name_has_a_type_and_a_place() {
    file("name.vow", TEXT);
    // Columns are characters, as in diagnostics.
    let found = json(&["name.vow", "--at", "8:13", "--json"]);
    assert_eq!((found.get("term").as_str(), found.get("type").as_str()), (Some("s.n"), Some("i64")));
    let declared = &found.get("declared").items()[0];
    assert_eq!((declared.get("file").as_str(), declared.get("line").as_int(), declared.get("column").as_int()), (Some("name.vow"), Some(4), Some(16)));
    // A name of the library: how it is declared, and what is said about it.
    let (_, out, _) = query(&["name.vow", "--at", "15:19"]);
    assert!(out.contains("fn list.len(ghost T: Own, ref l: list.List(T)) -> i64\n"), "{out}");
    assert!(out.contains("declared: std/list.vow:"), "{out}");
}

#[test]
fn a_mistake_elsewhere_does_not_matter_and_one_here_is_named() {
    file("broken.vow", &format!("{TEXT}\nfn a( -> i64\nfn b(n: i64) -> i64 {{ let m = gone(n); n }}\nfn c(n: Gone) -> i64 {{ 1 }}\n"));
    let found = json(&["broken.vow", "--at", "9:14", "--json"]);
    assert_eq!(found.get("scope").items().len(), 3);
    let found = json(&["broken.vow", "--at", "20:41", "--json"]);
    assert_eq!((found.get("term").as_str(), found.get("type").as_str()), (Some("n"), Some("i64")));
    let (status, out, errors) = query(&["broken.vow", "--at", "21:24"]);
    assert_eq!((status, &*out), (1, ""));
    assert!(errors.contains("broken.vow:21:9: E1001"), "{errors}");
}

#[test]
fn the_declarations_of_a_file() {
    file("symbols.vow", TEXT);
    let (_, out, _) = query(&["symbols.vow", "--symbols"]);
    let expected = "// A number that is not negative.
4: type Size { mk(n: i64, ghost ok: Eq(Bool, 0 <= n, true)) }
// é: the next one.
7: fn Size.next(s: Size, ghost h: Eq(Bool, s.n < 9, true)) -> Size
12: proc sizes(ref l: list.List(i64), s: Size) -> i64
";
    assert_eq!(out, expected);
    let found = json(&["symbols.vow", "--symbols", "--json"]);
    let all: Vec<_> = found.get("symbols").items().iter().map(|s| (s.get("name").as_str().expect("a name"), s.get("kind").as_str().expect("a kind"))).collect();
    assert_eq!(all, [("Size", "type"), ("Size.next", "fn"), ("sizes", "proc")]);
    let mk = &found.get("symbols").items()[0].get("constructors").items()[0];
    assert_eq!((mk.get("name").as_str(), mk.get("line").as_int()), (Some("Size.mk"), Some(4)));
    // The library is asked by the path of the import, from everywhere.
    let found = json(&["std/list.vow", "--symbols", "--json"]);
    assert!(found.get("symbols").items().iter().any(|s| s.get("name").as_str() == Some("list.push")));
}

#[test]
fn signatures_end_where_the_declaration_does() {
    let text = "type P { mk(n: i64) }\nderive Eq for P;\n\nfn a(ref s: Str, p: P) -> i64 { Str.len(s) }\nstored fn b() -> i64 { 1 }\naxiom c : (n: i64) -> Eq(i64, n, n);\n";
    file("ends.vow", text);
    let (_, out, _) = query(&["ends.vow", "--symbols"]);
    assert_eq!(out, "1: type P { mk(n: i64) }\n4: fn a(ref s: Str, p: P) -> i64\n5: fn b() -> i64\n6: axiom c : (n: i64) -> Eq(i64, n, n)\n");
    let (_, out, _) = query(&["ends.vow", "--at", "4:33"]);
    assert!(out.contains("name: builtin fn Str.len(ref s: Str) -> i64\n"), "{out}");
}

#[test]
fn wrong_questions() {
    file("wrong.vow", TEXT);
    for (args, status, why) in [
        (&["wrong.vow", "--at", "2:1"][..], 1, "only space or a comment"),
        (&["wrong.vow", "--at", "900:1"], 1, "has no line 900"),
        (&["wrong.vow", "--at", "1:0"], 2, "LINE:COL"),
        (&["wrong.vow", "--at", "1"], 2, "LINE:COL"),
        (&["wrong.vow", "--at"], 2, "LINE:COL"),
        (&["wrong.vow"], 2, "either --at LINE:COL or --symbols"),
        (&["wrong.vow", "--at", "1:1", "--symbols"], 2, "either --at LINE:COL or --symbols"),
        (&["missing.vow", "--symbols"], 2, "cannot read missing.vow"),
        (&["std/missing.vow", "--at", "1:1"], 2, "cannot read std/missing.vow"),
        (&[], 2, "missing FILE"),
    ] {
        let (code, out, errors) = query(args);
        assert_eq!((code, &*out), (status, ""), "{args:?}: {errors}");
        assert!(errors.contains(why), "{args:?}: {errors}");
    }
}

/// The procs of a group are declarations of their own, and what `derive` writes is listed with
/// the place of its word.
#[test]
fn groups_and_derived_functions() {
    let text = "type P { p(x: i64) } derive (eq, show)\n\nrec {\n  // One.\n  proc a(n: i64) -> P { b(n) }\n  proc b(k: i64) -> P { let r = a(k - 1); P.p(r.x) }\n}\n\nfn c(v: P) -> Bool { P.eq(v, v) }\n";
    file("forms.vow", text);
    let (status, out, _) = query(&["forms.vow", "--symbols"]);
    assert_eq!(status, 0);
    let expected = "1: type P { p(x: i64) }
1: fn P.eq(a: P, b: P) -> Bool  // derive
1: fn P.eq_true(a: P, b: P, ghost h: Eq(Bool, P.eq(a, b), true)) -> Eq(P, a, b)  // derive
1: fn P.show(x: P) -> Str  // derive
// One.
5: proc a(n: i64) -> P
6: proc b(k: i64) -> P
9: fn c(v: P) -> Bool
";
    assert_eq!(out, expected);
    let all = json(&["forms.vow", "--symbols", "--json"]);
    let symbols = all.get("symbols").items();
    let names = |all: &[Value]| all.iter().map(|d| d.get("name").as_str().expect("a name").to_string()).collect::<Vec<_>>();
    assert_eq!(names(symbols), ["P", "a", "b", "c"]);
    let derived = symbols[0].get("derived").items();
    assert_eq!(names(derived), ["P.eq", "P.eq_true", "P.show"]);
    assert_eq!((derived[0].get("line").as_int(), derived[0].get("column").as_int()), (Some(1), Some(30)));
    let (_, out, _) = query(&["forms.vow", "--at", "6:49"]);
    assert_eq!(out, "forms.vow:6:49: `r.x`\ntype: i64\ngoal: i64\ndeclared: forms.vow:1:12\nscope:\n  k: i64\n  r: P\n");
    let (_, out, _) = query(&["forms.vow", "--at", "9:25"]);
    assert_eq!(out, "forms.vow:9:25: `P.eq(v, v)`\ntype: Bool\ngoal: Bool\nname: fn P.eq(a: P, b: P) -> Bool\ncomment: Written by `derive (eq)` of `P`.\ndeclared: forms.vow:1:30\nscope:\n  v: P\n");
}

/// Without the places in the library, which move with every change to it.
fn without_library_places(text: &str) -> String {
    let lines = text.lines().map(|l| match l.strip_prefix("declared: std/").and_then(|p| p.split_once(':')) {
        Some((file, _)) => format!("declared: std/{file}"),
        None => l.to_string(),
    });
    lines.collect::<Vec<_>>().join("\n")
}

/// A service is a declaration, and what is known of its names is how these are declared.
#[test]
fn services() {
    let text = "// The time.\nservice C { now() -> i64, wait(ns: i64) -> i64 }\nproc a(n: i64) -> i64 needs C { C.wait(n) }\nproc b() -> i64 { provide C { now() => 1, wait(ns) => ns } { a(2) } }\n";
    file("service.vow", text);
    let (_, out, _) = query(&["service.vow", "--symbols"]);
    assert_eq!(out, "// The time.\n2: service C { now() -> i64, wait(ns: i64) -> i64 }\n3: proc a(n: i64) -> i64 needs C\n4: proc b() -> i64\n");
    let all = json(&["service.vow", "--symbols", "--json"]);
    assert_eq!(all.get("symbols").items()[0].get("kind").as_str(), Some("service"));
    let service = "`C`\nname: service C { now() -> i64, wait(ns: i64) -> i64 }\ncomment: The time.\ndeclared: service.vow:2:9\n";
    for at in ["2:9", "3:29", "4:27"] {
        assert_eq!(query(&["service.vow", "--at", at]).1, format!("service.vow:{at}: {service}"));
    }
    // At the name of a called proc is the call, not what is added to it.
    file("needs.vow", "service C { now() -> i64 }\nproc a(n: i64) -> Bool where 0 <= n needs C { n < C.now() }\nproc b() -> Bool needs C { a(2) }\n");
    let (_, out, _) = query(&["needs.vow", "--at", "3:28"]);
    let wanted = "needs.vow:3:28: `a(2)`\ntype: Bool\ngoal: Bool\nname: proc a(n: i64) -> Bool where 0 <= n needs C\ndeclared: needs.vow:2:6\n";
    assert!(out.starts_with(wanted), "{out}");
    let (_, out, _) = query(&["needs.vow", "--at", "2:53"]);
    assert!(out.contains("name: C.now() -> i64"), "{out}");
    let wait = "`wait`\nname: C.wait(ns: i64) -> i64\ncomment: The time.\ndeclared: service.vow:2:27\n";
    for at in ["2:27", "4:43"] {
        assert_eq!(query(&["service.vow", "--at", at]).1, format!("service.vow:{at}: {wait}"));
    }
    let (_, out, _) = query(&["service.vow", "--at", "3:36"]);
    let called = "`C.wait`\ntype: proc(ns: i64) -> i64\nname: C.wait(ns: i64) -> i64\ncomment: The time.\ndeclared: service.vow:2:27\n";
    assert!(out.starts_with(&format!("service.vow:3:36: {called}")), "{out}");
}

/// The language reference shows what is really printed.
#[test]
fn the_reference_shows_real_answers() {
    let guide = include_str!("../../../docs/LANGUAGE.md");
    let part = guide.split("\n### `vow lsp` and `vow query`\n").nth(1).and_then(|p| p.split("\n## ").next()).expect("the section");
    let blocks: Vec<(&str, &str)> = part.split("\n```").skip(1).step_by(2).filter_map(|b| b.split_once('\n')).collect();
    let program = blocks.iter().find(|b| b.0 == "vow-error").expect("the program").1;
    file("prog.vow", &format!("{program}\n"));
    let mut asked = 0;
    for pair in blocks.windows(2).filter(|w| w[0].0 == "sh" && w[1].0 == "text") {
        let args: Vec<&str> = pair[0].1.split_whitespace().skip(2).collect();
        let (status, out, errors) = query(&args);
        let [out, shown] = [out.trim_end(), pair[1].1].map(without_library_places);
        assert_eq!((status, out, &*errors), (0, shown, ""), "{args:?}");
        asked += 1;
    }
    assert_eq!(asked, 2);
}
