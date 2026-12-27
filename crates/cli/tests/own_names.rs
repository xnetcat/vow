//! Names of a program that a module of the library has too, where the program does not import the module itself
//! (docs/LANGUAGE.md 4.1).
// Not on Windows: the client of the language server makes symbolic links.
#![cfg(unix)]

#[path = "lsp/client.rs"]
mod client;
mod common;

use std::path::PathBuf;
use std::process::Command;
use std::time::Duration;

use client::{string, Client, ALL};
use common::{engines, in_engine, native, run_cmd, s, vow, Out, TempDir};

/// Files in a directory of their own.
struct World(TempDir);

impl World {
    fn new(tag: &str, files: &[(&str, &str)]) -> World {
        let world = World(TempDir::new(tag));
        for (name, text) in files {
            world.put(name, text);
        }
        world
    }

    fn put(&self, name: &str, text: &str) -> PathBuf {
        let path = self.0.path(name);
        std::fs::create_dir_all(path.parent().expect("a directory")).expect("a directory");
        std::fs::write(&path, text).expect("a file");
        path
    }

    fn vow(&self, args: &[&str]) -> Out {
        run_cmd(Command::new(common::vow_bin()).args(args).current_dir(&self.0 .0), Duration::from_secs(120))
    }

    fn ok(&self, args: &[&str]) -> String {
        let out = self.vow(args);
        assert_eq!(out.status, Some(0), "{args:?}: {}{}", out.stdout, out.stderr);
        out.stdout + &out.stderr
    }

    /// What `vow check` says of a program that is wrong.
    fn refused(&self, file: &str) -> String {
        let out = self.vow(&["check", file]);
        assert_eq!(out.status, Some(1), "{}{}", out.stdout, out.stderr);
        out.stdout + &out.stderr
    }
}

/// `std/fs.vow` imports `std/path.vow`, which the program does not know.
#[test]
fn a_program_can_have_a_name_of_a_module_that_it_did_not_import() {
    let w = World::new(
        "own-reported",
        &[(
            "a.vow",
            "import \"std/fs.vow\";\n\
             fn path.join(ref a: Str, ref b: Str) -> Str { $\"{a}/{b}\" }\n\
             proc main() -> i64 { print(path.join(\"x\", \"y\")); 0 }\n",
        )],
    );
    assert!(w.ok(&["check", "a.vow"]).contains("axioms used: none"));
    assert_eq!(w.ok(&["run", "a.vow"]), "x/y");
    // Nothing is reused, and what is reused says the same.
    assert!(w.ok(&["check", "a.vow", "--no-cache"]).contains(" 0 reused"));
}

/// Functions, a law that `auto` finds by its name, a type with what is derived, a constant, a service and a circle, in a file that
/// another one imports. The rest of the module can be used as before.
const PATHS: &str = "\
import \"std/fs.vow\";

// Twice.
fn path.twice(n: i64) -> i64 { n + n }

fn path.join(a: i64, b: i64) -> i64 { a + b }

fn path.join_comm(ghost a: i64, ghost b: i64) -> Eq(i64, path.join(a, b), path.join(b, a)) { auto }

type path.has { yes(n: i64), no } derive (eq, show)

const path.name: i64 = 4;

fn path.normal(n: i64) -> i64 decreases n { if n <= 0 { 0 } else { path.normal(n - 1) } }

fn path.normal_lo(n: i64) -> 0 <= path.normal(n) decreases n {
  if n <= 0 { auto } else { let _ = path.normal_lo(n - 1); auto }
}

fn path.at_least(n: i64) -> i64 where 0 <= n { n }

// The law is found by its name.
fn path.normal_at(n: i64) -> i64 where 0 <= n { path.at_least(path.normal(n)) }

type path.shared { ok(n: i64), bad(n: i64) }

proc path.stem() -> i64 { 7 }

service path.stream { now() -> i64 = path.stem, later(n: i64) -> i64 }

proc path.clean(n: i64) -> i64 needs path.stream {
  if n <= 0 { path.stream.now() } else { path.clean(n - 1) + path.stream.later(3) }
}

proc path.small(n: i64) -> path.shared { if n > 3 { path.shared.bad(n) } else { path.shared.ok(n) } }

proc path.parent(n: i64) -> path.shared { let a = path.small(n)?; path.small(a + 1) }

proc test.join() -> Bool { path.join(1, 2) == 3 }
";

const MAIN: &str = "\
import \"std/fs.vow\";
import \"g.vow\";

proc main() -> i64 {
  print_line(path.join(path.twice(20), 2));
  print_line(path.extension(\"a.txt\"));
  let h = path.has.yes(path.name);
  print_line($\"{h} {path.has.eq(h, path.has.no)}\");
  provide path.stream { now() => path.stem() + 1, later(n) => n + 1 } { print_line(path.clean(2)) };
  match path.parent(3) { ok(_) => 0, bad(n) => n }
}
";

#[test]
fn every_kind_of_declaration() {
    let w = World::new("own-kinds", &[("g.vow", PATHS), ("a.vow", MAIN)]);
    let out = w.vow(&["run", "a.vow"]);
    assert_eq!((out.stdout.as_str(), out.status), ("42\n.txt\nyes(4) false\n16\n", Some(4)), "{}", out.stderr);
    assert!(w.ok(&["test", "g.vow"]).contains("1 passed, 0 failed"));
}

const EXPORTS: &str = "\
import \"std/fs.vow\";

export fn path.join(a: i64, b: i64) -> i64 where 0 <= a { a + b }

type path.box: Own { box(n: i64) }

export proc path.open(n: i64) -> path.box { path.box.box(n) }

export proc path.close(b: path.box) -> i64 { let box(n) = b; n }

proc path.stem(n: i64) -> i64 { if n <= 0 { 0 } else { path.stem(n - 1) } }

proc main() -> i64 { let b = path.open(1); let n = path.close(b); path.stem(n) }
";

/// The mark by which the compiler tells the two apart is nobody's business: not in what a command says, not in a file that it
/// writes, and neither in the names that the caller of a module or of a library for C uses.
#[test]
fn only_the_compiler_sees_how_they_are_kept_apart() {
    let wrong = "import \"std/fs.vow\";\ntype path.join { a(n: i64) }\nfn path.stem(j: path.join) -> i64 { j }\n";
    let w = World::new("own-shown", &[("g.vow", PATHS), ("a.vow", MAIN), ("x.vow", EXPORTS), ("wrong.vow", wrong)]);
    let commands = [
        "check",
        "check --ends",
        "check --waits",
        "check --stack",
        "check --json",
        "check --json --ends --waits --stack",
        "effects",
        "effects --json",
        "expand",
        "lint",
        "lint --json",
        "query --symbols",
        "query --symbols --json",
        "doc -o doc",
        "doc --json",
        "profile --json",
        "test --json",
    ];
    for file in ["g.vow", "a.vow", "x.vow", "wrong.vow"] {
        for c in commands {
            let out = w.vow(&c.split(' ').chain([file]).collect::<Vec<_>>());
            let all = out.stdout + &out.stderr;
            assert!(!all.contains("%own") && !all.contains("internal error"), "{c} {file}: {all}");
        }
    }
    let said = w.refused("wrong.vow");
    assert!(said.contains("E2002") && said.contains("path.join"), "{said}");
    w.ok(&["build", "x.vow", "--target", "wasm", "-o", "x.wasm"]);
    w.ok(&["build", "x.vow", "--target", "component", "-o", "c.wasm"]);
    w.ok(&["build", "x.vow", "--symbols", "-o", "x"]);
    if native() != "windows-x86_64" && !native().is_empty() {
        w.ok(&["build", "x.vow", "--emit", "lib", "-o", "libx.a"]);
        let header = std::fs::read_to_string(w.0.path("x.h")).expect("the header");
        for part in ["int64_t x_path_join(int64_t a, int64_t b);", "/* path.box */", "x_path_open(int64_t n);"] {
            assert!(header.contains(part), "{part}: {header}");
        }
    }
    let interface = std::fs::read_to_string(w.0.path("c.wit")).expect("the interface");
    assert!(interface.contains("path-join: func(a: s64, b: s64) -> s64;") && interface.contains("resource path-box;"), "{interface}");
    for e in std::fs::read_dir(&w.0 .0).expect("a directory").map(|e| e.expect("an entry").path()).filter(|e| e.is_file()) {
        let bytes = std::fs::read(&e).expect("a file");
        assert!(!bytes.windows(4).any(|b| b == b"%own"), "{}", e.display());
    }
    // A host calls them by the names of the text.
    let call = "const fs = require('fs'); const e = new WebAssembly.Module(fs.readFileSync(process.argv[1]));\
                console.log(WebAssembly.Module.exports(e).map(x => x.name).filter(n => n.startsWith('path')).sort().join(' '))";
    let out = run_cmd(Command::new("node").args(["-e", call, s(&w.0.path("x.wasm"))]), Duration::from_secs(30));
    assert_eq!(out.stdout.trim(), "path.close path.join path.open", "{}", out.stderr);
    for engine in engines() {
        let out = run_cmd(&mut in_engine(engine, &w.0.path("x.wasm")), Duration::from_secs(30));
        assert_eq!(out.status, Some(0), "{}", out.stderr);
    }
}

/// What a program imports itself, it cannot declare: nobody could say which of the two is meant. Neither can a file whose importer
/// imports the module, for that one sees both.
#[test]
fn a_direct_import_still_clashes() {
    let own = "fn path.join(a: i64, b: i64) -> i64 { a + b }\n";
    let w = World::new(
        "own-direct",
        &[
            ("same.vow", &format!("import \"std/path.vow\";\n{own}")),
            ("g.vow", &format!("import \"std/fs.vow\";\n{own}")),
            ("both.vow", "import \"std/path.vow\";\nimport \"g.vow\";\nproc main() -> i64 { 0 }\n"),
            ("far.vow", "import \"std/path.vow\";\nimport \"near.vow\";\n"),
            ("near.vow", "import \"g.vow\";\n"),
            // The same module, reached in both ways.
            ("twice.vow", &format!("import \"std/fs.vow\";\nimport \"std/path.vow\";\n{own}")),
            // Every program has these.
            ("always.vow", "fn Str.concat(a: i64) -> i64 { a }\n"),
        ],
    );
    for file in ["same.vow", "both.vow", "far.vow", "twice.vow", "always.vow"] {
        let said = w.refused(file);
        assert!(said.contains("E1003"), "{file}: {said}");
        assert!(file == "always.vow" || said.contains("`path.join` is first declared in <std>/path.vow"), "{file}: {said}");
    }
    w.ok(&["check", "g.vow"]);
}

/// Among the files of a program nothing changed: one name is one declaration, also for files that do not see each other.
#[test]
fn two_files_of_a_program_still_clash() {
    let own = |n: i64| format!("import \"std/fs.vow\";\nfn path.join(a: i64) -> i64 {{ a + {n} }}\n");
    let plain = |n: i64| format!("fn mine.join(a: i64) -> i64 {{ a + {n} }}\n");
    let main = "import \"g.vow\";\nimport \"h.vow\";\nproc main() -> i64 { 0 }\n";
    for (tag, g, h) in [("own-two", own(1), own(2)), ("plain-two", plain(1), plain(2))] {
        let w = World::new(tag, &[("g.vow", &g), ("h.vow", &h), ("a.vow", main)]);
        let said = w.refused("a.vow");
        assert!(said.contains("E1003") && said.contains("is first declared in") && said.contains("g.vow"), "{said}");
    }
}

/// A file that does not see the program's declaration means that of the library, whatever is read first, and one that sees it means
/// that one, also where it is declared further down.
#[test]
fn each_file_means_what_it_sees() {
    let w = World::new(
        "own-each",
        &[
            ("lib.vow", "import \"std/fs.vow\";\nfn lib.join(ref a: Str) -> Str { path.join(a, \"z\") }\nfn lib.last(ref a: Str) -> Str { path.name(a) }\n"),
            ("own.vow", "fn path.join(a: i64, b: i64) -> i64 { a * b }\nfn own.join() -> i64 { path.join(6, 7) }\n"),
            ("a.vow", "import \"own.vow\";\nimport \"lib.vow\";\nproc main() -> i64 { print_line(lib.join(\"y\")); print_line(lib.last(\"p/q\")); print_line(path.name(\"r/s\")); print_line(own.join() + path.join(1, 1)); 0 }\n"),
            ("b.vow", "import \"lib.vow\";\nimport \"own.vow\";\nproc main() -> i64 { print_line(lib.join(\"y\")); print_line(path.join(2, 3)); 0 }\n"),
            ("late.vow", "import \"std/fs.vow\";\nfn f() -> Str { path.join(\"a\", \"b\") }\nfn path.join(a: i64, b: i64) -> i64 { a }\n"),
        ],
    );
    assert_eq!(w.ok(&["run", "a.vow"]), "y/z\nq\ns\n43\n");
    assert_eq!(w.ok(&["run", "b.vow"]), "y/z\n6\n");
    let said = w.refused("late.vow");
    assert!(said.contains("E1001") && said.contains("`path.join` is declared further down in this file"), "{said}");
    assert!(!said.contains("add `import"), "{said}");
}

/// A law of the library is about its own function. With a function of the program by the same name nothing false follows.
#[test]
fn a_law_of_the_library_says_nothing_about_a_function_of_the_program() {
    let head = "import \"std/deque.vow\";\nfn vec.len(T: Own, ref v: vec.Vec(T)) -> i64 { 0 }\n";
    let goal = "Eq(i64, vec.len(T, vec.push(T, v, x)), vec.len(T, v) + 1)";
    let ghosts = "ghost T: Own, ghost v: vec.Vec(T), ghost x: T";
    let falses = [
        format!("fn wrong({ghosts}) -> {goal} {{ auto }}\n"),
        format!("fn wrong({ghosts}) -> {goal} {{ ghost let _ = vec.len_push_is(T, v, x); auto }}\n"),
        format!("fn wrong({ghosts}, ghost room: vec.len(T, v) < 5) -> {goal} {{ vec.len_push(T, v, x) }}\n"),
        format!("fn wrong({ghosts}) -> {goal} {{ vec.len_push(T, v, x, auto) }}\n"),
        // The other way round: what is true of the program's is false of the library's.
        "fn zero(ghost T: Own, ghost v: vec.Vec(T)) -> Eq(i64, vec.len(T, v), 0) { auto }\n\
         fn wrong(ghost T: Own, v: vec.Vec(T)) -> Unit { vec.free(T, v, zero(T, v)) }\n"
            .to_string(),
        // A type with the name of the library's is another type.
        "type vec.Slot(T: Own) : Own { some(x: T), none }\n\
         fn wrong(ghost T: Own, ghost v: vec.Vec(T), ghost i: i64) -> vec.Slot(T) { vec.slot(T, v, i) }\n"
            .to_string(),
    ];
    let w = World::new("own-false", &[]);
    for (i, f) in falses.iter().enumerate() {
        w.put("a.vow", &format!("{head}{f}"));
        let said = w.refused("a.vow");
        assert!(!said.contains("E41") && !said.contains("E0100") && !said.contains("internal"), "{i}: {said}");
        let only = said.matches("error[").count();
        assert_eq!(only, 1, "{i}: {said}");
    }
    // The message tells them apart.
    w.put("a.vow", &format!("{head}{}", falses[4]));
    let said = w.refused("a.vow");
    assert!(said.contains("std/vec.vow:vec.len"), "{said}");
    // The program's own law is found by its name.
    w.put("a.vow", &format!("{head}fn vec.len_lo(T: Own, ghost v: vec.Vec(T)) -> 0 <= vec.len(T, v) {{ auto }}\n"));
    w.ok(&["check", "a.vow"]);
}

/// Functions that call each other are declared together, and the second checker finds each of them and its law by its own name.
#[test]
fn a_member_of_a_group() {
    // In `same`, `path.join.unfold` is the law of the function, and no field of the parameter `path`.
    let group = "import \"std/fs.vow\";
rec {
  fn path.even(n: i64) -> Bool decreases n { if n <= 0 { true } else { path.join(n - 1) } }
  fn path.join(n: i64) -> Bool decreases n { if n <= 0 { false } else { path.even(n - 1) } }
}
fn path.join_step(n: i64) -> Eq(Bool, path.join(n), if n <= 0 { false } else { path.even(n - 1) }) { path.join.unfold(n) }
type path.Odd { odd(n: i64, ghost is: path.join(n)) }
fn same(path: i64, n: i64) -> Eq(Eq(Bool, path.join(n), if n <= 0 { false } else { path.even(n - 1) }), path.join.unfold(n), path.join.unfold(n)) {
  refl(Eq(Bool, path.join(n), if n <= 0 { false } else { path.even(n - 1) }), path.join.unfold(n))
}
";
    let main = "import \"group.vow\";
fn again(n: i64, ghost h: path.join(n)) -> path.Odd { path.Odd.odd(n, h) }
proc main() -> i64 { print($\"{path.join(7)} {path.even(7)} {again(3, auto).n}\"); 0 }
";
    let w = World::new("own-group", &[("group.vow", group), ("main.vow", main)]);
    let said = w.ok(&["check", "main.vow"]);
    assert!(said.contains("re-checked by the second checker") && !said.contains("not compared"), "{said}");
    assert_eq!(w.ok(&["run", "main.vow"]), "true false 3");
}

/// What the compiler writes for a short form is of the library, whatever the program calls its own.
#[test]
fn short_forms_mean_the_library() {
    let text = "\
import \"std/deque.vow\";
fn vec.push(n: i64) -> i64 { n }
fn vec.new(n: i64) -> i64 { n }
fn vec.get(n: i64) -> i64 { n }
fn vec.len(n: i64) -> i64 { 100 }
const TABLE: vec.Table(i64, _) = [7, 8, 9];
proc main() -> i64 {
  let n = TABLE[1];
  for x in TABLE { print(x) };
  print_line(vec.push(3) + vec.len(1) + vec.new(0) + vec.get(0) + n);
  0
}
";
    let w = World::new("own-short", &[("a.vow", text)]);
    assert_eq!(w.ok(&["run", "a.vow"]), "789111\n");
}

/// A package cannot be called like a module of the library. What it takes from one stays that, whatever the program declares.
#[test]
fn a_package_beside_it() {
    let w = World::new(
        "own-package",
        &[
            ("near/vow.pkg", "package near\nversion 0.1.0\n"),
            ("near/near.vow", "import \"std/fs.vow\";\nfn near.join(ref a: Str) -> Str { path.join(a, \"b\") }\n"),
            ("app/vow.pkg", "package app\nversion 0.1.0\ndep near path \"../near\"\n"),
            (
                "app/main.vow",
                "import \"pkg:near/near.vow\";\nfn path.join(a: i64, b: i64) -> i64 { a + b }\n\
                 proc main() -> i64 { print_line(near.join(\"a\")); print_line(path.join(20, 1)); 0 }\n",
            ),
        ],
    );
    let app = |args: &[&str]| {
        let mut c = Command::new(common::vow_bin());
        run_cmd(c.args(args).current_dir(w.0.path("app")).env("VOW_PKG_DIR", w.0.path("cache")), Duration::from_secs(120))
    };
    assert_eq!(app(&["fetch"]).status, Some(0));
    let out = app(&["run", "main.vow"]);
    assert_eq!((out.stdout.as_str(), out.status), ("a/b\n21\n", Some(0)), "{}", out.stderr);
}

/// A name under one of the library's that a `derive` makes, and that something above has meant as the library's, is a clash.
#[test]
fn a_derived_name_that_is_in_use() {
    let w = World::new("own-derived", &[]);
    let type_ = "type path { a(n: i64) } derive (show)\nfn path.join(n: i64) -> i64 { n }\n";
    w.put("a.vow", &format!("import \"std/fs.vow\";\n{type_}proc main() -> i64 {{ print_line(path.show(path.a(path.join(3)))); 0 }}\n"));
    assert_eq!(w.ok(&["run", "a.vow"]), "a(3)\n");
}

/// The language server: no error, the declaration of the program behind each name, and a rename that takes only its uses along.
#[test]
fn the_language_server() {
    let w = World::new("own-lsp", &[("g.vow", PATHS), ("a.vow", MAIN)]);
    let folder = std::fs::canonicalize(&w.0 .0).expect("a directory");
    let mut c = Client::start(&folder, ALL, &[]);
    let main = c.open(&folder.join("a.vow"), MAIN);
    let g = c.open(&folder.join("g.vow"), PATHS);
    assert_eq!(c.diagnostics(&main), []);
    assert_eq!(c.diagnostics(&g), []);
    let at = |text: &str, part: &str| text.find(part).unwrap_or_else(|| panic!("{part}")) + part.len() - 1;
    let defined = |c: &mut Client, uri: &str, at: usize| {
        let found = c.request("textDocument/definition", &c.at(uri, at, "")).expect("an answer");
        found.items()[0].get("uri").as_str().expect("a URI").to_string()
    };
    assert_eq!(defined(&mut c, &main, at(MAIN, "path.join")), g);
    assert!(defined(&mut c, &main, at(MAIN, "path.extension")).ends_with("path.vow"));
    let hover = c.request("textDocument/hover", &c.at(&main, at(MAIN, "path.join"), "")).expect("an answer");
    let hover = format!("{hover:?}");
    assert!(hover.contains("fn path.join(a: i64, b: i64) -> i64") && !hover.contains("%own"), "{hover}");
    let list = c.request("textDocument/completion", &c.at(&main, at(MAIN, "path.jo") + 1, "")).expect("an answer");
    let items = format!("{list:?}");
    assert!(items.contains("path.join") && !items.contains("%own") && !items.contains("ref dir"), "{items}");
    // Its use of the library's in a file that does not see the program's stays.
    let rename = |c: &mut Client, uri: &str, at: usize, new: &str| {
        c.request("textDocument/rename", &c.at(uri, at, &format!(r#","newName":{}"#, string(new))))
    };
    let edit = rename(&mut c, &main, at(MAIN, "path.join"), "path.plus").expect("a rename");
    let changed = c.edited(&edit);
    let renamed = |text: &str| text.replace("path.join(", "path.plus(");
    assert_eq!(changed[&main], renamed(MAIN));
    assert_eq!(changed[&g], renamed(PATHS));
    let edit = rename(&mut c, &g, at(PATHS, "type path.has"), "path.Has").expect("a rename");
    let changed = c.edited(&edit);
    assert_eq!(changed[&main], MAIN.replace("path.has", "path.Has"));
    // The name of another declaration that the program has.
    let (_, why) = rename(&mut c, &g, at(PATHS, "fn path.twice"), "path.extension").expect_err("a refusal");
    assert!(why.contains("`path.extension` is declared already"), "{why}");
    c.shut_down();
}

#[test]
fn the_front_door() {
    let w = World::new("own-front", &[("g.vow", PATHS)]);
    let out = vow(&["query", s(&w.0.path("g.vow")), "--at", "6:10"]);
    assert!(out.stdout.contains("path.join") && !out.stdout.contains("%own"), "{}{}", out.stdout, out.stderr);
}

const RANKED: &str = r#"import "std/fs.vow";

fn path.join(a: i64, b: i64) -> i64 { a + b }

interface path.Rank(T: Own) {
  fn le(ref a: T, ref b: T) -> Bool;
  fn least(a: T, b: T) -> T;
  law le_refl(a: T) -> le(a, a);
}
type path.Seat { at(row: i64) } derive (eq, cmp)
type path.Pair(T: Type) { pair(first: T, second: T) }
instance path.Rank(i64) { fn le(a, b) { a <= b } fn least(a, b) { if le(a, b) { a } else { b } } }
instance path.Rank(path.Seat) { fn le(a, b) { a.row <= b.row } fn least(a, b) { if le(a, b) { a } else { b } } }
instance path.Rank(path.Pair(T: Type)) where T: path.Rank {
  fn le(a, b) { path.Rank.le(a.first, b.first) }
  fn least(a, b) { path.Pair.pair(path.Rank.least(a.first, b.first), path.Rank.least(a.second, b.second)) }
  law le_refl(a) { path.Rank.le_refl(a.first) }
}
instance std.Equal(path.Seat) by derive
instance std.Show(path.Seat) { fn show(a) { $"row {a.row}" } }

fn path.first(ghost T: Type, a: T, b: T, c: T) -> T where T: path.Rank { path.Rank.least(path.Rank.least(a, b), c) }
fn path.itself(ghost T: Type, a: T) -> Eq(Bool, path.Rank.le(a, a), true) where T: path.Rank { path.Rank.le_refl(a) }
"#;

/// The function of an instance is found by the names of the type and of the member, and each can be one that the library has, too.
#[test]
fn interfaces_and_instances() {
    let main = r#"import "ranked.vow";

type Row { row(n: i64) }
instance path.Rank(Row) { fn le(a, b) { a.n <= b.n } fn least(a, b) { if le(a, b) { a } else { b } } }

proc main() -> i64 {
  let s = path.first(path.Seat.at(4), path.Seat.at(2), path.Seat.at(3));
  let p = path.first(path.Pair.pair(4, 1), path.Pair.pair(2, 5), path.Pair.pair(3, 3));
  let r = path.first(Row.row(8), Row.row(7), Row.row(9));
  let e = path.extension("a.txt");
  print_line($"{s} {s == path.Seat.at(2)} {p.first} {p.second} {r.n} {path.join(1, 2)} {e}");
  Str.drop(e);
  0
}
"#;
    let w = World::new("own-interfaces", &[("ranked.vow", RANKED), ("main.vow", main)]);
    let said = w.ok(&["check", "main.vow"]);
    assert!(said.contains("re-checked by the second checker") && !said.contains("not compared"), "{said}");
    assert!(w.ok(&["run", "main.vow"]).starts_with("row 2 true 2 1 7 3 .txt\n"));
    // Again from the cache.
    assert!(w.ok(&["check", "main.vow"]).contains(" 0 re-checked"));
    for args in [&["expand", "ranked.vow"][..], &["effects", "main.vow"], &["query", "--symbols", "main.vow"], &["doc", "ranked.vow"]] {
        let said = w.ok(args);
        assert!(!said.contains("%own"), "{args:?}: {said}");
    }
    // The same without the library's names beside it.
    let alone = World::new(
        "own-interfaces-alone",
        &[
            ("ranked.vow", &RANKED.replace("import \"std/fs.vow\";\n", "")),
            ("main.vow", &main.replace("path.extension(\"a.txt\")", "\".txt\"")),
        ],
    );
    assert!(alone.ok(&["run", "main.vow"]).starts_with("row 2 true 2 1 7 3 .txt\n"));
}

#[test]
fn what_is_wrong_with_an_instance() {
    let w = World::new("own-instance-wrong", &[]);
    for (old, new, says) in [
        ("{ a.row <= b.row }", "{ a.row < b.row }", "`path.Rank(path.Seat)`"),
        ("instance path.Rank(path.Seat) {", "instance path.Rank(path.Seat) { fn more(a) { a }", "`more` is no member of `path.Rank`"),
        ("fn path.itself(", "fn wrong(a: path.Seat) -> path.Pair(Bool) { path.first(path.Pair.pair(true, true), path.Pair.pair(true, true), path.Pair.pair(true, true)) }\nfn path.itself(", "no instance `path.Rank(Bool)`"),
        ("instance std.Equal(path.Seat) by derive", "instance std.Equal(path.Seat) by derive\ninstance std.Equal(path.Seat) by derive", "a second instance `std.Equal(path.Seat)`"),
        ("instance std.Equal(path.Seat) by derive", "instance std.Ord(path.Seat) { fn le(a, b) { a.row < b.row } }", "std.Ord"),
    ] {
        assert!(RANKED.contains(old), "{old}");
        w.put("a.vow", &(RANKED.replacen(old, new, 1) + "proc main() -> i64 { 0 }\n"));
        let said = w.refused("a.vow");
        assert!(said.contains(says) && !said.contains("%own"), "{new}: {said}");
    }
}
