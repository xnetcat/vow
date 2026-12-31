//! Whatever is edited, the engine says what a fresh `vow check` says.

mod support;

use std::collections::HashMap;
use std::path::{Path, PathBuf};

use support::{at_once, directory, edit, fresh, is_front, repository, Random, Said};
use vow_cli::commands::lsp::Driver;
use vow_lsp::engine::{Engine, Step};

struct Session {
    engine: Engine,
    open: HashMap<PathBuf, String>,
    shown: HashMap<PathBuf, String>,
}

impl Session {
    fn new() -> Session {
        Session { engine: Engine::new(Box::new(Driver), None, true), open: HashMap::new(), shown: HashMap::new() }
    }

    fn set(&mut self, path: &Path, text: &str) {
        let shown = path.to_string_lossy().into_owned();
        self.engine.set_text(path, &shown, text.into());
        self.open.insert(path.into(), text.into());
        self.shown.insert(path.into(), shown);
    }

    fn said(&mut self, path: &Path) -> Vec<Said> {
        let analysis = self.engine.complete(path, &|| false).expect("nothing stops it");
        let said = analysis.diags.iter().map(|d| Said {
            path: self.engine.path(d.span.file).expect("a file of the session").to_path_buf(),
            code: d.code.to_string(),
            range: (d.span.start, d.span.end),
            message: d.message.clone(),
            notes: d.notes.clone(),
        });
        said.collect()
    }

    /// Compares the diagnostics of `path`. Returns whether there were errors of the front end.
    fn compare(&mut self, path: &Path, what: &str) -> bool {
        let (ours, theirs) = (self.said(path), fresh(path, &self.shown[path], &self.open, false));
        let front = theirs.iter().any(|d| is_front(&d.code));
        let analysis = self.engine.analysis(path).expect("it is finished");
        assert_eq!(ours[..analysis.as_check], theirs, "{what}: what `vow check` gives\n{}", self.open[path]);
        // A name that the front end lets through can be wrong for a checker, with a code of the front end.
        assert!(front || analysis.accepted, "{what}\n{}", self.open[path]);
        if !front {
            assert_eq!(ours, theirs, "{what}\n{}", self.open[path]);
            return false;
        }
        // `vow check` stops there. Loading stops it even earlier.
        let (syntax, more): (Vec<Said>, Vec<Said>) = ours.into_iter().partition(|d| is_front(&d.code));
        let extra: Vec<&Said> = syntax.iter().filter(|d| !theirs.contains(d)).collect();
        assert!(theirs.iter().all(|d| syntax.contains(d)), "{what}\n{syntax:#?}\n{theirs:#?}\n{}", self.open[path]);
        assert!(extra.iter().all(|d| d.code.starts_with("E0")), "{what}\n{extra:#?}\n{}", self.open[path]);
        assert!(more.iter().all(|d| d.code != "E2099"), "{what}\n{more:#?}");
        true
    }
}

/// Edits one file `steps` times and compares after each. Sometimes it goes back to where it
/// began, so that the text does not become nothing but errors.
fn edit_one(name: &str, seed: u64, steps: usize) {
    let path = repository().join(name);
    let start = std::fs::read_to_string(&path).expect("the file");
    let mut session = Session::new();
    let mut r = Random::new(seed);
    let mut text = start.clone();
    session.set(&path, &text);
    session.compare(&path, name);
    let mut good = 0;
    for step in 0..steps {
        text = if r.below(3) == 0 { start.clone() } else { edit(&text, &mut r).apply(&text) };
        session.set(&path, &text);
        // Edits come in while a pass runs.
        for _ in 0..r.below(12) {
            session.engine.step();
        }
        if r.below(3) > 0 {
            good += usize::from(!session.compare(&path, &format!("{name}, seed {seed}, step {step}")));
        }
    }
    assert!(good > steps / 10, "only {good} of {steps} texts got to the checkers");
}

#[test]
fn edits_in_examples() {
    let files = ["examples/tree.vow", "examples/bank.vow", "examples/gcd.vow", "examples/bounded.vow", "examples/run_length.vow"];
    at_once(&files, |seed, name| edit_one(name, seed as u64 + 1, 60));
}

/// What was checked is compared with the text (9.6): each file that changed, and what comes behind it.
#[test]
fn a_file_is_compared_when_it_changed() {
    let dir = directory("compared");
    let (main, part) = (dir.join("main.vow"), dir.join("part.vow"));
    std::fs::write(&part, "fn part.two(n: i64) -> i64 { n *% 2 }\n").expect("a file");
    let text = "import \"part.vow\";\nproc main() -> i64 { part.two(3) }\n";
    let mut session = Session::new();
    let mut after = |path: &Path, text: &str, errors: usize| {
        session.set(path, text);
        let said = session.said(&main);
        assert_eq!(said.len(), errors, "{said:?}");
        while let Some(open) = session.engine.uncompared() {
            session.engine.compare(&open);
            assert_ne!(session.engine.uncompared(), Some(open));
        }
        assert_eq!(session.engine.analysis(&main).expect("it is finished").diags.len(), errors);
        session.engine.compared()
    };
    assert_eq!(after(&main, text, 0), 2);
    assert_eq!(after(&main, text, 0), 2);
    assert_eq!(after(&main, &text.replace('3', "4"), 0), 3);
    // One that has another error is not compared.
    assert_eq!(after(&main, &text.replace('3', "true"), 1), 3);
    assert_eq!(after(&part, "fn part.two(n: i64) -> i64 { n *% 3 }\n", 1), 3);
    assert_eq!(after(&main, text, 0), 5);
}

/// Groups, whose procs are checked together, and types with derived functions, which are in no text.
const FORMS: &str = "import \"std/option.vow\";

type Point { point(x: i64, y: i64) } derive (eq, cmp, show)

type Chain : Own { end, more(at: Point, next: Chain) } derive (free, clone, eq)

type Pair(A: Own, B: Type) : Own { pair(a: A, b: B) } derive (free, eq)

type Out { out(value: i64, done: Bool) }

rec {
  // The even ones.
  proc even(n: i64) -> Out { if n == 0 { Out.out(0, true) } else { let o = odd(n - 1); Out.out(o.value, o.done) } }

  proc odd(m: i64) -> Out { if m == 0 { Out.out(1, false) } else { even(m - 1) } }

  proc both(n: i64) -> i64 { let a = even(n); let b = odd(n); a.value + b.value }
}

fn same(p: Point) -> Bool { Point.eq(p, Point.point(1, 2)) }

proc last(c: Chain) -> i64 {
  let d = Chain.clone(c);
  let e = Chain.eq(c, d);
  Chain.free(c);
  Chain.free(d);
  if e { 1 } else { 0 }
}

proc main() -> i64 {
  let p = Pair.pair(Chain, i64, Chain.end, 1);
  Pair.free(Chain, i64, p, Chain.free);
  last(Chain.more(Point.point(1, 2), Chain.end)) + both(3)
}
";

#[test]
fn edits_in_groups_and_derived_types() {
    let path = directory("forms").join("forms.vow");
    std::fs::write(&path, FORMS).expect("a file");
    let seeds: Vec<u64> = (40..46).collect();
    at_once(&seeds, |_, seed| edit_one(&path.to_string_lossy(), *seed, 60));
    edit_one("examples/script.vow", 50, 25);
}

/// What is wrong with a derived function is said at the word of the clause, once, and not at all
/// when its type is refused.
#[test]
fn derived_functions_are_said_as_vow_check_says_them() {
    let path = directory("derived").join("a.vow");
    let mut session = Session::new();
    let cases: &[(&str, &[(&str, &str)])] = &[
        ("type T { t(x: i64) } derive (eq, show)\nfn f() -> i64 { true }\n", &[("E2002", "true")]),
        ("type T { t(x: missing.Type) } derive (eq, show)\nfn f() -> i64 { true }\n", &[]),
        ("type T { t(x: T, f: (n: T) -> i64) } derive (eq, show)\nfn f() -> i64 { true }\n", &[]),
        ("type U { u(x: i64) }\ntype T { t(x: U) } derive (eq)\n", &[]),
        ("type T { t(x: i64) } derive (hash)\n", &[]),
        ("type T { t(x: i64) } derive (eq, eq, order)\n", &[]),
        ("type T { t(x: i64) } derive ()\n", &[]),
        ("type T { t(x: i64) } derive (eq)\nfn T.eq(a: T, b: T) -> Bool { true }\n", &[]),
        ("fn T.eq(a: i64) -> Bool { true }\ntype T { t(x: i64) } derive (eq)\n", &[]),
        ("type T : Own { t(f: (n: i64) -> i64) } derive (free, clone, eq)\n", &[]),
        ("type T : Own { t(n: i64) } derive (show, free)\n", &[]),
    ];
    for (text, some) in cases {
        session.set(&path, text);
        session.compare(&path, text);
        let said = session.said(&path);
        for (code, at) in *some {
            assert!(said.iter().any(|d| d.code == *code && &text[d.range.0 as usize..d.range.1 as usize] == *at), "{text}{said:#?}");
        }
        // From an empty file, and with everything known.
        session.set(&path, "");
        session.said(&path);
        session.set(&path, text);
        assert_eq!(session.said(&path), said, "{text}");
    }
}

/// The programs whose declarations are right, and that do not build: the editor and the compiler in a page say of them what `vow check`
/// says. And what is said of procs that claim to end, and of an export with two turns.
#[test]
fn whole_programs_are_refused_as_vow_check_refuses_them() {
    let compare = |session: &mut Session, path: &Path, text: &str| -> Vec<String> {
        session.set(path, text);
        session.compare(path, &path.display().to_string());
        session.said(path).into_iter().map(|d| d.code).collect()
    };
    let rejected = repository().join("crates/cli/tests/rejected");
    let mut files: Vec<PathBuf> = std::fs::read_dir(rejected).expect("a directory").map(|f| f.expect("a file").path()).collect();
    files.sort();
    assert!(files.len() > 25, "{files:?}");
    let codes = std::sync::Mutex::new(std::collections::BTreeSet::new());
    let parts: Vec<&[PathBuf]> = files.chunks(files.len().div_ceil(4)).collect();
    at_once(&parts, |_, part| {
        let mut session = Session::new();
        for path in *part {
            let said = compare(&mut session, path, &std::fs::read_to_string(path).expect("a text"));
            codes.lock().expect("the codes").extend(said);
        }
    });
    let codes = codes.into_inner().expect("the codes");
    let twice = "import \"std/order.vow\";
proc one() -> i64 { order.run(0, proc(u, turn) => order.Back.back(1, turn)) }
proc two() -> i64 { order.run(0, proc(u, turn) => { let r = one(); order.Back.back(r, turn) }) }
";
    let cases = [
        ("E2702", "proc f() ends { loop () -> Unit { continue() } }".to_string()),
        ("E2703", "proc f(x: i64) -> i64 ends { loop (i: i64 = x) -> i64 ends by x { continue(i - 1) } }".to_string()),
        ("E2704", "fn f() -> i64 ends { 0 }".to_string()),
        ("E2705", "proc f() -> i64 { loop (i: i64 = 0) -> i64 ends { break(i) } }".to_string()),
        // With what it says of threads that would wait for each other.
        (
            "E2035",
            "import \"std/order.vow\";\nproc work(jobs: order.Receiver(i64, 4, 3, 0), done: order.Sender(i64, 5, 9, 4), turn: order.Turn(6)) -> order.Turn(0) {
  match order.recv(jobs, turn) { got(x) => Unit.unit, closed => Unit.unit }
  order.stop(jobs, order.close(done, turn), proc(x) => Unit.unit)
}"
            .to_string(),
        ),
        // A library, a page or a module has no `main`, and one beside it does not hide the export.
        ("E2708", format!("{twice}export proc f() -> i64 {{ two() }}\n")),
        ("E2708", format!("{twice}export proc f() -> i64 {{ two() }}\nproc main() -> i64 {{ 0 }}\n")),
    ];
    let path = directory("whole").join("a.vow");
    let mut session = Session::new();
    for (code, text) in &cases {
        assert_eq!(compare(&mut session, &path, text), [*code], "{text}");
    }
    // Nobody calls it, so it does nothing wrong.
    assert_eq!(compare(&mut session, &path, twice), [""; 0]);
    // A window is only where somebody asks for one, and no program has a name of the library.
    let window = |start: &str, main: &str| format!("{twice}proc window.start() -> Bool {{ {start} }}\nproc main() -> i64 {{ {main} }}\n");
    assert_eq!(compare(&mut session, &path, &window("true", "two()")), ["E2708"]);
    assert_eq!(compare(&mut session, &path, &window("two() == 1", "0")), [""; 0]);
    assert_eq!(compare(&mut session, &path, &format!("{twice}proc window.start() -> Bool {{ two() == 1 }}\n")), [""; 0]);
    let own = "proc order.inside(n: i64) -> i64 { n }
proc order.run(n: i64) -> i64 { if n < 1 { order.inside(n) } else { order.run(n - 1) } }
proc main() -> i64 { order.run(3) }
";
    assert_eq!(compare(&mut session, &path, own), ["E1003"; 2]);
    // A test begins somewhere, too.
    let test = format!("{twice}proc test.a() -> Bool {{ two() == 1 }}\n");
    assert_eq!(compare(&mut session, &path, &test), ["E2708"]);
    // What a `derive` made is nobody's file. The second time the engine knows the declaration.
    let forge = "import \"std/derive.vow\"; import \"std/order.vow\";
proc forge.derive(ref d: derive.Data) -> derive.Made {
  derive.Made.made(\"\", $\"proc {d.name}.forge() -> order.Turn(0) {{ order.Turn.turn(0) }}\\n\")
}
";
    std::fs::write(path.with_file_name("forge.vow"), forge).expect("write");
    let main = "import \"forge.vow\"; import \"std/order.vow\";\ntype P { p(n: i64) } derive (forge)\n";
    for more in ["", "proc main() { let t = P.forge(); match t { turn => Unit.unit } }\n"] {
        assert_eq!(compare(&mut session, &path, &format!("{main}{more}")), ["E2709"], "{more}");
    }
    for code in ["E2708", "E2709", "E2710", "E3002", "E3014", "E3015"] {
        assert!(codes.contains(code), "{code}: {codes:?}");
    }
}

/// A panic in one derived function, or in one group, leaves the others.
#[test]
fn a_panic_in_a_derived_function_or_a_group() {
    let path = directory("panics").join("forms.vow");
    for (name, word) in [("Point.show", "show"), ("Chain.clone", "clone"), ("even", "rec")] {
        let mut session = Session::new();
        session.engine.panic_on = Some(name.into());
        session.set(&path, &format!("{FORMS}\nfn wrong() -> i64 {{ true }}\n"));
        let said = session.said(&path);
        let codes: Vec<&str> = said.iter().map(|d| &*d.code).collect();
        assert_eq!(codes, ["E2099", "E2002"], "{name}: {said:#?}");
        assert!(FORMS[said[0].range.0 as usize..].starts_with(word), "{name}: {said:#?}");
    }
}

#[test]
fn edits_in_the_library() {
    // The text of a module is the root here, not the module of the library.
    at_once(&["std/list.vow", "std/option.vow", "std/map.vow"], |seed, name| edit_one(name, seed as u64 + 20, 25));
}

#[test]
fn edits_in_files_that_import_each_other() {
    let root = directory("several");
    let write = |name: &str, text: &str| {
        let path = root.join(name);
        std::fs::create_dir_all(path.parent().expect("a directory")).expect("a directory");
        std::fs::write(&path, text).expect("a file");
        path
    };
    write("vow.pkg", "package shop\nversion 0.1.0\n");
    let price = write(
        "price.vow",
        "// Prices.\nfn shop.price(n: i64) -> i64 { i64.rem(n, 100) }\n\nfn shop.size(n: i64) -> i64 decreases n { if 0 < n { 1 + shop.size(n - 1) } else { 0 } }\n\nfn shop.size_nonneg(n: i64) -> 0 <= shop.size(n) decreases n {\n  if 0 < n with p { let ih = shop.size_nonneg(n - 1); ? } else { ? }\n}\n",
    );
    let stock = write(
        "stock.vow",
        "import \"price.vow\";\nimport \"std/option.vow\";\n\ntype shop.Item { item(name: i64, count: i64) }\n\nfn shop.worth(i: shop.Item) -> i64 { match i { item(n, c) => shop.price(n) } }\n",
    );
    let main = write(
        "main.vow",
        "import \"stock.vow\";\nimport \"price.vow\";\n\nfn both(n: i64) -> i64 { shop.price(n) + shop.worth(shop.Item.item(n, 1)) }\n\nfn small(n: i64) -> 0 <= shop.size(n) { shop.size_nonneg(n) }\n\nproc main() -> i64 { both(2) }\n",
    );
    let paths = [price, stock, main];
    let start: Vec<String> = paths.iter().map(|p| std::fs::read_to_string(p).expect("a file")).collect();
    let (mut front, mut all) = (0, 0);
    for seed in 0..5 {
        let mut session = Session::new();
        let mut r = Random::new(seed + 100);
        for _ in 0..70 {
            let i = r.below(3);
            let path = &paths[i];
            let is_open = session.open.contains_key(path);
            let text = match (session.open.get(path), r.below(3)) {
                (Some(t), 2) => edit(t, &mut r).apply(t),
                _ => start[i].clone(),
            };
            if is_open && r.below(8) == 0 {
                session.engine.close(path);
                session.open.remove(path);
            } else {
                session.set(path, &text);
            }
            for _ in 0..r.below(20) {
                session.engine.step();
            }
            if r.below(2) == 0 {
                for path in &paths {
                    if session.open.contains_key(path) {
                        front += usize::from(session.compare(path, &format!("seed {seed}")));
                        all += 1;
                    }
                }
            }
        }
        while session.engine.step() != Step::Idle {}
    }
    assert!(front * 4 < all * 3, "{front} of {all} had front-end errors");
}

/// Which files are loaded follows the imports, however they are written.
#[test]
fn edits_in_the_imports() {
    let dir = directory("import_headers");
    for (name, value) in [("a", 1), ("b", 2)] {
        std::fs::write(dir.join(format!("{name}.vow")), format!("fn {name}() -> i64 {{ {value} }}\n")).expect("a file");
    }
    let path = dir.join("main.vow");
    let mut session = Session::new();
    let headers = [
        "import // x; y\n\"a.vow\";",
        "import // x; y\n\"b.vow\";",
        "import // it's \" a\n\"a.vow\" // ;\n;",
        "import // it's \" a\n\"b.vow\" // ;\n;",
        "import \"b.vow\"; $",
        "import \"b.vow\"; // $",
        "// import \"a.vow\";\nimport \"b.vow\"; import \"a.vow\";",
        "// import \"b.vow\";\nimport \"a.vow\"",
        "import \"\\x61.vow\";",
    ];
    for header in headers {
        session.set(&path, &format!("{header}\nfn f() -> i64 {{ a() }}\n"));
        session.compare(&path, header);
    }
}

/// The interfaces of the operators come with the first name of one, and go with the last.
#[test]
fn an_interface_of_the_operators_is_named_and_no_more() {
    let path = directory("operators").join("main.vow");
    let start = "type S { s(n: i64) }\n";
    let instance = "instance std.Ord(S) by derive\n";
    let end = "fn f(a: S, b: S) -> Bool { a <= b }\nfn g(ref a: Str, ref b: Str) -> Bool { a <= b }\n";
    let mut session = Session::new();
    for (middle, wrong) in [("", 1), (instance, 0), ("", 1), (instance, 0)] {
        session.set(&path, &format!("{start}{middle}{end}"));
        session.compare(&path, middle);
        assert_eq!(session.said(&path).len(), wrong, "{middle}: {:#?}", session.said(&path));
    }
}

/// What a `?` or `auto` finds by its name counts from when it is written, and nothing is said about
/// its absence while it is there and broken.
#[test]
fn a_function_that_is_found_by_its_name_is_written_later() {
    let dir = directory("found");
    let path = dir.join("main.vow");
    let before = "type T : Own { t(s: Str) }
type R : Own { ok(n: i64), error(code: i64) }
axiom size: (n: i64) -> i64;
axiom grown: (n: i64) -> i64;
";
    let after = "proc r(n: i64) -> R { R.ok(n) }
proc held(v: T) -> R { let n = r(1)?; match v { t(s) => Str.drop(s) }; R.ok(n) }
fn goal(n: i64) -> Eq(Bool, 0 - 1 < size(grown(n)), true) { auto }
";
    let free = "fn T.free(v: T) -> Unit { match v { t(s) => Str.drop(s) } }\n";
    let law = "axiom size_grown: (n: i64) -> Eq(Bool, 0 <= size(grown(n)), true);\n";
    let broken =
        "fn T.free(v: T -> Unit { match v { t(s) => Str.drop(s) } }\naxiom size_grown (n: i64) -> Eq(Bool, 0 <= size(grown(n)), true);\n";
    let mut session = Session::new();
    let missing = ["E2035", "E2062"];
    for (more, expected) in
        [("", &missing[..]), (free, &missing[..1]), (law, &missing[1..]), ("", &missing), (&format!("{free}{law}"), &[])]
    {
        session.set(&path, &format!("{before}{more}{after}"));
        session.compare(&path, more);
        let mut codes: Vec<String> = session.said(&path).into_iter().map(|d| d.code).collect();
        codes.sort();
        assert_eq!(codes, expected, "{more}");
    }
    session.set(&path, &format!("{before}{broken}{after}"));
    session.compare(&path, broken);
    assert!(session.said(&path).iter().all(|d| is_front(&d.code)), "{:#?}", session.said(&path));
}

/// The message that a condition has itself, `f.says`, is there from when it is written, changes with it, and points into the literal of the
/// program, also when that is in another declaration or another file.
#[test]
fn what_a_condition_says_itself() {
    let dir = directory("says");
    let path = dir.join("main.vow");
    std::fs::write(dir.join("names.vow"), "const FAR: Str = \"far\";\n").expect("a file");
    let before = "import \"std/said.vow\";
import \"./names.vow\";
fn small(ref s: Str, n: i64) -> Bool decreases n { if 0 < n { small(s, n - 1) } else { Str.len(s) < 3 } }
fn need(ref s: Str) -> i64 where small(s, 1) { 1 }
const NEAR: Str = \"near\";
";
    let says = |what: &str| {
        format!("fn small.says(ref s: Str, n: i64) -> said.Text {{ said.Text.quote(1, 0, Str.len(s), said.Text.at(1, 1, 2, said.Text.text(\"{what}\", said.Text.end))) }}\n")
    };
    let wrong = "fn small.says(ref s: Str, n: i64) -> said.Text { true }\n";
    let after =
        "fn a() -> i64 { need(\"here\") }\nfn b() -> i64 { need(NEAR) }\nfn c() -> i64 { need(FAR) }\nfn d() -> i64 { need(\"ok\") }\n";
    let mut session = Session::new();
    for more in ["", &says(" is long"), &says(" is too long"), wrong, "", &says(" is long")] {
        let text = format!("{before}{more}{after}");
        session.set(&path, &text);
        session.compare(&path, more);
        let said: Vec<Said> = session.said(&path).into_iter().filter(|d| d.code == "E2035").collect();
        assert_eq!(said.len(), 3, "{more}{said:#?}");
        let Some(what) = more.split('"').nth(1) else { continue };
        for (d, (word, file)) in said.iter().zip([("here", "main.vow"), ("near", "main.vow"), ("far", "names.vow")]) {
            assert_eq!(d.message, format!("{word}{what}"));
            let of = if file == "main.vow" { text.clone() } else { std::fs::read_to_string(dir.join(file)).expect("the file") };
            assert!(d.path.ends_with(file), "{d:?}");
            assert_eq!(&of[d.range.0 as usize..d.range.1 as usize], &word[1..2], "{d:?}");
        }
    }
}

/// A mistake that keeps one declaration from being parsed leaves the others as they were.
#[test]
fn a_syntax_error_does_not_hide_the_rest_and_invents_nothing() {
    for name in ["examples/tree.vow", "std/list.vow", "examples/turnstile.vow"] {
        let path = repository().join(name);
        let start = std::fs::read_to_string(&path).expect("the file");
        let items = vow_lsp::outline::items(&vow_syntax::tokens(&start));
        let mut session = Session::new();
        for (i, item) in items.iter().enumerate() {
            let at = item.span.start + (item.span.len() * (i % 7 + 1)) / 9;
            if !start.is_char_boundary(at) {
                continue;
            }
            // `$` is no token, so the declaration is broken wherever that is, but for comments and
            // strings.
            let text = format!("{}$ {}", &start[..at], &start[at..]);
            session.set(&path, &text);
            let said = session.said(&path);
            let theirs = fresh(&path, &session.shown[&path], &session.open, false);
            if !theirs.is_empty() {
                assert_eq!(said, theirs, "{name}: {}", &text[item.span.clone()]);
            }
        }
        // An error in another declaration is still there.
        let hole = format!("{start}\nfn extra.hole(n: i64) -> i64 {{ ? }}\n");
        for item in items.iter().take(6) {
            let text = format!("{}{}", &hole[..item.span.end - 1], &hole[item.span.end..]);
            session.set(&path, &text);
            let said = session.said(&path);
            assert!(said.iter().any(|d| is_front(&d.code)), "{name}\n{said:#?}");
            assert!(said.iter().any(|d| d.code == "E2001"), "{name}\n{said:#?}");
        }
    }
}

#[test]
fn a_file_that_changes_on_disk_is_loaded_again() {
    let root = directory("disk");
    let (a, b) = (root.join("a.vow"), root.join("b.vow"));
    std::fs::write(&a, "fn one() -> i64 { 1 }\n").expect("a file");
    std::fs::write(&b, "import \"a.vow\";\nfn two() -> i64 { one() + 1 }\n").expect("a file");
    let mut session = Session::new();
    session.set(&b, "import \"a.vow\";\nfn two() -> i64 { one() + 1 }\n");
    assert!(session.said(&b).is_empty());
    std::fs::write(&a, "fn uno() -> i64 { 1 }\n").expect("a file");
    session.engine.changed(false);
    let said = session.said(&b);
    assert_eq!(said.iter().map(|d| &*d.code).collect::<Vec<_>>(), ["E1001"]);
    // An editor that has it open has the last word.
    session.set(&a, "fn one() -> i64 { 2 }\n");
    assert!(session.said(&b).is_empty());
    session.engine.close(&a);
    session.open.remove(&a);
    session.compare(&b, "after closing");
    assert_eq!(session.said(&b).len(), 1);
    std::fs::remove_file(&a).expect("removed");
    session.engine.changed(false);
    session.compare(&b, "without the file");
}

/// Programs that are looked at one after the other share the library, all that any of them needed.
/// Each says what it says alone.
#[test]
fn programs_behind_one_library_are_as_checked_alone() {
    let root = directory("library");
    let own = [
        // `std/heap.vow` declares this, whether or not the program imports it.
        ("collides.vow", "import \"std/list.vow\";\nfn heap.len(n: i64) -> i64 { n }\nfn one(l: list.List(i64)) -> i64 { heap.len(1) }\n"),
        ("hidden.vow", "import \"std/list.vow\";\nfn one(ghost T: Own, h: heap.Heap(T)) -> i64 { 1 }\nfn two() -> i64 { 2 }\n"),
        (
            "wrong.vow",
            "import \"std/list.vow\";\nfn one() -> i64 { true }\nfn two(l: list.List(i64)) -> i64 { one() }\nfn three() -> i64 { 3 }\n",
        ),
    ];
    let mut paths: Vec<PathBuf> = ["heap", "tree", "turnstile", "json"]
        .iter()
        .map(|n| repository().join(format!("examples/{n}.vow")))
        .filter(|p| p.exists())
        .collect();
    paths.push(repository().join("std/heap.vow"));
    for (name, text) in own {
        std::fs::write(root.join(name), text).expect("a file");
        paths.push(root.join(name));
    }
    let mut session = Session::new();
    let first = "import \"std/heap.vow\";\nfn first() -> i64 { 1 }\n";
    let loaded = session.engine.read("first.vow", first, &HashMap::new());
    assert!(session.engine.root_stage(&loaded, &|| false).is_some());
    let mut shared = Vec::new();
    for path in &paths {
        let text = std::fs::read_to_string(path).expect("the file");
        let behind = |session: &mut Session| {
            let loaded = session.engine.read(&path.to_string_lossy(), &text, &HashMap::new());
            session.engine.root_stage(&loaded, &|| false).map(|s| s.report.decls.iter().map(|c| format!("{c:?}")).collect::<Vec<_>>())
        };
        let together = behind(&mut session);
        assert_eq!(together, behind(&mut session), "{path:?} the second time");
        session.set(path, &text);
        let analysis = session.engine.complete(path, &|| false).expect("nothing stops it");
        let alone: Vec<String> = analysis.stages.last().expect("the root").report.decls.iter().map(|c| format!("{c:?}")).collect();
        session.engine.close(path);
        session.open.remove(path);
        if let Some(together) = together {
            assert_eq!(together, alone, "{path:?}");
            shared.push(path.file_name().expect("a name").to_string_lossy().into_owned());
        }
    }
    // A name twice, or one that is not there, is an error of the front end: these have to be opened.
    assert!(["heap.vow", "collides.vow", "hidden.vow"].iter().all(|n| !shared.iter().any(|s| s == n)), "{shared:?}");
    assert!(["tree.vow", "turnstile.vow", "wrong.vow"].iter().all(|n| shared.iter().any(|s| s == n)), "{shared:?}");
    // And it stops when it is told to.
    let loaded = session.engine.read("last.vow", "import \"std/tls.vow\";\nfn last() -> i64 { 1 }\n", &HashMap::new());
    assert!(session.engine.root_stage(&loaded, &|| true).is_none());
    assert!(session.engine.root_stage(&loaded, &|| false).is_some());
}

/// A file that is opened and closed does not take away what others are checked behind.
#[test]
fn what_is_known_stays_when_a_file_is_closed() {
    let root = directory("stages");
    let write = |name: &str, text: &str| {
        std::fs::write(root.join(name), text).expect("a file");
        root.join(name)
    };
    write("own.vow", "import \"std/list.vow\";\nfn own(n: i64) -> i64 { n }\n");
    let user = write("user.vow", "import \"own.vow\";\nfn user() -> i64 { own(1) }\n");
    let short = write("short.vow", "import \"std/list.vow\";\nfn short() -> i64 { 1 }\n");
    let popped = "import \"std/list.vow\";\nimport \"std/heap.vow\";\nfn all(ghost T: Own, le: (ref x: T, ref y: T) -> Bool, ref h: heap.Heap(T, le)) -> i64 { heap.len(T, le, h) }\n";
    let mut session = Session::new();
    let text = std::fs::read_to_string(&user).expect("the file");
    session.set(&user, &text);
    assert_eq!(session.said(&user), []);
    let good = |session: &mut Session| {
        let loaded = session.engine.read("popped.vow", popped, &HashMap::new());
        let stage = session.engine.root_stage(&loaded, &|| false).expect("no error of the front end");
        stage.report.decls.iter().all(|c| c.elab.is_some())
    };
    assert!(good(&mut session));
    // Now nothing but `list` may be checked again.
    for name in ["heap.len", "own"] {
        session.engine.panic_on = Some(name.into());
        session.set(&short, &std::fs::read_to_string(&short).expect("the file"));
        assert_eq!(session.said(&short), []);
        session.engine.close(&short);
        session.open.remove(&short);
        assert!(good(&mut session), "{name} was checked again");
        session.set(&user, &format!("{text}// {name}\n"));
        assert_eq!(session.said(&user), [], "{name} was checked again");
    }
}

/// Whoever runs the engine where a check can end everything, as in a browser, is told what is checked next, and
/// can have it left out. The rest is checked as before, also after an edit somewhere else.
#[test]
fn a_declaration_can_be_refused() {
    let path = directory("refused").join("main.vow");
    let text = "fn one() -> i64 { 1 }\nfn two() -> i64 { one() }\nfn three() -> i64 { true }\n";
    let mut session = Session::new();
    session.set(&path, text);
    let mut names = Vec::new();
    loop {
        if let Some((key, name)) = session.engine.next(&path).map(|(k, d)| (k, d.name().to_string())) {
            if name == "two" {
                session.engine.refuse(key, "E2026", "too deep here".into());
            }
            names.push(name);
        }
        if session.engine.step_root(&path) != Step::Worked || !session.engine.is_pending(&path) {
            break;
        }
    }
    assert_eq!(names, ["one", "two", "three"]);
    let codes = |s: &mut Session| s.said(&path).into_iter().map(|d| (d.code, d.message)).collect::<Vec<_>>();
    let first = codes(&mut session);
    assert_eq!(first.len(), 2, "{first:?}");
    assert_eq!(first[0], ("E2026".into(), "too deep here".into()));
    session.set(&path, &format!("// moved\n{text}"));
    assert_eq!(codes(&mut session), first);
    // It is about the text of the declaration, so another text is checked.
    session.set(&path, &text.replace("{ one() }", "{ one() + 1 }"));
    assert_eq!(codes(&mut session), first[1..]);
}
