//! `vow lsp`: what an editor shows between the words and above the declarations, and what `vow lint` tells it.

#[path = "lsp/client.rs"]
mod client;
#[path = "../../lsp/tests/support/mod.rs"]
mod support;

use client::{Client, ALL};
use support::{at_once, directory, repository};
use vow_lsp::json::Value;
use vow_lsp::names::Names;

fn everything(c: &Client, uri: &str) -> String {
    let text = &c.texts[uri].0;
    c.about(uri, &format!(r#","range":{},"context":{{"diagnostics":[]}}"#, c.range(text, &(0..text.len()))))
}

/// The byte, the label and the kind of each hint.
fn hints(c: &mut Client, uri: &str) -> Vec<(usize, String, i64)> {
    let found = c.request("textDocument/inlayHint", &everything(c, uri)).expect("hints");
    let text = c.texts[uri].0.clone();
    let one =
        |h: &Value| (place(c, &text, h), h.get("label").as_str().expect("a label").to_string(), h.get("kind").as_int().expect("a kind"));
    found.items().iter().map(one).collect()
}

/// The byte of `text` before which `hint` stands.
fn place(c: &Client, text: &str, hint: &Value) -> usize {
    let part = |k: &str| hint.at(&["position", k]).as_int().expect("a number");
    let p = format!(r#"{{"line":{},"character":{}}}"#, part("line"), part("character"));
    c.bytes(text, &vow_lsp::json::parse(&format!(r#"{{"start":{p},"end":{p}}}"#)).expect("JSON")).start
}

/// `text` with its hints in it.
fn with(text: &str, hints: &[(usize, String, i64)]) -> String {
    let (mut out, mut last) = (String::new(), 0);
    for (at, label, _) in hints {
        out.push_str(&text[last..*at]);
        out.push_str(&format!("«{label}»"));
        last = *at;
    }
    out + &text[last..]
}

const PROGRAM: &str = r#"import "std/map.vow";
import "std/vec.vow";
type P { mk(n: i64, s: Bool), none }
type Pair(A: Type) { of(a: A, b: A) }
fn half(n: i64) -> i64 where 0 <= n { i64.div(n, 2) }
fn f(p: P, v: vec.Vec(i64)) -> i64 {
  let one = 1; let two = one + 1; // 𝕏
  let w = vec.push(v, two);
  let all = vec.fold(w, 0, fn(sum, x) => sum + x);
  vec.drop(w);
  match p {
    mk(n, s) => { let written: i64 = n; if s { written } else { all } },
    none => if 0 <= all { half(all) } else { 0 },
  }
}
fn g(a: Pair(i64)) -> i64 {
  let of(x, y) = a;
  let _ = x;
  y
}
fn long(a: Pair(Pair(Pair(Pair(Pair(Pair(Pair(Pair(i64))))))))) -> i64 { let m = a; let _ = m; 0 }
fn inner(ghost A: Type, x: A) -> i64 { let a = x; let A = 1; let b = x; A }
fn outer(ghost A: Type, ghost x: A, ghost B: Type) -> (ghost A: Type, y: A) -> i64 { fn(ghost A, y) => { let c = y; let _ = c; 0 } }
fn same(ghost A: Type, x: A) -> A { x }
fn nameless(ghost A: Type, x: A) -> i64 { let A = 1; let _ = same(x); A }
fn wrong(n: i64) -> Bool { let more = n; more }
"#;

#[test]
fn types_and_arguments_that_nobody_wrote() {
    let dir = directory("hints");
    let path = dir.join("a.vow");
    // The last function does not check, and has no hints; the others have theirs all the same.
    for options in [r#"{"lint":false}"#, r#"{"lint":false,"hints":"all"}"#] {
        let mut c = Client::start_with(&dir, ALL, options, &[]);
        let uri = c.open(&path, PROGRAM);
        let found = hints(&mut c, &uri);
        let shown = with(PROGRAM, &found);
        let has = |line: &str| assert!(shown.lines().any(|l| l.trim() == line), "no `{line}` in\n{shown}");
        if options.contains("all") {
            has("let w«: vec.Vec(i64)» = vec.push(«i64, »v, two);");
            assert!(shown.contains("vec.fold(«i64, »«i64, »w, 0"), "{shown}");
            // What is proved is no argument. One that has no name there is an `_`.
            assert!(shown.contains("half(all)"), "{shown}");
            assert!(shown.contains("same(«_, »x)"), "{shown}");
        } else {
            has("let one = 1; let two«: i64» = one + 1; // 𝕏");
            has("let w«: vec.Vec(i64)» = vec.push(v, two);");
            has("let all«: i64» = vec.fold(w, 0, fn(sum«: i64», x«: i64») => sum + x);");
            has("mk(n«: i64», s«: Bool») => { let written: i64 = n; if s { written } else { all } },");
            has("let of(x«: i64», y«: i64») = a;");
            assert!(shown.contains("let m«: Pair(Pair(Pair(Pair(Pair(Pair(Pair(Pair(..» = a"), "{shown}");
            // A name that means another variable there is not shown, and the last one of a name is that name.
            has("fn inner(ghost A: Type, x: A) -> i64 { let a«: A» = x; let A = 1; let b = x; A }");
            assert!(shown.contains("let c«: A» = y"), "{shown}");
            has("fn wrong(n: i64) -> Bool { let more = n; more }");
        }
        // Only what was asked for.
        let half = PROGRAM.find("fn half").expect("it")..PROGRAM.find("fn f(").expect("it");
        let part = c.request("textDocument/inlayHint", &c.about(&uri, &format!(r#","range":{}"#, c.range(PROGRAM, &half)))).expect("hints");
        assert!(part.items().iter().all(|h| half.contains(&place(&c, PROGRAM, h))));
        // Behind a change they are those of the new text.
        c.change(&uri, &[(0..0, "// one more line\n")]);
        let moved = hints(&mut c, &uri);
        assert_eq!(
            moved.iter().map(|h| (h.0 - 17, h.1.clone())).collect::<Vec<_>>(),
            found.iter().map(|h| (h.0, h.1.clone())).collect::<Vec<_>>()
        );
        c.shut_down();
    }
}

/// Of the short forms: what has a type shows it, and what they are made into is not to be seen.
#[test]
fn short_forms() {
    let text = r#"import "std/vec.vow";
type Month = i64 where 1 <= self && self <= 12;
type P { p(x: i64, y: Month) }
type T : Own { none, some(v: vec.Vec(i64)) }
fn next(m: Month) -> Month { let n = m; if n == 12 { 1 } else { n + 1 } }
fn more(a: P) -> P { let b = a with { x = a.x + 1 }; b with { y = next(b.y) } }
fn digit(b: i64) -> Bool { let is = b in '0'..='9'; is || b in "+-" }
proc sum(ref v: vec.Vec(P)) -> i64 {
  let all = for a in v with n: i64 = 0 { let c = a.x; n + c };
  for _ in v { print(1) };
  for i in 0..all { print(i) };
  all
}
proc size(ref t: T) -> i64 { match ref t { some(v) => vec.len(v), none => 0 } }
proc main() {}
"#;
    let dir = directory("hints-short");
    let mut c = Client::start_with(&dir, ALL, r#"{"lint":false}"#, &[]);
    let uri = c.open(&dir.join("a.vow"), text);
    let shown = with(text, &hints(&mut c, &uri));
    let expected = text
        .replace("let n =", "let n«: Month» =")
        .replace("let b =", "let b«: P» =")
        .replace("let is =", "let is«: Bool» =")
        .replace("let all = for a in", "let all«: i64» = for a«: P» in")
        .replace("let c =", "let c«: i64» =")
        .replace("some(v) =>", "some(v«: vec.Vec(i64)») =>");
    assert_eq!(shown, expected);
    c.shut_down();
}

/// A type that is shown is the type: written there, the program checks as before. All of them together, in programs of all kinds.
#[test]
fn a_type_that_is_shown_can_be_written() {
    let jobs = [
        "examples/services.vow",
        "examples/tree.vow",
        "examples/strings.vow",
        "examples/copy.vow",
        "std/json.vow",
        "std/fake.vow",
        "std/csv.vow",
    ];
    at_once(&jobs, |_, name| {
        let path = repository().join(name);
        let mut text = std::fs::read_to_string(&path).expect("it reads");
        if let Some(module) = name.strip_prefix("std/").and_then(|m| m.strip_suffix(".vow")) {
            // An edited copy of a file of the library has an error, unless its names are its own.
            text = text.replace(&format!("{module}."), &format!("own_{module}."));
        }
        let mut c = Client::start(&repository(), ALL, &[]);
        let uri = c.open(&path, &text);
        assert!(c.diagnostics(&uri).is_empty(), "{name}");
        let params = everything(&c, &uri);
        let all = c.request("textDocument/inlayHint", &params).expect("hints");
        let names = Names::of(text.as_str().into());
        let mut edits: Vec<(usize, String)> = Vec::new();
        for h in all.items() {
            let at = place(&c, &text, h);
            // The whole type, when only a part is shown. Variables of patterns have no place for one.
            let whole = h.get("tooltip").as_str().map(|t| format!(": {t}"));
            if names.lets.iter().any(|l| l.name.end == at) {
                edits.push((at, whole.unwrap_or_else(|| h.get("label").as_str().expect("a label").to_string())));
            }
        }
        assert!(edits.len() > 2, "{name}: {}", edits.len());
        let changes: Vec<_> = edits.iter().rev().map(|(at, new)| (*at..*at, new.as_str())).collect();
        c.change(&uri, &changes);
        let said = c.diagnostics(&uri);
        assert!(said.is_empty(), "{name}: {:?}\n{}", said.first(), c.texts[&uri].0);
        c.shut_down();
    });
}

#[test]
fn buttons_for_what_can_run() {
    let text = "proc main() -> i64 { 0 }\nproc test.a() -> Bool { true }\nproc helper() -> i64 { 0 }\nproc test.all(n: i64) -> Bool { true }\nbench \"a b\" { 1 }\nfn main.x() -> i64 { 0 }\n";
    let dir = directory("lens");
    let mut c = Client::start_with(&dir, ALL, r#"{"lint":false,"commands":true}"#, &[]);
    let uri = c.open(&dir.join("a.vow"), text);
    let all = c.request("textDocument/codeLens", &c.about(&uri, "")).expect("lenses");
    let told: Vec<_> = all
        .items()
        .iter()
        .map(|l| {
            let command = l.get("command");
            let what = command.get("arguments").items()[0].clone();
            assert!(what.get("file").as_str().is_some_and(|f| f.ends_with("a.vow")));
            let name = what.get("name").as_str().unwrap_or_default().to_string();
            (text[c.bytes(text, l.get("range"))].to_string(), command.get("command").as_str().expect("a command").to_string(), name)
        })
        .collect();
    let expected =
        [("main", "vow.run", ""), ("test.a", "vow.test", "test.a"), ("test.all", "vow.test", "test.all"), ("\"a b\"", "vow.bench", "a b")];
    assert_eq!(told, expected.map(|(a, b, c)| (a.to_string(), b.to_string(), c.to_string())));
    c.shut_down();
}

const WITH_FINDINGS: &str = "fn f(n: i64) -> i64 {\n  let unused = n *% 3;\n  let other = n *% 4;\n  n + 1\n}\n";

/// The codes of the diagnostics of `uri` once there are as many as `count`.
fn told(c: &mut Client, uri: &str, count: usize) -> Vec<String> {
    for _ in 0..3000 {
        let said = c.diagnostics(uri);
        if said.len() == count {
            return said.iter().map(|d| d.get("code").as_str().expect("a code").to_string()).collect();
        }
        std::thread::sleep(std::time::Duration::from_millis(10));
        // An answer comes after what was said before.
        c.request("textDocument/documentSymbol", &c.about(uri, "")).expect("symbols");
    }
    panic!("not {count}: {:?}", c.diagnostics(uri));
}

#[test]
fn findings_come_after_opening_and_saving() {
    let dir = directory("lint");
    let mut c = Client::start_with(&dir, ALL, "{}", &[]);
    let uri = c.open(&dir.join("a.vow"), WITH_FINDINGS);
    // What the checkers say does not wait for it, and requests are answered on the way.
    assert!(c.request("textDocument/hover", &c.at(&uri, 5, "")).is_ok());
    assert_eq!(told(&mut c, &uri, 2), ["unused-variable", "unused-variable"]);
    let first = c.diagnostics(&uri)[0].clone();
    assert_eq!((first.get("severity").as_int(), first.get("source").as_str()), (Some(2), Some("vow lint")));
    assert_eq!(first.get("tags").items().len(), 1);

    // The fix of one, and that of all.
    let line = c.range(WITH_FINDINGS, &c.bytes(WITH_FINDINGS, first.get("range")));
    let one = c
        .request("textDocument/codeAction", &c.about(&uri, &format!(r#","range":{line},"context":{{"diagnostics":[]}}"#)))
        .expect("actions");
    assert_eq!(one.items().len(), 1);
    let fixed = c.edited(one.items()[0].get("edit"));
    assert_eq!(fixed[&uri], WITH_FINDINGS.replace("  let unused = n *% 3;\n", ""));
    let all = |c: &mut Client, uri: &str| {
        let text = c.texts[uri].0.clone();
        let params =
            c.about(uri, &format!(r#","range":{},"context":{{"diagnostics":[],"only":["source.fixAll"]}}"#, c.range(&text, &(0..0))));
        let all = c.request("textDocument/codeAction", &params).expect("actions");
        all.items()
            .iter()
            .map(|a| (a.get("kind").as_str().expect("a kind").to_string(), c.edited(a.get("edit"))[uri].clone()))
            .collect::<Vec<_>>()
    };
    let clean = "fn f(n: i64) -> i64 {\n  n + 1\n}\n";
    assert_eq!(all(&mut c, &uri), [("source.fixAll.vow".to_string(), clean.to_string())]);

    // They are about one text, and gone with it. Whoever asks to fix all gets the fixes of the new one.
    c.change(&uri, &[(0..0, "// new\n")]);
    assert!(c.diagnostics(&uri).is_empty());
    assert_eq!(all(&mut c, &uri), [("source.fixAll.vow".to_string(), format!("// new\n{clean}"))]);
    c.change(&uri, &[(0..0, "// newer\n")]);
    assert!(c.diagnostics(&uri).is_empty());
    c.notify("textDocument/didSave", &c.about(&uri, ""));
    assert_eq!(told(&mut c, &uri, 2).len(), 2);

    // A text with an error has the error and nothing else, and no fix.
    let text = c.texts[&uri].0.clone();
    let end = text.find("n + 1").expect("it");
    c.change(&uri, &[(end..end + 5, "true")]);
    c.notify("textDocument/didSave", &c.about(&uri, ""));
    assert_eq!(told(&mut c, &uri, 1), ["E2002"]);
    assert!(all(&mut c, &uri).is_empty());
    // The server has the text of the editor, not one that was tried.
    let symbols = c.request("textDocument/documentSymbol", &c.about(&uri, "")).expect("symbols");
    assert_eq!(symbols.items().len(), 1);
    c.shut_down();

    // Not for those who do not want it.
    let mut c = Client::start(&dir, ALL, &[]);
    let uri = c.open(&dir.join("a.vow"), WITH_FINDINGS);
    assert!(c.diagnostics(&uri).is_empty());
    std::thread::sleep(std::time::Duration::from_millis(1500));
    c.request("textDocument/documentSymbol", &c.about(&uri, "")).expect("symbols");
    assert!(c.diagnostics(&uri).is_empty());
    c.shut_down();
}

/// A sum that may not fit can end the program, so no action takes it out. The finding says so.
#[test]
fn no_action_takes_out_what_can_end_the_program() {
    let dir = directory("lint-stops");
    let mut c = Client::start_with(&dir, "{}", r#"{"lint":true}"#, &[]);
    let text = "proc work(n: i64) {\n  let unused = n + n;\n  n * 3;\n  n +% 1;\n  print(1);\n}\n\nproc main() { work(2); }\n";
    let uri = c.open(&dir.join("a.vow"), text);
    let start = |s: &str| text.find(s).expect("it is there");
    let mut asked = |at: usize, only: &str| -> String {
        let params = c.about(&uri, &format!(r#","range":{},"context":{{"diagnostics":[],"only":["{only}"]}}"#, c.range(text, &(at..at))));
        format!("{:?}", c.request("textDocument/codeAction", &params).expect("actions").items())
    };
    let all = asked(0, "source.fixAll");
    assert_eq!(all.matches("newText").count(), 2, "{all}");
    let (unused, product, wraps) =
        (asked(start("unused"), "quickfix"), asked(start("n * 3"), "quickfix"), asked(start("n +%"), "quickfix"));
    assert!(unused.contains("Write `_`") && !unused.contains("Remove it"), "{unused}");
    assert!(product == "[]" && wraps.contains("Remove it"), "{product}\n{wraps}");
    c.shut_down();
}

/// Long functions with something to look at in each line, and one that takes too much work: the server has bounded memory and goes on.
#[test]
fn lint_of_a_long_function_does_not_end_the_server() {
    let dir = directory("lint-long");
    let mut c = Client::start_with(&dir, "{}", r#"{"lint":true}"#, &[]);
    let lines = |n: usize, line: &dyn Fn(usize) -> String| (0..n).map(line).collect::<String>();
    let ifs = |n| {
        let all = lines(n, &|i| format!("  let _y{i} = if {i} < x {{ 1 }} else {{ 2 }};\n"));
        format!("fn f(x: i64) -> i64 {{\n{all}  x\n}}\n")
    };
    for (name, text, found) in [
        ("ones", format!("proc main() {{\n{}}}\n", lines(300, &|_| "  1;\n".into())), true),
        ("ifs", ifs(800), false),
        ("many", format!("proc main() {{\n{}}}\n", lines(2000, &|_| "  1;\n".into())), false),
    ] {
        let uri = c.open(&dir.join(format!("{name}.vow")), &text);
        // The answer needs all that lint finds.
        let params =
            c.about(&uri, &format!(r#","range":{},"context":{{"diagnostics":[],"only":["source.fixAll"]}}"#, c.range(&text, &(0..0))));
        let all = c.request("textDocument/codeAction", &params).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        assert_eq!(all.items().len(), usize::from(found), "{name}");
        c.close(&uri);
    }
    // Where the system says it, the most memory that it ever had.
    let status = std::fs::read_to_string(format!("/proc/{}/status", c.id())).unwrap_or_default();
    if let Some(most) = status.lines().find_map(|l| l.strip_prefix("VmHWM:")) {
        let most: u64 = most.trim().trim_end_matches("kB").trim().parse().expect("a number");
        println!("{most} kB at most");
        assert!(most < 1_000_000, "{most} kB");
    }
    c.shut_down();
}

/// The changes of all fixes are one list in which none overlaps another, and each fix is right alone, too. `Client::edited` looks for overlaps.
#[test]
fn fixes_that_meet() {
    let dir = directory("lint-meet");
    let mut c = Client::start_with(&dir, "{}", r#"{"lint":true}"#, &[]);
    let text = "fn f(x: i64, y: i64) -> i64 { y }\nfn dead() -> i64 { f(x = 0, y = 0) + f(x = 0, y = 0) }\nfn later() -> i64 { dead() } // \u{1f600}\nproc main() { print($\"\u{1f600}{f(x = 1, y = 3)}\"); }\n";
    let uri = c.open(&dir.join("a.vow"), text);
    let asked = |c: &mut Client, at: usize, only: &str| -> Vec<(String, String)> {
        let params = c.about(&uri, &format!(r#","range":{},"context":{{"diagnostics":[],"only":["{only}"]}}"#, c.range(text, &(at..at))));
        let all = c.request("textDocument/codeAction", &params).expect("actions");
        all.items().iter().map(|a| (a.get("title").as_str().expect("a title").to_string(), c.edited(a.get("edit"))[&uri].clone())).collect()
    };
    let used = "fn f(_x: i64, y: i64) -> i64 { y }\nproc main() { print($\"\u{1f600}{f(_x = 1, y = 3)}\"); }\n";
    assert_eq!(asked(&mut c, 0, "source.fixAll"), [("Fix what `vow lint` finds".to_string(), used.to_string())]);
    let alone = text.replace("x: i64", "_x: i64").replace("x = ", "_x = ");
    assert_eq!(asked(&mut c, 5, "quickfix"), [("Begin its name with `_`".to_string(), alone)]);
    // Without `dead` there is no `later`.
    let both = text.split_inclusive('\n').enumerate().filter(|(i, _)| ![1, 2].contains(i)).map(|l| l.1).collect::<String>();
    let dead = text.find("dead").expect("it is there");
    assert_eq!(asked(&mut c, dead, "quickfix"), [("Remove it and what only uses it".to_string(), both)]);
    let later = text.find("later").expect("it is there");
    let one = text.split_inclusive('\n').enumerate().filter(|(i, _)| *i != 2).map(|l| l.1).collect::<String>();
    assert_eq!(asked(&mut c, later, "quickfix"), [("Remove it".to_string(), one)]);
    c.shut_down();
}
