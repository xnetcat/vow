//! `vow lint`: what each rule finds and what its fix makes of it, what has to stay unmentioned, and that a fixed program does
//! what it did.

mod common;
use common::*;

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
use std::time::Duration;

#[path = "lint/limits.rs"]
mod limits;
#[path = "lint/random.rs"]
mod random;

#[derive(Debug)]
struct Ran {
    code: Option<i32>,
    stdout: String,
    stderr: String,
}

fn ran(args: &[&str], dir: &Path) -> Ran {
    ran_for(args, dir, 120)
}

fn ran_for(args: &[&str], dir: &Path, seconds: u64) -> Ran {
    let out =
        run_cmd(Command::new(vow_bin()).args(args).current_dir(dir).env(vow_cli::CACHE_DIR_VAR, cache_dir()), Duration::from_secs(seconds));
    Ran { code: out.status, stdout: out.stdout, stderr: out.stderr }
}

fn lint(dir: &Path, args: &[&str]) -> Ran {
    ran(&[&["lint"], args].concat(), dir)
}

/// `LINE:COL RULE` of all that is found in `text`, and the text with the fixes.
fn linted(tag: &str, text: &str, rules: &str) -> (Vec<String>, String) {
    let dir = TempDir::new(tag);
    std::fs::write(dir.path("a.vow"), text).expect("write");
    let out = lint(&dir.0, &["a.vow", "--rule", rules, "--json"]);
    assert!(out.stderr.is_empty() && out.code == Some(i32::from(out.stdout.contains("\"rule\""))), "{tag}: {out:?}");
    let found = node_json(&out.stdout, "j.findings.map(f => `${f.line}:${f.col} ${f.rule}`).join('\\n')");
    lint(&dir.0, &["a.vow", "--rule", rules, "--fix"]);
    (found.lines().map(String::from).collect(), std::fs::read_to_string(dir.path("a.vow")).expect("read"))
}

/// Each case: a rule, a program, where something is found, and the program after `--fix`.
fn cases(all: &[(&str, &str, &[&str], &str)]) {
    std::thread::scope(|s| {
        for part in 0..3 {
            s.spawn(move || {
                for (n, (rule, text, places, fixed)) in all.iter().enumerate().skip(part).step_by(3) {
                    let (found, now) = linted(&format!("lint-{rule}-{n}"), text, rule);
                    let rules: Vec<&str> = rule.split(',').collect();
                    let places: Vec<String> = places.iter().enumerate().map(|(i, p)| format!("{p} {}", rules[i % rules.len()])).collect();
                    assert_eq!(found, places, "{rule}, case {n}:\n{text}");
                    assert_eq!(now, *fixed, "{rule}, case {n}");
                }
            });
        }
    });
}

#[test]
fn each_rule_finds_and_fixes() {
    cases(&[
        (
            "unused-import",
            "import \"std/vec.vow\";\nimport \"std/text.vow\";\n\nproc main() {\n  print(text.lower_byte('A'));\n}\n",
            &["1:1"],
            "import \"std/text.vow\";\n\nproc main() {\n  print(text.lower_byte('A'));\n}\n",
        ),
        (
            "unused-variable",
            "fn f(a: i64, b: i64) -> i64 { a }\n\nproc tick() -> i64 {\n  print(1);\n  2\n}\n\nproc main() {\n  let x = 3;\n  let y = tick();\n  print(f(1, 2));\n}\n",
            &["1:14", "9:7", "10:7"],
            "fn f(a: i64, _b: i64) -> i64 { a }\n\nproc tick() -> i64 {\n  print(1);\n  2\n}\n\nproc main() {\n  let _ = tick();\n  print(f(1, 2));\n}\n",
        ),
        (
            "unused-field",
            "type P { mk(a: i64, b: i64) }\n\nproc main() {\n  match P.mk(1, 2) { mk(a, b) => print(a) };\n}\n",
            &["4:28"],
            "type P { mk(a: i64, b: i64) }\n\nproc main() {\n  match P.mk(1, 2) { mk(a, _) => print(a) };\n}\n",
        ),
        (
            "unused-declaration",
            "fn b() -> i64 { 1 }\n\n// Nobody.\nfn a() -> i64 { b() }\n\nfn c() -> i64 { 2 }\n\nproc main() { print(c()); }\n",
            &["1:4", "4:4"],
            "fn c() -> i64 { 2 }\n\nproc main() { print(c()); }\n",
        ),
        (
            "ignored-failure",
            "type R { ok(n: i64), failed(why: i64) }\n\nproc ask(n: i64) -> R {\n  print(n);\n  if n < 3 { R.ok(n) } else { R.failed(n) }\n}\n\nproc main() {\n  ask(2);\n  let _ = ask(4);\n}\n",
            &["9:3"],
            "type R { ok(n: i64), failed(why: i64) }\n\nproc ask(n: i64) -> R {\n  print(n);\n  if n < 3 { R.ok(n) } else { R.failed(n) }\n}\n\nproc main() {\n  ask(2);\n  let _ = ask(4);\n}\n",
        ),
        (
            "no-effect",
            "fn f(n: i64) -> i64 { n }\n\nproc g(n: i64) -> i64 {\n  print(n);\n  n\n}\n\nproc main() {\n  f(1);\n  g(2);\n  f(g(3));\n  print(4);\n}\n",
            &["9:3"],
            "fn f(n: i64) -> i64 { n }\n\nproc g(n: i64) -> i64 {\n  print(n);\n  n\n}\n\nproc main() {\n  g(2);\n  f(g(3));\n  print(4);\n}\n",
        ),
        (
            "constant-condition",
            "fn f(n: i64) -> i64 {\n  if 5 < n {\n    if 3 < n { 1 } else { 2 }\n  } else {\n    if 7 < n { 3 } else { 4 }\n  }\n}\n\nproc main() { print(f(1)); }\n",
            &["3:8", "5:8"],
            "fn f(n: i64) -> i64 {\n  if 5 < n {\n    1\n  } else {\n    4\n  }\n}\n\nproc main() { print(f(1)); }\n",
        ),
        (
            "unneeded-fact",
            "fn at(n: i64, ghost low: 0 <= n) -> i64 { n }\n\nproc main() {\n  ghost let a: 1 <= 2 = auto;\n  ghost let b: 0 <= 5 = auto;\n  print(at(5, b));\n}\n",
            &["4:3"],
            "fn at(n: i64, ghost low: 0 <= n) -> i64 { n }\n\nproc main() {\n  ghost let b: 0 <= 5 = auto;\n  print(at(5, b));\n}\n",
        ),
        (
            "needless-copy",
            "proc size(ref s: Str) -> i64 {\n  let copy = Str.clone(s);\n  let n = Str.len(copy) + Str.len(s);\n  Str.drop(copy);\n  n\n}\n\nproc main() { print(size(\"abc\")); }\n",
            &["2:14"],
            "proc size(ref s: Str) -> i64 {\n  let n = Str.len(s) + Str.len(s);\n  n\n}\n\nproc main() { print(size(\"abc\")); }\n",
        ),
        (
            "allocates-in-loop",
            "proc main() {\n  loop (i: i64 = 0) -> Unit {\n    if i < 3 {\n      let s = Str.clone(\"abc\");\n      print(s);\n      Str.drop(s);\n      continue(i + 1)\n    } else {\n      break(Unit.unit)\n    }\n  }\n}\n",
            &["4:15"],
            "proc main() {\n  let s = Str.clone(\"abc\");\n  let result = loop (i: i64 = 0) -> Unit {\n    if i < 3 {\n      print(s);\n      continue(i + 1)\n    } else {\n      break(Unit.unit)\n    }\n  };\n  Str.drop(s);\n  result\n}\n",
        ),
        (
            "could-be-fn",
            "proc twice(n: i64) -> i64 { n + n }\n\nproc says(n: i64) -> i64 {\n  print(n);\n  n\n}\n\nproc main() { print(twice(says(2))); }\n",
            &["1:6"],
            "fn twice(n: i64) -> i64 { n + n }\n\nproc says(n: i64) -> i64 {\n  print(n);\n  n\n}\n\nproc main() { print(twice(says(2))); }\n",
        ),
        (
            "may-wrap",
            "fn f(n: i64) -> i64 { n + 1 }\n\nfn g(n: i64) -> i64 where n < 100 { n + 1 }\n\nfn h(n: i64) -> i64 { if 0 < n && n < 100 { n * n } else { 0 } }\n\nproc main() { print(f(1) - g(2)); }\n",
            &["1:23"],
            "fn f(n: i64) -> i64 { n + 1 }\n\nfn g(n: i64) -> i64 where n < 100 { n + 1 }\n\nfn h(n: i64) -> i64 { if 0 < n && n < 100 { n * n } else { 0 } }\n\nproc main() { print(f(1) - g(2)); }\n",
        ),
        (
            "condition-may-wrap",
            "type Stay { stay(start: i64, nights: i64) where 0 < nights && start + nights <= 365 }\n\ntype Safe { safe(start: i64, nights: i64) where start in 0..366 && nights in 1..366 && start + nights <= 365 }\n\ntype Even = i64 where self * 2 < 10 && self in 0..9;\n\ntype Far = i64 where 3 < self - 5;\n\nproc main() {}\n",
            &["1:63", "7:26"],
            "type Stay { stay(start: i64, nights: i64) where 0 < nights && start + nights <= 365 }\n\ntype Safe { safe(start: i64, nights: i64) where start in 0..366 && nights in 1..366 && start + nights <= 365 }\n\ntype Even = i64 where self * 2 < 10 && self in 0..9;\n\ntype Far = i64 where 3 < self - 5;\n\nproc main() {}\n",
        ),
        // What can end the program stays: a sum that nothing shows to fit, in the value or in a function.
        (
            "no-effect",
            "fn far(n: i64) -> i64 { n + n }\n\nfn app(f: i64 -> i64, n: i64) -> i64 { f(n) }\n\nproc p(n: i64, k: i64) {\n  n + 1;\n  let _ = 3 * n;\n  far(n);\n  app(far, n);\n  app(fn(i) => i - n, n);\n  app(fn(i) => i, n);\n  n +% 1;\n  if k in 0..9 { k + 1; print(k) };\n}\n\nproc main() { p(2, 0); }\n",
            &["6:3", "7:11", "8:3", "9:3", "10:3", "11:3", "12:3", "13:18"],
            "fn far(n: i64) -> i64 { n + n }\n\nfn app(f: i64 -> i64, n: i64) -> i64 { f(n) }\n\nproc p(n: i64, k: i64) {\n  n + 1;\n  let _ = 3 * n;\n  far(n);\n  app(far, n);\n  app(fn(i) => i - n, n);\n  if k in 0..9 { print(k) };\n}\n\nproc main() { p(2, 0); }\n",
        ),
        (
            "unused-variable",
            "fn far(n: i64) -> i64 { n + n }\n\nfn app(f: i64 -> i64, n: i64) -> i64 { f(n) }\n\nproc p(n: i64, k: i64) {\n  let a = far(n);\n  let b = app(fn(i) => i, n);\n  let c = if n < 2 { n + n } else { 0 };\n  let d = if n < 2 { n } else { 0 };\n  print(k);\n}\n\nproc main() { p(2, 0); }\n",
            &["6:7", "7:7", "8:7", "9:7"],
            "fn far(n: i64) -> i64 { n + n }\n\nfn app(f: i64 -> i64, n: i64) -> i64 { f(n) }\n\nproc p(n: i64, k: i64) {\n  let _ = far(n);\n  let _ = if n < 2 { n + n } else { 0 };\n  print(k);\n}\n\nproc main() { p(2, 0); }\n",
        ),
        (
            "constant-condition",
            "fn far(n: i64) -> i64 { n + n }\n\nfn app(f: i64 -> i64, n: i64) -> i64 { f(n) }\n\nproc p(n: i64, k: i64) {\n  if n + k == n + k { print(1) } else { print(2) }\n  if n +% k == n +% k { print(1) } else { print(2) }\n}\n\nproc main() { p(2, 0); }\n",
            &["6:6", "7:6"],
            "fn far(n: i64) -> i64 { n + n }\n\nfn app(f: i64 -> i64, n: i64) -> i64 { f(n) }\n\nproc p(n: i64, k: i64) {\n  if n + k == n + k { print(1) } else { print(2) }\n  print(1)\n}\n\nproc main() { p(2, 0); }\n",
        ),
        (
            "allocates-in-loop",
            "fn far(n: i64) -> i64 { n + n }\n\nfn app(f: i64 -> i64, n: i64) -> i64 { f(n) }\n\nproc p(n: i64, k: i64) {\n  for i in 0..k {\n    let s = std.push_i64(Str.clone(\"a\"), n + n);\n    let t = std.push_i64(Str.clone(\"a\"), n);\n    print(s);\n    print(t);\n    Str.drop(s);\n    Str.drop(t);\n  };\n}\n\nproc main() { p(2, 0); }\n",
            &["7:13", "8:13"],
            "fn far(n: i64) -> i64 { n + n }\n\nfn app(f: i64 -> i64, n: i64) -> i64 { f(n) }\n\nproc p(n: i64, k: i64) {\n  let t = std.push_i64(Str.clone(\"a\"), n);\nfor i in 0..k {\n    let s = std.push_i64(Str.clone(\"a\"), n + n);\n    print(s);\n    print(t);\n    Str.drop(s);\n  };\nStr.drop(t);\n}\n\nproc main() { p(2, 0); }\n",
        ),
        (
            "unused-allow",
            "// lint: allow unused-variable: the interface asks for it\nfn f(a: i64, b: i64) -> i64 { a + b }\n\nproc main() { print(f(1, 2)); }\n",
            // The other rule has to be looked for, too, to know that.
            &[],
            "// lint: allow unused-variable: the interface asks for it\nfn f(a: i64, b: i64) -> i64 { a + b }\n\nproc main() { print(f(1, 2)); }\n",
        ),
    ]);
}

/// The same rules in a `for`, with refinement types, ranges and `with`.
#[test]
fn short_forms_have_the_same_rules() {
    let vec = "import \"std/vec.vow\";\n\n";
    let each = |head: &str| {
        format!("{vec}proc f(ref v: vec.Vec(i64), n: i64) {{\n  print(vec.len(v) + n);\n  {head} {{ print(1) }}\n}}\n\nproc main() {{\n  let v = vec.push(vec.new(i64), 7);\n  f(v, 2);\n  vec.drop(v);\n}}\n")
    };
    let (numbers, elements) = (each("for i in 0..n"), each("for x in v"));
    let clone = "proc main() {\n  for i in 0..3 with n: i64 = 0 {\n    let s = Str.clone(\"abc\");\n    print(s);\n    Str.drop(s);\n    n + i\n  };\n  print(1);\n}\n";
    let once = "proc main() {\n  let s = Str.clone(\"abc\");\nfor i in 0..3 with n: i64 = 0 {\n    print(s);\n    n + i\n  };\nStr.drop(s);\n  print(1);\n}\n";
    let month = "type Month = i64 where 1 <= self && self <= 12;\n\n";
    let known = format!("{month}fn f(m: Month) -> i64 {{\n  if m in 0..=12 {{ 1 }} else {{ 2 }}\n}}\n\nproc main() {{ print(f(3)); }}\n");
    let short = format!("{month}fn f(m: Month) -> i64 {{\n  1\n}}\n\nproc main() {{ print(f(3)); }}\n");
    let changed = "type P { p(x: i64, y: i64) }\n\nproc f(a: P) -> P { a with { x = a.y } }\n\nproc main() {\n  f(P.p(1, 2)).x;\n  print(f(P.p(1, 2)).x);\n}\n";
    cases(&[
        ("unused-variable", &numbers, &["5:7"], &numbers.replace("for i", "for _")),
        ("unused-variable", &elements, &["5:7"], &elements.replace("for x", "for _")),
        ("allocates-in-loop", clone, &["3:13"], once),
        ("constant-condition", &known, &["4:6"], &short),
        ("could-be-fn", changed, &["3:6"], &changed.replace("proc f", "fn f")),
        ("unused-declaration", &format!("{month}proc main() {{}}\n"), &["1:6"], "proc main() {}\n"),
    ]);
    for text in [
        // The variable is used, in the body or in what holds before each round.
        &each("for i in 0..n").replace("print(1)", "print(i)"),
        &each("for x in v").replace("print(1)", "print(x)"),
        "proc main() {\n  let n = for i in 0..3 with n: i64 = 0 where n == i { n + 1 };\n  print(n);\n}\n",
        // What is made depends on the round, on the element and on what the round is given.
        "proc main() {\n  for i in 0..3 {\n    let s = $\"{i}\";\n    print(s);\n    Str.drop(s);\n  }\n}\n",
        "proc main() {\n  let n = for _ in 0..3 with n: i64 = 0 {\n    let s = $\"{n}\";\n    print(s);\n    Str.drop(s);\n    n + 1\n  };\n  print(n);\n}\n",
        &format!("{vec}proc main() {{\n  let v = vec.push(vec.new(i64), 7);\n  for x in v {{\n    let s = $\"{{x}}\";\n    print(s);\n    Str.drop(s);\n  }};\n  vec.drop(v);\n}}\n"),
    ] {
        let (found, now) = linted(&format!("lint-short-{}", text.len()), text, "unused-variable,allocates-in-loop");
        assert!(found.is_empty() && now == *text, "{found:?}\n{now}");
    }
}

/// A call of C does something, whatever becomes of its result, and what C gives back has names for the reader. A binding
/// that nothing uses stays: they are often declared for a whole library.
#[test]
fn functions_of_c() {
    let dir = TempDir::new("lint-c");
    std::fs::write(dir.path("vow.pkg"), "package t\nversion 0.1.0\nffi\n").expect("write");
    let text = "extern \"C\" proc t.pid() -> c.int = \"c\" \"getpid\";\n\nextern \"C\" proc t.parts(x: c.double, whole: c.out(c.double), e: c.out(c.int)) -> c.double = \"m\" \"parts\";\n\nextern \"C\" proc t.spare(n: c.int) -> c.int = \"c\" \"abs\";\n\nproc own() -> i64 { t.pid() }\n\nproc main() {\n  t.pid();\n  let p = t.pid();\n  print(own());\n  let r = t.parts(1.5);\n  print(r.e);\n}\n";
    std::fs::write(dir.path("a.vow"), text).expect("write");
    let out = lint(&dir.0, &["a.vow", "--rule", "all", "--fix"]);
    assert!(out.stderr.is_empty(), "{out:?}");
    let now = std::fs::read_to_string(dir.path("a.vow")).expect("read");
    assert_eq!(now, text.replace("let p =", "let _ ="), "{out:?}");
}

/// Constants, tables and arguments with a name.
#[test]
fn constants_and_named_arguments() {
    let two = "const LIMIT: i64 = 4;\n\nconst app.name: Str = \"vow\";\n\n";
    cases(&[
        (
            "unused-declaration",
            &format!("import \"std/vec.vow\";\n\n{two}// Nobody.\nconst PRIMES: vec.Table(i64, _) = [2, 3];\n\nproc main() {{ print(LIMIT + Str.len(app.name)); }}\n"),
            &["8:7"],
            &format!("import \"std/vec.vow\";\n\n{two}proc main() {{ print(LIMIT + Str.len(app.name)); }}\n"),
        ),
        (
            "needless-copy",
            &format!("{two}proc main() {{\n  let s = Str.clone(app.name);\n  print(s);\n  Str.drop(s);\n  print(LIMIT);\n}}\n"),
            &["6:11"],
            &format!("{two}proc main() {{\n  print(app.name);\n  print(LIMIT);\n}}\n"),
        ),
        ("no-effect", &format!("{two}proc main() {{\n  LIMIT;\n  print(app.name);\n}}\n"), &["6:3"], &format!("{two}proc main() {{\n  print(app.name);\n}}\n")),
        // The name goes with its parameter, also in the function itself, and a named argument uses nothing of that name.
        (
            "unused-variable",
            "fn f(n: i64, by: i64) -> i64 decreases n { if n <= 0 { 0 } else { f(n - 1, by = 2) } }\n\nproc main() {\n  let by = 3;\n  print(f(2, by = 5));\n}\n",
            &["1:14", "4:7"],
            "fn f(n: i64, _by: i64) -> i64 decreases n { if n <= 0 { 0 } else { f(n - 1, _by = 2) } }\n\nproc main() {\n  print(f(2, _by = 5));\n}\n",
        ),
        // The call is in a declaration that goes.
        (
            "unused-variable,unused-declaration",
            "fn f(n: i64) -> i64 { 1 }\n\nfn old() -> i64 { f(n = 2) }\n\nproc main() { print(f(n = 1)); }\n",
            &["1:6", "3:4"],
            "fn f(_n: i64) -> i64 { 1 }\n\nproc main() { print(f(_n = 1)); }\n",
        ),
        ("constant-condition", "proc main() {\n  if 2 < 1 { print(5) } else { };\n  print(6);\n}\n", &["2:6"], "proc main() {\n  print(6);\n}\n"),
    ]);
    // A setting says itself what it is, and a variable of its name is another matter.
    let loud = "const LOUD: Bool = false;\n\nproc main() { if LOUD { print(1) } else { print(2) } }\n";
    assert_eq!(linted("lint-setting", loud, "constant-condition"), (Vec::new(), loud.to_string()));
    let hidden = "const LOUD: Bool = false;\n\nproc main() {\n  let LOUD = 1 < 2;\n  if LOUD { print(1) } else { print(2) }\n}\n";
    assert_eq!(linted("lint-hidden", hidden, "constant-condition").0, ["5:6 constant-condition"]);
}

/// What is found in a declaration goes with it: a fix there would land in the next one.
#[test]
fn a_declaration_goes_with_what_is_found_in_it() {
    let rest = "fn sure(n: i64) -> i64 { n }\n\nproc main() { print(sure(4)); }\n";
    let text = format!("fn gone(m: i64) -> i64 {{ 1 }}\n\n{rest}");
    let (found, now) = linted("lint-gone", &text, "unused-declaration,unused-variable");
    assert_eq!((found, now.as_str()), (vec!["1:4 unused-declaration".to_string()], rest));
    // A comment that allows nothing goes, too. A declaration that a comment allows stays, and what it uses, with what is found there.
    let text = format!("fn gone(m: i64) -> i64 {{\n  // lint: allow no-effect\n  m\n}}\n\n{rest}");
    assert_eq!(linted("lint-gone-allow", &text, "all").1, rest);
    let text = format!("fn two() -> i64 {{ 2 }}\n\n// lint: allow unused-declaration\nfn kept(m: i64) -> i64 {{ two() }}\n\n{rest}");
    let (found, now) = linted("lint-gone-kept", &text, "unused-declaration,unused-variable");
    assert_eq!((found, now), (vec!["4:9 unused-variable".to_string()], text.replace("(m:", "(_m:")));
    // The other findings stay, and both fixes are made at once.
    let text = format!("fn gone(m: i64) -> i64 {{ 1 }}\n\nfn one(k: i64) -> i64 {{ 1 }}\n\n{}", rest.replace("sure(4)", "sure(one(4))"));
    let (found, now) = linted("lint-gone-two", &text, "unused-declaration,unused-variable");
    assert_eq!(found, ["1:4 unused-declaration", "3:8 unused-variable"]);
    assert_eq!(now, text["fn gone(m: i64) -> i64 { 1 }\n\n".len()..].replace("(k:", "(_k:"));
}

/// Nothing of this may be reported: it is needed, or the change would make another program of it.
#[test]
fn what_is_needed_stays() {
    let reply = "type R { ok(n: i64), failed(why: i64) }\n\nproc ask(n: i64) -> R {\n  print(n);\n  R.ok(n)\n}\n\n";
    let silent = |rule: &str, text: &str| {
        let (found, now) = linted(&format!("lint-stays-{rule}-{}", text.len()), text, rule);
        assert!(found.is_empty(), "{rule}: {found:?}\n{text}");
        assert_eq!(now, text);
    };
    let all: &[(&str, String)] = &[
        // The condition prints.
        ("constant-condition", "proc main() { if ({ print(1); true }) { print(2) } else { print(3) } }\n".into()),
        ("constant-condition", "fn f(n: i64) -> i64 { if n < 8 { 8 } else { n } }\n\nfn g(n: i64) -> i64 { if n < 9 { 9 } else { f(n) } }\n\nproc main() { print(g(1)); }\n".into()),
        // The original is gone, or another variable has its name, where the copy is read.
        ("needless-copy", "proc f(s: Str) {\n  let c = Str.clone(s);\n  Str.drop(s);\n  print(c);\n  Str.drop(c);\n}\n\nproc main() { f(Str.clone(\"a\")); }\n".into()),
        ("needless-copy", "proc f(ref s: Str) {\n  let c = Str.clone(s);\n  let s = Str.clone(\"other\");\n  print(c);\n  print(s);\n  Str.drop(c);\n  Str.drop(s);\n}\n\nproc main() { f(\"a\"); }\n".into()),
        // Another value in each round, one that a proc makes, and one that few rounds need.
        ("allocates-in-loop", "proc main() {\n  loop (i: i64 = 0) -> Unit {\n    if i < 3 {\n      let s = $\"{i}\";\n      print(s);\n      Str.drop(s);\n      continue(i + 1)\n    } else {\n      break(Unit.unit)\n    }\n  }\n}\n".into()),
        ("allocates-in-loop", "proc make() -> Str {\n  print(1);\n  Str.clone(\"a\")\n}\n\nproc main() {\n  loop (i: i64 = 0) -> Unit {\n    if i < 3 {\n      let s = make();\n      print(s);\n      Str.drop(s);\n      continue(i + 1)\n    } else {\n      break(Unit.unit)\n    }\n  }\n}\n".into()),
        ("allocates-in-loop", "proc main() {\n  loop (i: i64 = 0) -> Unit {\n    if i == 7 {\n      let s = Str.clone(\"seven\");\n      print(s);\n      Str.drop(s);\n      continue(i + 1)\n    } else {\n      if i < 9 { continue(i + 1) } else { break(Unit.unit) }\n    }\n  }\n}\n".into()),
        ("ignored-failure", format!("{reply}proc main() {{\n  let _ = ask(1);\n  match ask(2) {{ ok(n) => print(n), failed(_) => {{}} }};\n}}\n")),
        // Without an end it is no `fn`, and what is given where a proc is asked for stays one.
        ("could-be-fn", "proc spin(n: i64) -> i64 { loop (i: i64 = n) -> i64 { if i == 0 { break(i) } else { continue(i - 2) } } }\n\nproc main() { print(spin(4)); }\n".into()),
        // `auto` does not find the lemma that says more.
        ("unneeded-fact", "type Steps { done, step(at: i64, rest: Steps) }\n\nfn count(s: Steps) -> i64 {\n  match s {\n    done => 0,\n    step(_, r) => count(r) + 1,\n  }\n}\n\nfn onto(s: Steps, t: Steps) -> Steps {\n  match s {\n    done => t,\n    step(a, r) => onto(r, Steps.step(a, t)),\n  }\n}\n\nfn both(s: Steps, t: Steps) -> Eq(i64, count(onto(s, t)), count(s) + count(t)) { auto }\n\nfn turned(s: Steps) -> Eq(i64, count(onto(s, Steps.done)), count(s)) {\n  ghost let _ = both(s, Steps.done);\n  auto\n}\n\nproc main() {\n  print(count(Steps.step(1, Steps.done)));\n}\n".into()),
        ("unused-variable", "fn f(_a: i64, b: i64) -> i64 { b }\n\nfn at(n: i64, ghost low: 0 <= n) -> i64 { n }\n\nfn apply(g: (x: i64) -> i64) -> i64 { g(1) }\n\nfn one(n: i64) -> i64 { 1 }\n\nproc main() { print(f(1, 2) + at(3, auto) + apply(one) + apply(fn(x) => 2)); }\n".into()),
        ("unused-declaration", "fn a() -> i64 { 1 }\n\nfn b() -> i64 { 2 }\n\nproc test.a() -> Bool { a() == 1 }\n\nexport proc c() -> i64 { b() }\n\nproc main() {}\n".into()),
        // Nothing starts here: all of it is for others.
        ("unused-declaration,could-be-fn", "proc a() -> i64 { 1 }\n".into()),
    ];
    std::thread::scope(|s| {
        for part in 0..3 {
            s.spawn(move || all.iter().skip(part).step_by(3).for_each(|(rule, text)| silent(rule, text)));
        }
    });
}

/// With every fix, and what those make room for, an example prints what it printed.
#[test]
fn a_fixed_program_does_what_it_did() {
    std::thread::scope(|s| {
        for name in ["prices", "seats", "wrap", "word_index"] {
            s.spawn(move || {
                let dir = TempDir::new(&format!("lint-{name}"));
                std::fs::copy(root().join(format!("examples/{name}.vow")), dir.path("a.vow")).expect("copy");
                let before = ran(&["run", "a.vow"], &dir.0);
                let text = std::fs::read_to_string(dir.path("a.vow")).expect("read");
                // With something for it to do.
                let more = text.replace(
                    "proc main() {\n",
                    "proc main() {\n  ghost let _: 1 <= 2 = auto;\n  if 2 < 1 { print(5) } else { print(6) };\n  let extra = 7;\n",
                );
                assert_ne!(more, text, "{name}");
                std::fs::write(dir.path("a.vow"), more).expect("write");
                let out = lint(&dir.0, &["a.vow", "--rule", "all", "--fix"]);
                assert!(out.stdout.contains(" fixed"), "{name}: {out:?}");
                let now = std::fs::read_to_string(dir.path("a.vow")).expect("read");
                assert!(!now.contains("extra = 7") && !now.contains("2 < 1") && !now.contains("1 <= 2"), "{now}");
                let after = ran(&["run", "a.vow"], &dir.0);
                assert_eq!((after.code, after.stdout), (before.code, format!("6{}", before.stdout)), "{name}");
            });
        }
    });
}

#[test]
fn a_package_comments_and_json() {
    let dir = TempDir::new("lint-package");
    let put = |name: &str, text: &str| std::fs::write(dir.path(name), text).expect("write");
    put("vow.pkg", "package app\nversion 0.1.0\n");
    // Nothing in the package uses `app.spare`, but another package can. `helper` is used in the other file as a proc.
    put("app.vow", "fn app.spare() -> i64 { 1 }\n\nproc app.run(f: proc(x: i64) -> i64) -> i64 { f(1) }\n");
    put(
        "main.vow",
        "// lint: allow unused-variable: a sample\n\nimport \"app.vow\";\n\nfn f(a: i64, b: i64) -> i64 { a }\n\n// lint: allow no-effect, unused-declaration\nproc g() { f(1, 2); }\n\nproc main() {\n  f(3, 4); // lint: allow no-effect: to show it\n  f(5, 6);\n  print(app.run(proc(n) => n));\n}\n",
    );
    let out = lint(&dir.0, &["--json"]);
    let got =
        node_json(&out.stdout, "JSON.stringify([j.ok, j.findings.map(f => [f.file, f.line, f.rule, f.fix.title, f.fix.edits.length])])");
    assert_eq!((got.trim(), out.code), (r#"[false,[["main.vow",12,"no-effect","Remove it",1]]]"#, Some(1)));
    assert_eq!(lint(&dir.0, &["--fix"]).code, Some(0));
    let clean = lint(&dir.0, &[]);
    assert_eq!((clean.stdout.trim(), clean.code), ("nothing found in 2 files", Some(0)));

    put("bad.vow", "proc main() { f( }\n");
    let before = std::fs::read_to_string(dir.path("main.vow")).expect("read");
    let bad = lint(&dir.0, &["--fix"]);
    assert!(bad.code == Some(1) && bad.stderr.contains("bad.vow does not check, and only what checks is looked at"), "{bad:?}");
    assert_eq!(std::fs::read_to_string(dir.path("main.vow")).expect("read"), before);
    for (args, says) in [
        (&["--rule", "nothing"][..], "there is no rule `nothing`"),
        (&["--rule"], "missing value"),
        (&["--loud"], "unknown option `--loud`"),
        (&["none.vow"], "cannot read none.vow"),
    ] {
        let out = lint(&dir.0, args);
        assert!(out.code == Some(2) && out.stderr.contains(says), "{args:?}: {out:?}");
    }
    put("main.vow", "// lint: allow no-effect, unused-varable\nproc main() {}\n");
    let out = lint(&dir.0, &["main.vow"]);
    assert!(
        out.stdout.contains("nothing here is a case of `no-effect`") && out.stdout.contains("there is no rule `unused-varable`"),
        "{out:?}"
    );
}

/// What `a.vow` in `dir` prints, and how it ends.
fn printed(dir: &TempDir) -> (Option<i32>, String) {
    let out = ran(&["run", "a.vow"], &dir.0);
    assert!(out.stderr.is_empty(), "{}\n{}", out.stderr, std::fs::read_to_string(dir.path("a.vow")).expect("read"));
    (out.code, out.stdout)
}

/// Fixes that would make a name mean something else, change the order of what happens, or take out what does something. The program after
/// `--fix` does the same, with the rules that run by default and with all.
#[test]
fn a_fix_captures_nothing() {
    let all: &[(&str, &str)] = &[
        ("used before it in the round", "proc f(ref b: Str) {\n  loop (i: i64 = 0) -> Unit {\n    if i < 2 {\n      print(b);\n      let b = Str.concat(\"in\", \"ner\");\n      print(b);\n      Str.drop(b);\n      continue(i + 1)\n    } else { break(Unit.unit) }\n  }\n}\nproc main() { f(\"outer\"); }\n"),
        ("used in a start value", "proc f(ref b: Str) {\n  loop (i: i64 = Str.len(b)) -> Unit {\n    if i < 7 {\n      let b = Str.concat(\"in\", \"ner\");\n      print(b);\n      Str.drop(b);\n      continue(i + 1)\n    } else { break(Unit.unit) }\n  }\n}\nproc main() { f(\"abcd\"); }\n"),
        ("used in the bounds", "proc f(ref b: Str) {\n  for i in 0..Str.len(b) {\n    let b = Str.concat(\"in\", \"ner\");\n    print(b);\n    print(i);\n    Str.drop(b);\n  };\n}\nproc main() { f(\"ab\"); }\n"),
        ("used behind the loop", "proc f(ref b: Str) {\n  for i in 0..2 {\n    let b = Str.concat(\"in\", \"ner\");\n    print(b);\n    print(i);\n    Str.drop(b);\n  };\n  print(b);\n}\nproc main() { f(\"abcd\"); }\n"),
        ("freed with an effect", "type P : Own { p(n: i64, s: Str) }\nproc P.drop(a: P) { print(77); match a { p(_, s) => Str.drop(s) } }\nproc main() {\n  for i in 0..2 {\n    let a = P.p(1, Str.clone(\"x\"));\n    print(a.n + i);\n    P.drop(a);\n  }\n}\n"),
        ("a parameter with the name", "proc pick(_x: i64, x: i64) -> i64 {\n  print(0);\n  _x\n}\nproc main() { print(pick(1, 2)); }\n"),
        ("a parameter with the name, called by name", "proc pick(_x: i64, x: i64, __x: i64) -> i64 {\n  print(0);\n  _x + __x\n}\nproc main() { print(pick(_x = 1, x = 2, __x = 3)); }\n"),
        ("a variable with the name", "proc pick(x: i64, y: i64) -> i64 {\n  print(0);\n  let _x = 5;\n  y + _x\n}\nproc main() { print(pick(1, 2)); }\n"),
        ("a function with the name", "fn _x() -> i64 { 7 }\nproc pick(x: i64) -> i64 {\n  print(0);\n  _x()\n}\nproc main() { print(pick(1)); }\n"),
        ("a branch that needs its braces", "fn f(a: i64, b: i64) -> i64 { 10 - if 1 < 2 { a - b } else { 0 } }\nproc main() {\n  print(f(5, 2));\n  let a = 2;\n  let b = 3;\n  print(4 * (if 1 < 2 { a + b } else { 0 }));\n}\n"),
        ("a branch with a variable", "proc main() {\n  let x = 1;\n  if 1 < 2 {\n    let\n      x = 5;\n    print(x);\n  };\n  print(x);\n}\n"),
        ("a condition with an effect", "proc p() -> Bool {\n  print(9);\n  true\n}\nproc main() { if p() || true { print(1) } else { print(2) } }\n"),
        ("a copy that is none", "type P : Own { p(n: i64, s: Str) }\nfn P.clone(ref a: P) -> P { match a { p(n, s) => P.p(n + 1, Str.clone(s)) } }\nfn P.drop(a: P) -> Unit { match a { p(_, s) => Str.drop(s) } }\nproc f(ref a: P) {\n  let b = P.clone(a);\n  print(b.n);\n  P.drop(b);\n}\nproc main() {\n  let a = P.p(1, Str.clone(\"x\"));\n  f(a);\n  P.drop(a);\n}\n"),
        ("a copy of what is hidden", "proc f(ref a: Str) {\n  let b = Str.clone(a);\n  let a = 5;\n  print(b);\n  print(a);\n  Str.drop(b);\n}\nproc main() { f(\"in\"); }\n"),
        ("fields that change places", "type P { p(a: i64, b: i64) }\nproc main() {\n  let b = 9;\n  let p = P.p(1, 2);\n  match p { p(b, a) => print(a) };\n  print(b);\n}\n"),
        ("a fact that hides a variable", "proc main() {\n  let h = 1;\n  ghost let h = 2;\n  let k = 5;\n  print(k);\n}\n"),
        ("a comment in a text", "proc main() {\n  print(\"// lint: allow no-effect\"); // lint: allow no-effect\n  print(1);\n}\n"),
    ];
    std::thread::scope(|s| {
        for part in 0..4 {
            s.spawn(move || {
                for (n, (what, text)) in all.iter().enumerate().skip(part).step_by(4) {
                    for more in [&[][..], &["--rule", "all"]] {
                        let dir = TempDir::new(&format!("lint-capture-{n}-{}", more.len()));
                        std::fs::write(dir.path("a.vow"), text).expect("write");
                        let before = printed(&dir);
                        assert!(!before.1.is_empty(), "{what}");
                        let out = lint(&dir.0, &[&["a.vow", "--fix"], more].concat());
                        assert!(out.stderr.is_empty(), "{what}: {out:?}");
                        assert_eq!(printed(&dir), before, "{what}: {}", std::fs::read_to_string(dir.path("a.vow")).expect("read"));
                    }
                }
            });
        }
    });
}

/// Examples and the test programs of the library, with procs whose names hide each other and that have something for every rule: after
/// `--fix` they print the same, and the tests pass. `SEED` is for others than these.
#[test]
fn random_programs_do_the_same_after_a_fix() {
    let mut programs: Vec<String> =
        ["prices", "seats", "wrap", "word_index", "generic", "records", "run_length", "strings", "links", "tokens", "gate", "inventory"]
            .map(|name| format!("examples/{name}.vow"))
            .into();
    programs.extend(
        ["sums", "deque", "trie", "intset", "path", "semver", "lru", "diff"].map(|name| format!("crates/cli/tests/std/{name}.vow")),
    );
    let first: u64 = std::env::var("SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(1);
    let fixed = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|s| {
        for part in 0..4 {
            let (fixed, programs) = (&fixed, &programs);
            s.spawn(move || {
                for (n, name) in programs.iter().enumerate().skip(part).step_by(4) {
                    let text = std::fs::read_to_string(root().join(name)).expect("read");
                    // Those of the library have only tests.
                    let tested = !text.contains("proc main()");
                    let text = if tested { text + "\nproc main() {}\n" } else { text };
                    let (procs, calls) = random::Maker::new(first + n as u64).procs(3);
                    let at = text.find("proc main()").and_then(|i| Some(i + text[i..].find('{')? + 1)).expect("a `main`");
                    let dir = TempDir::new(&format!("lint-random-{n}"));
                    let main = text.find("proc main()").expect("a `main`");
                    let whole = format!("{}{procs}\n{}\n{calls}{}", &text[..main], &text[main..at], &text[at..]);
                    std::fs::write(dir.path("a.vow"), &whole).expect("write");
                    let before = printed(&dir);
                    let out = lint(&dir.0, &["a.vow", "--fix", "--rule", "all"]);
                    assert!(out.stderr.is_empty(), "{name}, seed {first} + {n}: {out:?}\n{whole}");
                    let count = out.stdout.lines().find_map(|l| l.strip_prefix("a.vow: ")?.strip_suffix(" fixed")?.parse::<usize>().ok());
                    fixed.fetch_add(count.unwrap_or(0), std::sync::atomic::Ordering::SeqCst);
                    let now = std::fs::read_to_string(dir.path("a.vow")).expect("read");
                    assert!(printed(&dir) == before, "{name}, seed {first} + {n}:\n{whole}\nis now\n{now}");
                    if tested {
                        let out = ran(&["test", "a.vow"], &dir.0);
                        assert!(out.code == Some(0), "{name}, seed {first} + {n}: {out:?}\n{now}");
                    }
                }
            });
        }
    });
    let fixed = fixed.into_inner();
    println!("{fixed} fixes in {} programs", programs.len());
    assert!(fixed > 100, "{fixed}");
}

/// Whether a sum fits decides whether the program goes on: after `--fix` it still ends where it did. `SEED` is for others than these.
#[test]
fn a_fix_leaves_what_can_end_the_program() {
    let first: u64 = std::env::var("SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(1);
    let (fixed, ended, all) = (AtomicUsize::new(0), AtomicUsize::new(0), AtomicUsize::new(0));
    std::thread::scope(|s| {
        for part in 0..4 {
            let (fixed, ended, all) = (&fixed, &ended, &all);
            s.spawn(move || {
                let seed = first + part;
                let dir = TempDir::new(&format!("lint-limits-{part}"));
                let mut procs = limits::procs(seed, 24);
                // A sum of numbers that never fits is an error (`E1150`): without that proc.
                let text = loop {
                    let text = limits::program(&procs);
                    std::fs::write(dir.path("a.vow"), &text).expect("write");
                    let out = ran(&["check", "a.vow"], &dir.0);
                    let errors = format!("{}{}", out.stdout, out.stderr);
                    let lines = errors.lines().filter_map(|l| l.strip_prefix("a.vow:")?.split(':').next()?.parse::<usize>().ok());
                    let wrong: Vec<usize> = lines
                        .filter_map(|l| {
                            let before: Vec<&str> = text.lines().take(l).collect();
                            before.iter().rev().find(|l| l.starts_with("proc "))?.strip_prefix("proc p")?.split('(').next()?.parse().ok()
                        })
                        .collect();
                    if out.code == Some(0) {
                        break text;
                    }
                    let count = procs.len();
                    procs.retain(|p| !wrong.contains(&p.0));
                    assert!(procs.len() < count, "seed {seed}: {errors}\n{text}");
                };
                assert!(procs.len() >= 12, "seed {seed}: only {} procs check", procs.len());
                let run = |name: &str| -> Vec<(Option<i32>, String, bool)> {
                    let built = ran(&["build", "a.vow", "-o", name], &dir.0);
                    assert_eq!(built.code, Some(0), "seed {seed}: {built:?}");
                    let mut out = Vec::new();
                    for (p, _) in &procs {
                        for v in 0..limits::VALUES.len() {
                            let mut c = Command::new(dir.path(name));
                            let one = run_cmd(c.args([p.to_string(), v.to_string()]), Duration::from_secs(60));
                            out.push((one.status, one.stdout, one.stderr.contains("does not fit into an `i64`")));
                        }
                    }
                    out
                };
                let before = run("before");
                let out = lint(&dir.0, &["a.vow", "--fix", "--rule", "all"]);
                let now = std::fs::read_to_string(dir.path("a.vow")).expect("read");
                assert!(out.stderr.is_empty(), "seed {seed}: {out:?}\n{text}");
                let count = out.stdout.lines().find_map(|l| l.strip_prefix("a.vow: ")?.strip_suffix(" fixed")?.parse::<usize>().ok());
                for (i, (old, new)) in before.iter().zip(run("after")).enumerate() {
                    let (p, v) = (procs[i / limits::VALUES.len()].0, limits::VALUES[i % limits::VALUES.len()]);
                    assert_eq!(*old, new, "seed {seed}, p{p}{v:?}:\n{text}\nis now\n{now}");
                }
                fixed.fetch_add(count.unwrap_or(0), SeqCst);
                ended.fetch_add(before.iter().filter(|b| b.2).count(), SeqCst);
                all.fetch_add(before.len(), SeqCst);
            });
        }
    });
    let (fixed, ended, all) = (fixed.into_inner(), ended.into_inner(), all.into_inner());
    println!("{fixed} fixes; {ended} of {all} runs end at a sum");
    assert!(fixed > 100 && ended > all / 5 && ended < all * 4 / 5, "{fixed} fixes, {ended} of {all}");
}

/// The examples and the programs of the benchmarks, as they are: after `--fix` they check, and print what they did.
#[test]
fn programs_print_the_same_after_a_fix() {
    let apps = root().join("bench/apps");
    let benches = std::fs::read_dir(&apps).expect("the benchmarks").map(|e| e.expect("an entry").path());
    let mut dirs: Vec<PathBuf> = benches.filter(|p| p.is_dir()).collect();
    dirs.sort();
    dirs.push(root().join("examples"));
    let mut programs: Vec<(PathBuf, String)> = dirs
        .iter()
        .flat_map(|dir| vow_files(dir))
        .map(|p| (p.clone(), std::fs::read_to_string(&p).expect("read")))
        // Each goes to a directory of its own. The other examples wait for somebody, or need a file.
        .filter(|(_, text)| !text.lines().any(|l| l.starts_with("import \"") && !l.starts_with("import \"std/")))
        // `x.tuned.vow` does what `x.vow` does.
        .filter(|(p, _)| {
            if p.starts_with(&apps) {
                p.file_stem().is_some_and(|s| Path::new(s).extension().is_none())
            } else {
                p.with_extension("expected").exists()
            }
        })
        .collect();
    programs.sort_by_key(|(_, text)| std::cmp::Reverse(text.len()));
    let (next, fixed) = (std::sync::atomic::AtomicUsize::new(0), std::sync::atomic::AtomicUsize::new(0));
    std::thread::scope(|s| {
        for _ in 0..4 {
            s.spawn(|| {
                while let Some((path, text)) = programs.get(next.fetch_add(1, std::sync::atomic::Ordering::SeqCst)) {
                    let dir = TempDir::new("lint-programs");
                    std::fs::write(dir.path("a.vow"), text).expect("write");
                    let fix = lint(&dir.0, &["a.vow", "--fix", "--rule", "all"]);
                    assert!(matches!(fix.code, Some(0 | 1)) && fix.stderr.is_empty(), "{}: {fix:?}", path.display());
                    let now = std::fs::read_to_string(dir.path("a.vow")).expect("read");
                    if now == *text {
                        continue;
                    }
                    fixed.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                    let run = || {
                        let out = ran(&["run", "a.vow"], &dir.0);
                        (out.code, out.stdout, out.stderr)
                    };
                    let after = run();
                    std::fs::write(dir.path("a.vow"), text).expect("write");
                    assert_eq!(after, run(), "{} became\n{now}", path.display());
                }
            });
        }
    });
    let fixed = fixed.into_inner();
    println!("{fixed} of {} programs were changed", programs.len());
    assert!(programs.len() > 60 && fixed > 5, "{fixed} of {}", programs.len());
}

/// What a file has for one that is not looked at stays, unless somebody names the rule.
#[test]
fn a_file_that_others_import() {
    let dir = TempDir::new("lint-imported");
    let put = |name: &str, text: &str| std::fs::write(dir.path(name), text).expect("write");
    // A file keeps what those that import it live from, unless somebody names the rule.
    let through = |to: &str, from: &str, more: &[&str]| {
        put("mid.vow", "import \"std/vec.vow\";\n\nfn mid(n: i64) -> i64 { n }\n");
        put(to, &format!("import \"{from}\";\n\nproc main() -> i64 {{\n  let v = vec.push(vec.new(i64), mid(1));\n  let n = vec.len(v);\n  vec.drop(v);\n  n\n}}\n"));
        let out = lint(&dir.0, &[&["mid.vow", "--fix"], more].concat());
        assert_eq!(ran(&["check", to], &dir.0).code, Some(0), "{to}: {out:?}");
        std::fs::remove_file(dir.path(to)).expect("it goes");
        out
    };
    std::fs::create_dir_all(dir.path("tests/deep")).expect("a directory");
    for more in [&[][..], &["--rule", "all"]] {
        through("near.vow", "mid.vow", more);
        through("tests/t.vow", "../mid.vow", more);
        through("tests/deep/t.vow", "../../mid.vow", more);
    }
    let out = through("tests/t.vow", "../mid.vow", &[]);
    assert!(out.stdout.contains("std/vec.vow"), "it is still said: {out:?}");
    // Nobody imports it.
    lint(&dir.0, &["mid.vow", "--fix", "--rule", "unused-import"]);
    assert!(!std::fs::read_to_string(dir.path("mid.vow")).expect("read").contains("import"));
    std::fs::remove_file(dir.path("mid.vow")).expect("it goes");
    std::fs::remove_dir_all(dir.path("tests")).expect("it goes");

    let main = "import \"std/vec.vow\";\n\nfn helper(n: i64) -> i64 { n + 1 }\n\nfn spare() -> i64 { 1 }\n\nproc rest(n: i64) -> i64 { n }\n\nfn first(a: i64, b: i64) -> i64 { a }\n\nproc main() {\n  let x = 1;\n  print(rest(2) + first(1, 2));\n}\n";
    let left = |args: &[&str]| {
        put("main.vow", main);
        let out = lint(&dir.0, args);
        (std::fs::read_to_string(dir.path("main.vow")).expect("read"), out)
    };
    put("other.vow", "import \"main.vow\";\n\nfn two() -> i64 { helper(1) + first(a = 1, b = 2) }\n");
    // The variable goes, for it is nobody else's.
    let (text, out) = left(&["main.vow", "--fix"]);
    assert_eq!(text, main.replace("  let x = 1;\n", ""), "{out:?}");
    for says in ["nothing uses `spare`", "`other.vow` imports this file", "`rest` does nothing that a `fn` cannot", "nothing uses `b`"] {
        assert!(out.stdout.contains(says), "{says}: {out:?}");
    }
    assert!(!out.stdout.contains("`helper`") && !out.stdout.contains("--fix`"), "{out:?}");
    // `all` names none of them.
    assert_eq!(left(&["main.vow", "--fix", "--rule", "all"]).0, main.replace("  let x = 1;\n", ""));
    // One that is named is done, and still not with what the other file uses.
    let (text, out) = left(&["main.vow", "--fix", "--rule", "unused-declaration"]);
    assert_eq!(text, main.replace("fn spare() -> i64 { 1 }\n\n", ""), "{out:?}");
    assert_eq!(ran(&["check", "other.vow"], &dir.0).code, Some(0));
    // With both files there is nothing that is not known.
    let (text, out) = left(&["main.vow", "other.vow", "--fix"]);
    assert!(text.contains("fn helper") && !text.contains("spare") && text.contains("fn rest") && !text.contains("import"), "{text}{out:?}");
    assert_eq!(ran(&["check", "other.vow"], &dir.0).code, Some(0), "{text}");
    // Through a third file, also from a directory below, with a package and without one.
    put("other.vow", "import \"main.vow\";\n");
    std::fs::create_dir(dir.path("tests")).expect("a directory");
    put("tests/third.vow", "import \"../other.vow\";\n\nfn three() -> i64 { spare() }\n");
    assert!(left(&["main.vow", "--fix", "--rule", "unused-declaration"]).0.contains("spare"));
    put("vow.pkg", "package app\nversion 0.1.0\n");
    let (text, out) = left(&["main.vow", "--fix", "--rule", "unused-declaration"]);
    assert!(text.contains("spare") && !text.contains("helper"), "{text}{out:?}");
    // Nobody imports it: it goes.
    for name in ["other.vow", "tests/third.vow", "vow.pkg"] {
        std::fs::remove_file(dir.path(name)).expect("it goes");
    }
    let (text, out) = left(&["main.vow", "--fix"]);
    assert!(!text.contains("helper") && !out.stdout.contains("without a package"), "{out:?}");

    // Without a package a file in a directory beside it is not found, so it says when a fix changed what that can use.
    std::fs::create_dir(dir.path("lib")).expect("a directory");
    for (text, says) in [
        ("fn helper(n: i64) -> i64 { n }\n\nproc test.one() -> Bool { 1 == 1 }\n", true),
        ("proc test.one() -> Bool {\n  let x = 1;\n  1 == 1\n}\n", false),
    ] {
        put("lib/util.vow", text);
        let out = lint(&dir.0, &["lib/util.vow", "--fix"]);
        let last = "lib/util.vow: 1 of them changed a name or an import that a file can use which imports this one";
        assert!(out.stdout.starts_with("lib/util.vow: 1 fixed\n") && out.stdout.contains(last) == says, "{out:?}");
    }
}

/// The texts of the files that could import one are kept only up to a size. Beyond that nobody knows who imports it.
#[test]
fn many_long_files_beside_one_are_not_all_read() {
    let dir = TempDir::new("lint-beside");
    let main = "fn helper(n: i64) -> i64 { n }\n\nproc main() { print(1); }\n";
    let fixed = |files: usize| {
        std::fs::write(dir.path("main.vow"), main).expect("write");
        for n in 0..files {
            std::fs::write(dir.path(&format!("f{n}.vow")), format!("{}\n", "/".repeat(9 << 20))).expect("write");
        }
        let out = lint(&dir.0, &["main.vow", "--fix", "--rule", "all"]);
        let gone = !std::fs::read_to_string(dir.path("main.vow")).expect("read").contains("helper");
        assert_eq!(out.stdout.contains("which files import this one is not known"), !gone, "{out:?}");
        gone
    };
    assert_eq!((fixed(1), fixed(5)), (true, false));
}

/// To read the program is no trial: a thread may need more work for that than all the trials get, and the file is looked at all the same.
#[test]
fn a_thread_may_read_a_program_that_takes_more_than_the_trials() {
    use vow_lsp::engine::{identity, Engine};
    let dir = TempDir::new("lint-read");
    let f = |n| {
        format!("fn part{n}(x: i64, h: 0 <= x && x < 99) -> i64 {{ let y = (x + {n}) * (x + 7) - x * 3; if y < 5 {{ y + 1 }} else {{ y - x }} }}\n")
    };
    std::fs::write(dir.path("many.vow"), (0..900).map(f).collect::<String>()).expect("write");
    let procs: String = (0..32).map(|n| format!("proc p{n}() {{ {n}; print({n}); }}\n")).collect();
    let text = format!("import \"many.vow\";\n\n{procs}");
    let path = identity(&dir.path("main.vow"));
    let engine = || Engine::new(Box::new(vow_cli::commands::lsp::Driver), None, true);
    let look = |threads: usize, work: u64| {
        let mut session = vow_lsp::session::Session::new(engine());
        session.engine.set_text(&path, &path.to_string_lossy(), text.as_str().into());
        session.engine.complete(&path, &|| false).expect("nothing stops it");
        let read = session.engine.effort().get();
        let helpers = vow_lsp::lint::Helpers { threads, engine: &engine, work };
        let rules = std::collections::HashSet::from(["no-effect"]);
        let mut looked = session
            .lint(std::slice::from_ref(&path), &rules, &Default::default(), &|| false, Some(&helpers))
            .ok()
            .expect("it is looked at");
        let looked = looked.remove(0);
        (read, session.engine.effort().get() - read, looked.too_much, looked.findings.len())
    };
    let (read, trials, too_much, found) = look(4, u64::MAX);
    assert!(!too_much && found == 32 && trials * 4 < read, "{read} to read, {trials} for the trials, {found} found");
    let (_, _, too_much, found) = look(4, trials * 2);
    assert!(!too_much && found == 32, "{found} found");
    assert!(look(4, trials / 4).2, "this is too much for the trials");
}

/// A long function with something to look at in each line: the memory is that of a check and some copies, and what takes too long is left out.
#[test]
fn a_long_function_does_not_take_all_memory() {
    let lines = |n: usize, line: &dyn Fn(usize) -> String| (0..n).map(line).collect::<String>();
    let ifs = |n| {
        format!(
            "fn f(x: i64) -> i64 {{\n{}  x\n}}\n\nproc main() {{ print(f(1)); }}\n",
            lines(n, &|i| format!("  let _y{i} = if {i} < x {{ 1 }} else {{ 2 }};\n"))
        )
    };
    let ones = |n| format!("proc main() {{\n{}}}\n", lines(n, &|_| "  1;\n".into()));
    let procs = lines(12, &|n| ones(1000).replace("main", &format!("p{n}")));
    std::thread::scope(|s| {
        for (name, text, found) in [("ifs", ifs(800), Some(0)), ("ones", ones(1000), Some(1000)), ("many", procs + &ones(1), None)] {
            s.spawn(move || {
                let dir = TempDir::new(&format!("lint-long-{name}"));
                std::fs::write(dir.path("a.vow"), text).expect("write");
                let mut c = Command::new(if ULIMIT { "sh" } else { vow_bin() });
                if ULIMIT {
                    c.args(["-c", "ulimit -v 6000000; exec \"$0\" \"$@\"", vow_bin()]);
                }
                c.args(["lint", "a.vow", "--json", "--rule", "constant-condition,no-effect"]);
                let out = run_cmd(c.current_dir(&dir.0).env(vow_cli::CACHE_DIR_VAR, cache_dir()), Duration::from_secs(600));
                // A file that nobody has looked at is not one with nothing in it.
                assert_eq!(out.status, Some(i32::from(found != Some(0))), "{name}: {}", out.stderr);
                assert_eq!(node_json(&out.stdout, "j.ok"), if found == Some(0) { "true" } else { "false" }, "{name}");
                let count = node_json(&out.stdout, "j.left_out.length ? 'left out' : j.findings.length");
                assert_eq!(count, found.map_or("left out".into(), |n: usize| n.to_string()), "{name}");
                if found.is_none() {
                    std::fs::write(dir.path("b.vow"), "proc main() { print(1); }\n").expect("write");
                    for (files, last) in
                        [(&["a.vow"][..], "1 file left out\n"), (&["a.vow", "b.vow"], "nothing found in 1 file; 1 file left out\n")]
                    {
                        let out = ran_for(&[&["lint"], files, &["--rule", "no-effect"]].concat(), &dir.0, 600);
                        assert!(
                            out.code == Some(1) && out.stdout == last && out.stderr.starts_with("a.vow: this file takes too much work"),
                            "{out:?}"
                        );
                    }
                }
            });
        }
    });
}

/// Either all files are changed or none.
#[test]
fn a_file_that_cannot_be_written() {
    let dir = TempDir::new("lint-written");
    let text = "proc main() {\n  let x = 1;\n  print(2);\n}\n";
    for name in ["a.vow", "b.vow"] {
        std::fs::write(dir.path(name), text).expect("write");
    }
    let mut permissions = std::fs::metadata(dir.path("b.vow")).expect("metadata").permissions();
    permissions.set_readonly(true);
    std::fs::set_permissions(dir.path("b.vow"), permissions).expect("chmod");
    // Whoever may write everything can write this one.
    if std::fs::OpenOptions::new().append(true).open(dir.path("b.vow")).is_ok() {
        return;
    }
    let out = lint(&dir.0, &["a.vow", "b.vow", "--fix"]);
    assert!(out.code == Some(2) && out.stderr.contains("cannot write b.vow") && out.stderr.contains("nothing was changed"), "{out:?}");
    assert_eq!(std::fs::read_to_string(dir.path("a.vow")).expect("read"), text);
    assert_eq!(std::fs::read_dir(&dir.0).expect("it reads").count(), 2);
}

/// What `vow test` calls is used, though no text says so, and so is what gives a message its words.
#[test]
fn what_is_found_by_its_name_stays() {
    let same = |rule: &str, text: &str| assert_eq!(linted("lint-by-name", text, rule), (Vec::new(), text.to_string()), "{text}");
    let small = "type Small { small(n: i64), } derive (show)\n\n";
    let three = "fn made() -> Small { Small.small(3) }\n\nproc Small.gen(ref t: gen.Tape) -> gen.Of(Small) { gen.Of.made(made()) }\n\n";
    let test = "proc test.is_three(s: Small) -> Bool { match s { small(n) => n == 3 } }\n\n";
    let main = "proc main() {}\n";
    same("unused-declaration,unused-import", &format!("import \"std/gen.vow\";\n\n{small}{three}{test}{main}"));
    // In a type that has a `derive (gen)`, and in a vector.
    let outer = "type Big { big(s: Small, n: i64) } derive (show, gen)\n\nproc test.big(b: Big) -> Bool { b.s.n == 3 }\n\n";
    same("unused-declaration,unused-import", &format!("import \"std/gen.vow\";\n\n{small}{three}{outer}{main}"));
    let list = "proc test.all(v: vec.Vec(Small)) -> Bool { let n = vec.len(v); vec.drop(v); 0 <= n }\n\n";
    same("unused-declaration,unused-import", &format!("import \"std/gen.vow\";\nimport \"std/vec.vow\";\n\n{small}{three}{list}{main}"));
    // Without a test it is not used, and goes with what only it needs.
    let (found, now) = linted("lint-by-name", &format!("import \"std/gen.vow\";\n\n{small}{three}{main}"), "unused-declaration");
    assert!(found.len() == 3 && !now.contains("Small"), "{found:?}\n{now}");
    let says = "fn even(n: i64) -> Bool { n == 2 }\n\nfn even.says(n: i64) -> Str { \"the number is two\" }\n\nfn half(n: i64) -> i64 where even(n) { n }\n\nproc main() { print(half(2)); }\n";
    same("unused-declaration", says);
}

/// In two files: the test is in the one that imports the other.
#[test]
fn a_test_of_another_file_needs_what_it_calls() {
    let dir = TempDir::new("lint-other-test");
    let small = "import \"std/gen.vow\";\n\ntype Small { small(n: i64) } derive (show)\n\nproc Small.gen(ref t: gen.Tape) -> gen.Of(Small) { gen.Of.made(Small.small(3)) }\n\nproc main() {}\n";
    std::fs::write(dir.path("small.vow"), small).expect("write");
    let test = "import \"std/gen.vow\";\nimport \"small.vow\";\n\nproc test.three(s: Small) -> Bool { s.n == 3 }\n";
    std::fs::write(dir.path("all.vow"), test).expect("write");
    for files in [&["small.vow"][..], &["small.vow", "all.vow"]] {
        let out = lint(&dir.0, &[files, &["--fix", "--rule", "unused-declaration"]].concat());
        assert!(out.code == Some(0) && out.stderr.is_empty(), "{files:?}: {out:?}");
        assert_eq!(std::fs::read_to_string(dir.path("small.vow")).expect("read"), small, "{files:?}");
    }
}

/// The fix of each function in a chain takes away all that use it: 80,000 pieces of the text for these, and each was compared with each.
#[test]
fn a_long_chain_of_unused_functions() {
    let first = "fn step0(x: i64) -> i64 { x }\n\n".to_string();
    let chain: String = (1..400).map(|i| format!("fn step{i}(x: i64) -> i64 {{ step{}(x) }}\n\n", i - 1)).collect();
    let (found, now) = linted("lint-chain", &(first + &chain + "proc main() {}\n"), "unused-declaration");
    assert!(found.len() == 400 && now == "proc main() {}\n", "{} found\n{now}", found.len());
}

/// Lint looks what happens without `Ring.at`, and the error of that is none when the function is there again.
#[test]
fn a_fix_beside_elements_found_by_a_type() {
    let ring = "type Ring { of(n: i64) }\n\nfn Ring.at(r: Ring, i: i64) -> i64 { r.n + i }\n\nfn second(r: Ring) -> i64 { r[1] }\n\n";
    let main = |unused: &str| format!("{ring}proc main() {{\n{unused}  print(second(Ring.of(1)));\n}}\n");
    let dir = TempDir::new("lint-elements");
    std::fs::write(dir.path("a.vow"), main("  let unused = 5;\n")).expect("write");
    let out = lint(&dir.0, &["a.vow", "--fix"]);
    assert!(out.code == Some(0) && out.stderr.is_empty(), "{out:?}");
    assert_eq!(std::fs::read_to_string(dir.path("a.vow")).expect("read"), main(""));
}

/// What stands on the line of an unused declaration stays, and so does a comment of which nobody knows whose it is.
#[test]
fn a_declaration_goes_alone() {
    cases(&[
        (
            "unused-declaration",
            "fn dead() -> i64 { 1 } proc test.must_hold() -> Bool { 1 == 2 }\n",
            &["1:4"],
            "proc test.must_hold() -> Bool { 1 == 2 }\n",
        ),
        (
            "unused-declaration",
            "// About one of them.\nfn dead() -> i64 { 1 } proc main() { print(1); } fn late() -> i64 { 2 } // Behind.\n",
            &["2:4", "2:53"],
            "// About one of them.\nproc main() { print(1); } // Behind.\n",
        ),
        (
            "unused-declaration",
            "proc main() { print(1); } fn a() -> i64 { 1 } fn b() -> i64 { a() }\n",
            &["1:30", "1:50"],
            "proc main() { print(1); }\n",
        ),
        (
            "unused-declaration",
            "// The file.\r\n\r\n// Nobody.\r\nfn a() -> i64 { 1 } // Nor here.\r\n\r\nproc main() { print(1); }\r\n",
            &["4:4"],
            "// The file.\r\n\r\nproc main() { print(1); }\r\n",
        ),
        // The line above ends a text.
        (
            "unused-declaration",
            "const A: Str = \"\"\"\n  // no comment\n  \"\"\";\nfn a() -> i64 { 1 }\n\nproc main() { print(A); }",
            &["4:4"],
            "const A: Str = \"\"\"\n  // no comment\n  \"\"\";\nproc main() { print(A); }",
        ),
    ]);
}

/// A fix that would take a comment away is not made, and what was found is still said, with the reason.
#[test]
fn a_fix_takes_no_comment_away() {
    cases(&[
        (
            "unused-variable",
            "fn f(n: i64) -> i64 {\n  let y = // K1\n    2;\n  n\n}\n\nproc main() { print(f(1)); }\n",
            &["2:7"],
            "fn f(n: i64) -> i64 {\n  let _ = // K1\n    2;\n  n\n}\n\nproc main() { print(f(1)); }\n",
        ),
        (
            "constant-condition",
            "fn f(n: i64) -> i64 {\n  if 1 == 1 { n } // K2\n  else { 0 }\n}\n\nproc main() { print(f(1)); }\n",
            &["2:6"],
            "fn f(n: i64) -> i64 {\n  if 1 == 1 { n } // K2\n  else { 0 }\n}\n\nproc main() { print(f(1)); }\n",
        ),
        (
            "unused-import",
            "import // the import; of\n  \"std/vec.vow\"; // K3\n\nproc main() { print(1); }\n",
            &["1:1"],
            "import // the import; of\n  \"std/vec.vow\"; // K3\n\nproc main() { print(1); }\n",
        ),
    ]);
    let dir = TempDir::new("lint-comment-why");
    std::fs::write(dir.path("a.vow"), "proc main() {\n  1 + // K\n    2;\n}\n").expect("write");
    let out = lint(&dir.0, &["a.vow", "--fix"]);
    assert!(out.code == Some(1) && out.stdout.contains("no-effect") && out.stdout.contains("a comment would go with it"), "{out:?}");
}
