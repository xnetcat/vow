//! `vow lint`: what each rule finds and what its fix makes of it, what has to stay unmentioned, and that a fixed program does
//! what it did.

mod common;
use common::*;

use std::path::Path;
use std::process::Command;
use std::time::Duration;

#[derive(Debug)]
struct Ran {
    code: Option<i32>,
    stdout: String,
    stderr: String,
}

fn ran(args: &[&str], dir: &Path) -> Ran {
    let out =
        run_cmd(Command::new(vow_bin()).args(args).current_dir(dir).env(vow_cli::CACHE_DIR_VAR, cache_dir()), Duration::from_secs(120));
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
