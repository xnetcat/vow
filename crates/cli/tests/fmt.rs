//! `vow fmt`: over every `.vow` file of the repository, and over the same files with a
//! comment after every token, the result parses to the same trees, keeps the comments
//! (both checked by the formatter itself) and does not change when formatted again.

mod common;
use common::*;

use std::path::{Path, PathBuf};

use vow_cli::fmt::{format, FormatError};

fn repository_files() -> Vec<PathBuf> {
    let mut out = Vec::new();
    let mut todo = vec![root()];
    while let Some(d) = todo.pop() {
        for e in std::fs::read_dir(&d).expect("dir").flatten() {
            let name = e.file_name().to_string_lossy().into_owned();
            if e.file_type().is_ok_and(|t| t.is_dir()) {
                if !name.starts_with('.') && name != "target" {
                    todo.push(e.path());
                }
            } else if name.ends_with(".vow") {
                out.push(e.path());
            }
        }
    }
    out.sort();
    out
}

/// Formats `src` and formats the result again; `None` when `src` does not parse.
fn stable(what: &str, src: &str) -> Option<String> {
    let once = match format(src) {
        Ok(o) => o,
        Err(FormatError::Syntax(_)) => return None,
        Err(e) => panic!("{what}: {e:?}\n{src}"),
    };
    let twice = format(&once).unwrap_or_else(|e| panic!("{what}, again: {e:?}\n{once}"));
    assert!(once == twice, "{what}: not stable\n--- once\n{once}\n--- twice\n{twice}");
    assert!(once.lines().all(|l| l.trim_end() == l && !l.contains('\t')), "{what}: trailing space\n{once}");
    Some(once)
}

fn read(p: &Path) -> String {
    std::fs::read_to_string(p).unwrap_or_else(|e| panic!("{}: {e}", p.display()))
}

#[test]
fn every_file_of_the_repository_keeps_its_tree_and_is_stable() {
    let files = repository_files();
    assert!(files.len() > 80, "{}", files.len());
    let mut formatted = 0;
    for p in &files {
        let what = p.display().to_string();
        if let Some(out) = stable(&what, &read(p)) {
            formatted += 1;
            // Only what cannot be broken is longer than 100 columns: a long comment, or a
            // line with a long literal or name.
            let long: Vec<&str> =
                out.lines().filter(|l| l.chars().count() > 100 && !l.contains("//") && !l.contains('"')).collect();
            assert!(long.len() <= 2, "{what}: {long:#?}");
        }
    }
    assert!(formatted > 70, "{formatted} of {}", files.len());
}

/// Where a comment may stand: everywhere a line may end. One file at a time gets a
/// comment after each token in turn, and one gets comments between all of them.
#[test]
fn comments_anywhere_are_kept() {
    for p in repository_files() {
        let src = read(&p);
        if format(&src).is_err() {
            continue;
        }
        let ends: Vec<usize> = vow_syntax::tokens(&src).iter().map(|t| t.span.end as usize).collect();
        let what = p.display().to_string();
        let inject = |which: &dyn Fn(usize) -> Option<&'static str>| {
            let mut out = String::new();
            let mut last = 0;
            for (n, &end) in ends.iter().enumerate() {
                if let Some(c) = which(n) {
                    out.push_str(&src[last..end]);
                    out.push_str(c);
                    last = end;
                }
            }
            out.push_str(&src[last..]);
            out
        };
        // After every token on its line, on a line of its own, and with blank lines.
        for (name, comment) in [("trailing", " // c\n"), ("own line", "\n// c\n"), ("blank", "\n\n// c\n\n")] {
            let commented = inject(&|_| Some(comment));
            assert!(stable(&format!("{what} ({name} everywhere)"), &commented).is_some(), "{what}: does not parse");
        }
        // Sparse comments, so that lines stay joined around them.
        for offset in 0..3 {
            let commented = inject(&|n| (n % 7 == offset).then_some(" // c\n"));
            stable(&format!("{what} (every 7th, {offset})"), &commented);
        }
    }
}

/// One canonical layout: how the input was spaced and broken does not matter.
#[test]
fn the_input_s_spacing_does_not_matter() {
    for p in repository_files() {
        let src = read(&p);
        if format(&src).is_err() {
            continue;
        }
        let tokens = vow_syntax::tokens(&src);
        let words: Vec<&str> =
            tokens.iter().map(|t| &src[t.span.start as usize..t.span.end as usize]).filter(|w| !w.is_empty()).collect();
        let what = p.display().to_string();
        let spaced = stable(&what, &words.join(" ")).expect("parses");
        assert_eq!(stable(&what, &words.join("\n")).expect("parses"), spaced, "{what}");
    }
}

#[test]
fn the_layout() {
    let cases = [
        ("proc   main()->i64{0}", "proc main() -> i64 { 0 }\n"),
        ("fn f(a:i64,)->i64{a- -1}", "fn f(a: i64) -> i64 { a - -1 }\n"),
        ("fn f(a:i64)->i64{ - a}", "fn f(a: i64) -> i64 { -a }\n"),
        ("fn f(a:i64)->i64{-(a+a)-(- 5)}", "fn f(a: i64) -> i64 { -(a + a) - (-5) }\n"),
        ("type L:Own{nil,cons(head:i64,tail:L),}", "type L : Own { nil, cons(head: i64, tail: L) }\n"),
        ("fn f(b:Bool)->i64{match b{true=>1,false=>0}}", "fn f(b: Bool) -> i64 {\n  match b {\n    true => 1,\n    false => 0,\n  }\n}\n"),
        ("proc f()->i64{let x=1;x}", "proc f() -> i64 {\n  let x = 1;\n  x\n}\n"),
        ("axiom a:(ghost n:i64)->Eq(i64,n,n);", "axiom a: (ghost n: i64) -> Eq(i64, n, n);\n"),
        ("import \"a.vow\" ;\n\n\n\nimport \"b.vow\";", "import \"a.vow\";\n\nimport \"b.vow\";\n"),
        ("fn f()->i64->i64{fn(x:i64)=>x}", "fn f() -> i64 -> i64 { fn(x: i64) => x }\n"),
        ("fn f(x:i64)->i64{ if x<0 {0} else if x<1 {1} else {2} }", "fn f(x: i64) -> i64 { if x < 0 { 0 } else if x < 1 { 1 } else { 2 } }\n"),
        ("fn f(x:f64)->f64{g(- 1.5,x +. - 2.0e-3)-. 1.0}", "fn f(x: f64) -> f64 { g(-1.5, x +. -2.0e-3) -. 1.0 }\n"),
        ("proc f()->i64{par  let a=f(),b:i64=f();a+b}", "proc f() -> i64 {\n  par let a = f(), b: i64 = f();\n  a + b\n}\n"),
        ("proc f()->i64{spawn   g(1 , 2);0}", "proc f() -> i64 {\n  spawn g(1, 2);\n  0\n}\n"),
        ("// only a comment", "// only a comment\n"),
        ("", ""),
        ("fn f()->Str{\"a // not a comment\"} // one", "fn f() -> Str { \"a // not a comment\" } // one\n"),
    ];
    for (input, want) in cases {
        let got = stable(input, input).unwrap_or_else(|| panic!("{input} does not parse"));
        assert_eq!(got, want, "{input}");
    }
    let long = format!("proc f() -> i64 {{ g({}) }}", ["argument_number"; 12].join(", "));
    let got = stable("long", &long).expect("parses");
    assert!(got.lines().all(|l| l.len() <= 100) && got.contains("argument_number\n  )\n}"), "{got}");
    // A `par let` that does not fit has each branch on a line of its own.
    let branch = format!("a = g({}) // c\n", ["argument"; 7].join(","));
    let got = stable("par", &format!("proc f() -> i64 {{ par let {branch}, {branch}; a }}")).expect("parses");
    let line = format!("a = g({})", ["argument"; 7].join(", "));
    assert_eq!(got, format!("proc f() -> i64 {{\n  par let {line}, // c\n    {line}; // c\n  a\n}}\n"));
    // A comment before it does not change where it begins.
    let commented = "proc f() -> i64 {\n  // c\n  par let a = f(), // d\n    // e\n    b = f();\n  a\n}\n";
    assert_eq!(stable("par after a comment", commented).expect("parses"), commented);
}

#[test]
fn the_command() {
    let dir = TempDir::new("fmt");
    let (a, b) = (dir.path("a.vow"), dir.path("b.vow"));
    std::fs::write(&a, "proc main()->i64{0}\n").expect("write");
    std::fs::write(&b, "proc main() -> i64 { 0 }\n").expect("write");
    let out = vow(&["fmt", s(&a), s(&b), "--check"]);
    assert_eq!((out.status, out.stdout.trim()), (Some(1), s(&a)), "{}", out.stderr);
    assert_eq!(read(&a), "proc main()->i64{0}\n", "--check writes nothing");
    assert_eq!(vow(&["fmt", s(&a), s(&b)]).status, Some(0));
    assert_eq!(read(&a), read(&b));
    assert_eq!(vow(&["fmt", s(&a), s(&b), "--check"]).status, Some(0));
    // A file that does not parse is left alone, and the others are still done.
    std::fs::write(&a, "proc main( -> i64 { 0 }\n").expect("write");
    std::fs::write(&b, "proc main()->i64{0}\n").expect("write");
    let out = vow(&["fmt", s(&a), s(&b)]);
    assert_eq!(out.status, Some(1));
    assert!(out.stderr.contains("error[E01") && out.stderr.contains("a.vow:1:"), "{}", out.stderr);
    assert_eq!(read(&a), "proc main( -> i64 { 0 }\n");
    assert_eq!(read(&b), "proc main() -> i64 { 0 }\n");
    assert_eq!(vow(&["fmt"]).status, Some(2));
    assert_eq!(vow(&["fmt", "/nonexistent.vow"]).status, Some(2));
}
