//! What the documents show as printed is what `vow` prints: docs/TOOLS.md, the quoted messages of other documents, and the
//! answers of `vow query`. The programs themselves are checked and run in `guide.rs`; the READMEs of `apps/` are in `apps/readme.rs`.
// Not on Windows: the paths in messages are written otherwise there.
#![cfg(unix)]

mod common;
use common::*;

use std::io::{Read, Write};
use std::path::Path;
use std::process::Command;
use std::time::Duration;

fn document(name: &str) -> String {
    std::fs::read_to_string(root().join("docs").join(name)).unwrap_or_else(|e| panic!("docs/{name}: {e}"))
}

/// `(info string, body)` of every fenced code block, those in lists without their indentation.
fn blocks(text: &str) -> Vec<(String, String)> {
    let mut out = Vec::new();
    let mut open: Option<(String, String)> = None;
    let mut deep = 0;
    for line in text.lines() {
        if let Some(info) = line.trim_start().strip_prefix("```") {
            match open.take() {
                Some(block) => out.push(block),
                None => {
                    deep = line.len() - line.trim_start().len();
                    open = Some((info.trim_start_matches('`').trim().to_string(), String::new()));
                }
            }
        } else if let Some((_, body)) = open.as_mut() {
            body.push_str(line.get(deep..).unwrap_or(""));
            body.push('\n');
        }
    }
    out
}

/// The one block of `name` that `find` is in.
fn block(name: &str, find: &str) -> String {
    let found: Vec<String> = blocks(&document(name)).into_iter().map(|b| b.1).filter(|b| b.contains(find)).collect();
    assert_eq!(found.len(), 1, "docs/{name} has {} blocks with `{find}`", found.len());
    found.into_iter().next().unwrap_or_default()
}

/// Runs `vow` in `dir`: its status, and what it printed on both streams.
fn run_in(dir: &Path, args: &[&str]) -> (Option<i32>, String) {
    let out = run_cmd(Command::new(vow_bin()).args(args).current_dir(dir), Duration::from_secs(300));
    (out.status, format!("{}{}", out.stdout, out.stderr))
}

fn write(dir: &Path, name: &str, text: &str) {
    std::fs::write(dir.join(name), text).expect("a file");
}

/// The line without the seconds in it (`0.01 s`): they are others each time.
fn untimed(line: &str) -> String {
    let mut words: Vec<&str> = line.split(' ').collect();
    for i in 1..words.len() {
        if words[i].trim_end_matches([',', ')', ';']) == "s" && words[i - 1].contains('.') && words[i - 1].parse::<f64>().is_ok() {
            words[i - 1] = "?";
        }
    }
    words.join(" ")
}

/// Every line of `shown` is in `printed`, in this order and without its times. A line that ends with `..` is the beginning of one.
fn assert_lines(printed: &str, shown: &str, what: &str) {
    let mut rest = printed.lines().map(untimed);
    for line in shown.lines() {
        let begins = &untimed(line.strip_suffix("..").unwrap_or(line));
        let found = rest.any(|p| p.contains(begins));
        assert!(found, "{what} shows the line\n{line}\nwhich is not in what vow prints:\n{printed}");
    }
}

#[test]
fn a_new_package_says_what_the_text_about_tools_shows() {
    let dir = TempDir::new("shown-new");
    let shown = block("TOOLS.md", "$ vow new app --server");
    let (status, printed) = run_in(&dir.0, &["new", "app", "--server"]);
    assert_eq!((status, format!("$ vow new app --server\n{printed}")), (Some(0), shown));
}

/// The package of `vow new app --cli`, with a change in the function that one of its two tests calls.
#[test]
fn the_tests_that_run_again_are_those_that_are_shown() {
    let dir = TempDir::new("shown-test");
    assert_eq!(run_in(&dir.0, &["new", "app", "--cli"]).0, Some(0));
    let app = dir.path("app");
    assert_eq!(run_in(&app, &["test"]).0, Some(0));
    let source = std::fs::read_to_string(app.join("app.vow")).expect("app.vow");
    assert!(source.contains("io.Value.ok(n)"), "{source}");
    write(&app, "app.vow", &source.replace("io.Value.ok(n)", "io.Value.ok(0 + n)"));
    let (status, printed) = run_in(&app, &["test"]);
    assert_eq!((status, format!("$ vow test\n{printed}")), (Some(0), block("TOOLS.md", "$ vow test\n")));
}

/// A `bench` block that is shown can be measured: it has no sum that does not fit, for one.
#[test]
fn every_measurement_that_is_shown_runs() {
    let mut measured = 0;
    for name in ["TOOLS.md", "LANGUAGE.md"] {
        for (info, body) in blocks(&document(name)) {
            if info == "vow" && body.contains("\nbench \"") {
                let dir = TempDir::new("shown-bench");
                write(&dir.0, "sort.vow", &body);
                let (status, printed) = run_in(&dir.0, &["bench", "sort.vow", "--seconds", "0.05"]);
                assert_eq!(status, Some(0), "docs/{name}:\n{body}\n{printed}");
                measured += 1;
            }
        }
    }
    assert!(measured >= 2, "{measured}");
}

#[test]
fn what_lint_finds_is_what_the_text_about_tools_shows() {
    let dir = TempDir::new("shown-lint");
    write(&dir.0, "vow.pkg", "package shown\nversion 0.1.0\n");
    // The findings are on line 3 at column 8 and on line 10 at column 14.
    write(
        &dir.0,
        "main.vow",
        "fn pick(n: i64) -> i64 where 3 < n {\n\n    if 3 < n { 1 } else { 2 }\n}\n\nproc main() -> i64 {\n  let s = Str.from_i64(pick(4));\n  let n =\n    Str.len(s);\n  let copy = Str.clone(s);\n  let m = Str.len(copy);\n  Str.drop(copy);\n  Str.drop(s);\n  n + m\n}\n",
    );
    let (status, printed) = run_in(&dir.0, &["lint"]);
    assert_eq!((status, format!("$ vow lint\n{printed}")), (Some(1), block("TOOLS.md", "$ vow lint\n")));
}

/// The line that says what a program from an address reaches, from a server on this machine.
#[test]
fn what_a_program_from_an_address_reaches() {
    let program = "import \"std/env.vow\";\nimport \"std/fs.vow\";\nimport \"std/text.vow\";\nproc main() {\n  match env.args() { ok(l) => text.drop_list(l), error(code) => {} }\n  match fs.read(\"notes.txt\") { ok(s) => Str.drop(s), error(code) => {} }\n  print_line(\"hi\");\n}\n";
    let listener = std::net::TcpListener::bind("127.0.0.1:0").expect("a port");
    let address = format!("http://{}/count.vow", listener.local_addr().expect("an address"));
    std::thread::spawn(move || {
        for stream in listener.incoming() {
            let Ok(mut stream) = stream else { continue };
            let (mut head, mut b) = (Vec::new(), [0; 1]);
            while !head.ends_with(b"\r\n\r\n") && stream.read(&mut b).is_ok_and(|n| n == 1) {
                head.push(b[0]);
            }
            let _ = write!(stream, "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{program}", program.len());
        }
    });
    let dir = TempDir::new("shown-url");
    let (status, printed) = run_in(&dir.0, &["run", &address]);
    assert_eq!(status, Some(0), "{printed}");
    let reaches = |text: &str| text.lines().find_map(|l| l.split_once(") reaches: ").map(|p| p.1.to_string()));
    assert_eq!(reaches(&printed), reaches(&block("TOOLS.md", ") reaches: ")), "{printed}");
}

/// The message under a rejected program in the text about databases and about threads.
#[test]
fn the_quoted_messages_are_those_of_the_compiler() {
    for (name, file, find) in [("DATABASES.md", "shop.vow", "shop.vow:11:43"), ("THREADS.md", "t.vow", "waits at level 1")] {
        let all = blocks(&document(name));
        let at = all.iter().position(|b| b.0 == "text" && b.1.contains(find)).unwrap_or_else(|| panic!("docs/{name}: {find}"));
        assert_eq!(all[at - 1].0, "vow-error", "docs/{name}: the program stands in front of its message");
        let dir = TempDir::new("shown-error");
        write(&dir.0, file, &all[at - 1].1);
        let (status, printed) = run_in(&dir.0, &["check", file]);
        assert_eq!(status, Some(1), "{printed}");
        assert_lines(&printed, &all[at].1, name);
    }
}

#[test]
fn the_deadlock_that_is_drawn_is_found() {
    let all = blocks(&document("THREADS.md"));
    let at = all.iter().position(|b| b.0 == "text" && b.1.starts_with("FAIL t.vow: test.transfers")).expect("the drawing");
    assert_eq!(all[at - 1].0, "vow");
    let dir = TempDir::new("shown-deadlock");
    write(&dir.0, "t.vow", &all[at - 1].1);
    let (status, printed) = run_in(&dir.0, &["test", "t.vow", "--schedules", "1000"]);
    assert_eq!(status, Some(1), "{printed}");
    assert_lines(&printed, &all[at].1, "docs/THREADS.md");
}

/// docs/LIBRARY.md says what the test of its example prints without the first `sync`.
#[test]
fn a_save_without_sync_fails_as_the_library_text_says() {
    let program = block("LIBRARY.md", "proc test.a_save_survives");
    let sync = "  fs.Files.sync(\"notes.new\")?;\n";
    assert!(program.contains(sync));
    let dir = TempDir::new("shown-survives");
    write(&dir.0, "save.vow", &format!("{}proc main() {{}}\n", program.replace(sync, "")));
    let (status, printed) = run_in(&dir.0, &["test", "save.vow"]);
    assert_eq!(status, Some(1), "{printed}");
    assert_lines(&printed, &block("LIBRARY.md", "fake.survives: the files are wrong"), "docs/LIBRARY.md");
}

#[test]
fn the_answers_of_query_are_those_shown() {
    let language = document("LANGUAGE.md");
    let tools = &language[language.find("### `vow lsp` and `vow query`").expect("the part about query")..];
    let program = blocks(tools).into_iter().find(|b| b.0 == "vow-error").expect("prog.vow").1;
    let dir = TempDir::new("shown-query");
    write(&dir.0, "prog.vow", &program);
    // The line of a declaration of the library moves with each change of its file.
    let unnumbered = |text: &str| {
        let line = |l: &str| l.strip_prefix("declared: std/").map(|r| r.split(':').next().unwrap_or("").to_string());
        text.lines().map(|l| line(l).unwrap_or_else(|| l.to_string()) + "\n").collect::<String>()
    };
    for (at, first) in [("7:3", "prog.vow:7:3:"), ("6:18", "prog.vow:6:18:")] {
        let (status, printed) = run_in(&dir.0, &["query", "prog.vow", "--at", at]);
        assert_eq!((status, unnumbered(&printed)), (Some(0), unnumbered(&block("LANGUAGE.md", first))));
    }
}

/// The two programs of these samples are not in the documents; what they reach is.
#[test]
fn what_effects_lists_is_shown_as_it_is_printed() {
    for (name, find, program) in [
        (
            "TESTING.md",
            "main: clock output wait",
            "import \"std/time.vow\";\nproc main() needs time.Clock {\n  let now = time.Clock.now();\n  time.Clock.sleep(1);\n  std.print(\"x\")\n}\n",
        ),
        (
            "LANGUAGE.md",
            "main: read-files output",
            "import \"std/fs.vow\";\nimport \"std/io.vow\";\nproc load(ref p: Str) {\n  match fs.read(p) { ok(s) => Str.drop(s), error(code) => {} }\n}\nproc main() { load(\"a\"); io.print_i64(1) }\n",
        ),
    ] {
        let dir = TempDir::new("shown-effects");
        write(&dir.0, "main.vow", program);
        let (status, printed) = run_in(&dir.0, &["effects", "main.vow"]);
        assert_eq!(status, Some(0), "{printed}");
        let shown = block(name, find);
        // The sample of the reference goes on with a dependency, which this program has none of.
        let shown: String = shown.lines().filter(|l| !l.starts_with("package ")).map(|l| format!("{l}\n")).collect();
        assert_eq!(printed, shown, "docs/{name}");
    }
}
