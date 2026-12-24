//! `examples/tools`: programs that do the work of well-known ones, and print the same. What is expected is what the
//! well-known ones printed (`tests/tools/cases.py`).

mod common;
use common::*;

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

/// The text of a field in a file of cases.
fn plain(field: &str) -> Vec<u8> {
    let (mut r, b, mut i) = (Vec::new(), field.as_bytes(), 0);
    while i < b.len() {
        if b[i] != b'\\' {
            r.push(b[i]);
            i += 1;
            continue;
        }
        i += 2;
        match b[i - 1] {
            b'n' => r.push(b'\n'),
            b't' => r.push(b'\t'),
            b'\\' => r.push(b'\\'),
            b'x' => {
                r.push(u8::from_str_radix(&field[i..i + 2], 16).expect("two digits"));
                i += 2;
            }
            other => panic!("\\{} in {field}", other as char),
        }
    }
    r
}

#[derive(Default)]
struct Case {
    line: usize,
    args: Vec<String>,
    input: Vec<u8>,
    out: Vec<u8>,
    err: Vec<u8>,
    status: i32,
}

/// Makes the files of `tests/tools/NAME` in `dir`; the cases in it.
fn cases(name: &str, dir: &Path) -> Vec<Case> {
    let text = std::fs::read_to_string(root().join("crates/cli/tests/tools").join(name)).expect("the cases");
    let mut cases: Vec<Case> = Vec::new();
    for (i, line) in text.lines().enumerate() {
        let (kind, rest) = line.split_once('\t').unwrap_or((line, ""));
        if kind == "file" {
            let (path, content) = rest.split_once('\t').expect("a path and a text");
            let path = dir.join(path);
            std::fs::create_dir_all(path.parent().expect("a directory")).expect("a directory");
            std::fs::write(path, plain(content)).expect("a file");
        } else if kind == "run" {
            let args = rest.split('\t').map(|a| String::from_utf8(plain(a)).expect("an argument")).collect();
            cases.push(Case { line: i + 1, args, ..Case::default() });
        } else if let Some(case) = cases.last_mut() {
            let mut text = plain(rest);
            if kind == "out" || kind == "err" {
                text.push(b'\n');
            }
            match kind {
                "in" => case.input = text,
                "out" | "out-" => case.out.extend(text),
                "err" | "err-" => case.err.extend(text),
                "status" => case.status = rest.parse().expect("a number"),
                _ => assert!(line.trim().is_empty(), "{name}:{}: {line}", i + 1),
            }
        }
    }
    cases
}

/// Without the times in the messages of `--json`.
fn timeless(mut out: &[u8]) -> Vec<u8> {
    let mut r = Vec::new();
    let find = |out: &[u8]| {
        let names = [&b"\"elapsed\":{"[..], &b"\"elapsed_total\":{"[..]];
        let at = |name: &[u8]| Some(out.windows(name.len()).position(|w| w == name)? + name.len());
        names.into_iter().filter_map(at).min()
    };
    while let Some(at) = find(out) {
        r.extend(&out[..at]);
        out = &out[at..];
        out = &out[out.iter().position(|b| *b == b'}').expect("the end")..];
    }
    r.extend(out);
    r
}

struct Ran {
    out: Vec<u8>,
    err: Vec<u8>,
    status: Option<i32>,
}

/// Runs a tool in `dir`. Without `input` there is none, as from `/dev/null`.
fn run(tool: &mut Command, args: &[String], input: &[u8], dir: &Path) -> Ran {
    let stdin = if input.is_empty() { Stdio::null() } else { Stdio::piped() };
    tool.args(args).current_dir(dir).env("PWD", dir).env("HOME", dir).env_remove("XDG_CONFIG_HOME");
    let mut child = tool.stdin(stdin).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().expect("start");
    if let Some(mut to) = child.stdin.take() {
        // A program that found a mistake in its arguments does not read.
        let _ = to.write_all(input);
    }
    let out = child.wait_with_output().expect("the end");
    Ran { out: timeless(&out.stdout), err: out.stderr, status: out.status.code() }
}

fn build(tool: &str, exe: &Path, options: &[&str]) {
    let source = root().join(format!("examples/tools/{tool}/{tool}.vow"));
    let out = vow(&[&["build", s(&source), "-o", s(exe)], options].concat());
    assert_eq!(out.status, Some(0), "{}", out.stderr);
}

/// Runs every case of `NAME.txt` with the tool in several threads, each time with what `command` makes. `errors`: what is
/// printed about errors is compared, too.
fn compare(tool: &str, dir: &Path, errors: bool, command: impl Fn() -> Command + Sync) {
    let cases = cases(&format!("{tool}.txt"), dir);
    assert!(50 < cases.len(), "{} cases", cases.len());
    let next = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                while let Some(case) = cases.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let ran = run(&mut command(), &case.args, &case.input, dir);
                    let place = format!("{tool}.txt:{}: {:?}", case.line, case.args);
                    assert_eq!(String::from_utf8_lossy(&ran.out), String::from_utf8_lossy(&case.out), "{place}");
                    assert_eq!(ran.status, Some(case.status), "{place}: {}", String::from_utf8_lossy(&ran.err));
                    if errors {
                        assert_eq!(String::from_utf8_lossy(&ran.err), String::from_utf8_lossy(&case.err), "{place}");
                    }
                }
            });
        }
    });
}

/// A directory of files, and beside it the tools.
fn place(tag: &str) -> (TempDir, PathBuf) {
    let top = TempDir::new(tag);
    let files = top.path("files");
    std::fs::create_dir_all(&files).expect("a directory");
    // The path without links, which is the one in `PWD`.
    let files = files.canonicalize().expect("a path");
    (top, files)
}

#[test]
fn vgrep_prints_what_ripgrep_prints() {
    let (top, files) = place("vgrep");
    let exe = top.path("vgrep");
    build("vgrep", &exe, &[]);
    compare("vgrep", &files, false, || Command::new(&exe));
    let module = top.path("vgrep.wasm");
    build("vgrep", &module, &["--target", "wasm"]);
    compare("vgrep", &files, false, || in_engine("node", &module));

    // The rules of the directories above hold, too: the file sub/x/m.c is left out by git, not by ripgrep 14.1.
    let say = |args: &[&str], dir: &Path| {
        let args: Vec<String> = args.iter().map(|a| a.to_string()).collect();
        let ran = run(&mut Command::new(&exe), &args, b"", dir);
        (String::from_utf8_lossy(&ran.out).into_owned(), String::from_utf8_lossy(&ran.err).into_owned(), ran.status)
    };
    let (out, _, status) = say(&["-l", "fn", "sub"], &files);
    assert_eq!((out.as_str(), status), ("sub/a.o\nsub/build\nsub/top\nsub/x/y/m.c\n", Some(0)));
    let (out, _, status) = say(&["-l", "fn"], &files.join("sub/x"));
    assert_eq!((out.as_str(), status), ("y/m.c\n", Some(0)));

    // Errors are named, and the rest is searched all the same.
    let (out, err, status) = say(&["half", "missing", "code/one.vow", "."], &files.join("text"));
    assert_eq!(status, Some(2));
    assert_eq!(err.lines().collect::<Vec<_>>(), ["vgrep: missing: no such file or directory", "vgrep: code/one.vow: no such file or directory"]);
    assert!(out.starts_with("./words:2:") || out.starts_with("./words:"), "{out}");
    let (_, err, status) = say(&["half("], &files);
    assert_eq!((err.as_str(), status), ("vgrep: the expression is wrong at byte 4: this ( is not closed\n", Some(2)));

    // A binary file in a directory is left out wherever its zero byte is; ripgrep prints what comes in blocks before it.
    let mut late = b"half\n".repeat(30_000);
    late.push(0);
    std::fs::write(files.join("text/late"), late).expect("a file");
    let (out, _, _) = say(&["-l", "half", "text"], &files);
    assert_eq!(out, "text/words\n");

    // Links are not followed, but for those among the arguments; so a loop does no harm.
    std::os::unix::fs::symlink(".", files.join("docs/loop")).expect("a link");
    std::os::unix::fs::symlink("final", files.join("docs/other")).expect("a link");
    assert_eq!(say(&["-l", "fn", "docs"], &files).0, "docs/final\n");
    assert_eq!(say(&["-l", "fn", "docs/loop", "docs/other"], &files).0, "docs/loop/final\ndocs/other\n");

    // Directories in directories, and more files than fit into one reading of a directory.
    let mut deep = files.join("deep_ones");
    for _ in 0..300 {
        deep = deep.join("d");
    }
    std::fs::create_dir_all(&deep).expect("directories");
    std::fs::write(deep.join("f"), "fn\n").expect("a file");
    let many = files.join("many");
    std::fs::create_dir(&many).expect("a directory");
    for i in 0..3000 {
        std::fs::write(many.join(format!("a_long_name_for_a_file_{i:04}")), format!("fn {i}\n")).expect("a file");
    }
    let (out, _, _) = say(&["-c", "fn", "deep_ones"], &files);
    assert_eq!(out, format!("deep_ones/{}f:1\n", "d/".repeat(300)));
    let (out, _, _) = say(&["7$", "many"], &files);
    let expected: Vec<String> = (0..300).map(|i| format!("many/a_long_name_for_a_file_{:04}:fn {}", i * 10 + 7, i * 10 + 7)).collect();
    assert_eq!(out.lines().collect::<Vec<_>>(), expected);
}
