//! `examples/tools`: programs that do the work of well-known ones, and print the same. What is expected is what the
//! well-known ones printed (`tests/tools/cases.py`).

mod common;
use common::*;

use std::io::{Read, Write};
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
    for (i, line) in text.lines().enumerate().filter(|(_, line)| !line.starts_with('#')) {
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

/// Runs the cases of `NAME.txt` with the tool in several threads, one of `step`, each time with what `command` makes.
/// `errors`: what is printed about errors is compared, too.
fn compare(tool: &str, dir: &Path, errors: bool, step: usize, command: impl Fn() -> Command + Sync) {
    let cases = cases(&format!("{tool}.txt"), dir);
    assert!(50 < cases.len(), "{} cases", cases.len());
    let next = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                while let Some(case) = cases.get(next.fetch_add(step, Ordering::Relaxed)) {
                    let ran = run(&mut command(), &case.args, &case.input, dir);
                    let place = format!("{tool}.txt:{}: {:?}", case.line, case.args);
                    assert_eq!(String::from_utf8_lossy(&ran.out), String::from_utf8_lossy(&case.out), "{place}");
                    assert_eq!(ran.status, Some(case.status), "{place}: {}", String::from_utf8_lossy(&ran.err));
                    if errors {
                        // The same but for the name in front.
                        let expected: String = String::from_utf8_lossy(&case.err).lines().map(|l| format!("v{l}\n")).collect();
                        assert_eq!(String::from_utf8_lossy(&ran.err), expected, "{place}");
                    }
                }
            });
        }
    });
}

/// What a tool prints, what it says about errors, and its status.
fn say(tool: &mut Command, args: &[&str], input: &[u8], dir: &Path) -> (String, String, Option<i32>) {
    let args: Vec<String> = args.iter().map(|a| a.to_string()).collect();
    let ran = run(tool, &args, input, dir);
    (String::from_utf8_lossy(&ran.out).into_owned(), String::from_utf8_lossy(&ran.err).into_owned(), ran.status)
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
    compare("vgrep", &files, false, 1, || Command::new(&exe));
    let module = top.path("vgrep.wasm");
    build("vgrep", &module, &["--target", "wasm"]);
    compare("vgrep", &files, false, 1, || in_engine("node", &module));

    // The rules of the directories above hold, too: the file sub/x/m.c is left out by git, not by ripgrep 14.1.
    let say = |args: &[&str], dir: &Path| say(&mut Command::new(&exe), args, b"", dir);
    let (out, _, status) = say(&["-l", "fn", "sub"], &files);
    assert_eq!((out.as_str(), status), ("sub/a.o\nsub/build\nsub/top\nsub/x/y/m.c\n", Some(0)));
    let (out, _, status) = say(&["-l", "fn"], &files.join("sub/x"));
    assert_eq!((out.as_str(), status), ("y/m.c\n", Some(0)));

    // Errors are named, and the rest is searched all the same.
    let (out, err, status) = say(&["half", "missing", "code/one.vow", "."], &files.join("text"));
    assert_eq!(status, Some(2));
    assert_eq!(
        err.lines().collect::<Vec<_>>(),
        ["vgrep: missing: no such file or directory", "vgrep: code/one.vow: no such file or directory"]
    );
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

/// What vjq says to a program that it does not run: the byte, and what is wrong there.
const REFUSED: [(&str, u32, &str); 47] = [
    ("1 as", 2, "`as` is not in vjq"),
    (". as $x|$x", 2, "`as` is not in vjq"),
    ("$x", 0, "`$x` is not in vjq"),
    ("$__loc__", 0, "`$__loc__` is not in vjq"),
    ("@base64", 0, "`@base64` is not in vjq"),
    ("..", 0, "`..` is not in vjq"),
    ("if . then 1 else 2 end", 0, "`if` is not in vjq"),
    ("def f: 1; f", 0, "`def` is not in vjq"),
    ("try 1", 0, "`try` is not in vjq"),
    ("reduce .[] as $x (0;.)", 0, "`reduce` is not in vjq"),
    ("foreach .[] as $x (0;.)", 0, "`foreach` is not in vjq"),
    ("label $x|1", 0, "`label` is not in vjq"),
    ("import \"a\" as a;1", 0, "`import` is not in vjq"),
    ("1?//2", 1, "`?//` is not in vjq"),
    (".a=1", 2, "`=` is not in vjq"),
    (".a|=1", 2, "`|=` is not in vjq"),
    (".a+=1", 2, "`+=` is not in vjq"),
    (".a//=1", 2, "`//=` is not in vjq"),
    ("[.[]|input]", 5, "`input` is not in vjq"),
    ("foo", 0, "`foo` is not in vjq"),
    ("floor", 0, "`floor` is not in vjq"),
    ("error(\"a\")", 0, "`error` with an argument is not in vjq"),
    ("limit(1;1)", 0, "`limit` with more than one argument is not in vjq"),
    ("length(1)", 0, "`length` with an argument is not in vjq"),
    ("map", 0, "`map` needs an argument"),
    ("select()", 7, "`)` is not expected here"),
    ("(1", 2, "the program ends too early"),
    ("[1", 2, "the program ends too early"),
    ("{a", 2, "the program ends too early"),
    ("{a:1", 4, "the program ends too early"),
    ("\"a", 2, "a string does not end"),
    ("\"\\x\"", 1, "no such escape in a string"),
    ("\"\\u12\"", 1, "no such escape in a string"),
    ("\"\\(1\"", 4, "`\"` is not expected here"),
    ("1)", 1, "`)` is not expected here"),
    ("1 == 1 == 1", 6, "`==` is not expected here"),
    ("1,2;3", 3, "`;` is not expected here"),
    (".a.", 2, "`.` is not expected here"),
    (".a . b", 3, "`.` is not expected here"),
    (". a", 2, "`a` is not expected here"),
    (".[", 2, "the program ends too early"),
    ("1|", 2, "the program ends too early"),
    ("|1", 0, "`|` is not expected here"),
    ("&", 0, "`&` is not expected here"),
    ("1 é", 2, "`é` is not expected here"),
    ("'a'", 0, "`'` is not expected here"),
    (".5", 0, "not a number"),
];

/// What vjq says about a text that is not JSON.
const NOT_JSON: [(&[u8], &str, &str); 14] = [
    (b"nan", "a value is expected", "line 1, column 1"),
    (b"[1,]", "a value is expected", "line 1, column 4"),
    (b"[01]", "not a number", "line 1, column 2"),
    (b"[1.]", "not a number", "line 1, column 4"),
    (b"[1\n,2\n 3]", "`,` or `]` is expected", "line 3, column 2"),
    (b"{\"a\" 1}", "`:` is expected", "line 1, column 6"),
    (b"{a:1}", "a name in quotes is expected", "line 1, column 2"),
    (b"[1", "the text ends in a value", "line 1, column 3"),
    (b"\"a", "the text ends in a value", "line 1, column 3"),
    (b"\"a\tb\"", "a control character in a string has to be escaped", "line 1, column 3"),
    (b"\"\\x\"", "no such escape in a string", "line 1, column 2"),
    (b"\"\\ud800\"", "one half of a surrogate pair", "line 1, column 2"),
    (b"\xff\xfe1\0", "a value is expected", "line 1, column 1"),
    (b"1e1234567890", "this number is too large", "line 1, column 1"),
];

/// What the native program and the module both have to do, besides the cases.
fn vjq_does_more(command: &(impl Fn() -> Command + Sync), files: &Path, step: usize) {
    let say = |args: &[&str], input: &[u8]| say(&mut command(), args, input, files);
    for (filter, at, why) in REFUSED.into_iter().step_by(step) {
        let expected = format!("vjq: error in the filter at byte {at}: {why}\n");
        assert_eq!(say(&[filter], b"[1]"), (String::new(), expected, Some(3)), "{filter}");
    }
    for (text, why, place) in NOT_JSON.into_iter().step_by(step) {
        // What comes before is printed.
        let (out, err, status) = say(&["-c", "."], &[b"[0]\n", text].concat());
        let shown = String::from_utf8_lossy(text);
        assert_eq!((out.as_str(), status), ("[0]\n", Some(5)), "{shown}: {err}");
        let place = place.replacen("line 3", "line 4", 1).replacen("line 1", "line 2", 1);
        assert!(err.ends_with(&format!("this is not JSON: {why}, at {place}\n")) && err.lines().count() == 1, "{shown}: {err}");
    }

    // Values in each other, up to a limit and beyond.
    let deep = |n: usize| ["[".repeat(n), "]".repeat(n)].concat();
    assert_eq!(say(&["-c", "."], deep(10_000).as_bytes()), (deep(10_000) + "\n", String::new(), Some(0)));
    let (out, err, status) = say(&["."], deep(200_000).as_bytes());
    assert_eq!((out.as_str(), status), ("", Some(5)));
    assert!(err.contains("more than 10000 values in each other, at line 1, column 10001"), "{err}");
    let (_, err, status) = say(&[&"(".repeat(100_000)], b"1");
    assert_eq!(status, Some(3));
    assert!(err.contains("too many filters in each other"), "{err}");

    // A file that is not there is an error, and the others are read all the same.
    let (out, err, status) = say(&["-c", ".", "missing", "two.json"], b"");
    assert_eq!((out.as_str(), status), ("1\n[2]\n{\"a\":3}\n", Some(2)));
    assert_eq!(err, "vjq: error: could not open missing: no such file or directory\n");

    // A long text of lines is read in pieces by several processors. That cannot be seen: not with an error in the middle, with a
    // value over many lines, with lines without a value, nor when the text is damaged from some place on.
    let mut text = String::new();
    let (mut out, mut err) = (String::new(), String::new());
    let mut line = 0;
    let mut damaged = None;
    for i in 0..60_000 {
        line += 1;
        if i == 31_000 {
            text.push_str("[\"no name\"]\n");
            err.push_str(&format!("vjq: error (at <stdin>:{line}): Cannot index array with string \"a\"\n"));
        } else if i == 42_000 {
            text.push_str(&format!("{{\"a\":[{}1]}}\n", "1,\n".repeat(400_000)));
            out.push_str(&format!("[{}1]\n", "1,".repeat(400_000)));
            line += 400_000;
        } else {
            if i == 50_000 {
                damaged = Some((text.len(), out.len(), line));
            }
            text.push_str(&format!("{{\"b\":\"{}\\n\",\"a\":{{\"c\":{i}}}}}\n", "é".repeat(i % 97)));
            out.push_str(&format!("{{\"c\":{i}}}\n"));
            if i % 1000 == 0 {
                text.push_str("  \r\n\n");
                line += 2;
            }
        }
    }
    let (o, e, status) = say(&["-c", ".a"], text.as_bytes());
    assert!(o == out, "the output of a long text, of {} and {} bytes", o.len(), out.len());
    assert_eq!((e.as_str(), status), (err.as_str(), Some(0)));
    // One value over many lines, and with something behind it.
    let list = format!("[\n{}{{\"a\":2}}\n]\n", " {\"a\": 1},\n".repeat(60_000));
    assert_eq!(say(&["-c", "map(.a)|add,length"], list.as_bytes()), ("60002\n60001\n".into(), String::new(), Some(0)));
    assert_eq!(say(&["-c", "length"], (list + "[]").as_bytes()), ("60001\n0\n".into(), String::new(), Some(0)));
    let (at, printed, line) = damaged.expect("a place");
    text.replace_range(at..at + 1, "}");
    let (o, e, status) = say(&["-c", ".a"], text.as_bytes());
    assert!(o == out[..printed], "the output of a damaged text, of {} and {} bytes", o.len(), printed);
    assert_eq!(e, format!("{err}vjq: error (at <stdin>:{line}): this is not JSON: a value is expected, at line {line}, column 1\n"));
    assert_eq!(status, Some(5));
}

#[test]
fn vjq_prints_what_jq_prints() {
    let (top, files) = place("vjq");
    let exe = top.path("vjq");
    let module = top.path("vjq.wasm");
    build("vjq", &exe, &[]);
    build("vjq", &module, &["--target", "wasm"]);
    compare("vjq", &files, true, 1, || Command::new(&exe));
    vjq_does_more(&|| Command::new(&exe), &files, 1);
    // Most of the time goes into starting the engine.
    compare("vjq", &files, true, 4, || in_engine("node", &module));
    vjq_does_more(&|| in_engine("node", &module), &files, 4);

    // A disk that is full is an error; that nobody reads any more is not.
    if cfg!(target_os = "linux") {
        let full = std::fs::OpenOptions::new().write(true).open("/dev/full").expect("a full device");
        let ran = Command::new(&exe).args([".", "records.json"]).current_dir(&files).stdout(full).output().expect("start");
        assert_eq!(ran.status.code(), Some(2));
        assert_eq!(String::from_utf8_lossy(&ran.stderr), "vjq: error: writing the results failed: no space left\n");
    }
    std::fs::write(files.join("long"), "[1,2,3]\n".repeat(500_000)).expect("a file");
    let mut child =
        Command::new(&exe).args([".", "long"]).current_dir(&files).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().expect("start");
    let mut first = [0; 4];
    child.stdout.take().expect("the output").read_exact(&mut first).expect("the first bytes");
    let ran = child.wait_with_output().expect("the end");
    assert_eq!((&first, ran.status.code(), ran.stderr.as_slice()), (b"[\n  ", Some(0), &b""[..]));
}
