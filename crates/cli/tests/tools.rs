//! `examples/tools`: programs that do the work of well-known ones, and print the same. What is expected is what the
//! well-known ones printed (`tests/tools/cases.py`).
// Not on Windows: this compares with the tools of Unix.
#![cfg(unix)]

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

/// All files under `dir`, with their contents.
fn tree(dir: &Path, name: &str, into: &mut Vec<(String, Vec<u8>)>) {
    for e in std::fs::read_dir(dir).expect("a directory") {
        let e = e.expect("an entry");
        let name = format!("{name}/{}", e.file_name().to_string_lossy());
        if e.file_type().expect("a kind").is_dir() {
            into.push((name.clone(), Vec::new()));
            tree(&e.path(), &name, into);
        } else {
            into.push((name, std::fs::read(e.path()).expect("a file")));
        }
    }
    into.sort();
}

/// The file `name` with the text `bad`, as it stands in a zip file, and what the directory at the end says of it if it begins at `at`.
fn zip_entry(name: &str, at: usize) -> [Vec<u8>; 2] {
    let n = (name.len() as u16).to_le_bytes();
    // Stored, no time, the checksum, 3 bytes twice, the length of the name.
    let about = [&[20, 0, 0, 0, 0, 0, 0, 0, 0, 0][..], &0x822b_39fbu32.to_le_bytes(), &[3, 0, 0, 0, 3, 0, 0, 0], &n, &[0, 0]].concat();
    let file = [b"PK\x03\x04", &about[..], name.as_bytes(), b"bad"].concat();
    let central = [b"PK\x01\x02\x14\x00", &about[..], &[0; 10], &(at as u32).to_le_bytes(), name.as_bytes()].concat();
    [file, central]
}

/// A zip file with a file `bad` for each of the names.
fn zip_of(names: &[&str]) -> Vec<u8> {
    let (mut files, mut central) = (Vec::new(), Vec::new());
    for name in names {
        let [file, about] = zip_entry(name, files.len());
        files.extend(file);
        central.extend(about);
    }
    let n = (names.len() as u16).to_le_bytes();
    let (size, at) = ((central.len() as u32).to_le_bytes(), (files.len() as u32).to_le_bytes());
    [&files[..], &central, b"PK\x05\x06\0\0\0\0", &n, &n, &size, &at, &[0, 0]].concat()
}

/// The file `name` with the text `bad`, as it stands in a tar file.
fn tar_entry(name: &str) -> Vec<u8> {
    let mut h = [0u8; 512];
    h[..name.len()].copy_from_slice(name.as_bytes());
    h[100..107].copy_from_slice(b"0000644");
    h[124..135].copy_from_slice(b"00000000003");
    h[148..156].copy_from_slice(b"        ");
    h[156] = b'0';
    let sum: u32 = h.iter().map(|x| u32::from(*x)).sum();
    h[148..155].copy_from_slice(format!("{sum:06o}\0").as_bytes());
    [&h[..], b"bad", &[0; 509]].concat()
}

#[test]
fn varc_packs_and_unpacks_a_directory() {
    let top = TempDir::new("varc");
    let exe = top.path("varc");
    build("varc", &exe, &[]);
    let from = top.path("from");
    std::fs::create_dir_all(from.join("a/b/empty")).expect("directories");
    std::fs::create_dir_all(from.join("n".repeat(120))).expect("a directory");
    std::fs::write(from.join("a/one"), "one").expect("a file");
    std::fs::write(from.join("a/b/none"), "").expect("a file");
    std::fs::write(from.join("a/b/512"), [7; 512]).expect("a file");
    std::fs::write(
        from.join("n".repeat(120)).join("ä b"),
        (0..700_000u32).flat_map(|i| (i.wrapping_mul(i) / 7).to_le_bytes()).collect::<Vec<_>>(),
    )
    .expect("a file");
    let mut want = Vec::new();
    tree(&from, "", &mut want);
    let run = |args: &[&str]| {
        let r = Command::new(&exe).args(args).current_dir(&top.0).output().expect("start");
        (r.status.code(), String::from_utf8_lossy(&r.stdout).into_owned(), String::from_utf8_lossy(&r.stderr).into_owned())
    };
    let silent = (Some(0), String::new(), String::new());
    for form in ["tar", "tar.gz", "tgz", "tar.zst", "tar.lz4", "zip"] {
        let (file, to) = (format!("x.{form}"), format!("to.{form}"));
        assert_eq!(run(&["pack", "from", &file]), silent, "{form}");
        // Twice: what is there is replaced.
        assert_eq!(run(&["unpack", &file, &to]), silent, "{form}");
        assert_eq!(run(&["unpack", &file, &to]), silent, "{form}");
        let mut got = Vec::new();
        tree(&top.path(&to), "", &mut got);
        assert!(got == want, "{form}: not the same files");
        let (status, list, _) = run(&["list", &file]);
        assert_eq!((status, list.lines().count()), (Some(0), want.len()), "{form}: {list}");
        // Half of it is an error, never a part that looks whole.
        let whole = std::fs::read(top.path(&file)).expect("an archive");
        std::fs::write(top.path(&format!("half.{form}")), &whole[..whole.len() / 2]).expect("a file");
        assert_eq!(run(&["unpack", &format!("half.{form}"), "half"]).0, Some(2), "{form}");
    }

    // xz files are only unpacked. This one was made with liblzma from a tar file with `in/one`.
    let xz = b"\xfd7zXZ\x00\x00\x04\xe6\xd6\xb4F\x02\x00!\x01\x08\x00\x00\x00\xd8\x0f#\x13\xe0'\xff\x00Y]\x004\x9b\x81\xe5z\x06\x06\xdc\xfe\xf8]\x86\x9e\xf1\x16`\xa0\xe9\\\xfa\xaa<\x10\xaa\x8a\x19\xa7\x89$\xd8hO\xe1\x8c8w\xd6\x05\xe8s3\xe0\x02{mz\x85:\x97\x9d\xf0\x8a4'\x8e\xdf\xb4\xacLm\xf8\xef\xec\x97\xb3O`f[:\xf5\xceKiv\x0e\xd7d\x04\xd1\xd5\xc7\x08\x8b\x14HI}\x00\x00\x00\x00\x00\x87}\xff\xc7\xe5\xc9\xde\xea\x00\x01u\x80P\x00\x00\x00\x9f\xf7Q\xe2\xb1\xc4g\xfb\x02\x00\x00\x00\x00\x04YZ";
    std::fs::write(top.path("x.tar.xz"), xz).expect("a file");
    assert_eq!(run(&["unpack", "x.tar.xz", "to.xz"]), silent);
    let mut got = Vec::new();
    tree(&top.path("to.xz"), "", &mut got);
    assert!(got.contains(&("/in/one".to_string(), b"one".to_vec())), "{got:?}");
    std::fs::write(top.path("half.tar.xz"), &xz[..xz.len() / 2]).expect("a file");
    assert_eq!(run(&["unpack", "half.tar.xz", "half"]).0, Some(2));
    assert_eq!(
        run(&["pack", "from", "y.tar.xz"]),
        (Some(2), String::new(), "varc: y.tar.xz: files of this kind are only unpacked\n".to_string())
    );

    // Names that lead out, in a tar file made here.
    let mut tar: Vec<u8> = ["../out", "/tmp/varc-out", "in/../../out", "fine", "link/in"].into_iter().flat_map(tar_entry).collect();
    tar.extend([0; 1024]);
    std::fs::write(top.path("out.tar"), &tar).expect("a file");
    std::fs::write(top.path("out3.tar"), [&tar[..4096], &[0; 1024]].concat()).expect("a file");
    let left = |n| format!("varc: {n}: leads out of the directory, left out\n");
    let all = left("../out") + &left("/tmp/varc-out") + &left("in/../../out");
    assert_eq!(run(&["unpack", "out3.tar", "to.out"]), (Some(1), String::new(), all.clone()));
    let mut got = Vec::new();
    tree(&top.path("to.out"), "", &mut got);
    assert_eq!(got, [("/fine".to_string(), b"bad".to_vec())]);
    assert!(!top.path("out").exists());
    // Links that somebody put there are replaced or refused, and never followed.
    #[cfg(unix)]
    {
        std::fs::create_dir(top.path("linked")).expect("a directory");
        std::os::unix::fs::symlink("../victim", top.path("linked/fine")).expect("a link");
        std::os::unix::fs::symlink("..", top.path("linked/link")).expect("a link");
        std::fs::write(top.path("victim"), "safe").expect("a file");
        assert_eq!(run(&["unpack", "out.tar", "linked"]), (Some(2), String::new(), all + "varc: link/in: not a directory\n"));
        assert_eq!(std::fs::read(top.path("victim")).expect("a file"), b"safe");
        assert_eq!(std::fs::read(top.path("linked/fine")).expect("a file"), b"bad");
        assert!(!top.path("in").exists());
    }
}

/// What Windows takes for a way out of the directory is left out on every system.
#[test]
fn varc_leaves_out_names_that_lead_out_on_windows() {
    let top = TempDir::new("varc-names");
    let exe = top.path("varc");
    build("varc", &exe, &[]);
    std::fs::create_dir_all(top.path("deep/er/in")).expect("directories");
    let bad = [
        r"..\evil",
        r"..\..\evil",
        r"sub/..\..\..\evil",
        r"in\evil",
        r"\evil",
        r"\\localhost\C$\evil",
        "C:/evil",
        "C:evil",
        "a/../C:/evil",
    ];
    let names: Vec<&str> = bad.into_iter().chain(["12-30/fine"]).collect();
    let tar: Vec<u8> = names.iter().flat_map(|n| tar_entry(n)).chain([0; 1024]).collect();
    std::fs::write(top.path("deep/er/x.tar"), tar).expect("a file");
    std::fs::write(top.path("deep/er/x.zip"), zip_of(&names)).expect("a file");
    let left: String = bad.iter().map(|n| format!("varc: {n}: leads out of the directory, left out\n")).collect();
    for (file, to) in [("x.tar", "in"), ("x.zip", "in2"), ("x.zip", "in")] {
        let r = Command::new(&exe).args(["unpack", file, to]).current_dir(top.path("deep/er")).output().expect("start");
        assert_eq!((r.status.code(), &*String::from_utf8_lossy(&r.stderr)), (Some(1), &left[..]), "{file}");
    }
    let mut got = Vec::new();
    tree(&top.path("deep"), "", &mut got);
    let got: Vec<&str> = got.iter().map(|(n, _)| &n[..]).collect();
    let fine = ["/er/in", "/er/in/12-30", "/er/in/12-30/fine", "/er/in2", "/er/in2/12-30", "/er/in2/12-30/fine"];
    assert_eq!(got, [&["/er"], &fine[..], &["/er/x.tar", "/er/x.zip"]].concat());
    assert!(!top.path("evil").exists() && !Path::new("C:/evil").exists());
    // A junction needs no rights on Windows. A name goes neither through it nor in its place.
    #[cfg(windows)]
    {
        std::fs::create_dir(top.path("j")).expect("a directory");
        std::fs::create_dir(top.path("victim")).expect("a directory");
        let made = Command::new("cmd").args(["/c", "mklink", "/J", r"j\there", "victim"]).current_dir(&top.0).output().expect("start");
        assert!(made.status.success(), "{}", String::from_utf8_lossy(&made.stderr));
        for (name, status, said) in [
            (r"there\through", 1, "varc: there\\through: leads out of the directory, left out\n"),
            ("there/through", 2, "varc: there/through: not a directory\n"),
            ("there", 2, "varc: there: is a directory\n"),
        ] {
            std::fs::write(top.path("j.tar"), [&tar_entry(name)[..], &[0; 1024]].concat()).expect("a file");
            std::fs::write(top.path("j.zip"), zip_of(&[name])).expect("a file");
            for file in ["j.tar", "j.zip"] {
                let r = Command::new(&exe).args(["unpack", file, "j"]).current_dir(&top.0).output().expect("start");
                assert_eq!((r.status.code(), &*String::from_utf8_lossy(&r.stderr)), (Some(status), said), "{file}: {name}");
                assert_eq!(std::fs::read_dir(top.path("victim")).expect("a list").count(), 0, "{file}: {name}");
            }
        }
    }
}

/// What is there stays until something complete takes its place, and nothing that was begun is left behind.
#[test]
fn varc_replaces_only_with_what_is_complete() {
    let top = TempDir::new("varc-old");
    let exe = top.path("varc");
    build("varc", &exe, &[]);
    let run = |args: &[&str]| {
        let r = Command::new(&exe).args(args).current_dir(&top.0).output().expect("start");
        (r.status.code(), String::from_utf8_lossy(&r.stdout).into_owned(), String::from_utf8_lossy(&r.stderr).into_owned())
    };
    let files = |dir: &str| {
        let mut all = Vec::new();
        tree(&top.path(dir), "", &mut all);
        all
    };
    let write = |name: &str, s: &[u8]| std::fs::write(top.path(name), s).expect("a file");
    std::fs::create_dir(top.path("from")).expect("a directory");
    std::fs::create_dir(top.path("to")).expect("a directory");
    let text: Vec<u8> = (0..60_000u32).flat_map(|i| (i.wrapping_mul(i) / 7).to_le_bytes()).collect();
    write("from/one", b"one");
    write("from/two", &text);
    let whole = [("/one".to_string(), b"one".to_vec()), ("/two".to_string(), text.clone())];

    // The archive lies in the directory that is packed: neither the old one nor the new one is in it.
    for form in ["tar", "tar.gz", "zip"] {
        let (file, to) = (format!("from/x.{form}"), format!("in.{form}"));
        assert_eq!(run(&["pack", "from", &file]), (Some(0), String::new(), String::new()));
        let said = format!("varc: {file}: is the archive itself, not packed\n");
        assert_eq!(run(&["pack", "from", &file]), (Some(0), String::new(), said));
        assert_eq!(run(&["unpack", &file, &to]).0, Some(0));
        assert_eq!(files(&to), whole, "{form}");
        std::fs::rename(top.path(&file), top.path(&format!("x.{form}"))).expect("rename");
    }

    // One byte of `two` is another one, or the file ends in it.
    let zip = std::fs::read(top.path("x.zip")).expect("an archive");
    let mut wrong = zip.clone();
    let at = zip.len() - 30_000;
    wrong[at] ^= 1;
    write("wrong.zip", &wrong);
    let tar = std::fs::read(top.path("x.tar")).expect("an archive");
    write("wrong.tar", &tar[..100_000]);
    for form in ["zip", "tar"] {
        write("to/two", b"old");
        assert_eq!(run(&["unpack", &format!("wrong.{form}"), "to"]).0, Some(2), "{form}");
        assert_eq!(files("to"), [("/one".to_string(), b"one".to_vec()), ("/two".to_string(), b"old".to_vec())], "{form}");
    }

    // The checksum of these comes after the files: it is an error, but `two` has its name by then. docs/LIBRARY.md says so.
    for form in ["tar.gz", "tar.zst", "tar.lz4"] {
        assert_eq!(run(&["pack", "in.zip", &format!("y.{form}")]).0, Some(0));
        let mut bytes = std::fs::read(top.path(&format!("y.{form}"))).expect("an archive");
        // The last bytes are the checksum, but for gzip, where the length follows.
        let at = bytes.len() - if form == "tar.gz" { 8 } else { 4 };
        bytes[at] ^= 1;
        write(&format!("wrong.{form}"), &bytes);
        write("to/two", b"old");
        assert_eq!(run(&["unpack", &format!("wrong.{form}"), "to"]).0, Some(2), "{form}");
        assert_eq!(files("to"), whole, "{form}");
    }

    // What is to be packed is not there, is a file, or cannot be read: nothing is written.
    std::fs::create_dir(top.path("closed")).expect("a directory");
    write("closed/one", b"one");
    let mut sources = vec![("typo", "no such file or directory"), ("from/one", "not a directory")];
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(top.path("closed"), std::fs::Permissions::from_mode(0o000)).expect("the mode");
        if std::fs::read_dir(top.path("closed")).is_err() {
            sources.push(("closed", "permission denied"));
        } else {
            eprintln!("skipped: this user can read every directory");
        }
    }
    for (from, why) in &sources {
        for form in ["tar", "tar.gz", "tar.zst", "zip"] {
            let (old, new) = (format!("kept.{form}"), format!("none.{form}"));
            write(&old, b"old");
            for file in [&old, &new] {
                assert_eq!(run(&["pack", from, file]), (Some(2), String::new(), format!("varc: {from}: {why}\n")), "{form}");
            }
            assert_eq!(std::fs::read(top.path(&old)).expect("a file"), b"old", "{from}, {form}");
            assert!(!top.path(&new).exists());
        }
    }
    // Inside of a directory it is left out.
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let mode = |name: &str, mode| std::fs::set_permissions(top.path(name), std::fs::Permissions::from_mode(mode)).expect("the mode");
        if sources.len() == 3 {
            std::fs::create_dir_all(top.path("outer/closed")).expect("directories");
            write("outer/one", b"one");
            mode("outer/closed", 0o000);
            let said = "varc: outer/closed: permission denied\n".to_string();
            assert_eq!(run(&["pack", "outer", "outer.tar"]), (Some(1), String::new(), said));
            assert_eq!(run(&["list", "outer.tar"]).1.lines().count(), 2);
            mode("outer/closed", 0o755);
        }
        mode("closed", 0o755);
    }

    // A name that is that of the directory itself, which is a link here.
    #[cfg(unix)]
    for name in [".", "a/.."] {
        std::fs::create_dir_all(top.path("real/a")).expect("a directory");
        std::os::unix::fs::symlink("real", top.path("link")).expect("a link");
        write("self.tar", &[&tar_entry(name)[..], &[0; 1024]].concat());
        assert_eq!(run(&["unpack", "self.tar", "link"]), (Some(2), String::new(), format!("varc: {name}: is a directory\n")));
        assert!(std::fs::symlink_metadata(top.path("link")).expect("a link").is_symlink());
        assert_eq!(files("real"), [("/a".to_string(), Vec::new())]);
        std::fs::remove_file(top.path("link")).expect("a link");
    }

    // Linux has files that cannot be read: how fast the network is that has no wire. An archive without them is none.
    let odd = "/sys/class/net/lo";
    if std::fs::File::open(format!("{odd}/speed")).is_ok() && std::fs::read(format!("{odd}/speed")).is_err() {
        for form in ["tar", "tar.zst", "zip"] {
            let file = format!("old.{form}");
            write(&file, b"old");
            let (status, _, said) = run(&["pack", odd, &file]);
            assert_eq!(status, Some(2), "{form}: {said}");
            assert!(said.ends_with(&format!("varc: {file}: not written, invalid argument\n")), "{form}: {said}");
            assert_eq!(std::fs::read(top.path(&file)).expect("a file"), b"old", "{form}");
            assert_eq!(run(&["pack", odd, &format!("new.{form}")]).0, Some(2));
            assert!(!top.path(&format!("new.{form}")).exists());
        }
    } else {
        eprintln!("skipped: there is no file here that opens and cannot be read");
    }
    let left: Vec<_> = files(".").into_iter().map(|f| f.0).filter(|n| n.contains(".part")).collect();
    assert!(left.is_empty(), "{left:?}");
}
