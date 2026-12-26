//! `apps/`: tools that do the work of well-known ones, and print the same. What is expected is what the well-known ones printed
//! (`apps/cases.py`). Every tool has a file here with what its cases cannot say.

#[path = "../common/mod.rs"]
mod common;
use common::*;

#[cfg(unix)]
mod damage;
mod install;
mod vawk;
mod vbat;
mod vdiff;
mod vdu;
mod vfd;
mod vgrep;
mod vhash;
mod vjq;
mod vloc;
mod vmd;
mod vreplace;
mod vsed;
mod vsort;
mod vtoml;
mod vwc;

use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

/// The directories in `apps/` with a program.
fn tools() -> Vec<String> {
    let entries = std::fs::read_dir(root().join("apps")).expect("apps");
    let names = entries.map(|e| e.expect("an entry").path()).filter(|p| p.join("main.vow").exists());
    let mut names: Vec<String> = names.map(|p| p.file_name().expect("a name").to_string_lossy().into_owned()).collect();
    names.sort();
    names
}

/// A tool is found by its directory: the archive of the release, `apps/cases.py` and `apps/bench.py` have no lists.
#[test]
fn every_tool_is_complete() {
    let readme = std::fs::read_to_string(root().join("apps/README.md")).expect("the README");
    let this = include_str!("main.rs");
    for tool in tools() {
        for file in ["vow.pkg", "README.md", "cases.txt", "bench.py"] {
            assert!(root().join("apps").join(&tool).join(file).is_file(), "apps/{tool}/{file} is missing");
        }
        assert!(this.contains(&format!("\nmod {tool};\n")), "{tool} has no file beside main.rs");
        assert!(readme.contains(&format!("[`{tool}`]({tool}/README.md)")), "{tool} is not in the table of apps/README.md");
    }
}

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
    env: Vec<(String, String)>,
    input: Vec<u8>,
    out: Vec<u8>,
    err: Vec<u8>,
    status: i32,
}

/// A field that names a file.
fn name(field: &str) -> std::ffi::OsString {
    std::os::unix::ffi::OsStringExt::from_vec(plain(field))
}

/// Makes the files of `apps/TOOL/cases.txt` in `dir`; the cases in it.
fn cases(tool: &str, dir: &Path) -> Vec<Case> {
    let text = std::fs::read_to_string(root().join("apps").join(tool).join("cases.txt")).expect("the cases");
    let mut cases: Vec<Case> = Vec::new();
    for (i, line) in text.lines().enumerate().filter(|(_, line)| !line.starts_with('#')) {
        let (kind, rest) = line.split_once('\t').unwrap_or((line, ""));
        if kind == "file" {
            let (path, content) = rest.split_once('\t').expect("a path and a text");
            let path = dir.join(name(path));
            std::fs::create_dir_all(path.parent().expect("a directory")).expect("a directory");
            std::fs::write(path, plain(content)).expect("a file");
        } else if kind == "dir" {
            std::fs::create_dir_all(dir.join(name(rest))).expect("a directory");
        } else if kind == "link" {
            let (path, to) = rest.split_once('\t').expect("a path and where it leads");
            // It is there already when the cases run once more, with the module.
            let path = dir.join(name(path));
            if path.symlink_metadata().is_err() {
                std::os::unix::fs::symlink(name(to), path).expect("a link");
            }
        } else if kind == "like" || kind == "errors" || kind == "sorted" || kind == "unordered" || kind == "steady" {
            // For apps/cases.py.
        } else if kind == "run" {
            let args = line.split('\t').skip(1).map(|a| String::from_utf8(plain(a)).expect("an argument")).collect();
            cases.push(Case { line: i + 1, args, ..Case::default() });
        } else if let Some(case) = cases.last_mut() {
            let mut text = plain(rest);
            if kind == "out" || kind == "err" {
                text.push(b'\n');
            }
            match kind {
                "in" => case.input = text,
                "env" => {
                    let (name, value) = rest.split_once('\t').expect("a name and a value");
                    case.env.push((name.to_string(), value.to_string()));
                }
                "out" | "out-" => case.out.extend(text),
                "err" | "err-" => case.err.extend(text),
                "status" => case.status = rest.parse().expect("a number"),
                _ => assert!(line.trim().is_empty(), "{tool}: line {}: {line}", i + 1),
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

/// Runs a tool in `dir`. Without `input` there is none, as from `/dev/null`. `PWD` stays that of the tests, which is another directory.
fn run(tool: &mut Command, args: &[String], input: &[u8], dir: &Path) -> Ran {
    let stdin = if input.is_empty() { Stdio::null() } else { Stdio::piped() };
    tool.args(args).current_dir(dir).env("HOME", dir).env_remove("XDG_CONFIG_HOME");
    let mut child = tool.stdin(stdin).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().expect("start");
    if let Some(mut to) = child.stdin.take() {
        // A program that found a mistake in its arguments does not read.
        let _ = to.write_all(input);
    }
    let out = child.wait_with_output().expect("the end");
    Ran { out: timeless(&out.stdout), err: out.stderr, status: out.status.code() }
}

fn build(tool: &str, exe: &Path, options: &[&str]) {
    let source = root().join(format!("apps/{tool}/main.vow"));
    // Without a cache `vjq` takes 20 seconds of a processor, and there may be few that are free.
    let mut command = Command::new(vow_bin());
    let out = run_cmd(command.args([&["build", s(&source), "-o", s(exe)], options].concat()), Duration::from_secs(600));
    assert_eq!(out.status, Some(0), "{}", out.stderr);
}

/// Runs the cases of `NAME.txt` with the tool in several threads, one of `step`, each time with what `command` makes.
/// `errors`: what is printed about errors is compared, too.
fn compare(tool: &str, dir: &Path, errors: bool, step: usize, command: impl Fn() -> Command + Sync) {
    let cases = cases(tool, dir);
    assert!(50 < cases.len(), "{} cases", cases.len());
    let text = std::fs::read_to_string(root().join("apps").join(tool).join("cases.txt")).expect("the cases");
    let unordered = text.lines().any(|line| line == "unordered");
    let in_order = |out: &[u8]| {
        let text = String::from_utf8_lossy(out).into_owned();
        let mut lines: Vec<&str> = text.split_inclusive('\n').collect();
        if unordered {
            lines.sort();
        }
        lines.concat()
    };
    let next = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                while let Some(case) = cases.get(next.fetch_add(step, Ordering::Relaxed)) {
                    let mut command = command();
                    command.envs(case.env.iter().map(|(name, value)| (name, value)));
                    let ran = run(&mut command, &case.args, &case.input, dir);
                    let place = format!("apps/{tool}/cases.txt:{}: {:?}", case.line, case.args);
                    assert_eq!(in_order(&ran.out), in_order(&case.out), "{place}");
                    assert_eq!(ran.status, Some(case.status), "{place}: {}", String::from_utf8_lossy(&ran.err));
                    if errors {
                        // The same but for the name in front.
                        let (name, ours) = (format!("{}: ", &tool[1..]), format!("{tool}: "));
                        let renamed = |l: &str| l.strip_prefix(&name).map(|l| [&ours, l].concat()).unwrap_or_else(|| l.to_string());
                        let expected: String = String::from_utf8_lossy(&case.err).split_inclusive('\n').map(renamed).collect();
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

/// Runs a tool whose output nobody reads any more after ten bytes: it has to end soon, and to say nothing. Its status.
#[cfg(unix)]
fn unread(tool: &mut Command, args: &[&str], dir: &Path) -> Option<i32> {
    let mut child = tool
        .args(args)
        .current_dir(dir)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("start");
    child.stdout.take().expect("an output").read_exact(&mut [0; 10]).expect("ten bytes");
    let start = std::time::Instant::now();
    while child.try_wait().expect("a child").is_none() {
        if Duration::from_secs(60) < start.elapsed() {
            let _ = child.kill();
            panic!("{args:?}: no end");
        }
        std::thread::sleep(Duration::from_millis(5));
    }
    let out = child.wait_with_output().expect("the end");
    assert_eq!(String::from_utf8_lossy(&out.stderr), "", "{args:?}");
    out.status.code()
}

/// A directory of files, and beside it the tools.
fn place(tag: &str) -> (TempDir, PathBuf) {
    let top = TempDir::new(tag);
    let files = top.path("files");
    std::fs::create_dir_all(&files).expect("a directory");
    // The path without links, which is the one that the system gives a program that runs there.
    let files = files.canonicalize().expect("a path");
    (top, files)
}
