//! `apps/`: tools that do the work of well-known ones, and print the same. What is expected is what the well-known ones printed
//! (`apps/cases.py`). Every tool has a file here with what its cases cannot say. On Windows the cases alone run.
#![cfg_attr(windows, allow(dead_code))]

#[path = "../common/mod.rs"]
mod common;
use common::*;

#[cfg(unix)]
mod install;
#[cfg(unix)]
mod vfd;
#[cfg(unix)]
mod vgrep;
#[cfg(unix)]
mod vjq;
#[cfg(unix)]
mod vsort;
#[cfg(unix)]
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
#[cfg(unix)]
fn name(field: &str) -> std::ffi::OsString {
    std::os::unix::ffi::OsStringExt::from_vec(plain(field))
}

/// The same. In `n\nl`, a file of `vfd`, `~` stands for the end of a line, in what is expected, too.
#[cfg(windows)]
fn name(field: &str) -> std::ffi::OsString {
    String::from_utf8(plain(field)).expect("a name").replace('\n', "~").into()
}

/// Whether Windows has no file with this name: a device, or a name with a space at its end or, in `names` of `vwc`, control characters.
fn impossible(name: &str) -> bool {
    name == "nul" || name.ends_with("sp ") || name.starts_with("names")
}

/// Makes the link `path`.
#[cfg(unix)]
fn link(to: std::ffi::OsString, path: &Path) {
    std::os::unix::fs::symlink(to, path).expect("a link");
}

/// The same. It says whether a directory is meant, and has the separator of Windows, without which Windows does not follow it.
#[cfg(windows)]
fn link(to: std::ffi::OsString, path: &Path) {
    use std::os::windows::fs::{symlink_dir, symlink_file};
    let to = to.into_string().expect("a name").replace('/', "\\");
    let made = if path.with_file_name(&to).is_dir() { symlink_dir(to, path) } else { symlink_file(to, path) };
    made.expect("a link");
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
            if !(cfg!(windows) && impossible(path.strip_prefix(dir).expect("in it").to_str().expect("a text"))) {
                std::fs::write(path, plain(content)).expect("a file");
            }
        } else if kind == "dir" {
            std::fs::create_dir_all(dir.join(name(rest))).expect("a directory");
        } else if kind == "link" {
            let (path, to) = rest.split_once('\t').expect("a path and where it leads");
            // It is there already when the cases run once more, with the module.
            let path = dir.join(name(path));
            if path.symlink_metadata().is_err() {
                link(name(to), &path);
            }
        } else if kind == "like" || kind == "errors" || kind == "sorted" || kind == "steady" {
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

/// Whether a case expects what Windows cannot have: see `the_cases_on_windows`.
fn of_linux(tool: &str, case: &Case) -> bool {
    let out = String::from_utf8_lossy(&case.out);
    let link = tool == "vfd" && matches!(&case.args[..], [size, limit] if size == "-S" && limit.ends_with("1b"));
    link || case.args.iter().any(|a| impossible(a)) || out.lines().any(impossible)
}

/// What is wrong when a tool runs a case. `errors`: what is printed about errors is compared, too.
fn fault(tool: &str, dir: &Path, errors: bool, case: &Case, command: &mut Command) -> Option<String> {
    if cfg!(windows) && of_linux(tool, case) {
        return None;
    }
    command.envs(case.env.iter().map(|(name, value)| (name, value)));
    let ran = run(command, &case.args, &case.input, dir);
    let [out, err, wanted] = [&ran.out, &ran.err, &case.out].map(|b| String::from_utf8_lossy(b).into_owned());
    let wanted = if cfg!(windows) && tool == "vfd" { wanted.replace("n\nl", "n~l") } else { wanted };
    let place = format!("apps/{tool}/cases.txt:{}: {:?}", case.line, case.args);
    if (out.as_str(), ran.status) != (&wanted, Some(case.status)) {
        return Some(format!("{place}:\n{out:?}, status {:?}, where\n{wanted:?}, status {} is expected: {err}", ran.status, case.status));
    }
    // The same but for the name in front.
    let (name, ours) = (format!("{}: ", &tool[1..]), format!("{tool}: "));
    let renamed = |l: &str| l.strip_prefix(&name).map(|l| [&ours, l].concat()).unwrap_or_else(|| l.to_string());
    let expected: String = String::from_utf8_lossy(&case.err).split_inclusive('\n').map(renamed).collect();
    (errors && err != expected).then(|| format!("{place}: it says\n{err:?}, where\n{expected:?} is expected"))
}

/// Runs the cases of `NAME.txt` with the tool in several threads, one of `step`, each time with what `command` makes. The faults.
fn faults(tool: &str, dir: &Path, errors: bool, step: usize, command: impl Fn() -> Command + Sync) -> Vec<String> {
    let cases = cases(tool, dir);
    assert!(50 < cases.len(), "{} cases", cases.len());
    let next = AtomicUsize::new(0);
    let some = || {
        let mine = || cases.get(next.fetch_add(step, Ordering::Relaxed));
        std::iter::from_fn(mine).filter_map(|case| fault(tool, dir, errors, case, &mut command())).collect::<Vec<_>>()
    };
    std::thread::scope(|scope| {
        let threads: Vec<_> = (0..4).map(|_| scope.spawn(some)).collect();
        threads.into_iter().flat_map(|t| t.join().expect("no panic")).collect()
    })
}

fn compare(tool: &str, dir: &Path, errors: bool, step: usize, command: impl Fn() -> Command + Sync) {
    let faults = faults(tool, dir, errors, step, command);
    assert!(faults.is_empty(), "{} faults\n{}", faults.len(), faults.join("\n"));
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
    // The path without links, which is the one that the system gives a program that runs there.
    let files = files.canonicalize().expect("a path");
    (top, files)
}

/// The cases of every tool, on Windows, but for those about files that Windows cannot have, and about the size of a link, which is 0 there.
#[cfg(windows)]
#[test]
fn the_cases_on_windows() {
    let (mut all, mut left_out) = (Vec::new(), 0);
    for tool in tools() {
        let top = TempDir::new(&tool);
        let files = top.path("files");
        std::fs::create_dir_all(&files).expect("a directory");
        let exe = top.path(&format!("{tool}.exe"));
        build(&tool, &exe, &[]);
        all.extend(faults(&tool, &files, tool == "vjq", 1, || Command::new(&exe)));
        left_out += cases(&tool, &files).iter().filter(|c| of_linux(&tool, c)).count();
    }
    assert!(all.is_empty(), "{} faults\n{}", all.len(), all.join("\n"));
    assert!(left_out < 12, "{left_out} cases are left out");
}
