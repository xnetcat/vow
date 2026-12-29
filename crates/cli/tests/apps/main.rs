//! `apps/`: tools that do the work of well-known ones, and print the same. What is expected is what the well-known ones printed
//! (`apps/cases.py`). Every tool has a file here with what its cases cannot say. On Windows the cases alone run.
#![cfg_attr(windows, allow(dead_code))]

#[path = "../common/mod.rs"]
mod common;
use common::*;

#[cfg(unix)]
mod damage;
#[cfg(unix)]
mod deep;
#[cfg(unix)]
mod install;
#[cfg(unix)]
mod like;
mod names;
#[cfg(unix)]
mod readme;
mod rights;
#[cfg(unix)]
mod swapped;
#[cfg(unix)]
mod vawk;
#[cfg(unix)]
mod vbat;
#[cfg(unix)]
mod vdiff;
#[cfg(unix)]
mod vdu;
#[cfg(unix)]
mod vfd;
#[cfg(unix)]
mod vgrep;
#[cfg(unix)]
mod vhash;
#[cfg(unix)]
mod vjq;
#[cfg(unix)]
mod vloc;
#[cfg(unix)]
mod vmd;
#[cfg(unix)]
mod vproto;
#[cfg(unix)]
mod vps;
#[cfg(unix)]
mod vreplace;
#[cfg(unix)]
mod vsed;
#[cfg(unix)]
mod vsort;
#[cfg(unix)]
mod vtoml;
#[cfg(unix)]
mod vwc;

#[cfg(unix)]
use std::io::Read;
use std::io::Write;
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

/// The tools go out with `vow` and say the version of it. A release changes the number in all of them.
#[test]
fn the_tools_have_the_version_of_vow() {
    let version = env!("CARGO_PKG_VERSION");
    let mut wrong = Vec::new();
    for dir in std::fs::read_dir(root().join("apps")).expect("apps").map(|e| e.expect("an entry").path()) {
        let tool = dir.file_name().expect("a name").to_string_lossy().into_owned();
        for name in ["vow.pkg", "vow.lock", "main.vow", "README.md", "cases.txt"] {
            let text = std::fs::read(dir.join(name)).unwrap_or_default();
            let text = String::from_utf8_lossy(&text);
            for (n, line) in text.lines().enumerate() {
                // In the others `version` can be of something else, such as in an example.
                let of_package = name.starts_with("vow.").then(|| "version ".to_string());
                for before in of_package.into_iter().chain([format!("{tool} ")]) {
                    let said = line.split(&before).skip(1).map(|t| t.split(|c: char| !c.is_ascii_digit() && c != '.').next().unwrap_or(""));
                    let numbers = said.filter(|v| v.split('.').filter(|p| !p.is_empty()).count() == 3);
                    wrong.extend(numbers.filter(|v| *v != version).map(|v| format!("apps/{tool}/{name}:{}: {v}", n + 1)));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "vow has the version {version}:\n{}", wrong.join("\n"));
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
    /// The order of the lines is not said.
    unordered: bool,
}

/// A field that names a file.
#[cfg(unix)]
fn name(field: &str) -> std::ffi::OsString {
    std::os::unix::ffi::OsStringExt::from_vec(plain(field))
}

/// The same, but `~` stands for what no name can have on Windows.
#[cfg(windows)]
fn name(field: &str) -> std::ffi::OsString {
    possible(&String::from_utf8(plain(field)).expect("a name")).into()
}

/// The name that a file gets on Windows, whose names have no control characters and none of `<>:"\|?*`.
fn possible(path: &str) -> String {
    let forbidden = |c: char| c.is_ascii_control() || "<>:\"\\|?*".contains(c);
    path.replace(forbidden, "~")
}

/// Whether Windows has no such file: `nul` is a device, and no name ends with a space. With another name the `.gitignore` for `vgrep` would not mean it.
fn missing(path: &str) -> bool {
    path == "nul" || path.ends_with(' ')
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
    let unordered = text.lines().any(|line| line == "unordered");
    let mut cases: Vec<Case> = Vec::new();
    for (i, line) in text.lines().enumerate().filter(|(_, line)| !line.starts_with('#')) {
        let (kind, rest) = line.split_once('\t').unwrap_or((line, ""));
        if kind == "file" {
            let (field, content) = rest.split_once('\t').expect("a path and a text");
            let path = dir.join(name(field));
            std::fs::create_dir_all(path.parent().expect("a directory")).expect("a directory");
            if !(cfg!(windows) && missing(field)) {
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
        } else if kind == "like" || kind == "errors" || kind == "sorted" || kind == "unordered" || kind == "steady" {
            // For apps/cases.py.
        } else if kind == "run" {
            let args = line.split('\t').skip(1).map(|a| String::from_utf8(plain(a)).expect("an argument")).collect();
            cases.push(Case { line: i + 1, args, unordered, ..Case::default() });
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

/// What of the files of a tool a case cannot say on Windows: the names that a file cannot have there, also as `vdiff` and `vhash` write them, and
/// the files that such a name stands in, which are lists of checksums. `vfd` and `vdu` print a name as it is, so `n\nl` is no such name for them.
fn unsaid(tool: &str) -> (Vec<String>, Vec<String>) {
    let text = std::fs::read_to_string(root().join("apps").join(tool).join("cases.txt")).expect("the cases");
    let files = text.lines().filter_map(|l| l.strip_prefix("file\t")?.split_once('\t'));
    let files: Vec<(String, Vec<u8>)> =
        files.map(|(path, content)| (String::from_utf8(plain(path)).expect("a name"), plain(content))).collect();
    let mut names = Vec::new();
    for (path, _) in &files {
        let last = path.rsplit('/').next().expect("a name");
        let known = matches!(tool, "vfd" | "vdu") && possible(&path.replace('\n', "~")) == path.replace('\n', "~");
        if missing(path) || possible(path) != *path && !known {
            names.extend([last.to_string(), last.replace('\\', "\\\\").replace('\n', "\\n")]);
            names.push(last.replace('\\', "\\\\").replace('"', "\\\"").replace('\x1b', "\\033"));
        }
    }
    // The name of the user 0 is in `/etc/passwd`, which Windows does not have: `vps` shows the number.
    if tool == "vps" {
        names.push("root".to_string());
    }
    let lists = files.into_iter().filter(|(_, content)| names.iter().any(|n| String::from_utf8_lossy(content).contains(n)));
    let lists = lists.map(|(path, _)| path).collect();
    (names, lists)
}

/// Whether a case says what Windows cannot have.
fn of_linux((names, lists): &(Vec<String>, Vec<String>), case: &Case) -> bool {
    let out = String::from_utf8_lossy(&case.out);
    let named = |text: &str| names.iter().any(|n| text.contains(n));
    named(&out) || case.args.iter().any(|a| named(a) || lists.contains(a))
}

/// What is wrong when a tool runs a case. `errors`: what is printed about errors is compared, too.
fn fault(tool: &str, dir: &Path, errors: bool, case: &Case, command: &mut Command) -> Option<String> {
    command.envs(case.env.iter().map(|(name, value)| (name, value)));
    let ran = run(command, &case.args, &case.input, dir);
    // Bytes are compared: as text, all that are no UTF-8 look the same.
    let out = if cfg!(windows) && matches!(tool, "vfd" | "vdu") {
        String::from_utf8_lossy(&ran.out).replace("n~l", "n\nl").into_bytes()
    } else {
        ran.out
    };
    let err = String::from_utf8_lossy(&ran.err).into_owned();
    let place = format!("apps/{tool}/cases.txt:{}: {:?}", case.line, case.args);
    let in_order = |text: &[u8]| {
        let mut lines: Vec<&[u8]> = text.split_inclusive(|b| *b == b'\n').collect();
        if case.unordered {
            lines.sort();
        }
        lines.concat()
    };
    if (in_order(&out), ran.status) != (in_order(&case.out), Some(case.status)) {
        let [out, wanted] = [&out, &case.out].map(|b| b.escape_ascii().to_string());
        return Some(format!("{place}:\n{out}, status {:?}, where\n{wanted}, status {} is expected: {err}", ran.status, case.status));
    }
    // The same but for the name in front.
    let (name, ours) = (format!("{}: ", &tool[1..]), format!("{tool}: "));
    let renamed = |l: &str| l.strip_prefix(&name).map(|l| [&ours, l].concat()).unwrap_or_else(|| l.to_string());
    let expected: String = String::from_utf8_lossy(&case.err).split_inclusive('\n').map(renamed).collect();
    (errors && err != expected).then(|| format!("{place}: it says\n{err:?}, where\n{expected:?} is expected"))
}

/// Runs the cases of `NAME.txt` with the tool in several threads, one of `step`, each time with what `command` makes. The faults.
fn faults(tool: &str, dir: &Path, errors: bool, step: usize, command: impl Fn() -> Command + Sync) -> Vec<String> {
    let mut cases = cases(tool, dir);
    assert!(50 < cases.len(), "{} cases", cases.len());
    if cfg!(windows) {
        let unsaid = unsaid(tool);
        cases.retain(|c| !of_linux(&unsaid, c));
    }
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

/// Runs a tool whose output nobody reads any more after ten bytes: it has to end soon, and to say nothing. Its status.
#[cfg(unix)]
fn unread(tool: &mut Command, args: &[&str], dir: &Path) -> Option<i32> {
    let mut child =
        tool.args(args).current_dir(dir).stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().expect("start");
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

/// Reads the bytes of a message and writes them again.
const COPY: &str = r#"
import "all.vow";
import "std/env.vow";
import "std/json.vow";
import "std/text.vow";
proc main() -> i64 {
  let ok(s) = io.read_stdin() else { error(_) => 3 };
  let r = shop.type_.Item.read(s);
  Str.drop(s);
  match r {
    error(why) => {
      let line = $"{why}\n";
      io.eprint_str(line);
      Str.drop(line);
      Str.drop(why);
      1
    },
    ok(x) => {
      let out = shop.type_.Item.write(x);
      shop.type_.Item.free(x);
      io.print_str(out);
      Str.drop(out);
      0
    },
  }
}
"#;

fn compile(source: &Path, exe: &Path, options: &[&str]) {
    let mut command = Command::new(vow_bin());
    let out = run_cmd(command.args([&["build", s(source), "-o", s(exe)], options].concat()), Duration::from_secs(600));
    assert_eq!(out.status, Some(0), "{}", out.stderr);
}

/// The cases of `vproto` are for a program with its code: this makes `all.vow` and `copy.vow` in the directory of the cases, and builds the program.
fn copy_program(top: &TempDir, files: &Path) -> PathBuf {
    let exe = top.path("vproto.exe");
    build("vproto", &exe, &[]);
    let _ = cases("vproto", files);
    let (out, err, status) = say(&mut Command::new(&exe), &["p/all.proto", "-I", ".", "-o", "all.vow"], b"", files);
    assert_eq!((out.as_str(), err.as_str(), status), ("", "", Some(0)));
    std::fs::write(files.join("copy.vow"), COPY).expect("a program");
    let copy = top.path("copy.exe");
    compile(&files.join("copy.vow"), &copy, &[]);
    copy
}

/// Which cases do not run on Windows, because they show the name of a file that it cannot have, or that of a user. Every other case does.
#[test]
fn what_is_left_out_on_windows() {
    let left_out = |tool: &String| {
        let (_top, files) = place(tool);
        let unsaid = unsaid(tool);
        (tool.clone(), cases(tool, &files).iter().filter(|c| of_linux(&unsaid, c)).count())
    };
    let some: Vec<_> = tools().iter().map(left_out).filter(|(_, n)| 0 < *n).collect();
    let some: Vec<_> = some.iter().map(|(tool, n)| (&tool[..], *n)).collect();
    assert_eq!(some, [("vdiff", 2), ("vgrep", 2), ("vhash", 62), ("vloc", 3), ("vps", 12), ("vreplace", 8), ("vsort", 2), ("vwc", 5)]);
}

/// The cases of every tool on Windows. What the files beside this one test needs signals, devices or permissions of Linux.
#[cfg(windows)]
#[test]
fn the_cases_on_windows() {
    let mut all = Vec::new();
    for tool in tools() {
        let top = TempDir::new(&tool);
        // Not a path as `canonicalize` gives it, in which no program can be started.
        let files = top.path("files");
        std::fs::create_dir_all(&files).expect("a directory");
        let exe = if tool == "vproto" {
            copy_program(&top, &files)
        } else {
            let exe = top.path(&format!("{tool}.exe"));
            build(&tool, &exe, &[]);
            exe
        };
        all.extend(faults(&tool, &files, matches!(&tool[..], "vjq" | "vsed"), 1, || Command::new(&exe)));
    }
    assert!(all.is_empty(), "{} faults\n{}", all.len(), all.join("\n"));
}

/// The tools that write a file again, on Windows: it has the new content, stays read-only if it was, and nothing else is left in the directory.
#[cfg(windows)]
#[test]
fn a_changed_file_on_windows() {
    let top = TempDir::new("changed");
    let patch = "--- f\n+++ f\n@@ -1 +1 @@\n-a = 1\n+a = 2\n";
    let work: [(&str, &[&str], &str); 4] = [
        ("vsed", &["-i", "s/1/2/", "f"], ""),
        ("vreplace", &["1", "2", "f"], ""),
        ("vtoml", &["set", "f", "a", "2"], ""),
        ("vdiff", &["--apply"], patch),
    ];
    for (tool, args, input) in work {
        let exe = top.path(&format!("{tool}.exe"));
        build(tool, &exe, &[]);
        for read_only in [false, true] {
            let files = top.path(&format!("{tool}-{read_only}"));
            std::fs::create_dir(&files).expect("a directory");
            let f = files.join("f");
            std::fs::write(&f, "a = 1\n").expect("a file");
            let mut mode = f.metadata().expect("metadata").permissions();
            mode.set_readonly(read_only);
            std::fs::set_permissions(&f, mode).expect("permissions");
            let (_, err, status) = say(&mut Command::new(&exe), args, input.as_bytes(), &files);
            assert_eq!((status, &err[..]), (Some(0), ""), "{tool}, read-only: {read_only}");
            assert_eq!(std::fs::read_to_string(&f).expect("a text"), "a = 2\n", "{tool}");
            assert_eq!(f.metadata().expect("metadata").permissions().readonly(), read_only, "{tool}");
            let names: Vec<_> = std::fs::read_dir(&files).expect("a directory").map(|e| e.expect("an entry").file_name()).collect();
            assert_eq!(names, ["f"], "{tool}");
        }
    }
    // A patch that makes a file: it is open while the one with the content is renamed to its name.
    let files = top.path("new");
    std::fs::create_dir(&files).expect("a directory");
    let patch = "--- /dev/null\n+++ f\n@@ -0,0 +1 @@\n+a = 1\n";
    let (_, err, status) = say(&mut Command::new(top.path("vdiff.exe")), &["--apply"], patch.as_bytes(), &files);
    assert_eq!((status, &err[..]), (Some(0), ""));
    assert_eq!(std::fs::read_to_string(files.join("f")).expect("a text"), "a = 1\n");
    assert_eq!(std::fs::read_dir(&files).expect("a directory").count(), 1);
}
