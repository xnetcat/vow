//! Services (docs/LANGUAGE.md 5.10) as a program on disk has them: between files, in `vow test`, and
//! what they cost.

mod common;
use common::*;

fn write(dir: &TempDir, files: &[(&str, &str)]) {
    for (name, text) in files {
        std::fs::write(dir.path(name), text).expect("write");
    }
}

const LIB: &str = r#"
type lib.Text : Own { text(s: Str), none }
proc lib.really(ref path: Str) -> lib.Text { lib.Text.text(Str.clone(path)) }
service lib.Files { read(ref path: Str) -> lib.Text = lib.really }
proc lib.size(ref path: Str) -> i64 needs lib.Files {
  match lib.Files.read(path) { text(s) => { let n = Str.len(s); Str.drop(s); n }, none => -1 }
}
"#;

/// A service of another file, also through a third one, and one that the file does not see.
#[test]
fn services_between_files() {
    let dir = TempDir::new("services");
    write(&dir, &[
        ("lib.vow", LIB),
        ("mid.vow", "import \"./lib.vow\";\nproc mid.double(ref p: Str) -> i64 needs lib.Files { lib.size(p) * 2 }\nproc mid.fixed(ref p: Str) -> i64 { provide lib.Files { read(p) => lib.Text.none } { mid.double(p) } }\n"),
        ("main.vow", "import \"./mid.vow\";\nproc main() -> i64 { mid.fixed(\"abc\") + 10 }\n"),
        ("lost.vow", "import \"./mid.vow\";\nproc main() -> i64 { mid.double(\"abc\") }\n"),
        ("real.vow", "import \"./mid.vow\";\nproc main() -> i64 needs lib.Files { mid.double(\"abc\") }\n"),
        ("needs.vow", "proc needs.f() -> i64 needs lib.Files { 1 }\n"),
        ("uses.vow", "proc uses.f() -> i64 { lib.size(\"abc\") }\n"),
        ("hidden1.vow", "import \"./lib.vow\";\nimport \"./needs.vow\";\nproc main() -> i64 { 1 }\n"),
        ("hidden2.vow", "import \"./lib.vow\";\nimport \"./uses.vow\";\nproc main() -> i64 { 1 }\n"),
    ]);
    let run = |name: &str| vow(&["run", s(&dir.path(name))]);
    assert_eq!(run("main.vow").status, Some(8));
    assert_eq!(run("real.vow").status, Some(6));
    for (name, code) in [("lost.vow", "E1050"), ("hidden1.vow", "E1015"), ("hidden2.vow", "E1015")] {
        let out = run(name);
        assert_eq!(out.status, Some(125), "{name}");
        assert!(out.stderr.contains(code) && out.stderr.contains("1 error(s)"), "{name}: {}", out.stderr);
    }
}

/// `vow test` runs tests with fakes, and gives the real operations to one that says what it needs.
#[test]
fn tests_with_and_without_fakes() {
    let dir = TempDir::new("service-tests");
    write(
        &dir,
        &[
            ("lib.vow", LIB),
            (
                "main.vow",
                r#"
import "./lib.vow";
proc test.fake() -> Bool { provide lib.Files { read(p) => lib.Text.none } { lib.size("abc") == -1 } }
proc test.real() -> Bool needs lib.Files { lib.size("abc") == 3 }
proc test.wrong() -> Bool needs lib.Files { lib.size("abc") == 4 }
proc main() -> i64 { 0 }
"#,
            ),
        ],
    );
    let out = vow(&["test", s(&dir.path("main.vow"))]);
    assert_eq!(out.status, Some(1), "{}{}", out.stdout, out.stderr);
    assert!(out.stdout.contains("2 passed, 1 failed"), "{}", out.stdout);
}

/// A program that gets its operations as a service is the same machine code as one that calls them: the
/// functions are compiled away, and nothing is left of the service. (The sums wrap around: a message about one
/// would have the name of the file in it.)
#[test]
fn a_real_service_costs_nothing() {
    let program = |needs: &str, now: &str, plus: &str, service: &str| {
        format!(
            "import \"std/time.vow\";
proc plus(a: i64, ref s: Str) -> i64 {{ a +% Str.len(s) }}
{service}
proc round(n: i64, ref s: Str) -> i64 {needs} {{ let t = {now}(); let u = {plus}(n, s); if t < 0 {{ 0 }} else {{ u }} }}
proc work(n: i64, ref s: Str) -> i64 {needs} {{
  loop (i: i64 = 0, all: i64 = 0) -> i64 {{ if i < n {{ continue(i + 1, all +% round(i, s)) }} else {{ break(all) }} }}
}}
proc main() -> i64 {needs} {{ work(100, \"abc\") }}
"
        )
    };
    let dir = TempDir::new("service-cost");
    let service = "service Clock { now() -> i64 = time.now, add(a: i64, ref s: Str) -> i64 = plus }";
    write(
        &dir,
        &[("with.vow", &program("needs Clock", "Clock.now", "Clock.add", service)), ("without.vow", &program("", "time.now", "plus", ""))],
    );
    let build = |name: &str, target: &str| {
        let out = dir.path(&format!("{name}-{target}"));
        let built = vow(&["build", s(&dir.path(&format!("{name}.vow"))), "--target", target, "-o", s(&out)]);
        assert_eq!(built.status, Some(0), "{}", built.stderr);
        std::fs::read(out).expect("the program")
    };
    for target in ["wasm", "linux-x86_64", "linux-arm64", "macos-arm64"] {
        assert!(build("with", target) == build("without", target), "{target}");
    }
}

/// The example: its tests with fakes, and the program with the files and the clock of the machine.
#[test]
fn the_example() {
    let example = root().join("examples/services.vow");
    let out = vow(&["test", s(&example)]);
    assert!(out.status == Some(0) && out.stdout.contains("3 passed, 0 failed"), "{}{}", out.stdout, out.stderr);

    let dir = TempDir::new("reminders");
    let (program, file) = (dir.path("remind"), dir.path("reminders.txt"));
    assert_eq!(vow(&["build", s(&example), "-o", s(&program)]).status, Some(0));
    let remind = |args: &[&str]| {
        let out = std::process::Command::new(&program).arg(&file).args(args).output().expect("run");
        (out.status.code(), String::from_utf8(out.stdout).expect("text"), String::from_utf8(out.stderr).expect("text"))
    };
    let (status, out, err) = remind(&[]);
    assert!(status == Some(1) && out.is_empty() && err == "no such file or directory\n", "{out}{err}");
    for (seconds, what) in [("3600", "tea"), ("0", "eggs"), ("-5", "a walk")] {
        assert_eq!(remind(&[seconds, what]), (Some(0), String::new(), String::new()));
    }
    assert_eq!(remind(&["soon", "tea"]), (Some(1), String::new(), "invalid argument\n".into()));
    assert_eq!(remind(&[]), (Some(0), "eggs\na walk\n".into(), String::new()));
    assert_eq!(remind(&[]), (Some(0), String::new(), String::new()));
    let left = std::fs::read_to_string(&file).expect("the file");
    assert!(left.ends_with(" tea\n") && left.lines().count() == 1, "{left}");
    assert_eq!(std::fs::read_dir(file.parent().expect("a folder")).expect("list").count(), 2, "a file was left behind");
}
