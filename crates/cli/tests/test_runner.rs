//! `vow test`: which declarations are tests, one process each, and every way a test can
//! fail: `false`, a crash, a hang, a stack overflow, running out of memory. Tests with parameters
//! are in `properties.rs`.

mod common;
use common::*;

use std::process::Command;
use std::time::{Duration, Instant};

/// Every test runs: what is remembered is in `remembered.rs`.
fn run_in(dir: &TempDir, args: &[&str]) -> Out {
    let mut c = Command::new(vow_bin());
    c.args(["test", "--rerun"]).args(args).current_dir(&dir.0);
    run_cmd(&mut c, Duration::from_secs(120))
}

const FAILING: &str = r#"
proc spin(n: i64) -> Unit { if n == 0 { spin(1) } else { spin(0) } }
// Not a tail call, and not something an optimiser turns into a loop.
proc deep(n: i64) -> i64 { if n == 0 { 0 } else { let r = deep(n - 1); i64.xor(r * 3, n) } }
proc eat(n: i64) -> i64 {
  let a = Array.new(i64, 3000000, n, refl(Bool, true));
  let r = if n == 0 { 0 } else { eat(n - 1) };
  Array.drop(i64, 3000000, a);
  r
}
proc chatty(n: i64) -> Unit { io.print_i64(n); chatty(n + 1) }
proc test.passes() -> Bool { io.print_i64(7); true }
proc test.no() -> Bool { io.print_i64(8); false }
proc test.hangs() -> Bool { spin(0); true }
proc test.overflows() -> Bool { deep(100000000) == 0 }
proc test.no_memory() -> Bool { eat(10000) == 0 }
proc test.floods() -> Bool { chatty(0); true }
proc main() -> i64 { 1 }
"#;

#[test]
fn every_way_to_fail_is_a_failure_with_a_reason() {
    let dir = TempDir::new("runner-fail");
    std::fs::write(dir.path("t.vow"), FAILING).expect("write");
    let start = Instant::now();
    for opt in [&[][..], &["--no-opt"][..]] {
        let mut args = vec!["t.vow", "--timeout", "8", "--memory", "128", "--json"];
        args.extend(opt);
        let out = run_in(&dir, &args);
        assert_eq!(out.status, Some(1), "{}{}", out.stdout, out.stderr);
        let rows = node_json(&out.stdout, "j.tests.map(t => t.name + '=' + t.reason).join(';')");
        let rows: Vec<&str> = rows.split(';').collect();
        assert_eq!(rows[0], "test.passes=null", "{rows:?}");
        assert_eq!(rows[1], "test.no=returned false");
        assert_eq!(rows[2], "test.hangs=timed out after 8 s");
        assert!(rows[3].starts_with("test.overflows=stack overflow"), "{rows:?}");
        assert_eq!(rows[4], "test.no_memory=out of memory (status 134)");
        assert_eq!(rows[5], "test.floods=timed out after 8 s");
        assert_eq!(node_json(&out.stdout, "[j.ok, j.passed, j.failed].join()"), "false,1,5");
        // Output is captured, and cut when there is too much of it.
        assert_eq!(node_json(&out.stdout, "j.tests[1].stdout"), "8");
        assert_eq!(node_json(&out.stdout, "j.tests[5].stdout.length < 70000 && j.tests[5].stdout.includes('bytes in all')"), "true");
    }
    assert!(start.elapsed() < Duration::from_secs(110), "tests run side by side");
}

#[test]
fn filters_files_and_exit_status() {
    let dir = TempDir::new("runner-filter");
    std::fs::write(dir.path("a.vow"), "proc test.one() -> Bool { true }\nproc test.two() -> Bool { false }\n").expect("write");
    // The same names in another file do not collide, and the tests of an import are not
    // run again.
    std::fs::write(dir.path("b.vow"), "proc test.one() -> Bool { true }\n").expect("write");
    std::fs::write(dir.path("c.vow"), "import \"d.vow\";\nproc test.three() -> Bool { d() }\n").expect("write");
    std::fs::write(dir.path("d.vow"), "fn d() -> Bool { true }\nproc test.imported() -> Bool { false }\n").expect("write");
    let out = run_in(&dir, &["a.vow", "b.vow", "c.vow"]);
    assert_eq!(out.status, Some(1));
    assert_eq!(
        out.stdout,
        "ok   a.vow: test.one\nFAIL a.vow: test.two: returned false\nok   b.vow: test.one\nok   c.vow: test.three\n3 passed, 1 failed\n"
    );
    let out = run_in(&dir, &["a.vow", "b.vow", "--filter", "one"]);
    assert_eq!((out.status, out.stdout.ends_with("2 passed, 0 failed, 1 filtered out\n")), (Some(0), true), "{}", out.stdout);
    // A broken file is reported and the others still run.
    std::fs::write(dir.path("e.vow"), "proc test.x() -> Bool { nope }\n").expect("write");
    let out = run_in(&dir, &["e.vow", "b.vow"]);
    assert_eq!(out.status, Some(1));
    assert!(out.stderr.contains("error[E1001]") && out.stdout.contains("ok   b.vow: test.one"), "{}{}", out.stdout, out.stderr);
    assert!(out.stdout.ends_with("1 passed, 0 failed, 1 file(s) with errors\n"), "{}", out.stdout);
    assert_eq!(run_in(&dir, &["missing.vow"]).status, Some(2));
    assert_eq!(run_in(&dir, &["a.vow", "--timeout", "0"]).status, Some(2));
    assert_eq!(run_in(&dir, &["a.vow", "--nope"]).status, Some(2));
    assert_eq!(run_in(&dir, &[]).status, Some(2), "not in a package");
}

#[test]
fn what_is_under_test_dot_must_be_a_test() {
    let dir = TempDir::new("runner-shape");
    for decl in [
        "proc test.a(n: i64) -> i64 { n }",
        "fn test.a(n: i64) -> Bool { true }",
        "fn test.a() -> Bool { true }",
        "proc test.a() -> i64 { 0 }",
        "proc test.a() -> Unit { Unit.unit }",
    ] {
        std::fs::write(dir.path("t.vow"), format!("{decl}\n")).expect("write");
        let out = run_in(&dir, &["t.vow"]);
        assert_eq!(out.status, Some(1), "{decl}: {}", out.stdout);
        assert!(out.stderr.contains("error[E4028]"), "{decl}: {}", out.stderr);
    }
    // Tests in a group are tests, and what is wrong with one is said there too.
    let group = |ret: &str| {
        format!("rec {{\n  proc test.a() -> Bool {{ helper(2) }}\n  proc helper(n: i64) -> Bool {{ if n == 0 {{ true }} else {{ helper(n - 1) }} }}\n  proc test.b() -> {ret}\n}}\n")
    };
    std::fs::write(dir.path("t.vow"), group("Bool { let x = test.a(); !x }")).expect("write");
    let out = run_in(&dir, &["t.vow"]);
    assert_eq!(out.stdout, "ok   t.vow: test.a\nFAIL t.vow: test.b: returned false\n1 passed, 1 failed\n", "{}", out.stderr);
    std::fs::write(dir.path("t.vow"), group("i64 { 1 }")).expect("write");
    let out = run_in(&dir, &["t.vow"]);
    assert_eq!(out.status, Some(1), "{}", out.stdout);
    assert!(out.stderr.contains("error[E4028]"), "{}", out.stderr);
    // A result type that computes to Bool is Bool.
    std::fs::write(dir.path("t.vow"), "fn flag() -> Type { Bool }\nproc test.a() -> flag() { true }\n").expect("write");
    let out = run_in(&dir, &["t.vow"]);
    assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
}

/// Without files, the tests of every file of the package, not those of packages inside it
/// or of its dependencies. They are the same tests from every directory of the package, so
/// the second time all of them are known.
#[test]
fn a_whole_package() {
    let dir = TempDir::new("runner-package");
    let put = |p: &str, t: &str| {
        let p = dir.path(p);
        std::fs::create_dir_all(p.parent().expect("parent")).expect("mkdir");
        std::fs::write(p, t).expect("write");
    };
    put("p/vow.pkg", "package p\nversion 0.1.0\n");
    put("p/z.vow", "proc test.z() -> Bool { true }\n");
    put("p/sub/a.vow", "proc test.a() -> Bool { true }\n");
    put("p/plain.vow", "this file has no tests and is not looked at\n");
    put("p/.hidden/h.vow", "proc test.h() -> Bool { false }\n");
    put("p/other/vow.pkg", "package other\nversion 0.1.0\n");
    put("p/other/o.vow", "proc test.o() -> Bool { false }\n");
    for (from, summary) in [("p", "2 passed, 0 failed\n"), ("p/sub", "2 passed, 0 failed, 2 unchanged\n")] {
        let mut c = Command::new(vow_bin());
        c.arg("test").current_dir(dir.path(from));
        let out = run_cmd(&mut c, Duration::from_secs(120));
        assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
        assert!(out.stdout.ends_with(summary), "{}", out.stdout);
        assert!(out.stdout.contains("a.vow: test.a") && out.stdout.contains("z.vow: test.z"), "{}", out.stdout);
    }
}

/// Killing `vow test` kills the tests that run, on every system: nobody waits for them any more.
#[test]
fn killing_vow_test_kills_its_tests() {
    let dir = TempDir::new("runner-kill");
    let source = "import \"std/gen.vow\";\nproc spin(n: i64) -> Unit { if n == 0 { spin(1) } else { spin(0) } }\n\
                  proc test.first() -> Bool { spin(0); true }\nproc test.second(n: i64) -> Bool { spin(n); true }\n";
    std::fs::write(dir.path("t.vow"), source).expect("write");
    // The processes there are, as (number, that of the parent, name).
    let processes = || -> Vec<(u32, u32, String)> {
        let mut list = if cfg!(windows) {
            let all = "Get-CimInstance Win32_Process | ForEach-Object { \"$($_.ProcessId) $($_.ParentProcessId) $($_.Name)\" }";
            let mut c = Command::new("powershell");
            c.args(["-NoProfile", "-NonInteractive", "-Command", all]);
            c
        } else {
            let mut c = Command::new("ps");
            c.args(["-A", "-o", "pid=,ppid=,comm="]);
            c
        };
        let out = list.output().expect("a list of the processes");
        let text = String::from_utf8_lossy(&out.stdout).into_owned();
        let row = |l: &str| -> Option<(u32, u32, String)> {
            let mut words = l.split_whitespace();
            Some((words.next()?.parse().ok()?, words.next()?.parse().ok()?, words.collect::<Vec<_>>().join(" ")))
        };
        text.lines().filter_map(row).collect()
    };
    if cfg!(unix) && Command::new("ps").output().is_err() {
        println!("skipped: `ps` is not installed");
        return;
    }
    let mut child = Command::new(vow_bin())
        .args(["test", "t.vow", "--timeout", "60", "--jobs", "2"])
        .current_dir(&dir.0)
        .env(vow_cli::CACHE_DIR_VAR, cache_dir())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .spawn()
        .expect("spawn");
    let within = |what: &str, done: &mut dyn FnMut() -> bool| {
        let start = Instant::now();
        while !done() {
            assert!(start.elapsed() < Duration::from_secs(30), "{what}");
            std::thread::sleep(Duration::from_millis(50));
        }
    };
    let mut tests: Vec<u32> = Vec::new();
    within("the tests do not start", &mut || {
        let other = |name: &str| ["sh", "vow", "vow.exe", "conhost.exe"].iter().any(|end| name.ends_with(end));
        let children = processes().into_iter().filter(|p| p.1 == child.id() && !other(&p.2));
        tests = children.map(|p| p.0).collect();
        tests.len() == 2
    });
    child.kill().expect("kill");
    child.wait().expect("wait");
    within("the tests outlive `vow test`", &mut || processes().iter().all(|p| !tests.contains(&p.0)));
}
