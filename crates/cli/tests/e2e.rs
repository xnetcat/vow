//! End-to-end tests of the `vow` binary: examples and parser fixtures on both targets,
//! the reference interpreter, rejected programs, diagnostics, JSON and exit statuses.
// Not on Windows: this makes symbolic links and changes permissions.
#![cfg(unix)]

mod common;
use common::*;

use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

fn examples() -> PathBuf {
    root().join("examples")
}

fn fixtures() -> PathBuf {
    root().join("crates/syntax/tests/fixtures")
}

/// The examples in directories: `examples/DIR/main.vow`, or every file of a directory without one, such as `ui`. Not `web`
/// (owned by the browser demo), `tools` (whose programs `tools.rs` runs) and `rejected`.
fn example_projects() -> Vec<PathBuf> {
    let mut v: Vec<PathBuf> = std::fs::read_dir(examples())
        .expect("examples")
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|d| d.is_dir() && !d.ends_with("web") && !d.ends_with("tools") && !d.ends_with("rejected"))
        .filter(|d| !d.file_name().is_some_and(|n| n.to_string_lossy().starts_with('.')))
        .flat_map(|d| {
            let main = d.join("main.vow");
            let programs = if main.exists() { vec![main] } else { vow_files(&d) };
            assert!(!programs.is_empty(), "{}: a directory under examples/ needs a program", d.display());
            programs
        })
        .collect();
    v.sort();
    v
}

/// Programs with a committed `.expected` output: printed lines, then `main: N`.
fn runnable() -> Vec<PathBuf> {
    let mut v: Vec<PathBuf> = vow_files(&examples()).into_iter().chain(example_projects()).chain(vow_files(&fixtures())).collect();
    // Programs for these tests that import the standard library, which the fixtures of the parser cannot.
    v.extend(vow_files(&root().join("crates/cli/tests/programs")));
    v.retain(|p| p.with_extension("expected").exists());
    v
}

/// The reference result: load, check and lower through the library, then interpret.
/// The program must free every heap block before `main` returns.
fn interpret(path: &Path) -> String {
    let text = std::fs::read_to_string(path).expect("read");
    let checked = vow_cli::check_program(vow_cli::new_checker(true, true), path.to_str().unwrap_or("?"), &text);
    assert!(checked.ok(), "{}: {:?}", path.display(), checked.diags);
    let program = vow_lower::lower(checked.checker.env()).expect("lower");
    let mut it = vow_backend::Interpreter::new(&program).expect("valid program");
    it.set_fuel(2_000_000_000);
    let exit = it.run_main().expect("interpret");
    let mem = it.memory();
    if mem.len() >= 32 {
        let live = i64::from_le_bytes(mem[16..24].try_into().expect("8 bytes"));
        assert_eq!(live, 0, "{}: {live} heap blocks leaked", path.display());
    }
    format!("{}main: {}\n", String::from_utf8_lossy(it.output()), exit.code())
}

#[test]
fn every_example_and_fixture_checks() {
    let all: Vec<PathBuf> = vow_files(&examples()).into_iter().chain(example_projects()).chain(vow_files(&fixtures())).collect();
    assert!(all.len() >= 13, "{all:?}");
    for p in all {
        let out = vow(&["check", s(&p)]);
        assert_eq!(out.status, Some(0), "{}:\n{}", p.display(), out.stderr);
        assert!(out.stdout.starts_with("ok: "), "{}", out.stdout);
    }
    let rejected = vow_files(&examples().join("rejected"));
    assert!(!rejected.is_empty());
    for p in rejected {
        let out = vow(&["check", s(&p)]);
        assert_eq!(out.status, Some(1), "{}:\n{}", p.display(), out.stderr);
    }
}

#[test]
fn runnable_programs_agree_on_wasm_native_and_the_interpreter() {
    let programs = runnable();
    assert!(programs.len() >= 11, "{programs:?}");
    let handles: Vec<_> = programs
        .into_iter()
        .map(|p| {
            std::thread::spawn(move || {
                let dir = TempDir::new("agree");
                let expected = std::fs::read_to_string(p.with_extension("expected")).expect("expected file");
                let result: i64 =
                    expected.lines().last().and_then(|l| l.strip_prefix("main: ")).and_then(|r| r.parse().ok()).expect("main line");
                let printed: String = expected.lines().filter(|l| !l.starts_with("main: ")).map(|l| format!("{l}\n")).collect();
                // Optimised and with `--no-opt`, on both targets, with the same output.
                for (tag, opt) in [("opt", &[][..]), ("noopt", &["--no-opt"][..])] {
                    let wasm = dir.path(&format!("p-{tag}.wasm"));
                    let exe = dir.path(&format!("p-{tag}"));
                    let b = vow(&[&["build", s(&p), "--target", "wasm", "-o", s(&wasm)][..], opt].concat());
                    assert_eq!(b.status, Some(0), "{} ({tag}): {}", p.display(), b.stderr);
                    let b = vow(&[&["build", s(&p), "--target", native(), "-o", s(&exe)][..], opt].concat());
                    assert_eq!(b.status, Some(0), "{} ({tag}): {}", p.display(), b.stderr);
                    // The runner also fails when heap blocks are live after `main`.
                    let runner = root().join("crates/cli/tests/run_wasm.mjs");
                    let w = run_cmd(Command::new("node").arg(&runner).arg(&wasm), Duration::from_secs(120));
                    assert_eq!(w.status, Some(0), "{} ({tag}): node failed: {}", p.display(), w.stderr);
                    assert_eq!(w.stdout, expected, "{} ({tag}): wasm output", p.display());
                    let n = run_cmd(&mut Command::new(&exe), Duration::from_secs(120));
                    assert_eq!(n.stdout, printed, "{} ({tag}): native output", p.display());
                    assert_eq!(n.status, Some((result & 0xff) as i32), "{} ({tag}): native exit status", p.display());
                }
                assert_eq!(interpret(&p), expected, "{}: interpreter", p.display());
            })
        })
        .collect();
    let mut failed = 0;
    for h in handles {
        if h.join().is_err() {
            failed += 1;
        }
    }
    assert_eq!(failed, 0, "{failed} program(s) disagree");
}

/// Each program in examples/rejected/ that names its error (`// expect: CODE` and
/// `// error: LINE:COL: MESSAGE`) fails `vow check` with exactly that one diagnostic.
#[test]
fn rejected_examples_fail_with_exactly_their_diagnostic() {
    let mut n = 0;
    for p in vow_files(&examples().join("rejected")) {
        let text = std::fs::read_to_string(&p).expect("read");
        let Some(code) = text.lines().find_map(|l| l.strip_prefix("// expect: ")) else { continue };
        let want = text.lines().find_map(|l| l.strip_prefix("// error: ")).expect("an `// error:` line");
        let out = vow(&["check", s(&p), "--json"]);
        assert_eq!(out.status, Some(1), "{}", p.display());
        let got = node_json(&out.stdout, "j.diagnostics.map(d => d.code + ' ' + d.line + ':' + d.col + ': ' + d.message).join('\\n')");
        assert_eq!(got, format!("{} {want}", code.trim()), "{}", p.display());
        n += 1;
    }
    assert!(n >= 8, "{n} rejected examples name their error");
}

/// `// expect: CODE` on one of the first lines.
fn expected_code(text: &str) -> String {
    text.lines().find_map(|l| l.strip_prefix("// expect: ")).map(|c| c.trim().to_string()).expect("an `// expect: CODE` line")
}

#[test]
fn every_lowering_code_has_a_rejected_program() {
    let dir = root().join("crates/cli/tests/rejected");
    let files = vow_files(&dir);
    let mut covered = std::collections::BTreeSet::new();
    for p in &files {
        let text = std::fs::read_to_string(p).expect("read");
        let code = expected_code(&text);
        // Checking succeeds: these are lowering errors, except the type of `main` (9.1), the host
        // interface rules (9.4), the values of constants (3.7), `compile fn` (5.15), turns (docs/THREADS.md 4) and functions that
        // are kept (7.2), which `check` applies too.
        let c = vow(&["check", s(p)]);
        if ["E1105", "E2521", "E2708", "E2709", "E2710", "E3002", "E3014", "E3015", "E3055", "E3057", "E3070", "E3071", "E3072"]
            .contains(&code.as_str())
        {
            assert_eq!(c.status, Some(1), "{}", p.display());
            assert!(c.stderr.contains(&format!("error[{code}]")), "{}: {}", p.display(), c.stderr);
        } else {
            assert_eq!(c.status, Some(0), "{}: {}", p.display(), c.stderr);
        }
        let tmp = TempDir::new("rejected");
        for (target, _) in vow_cli::Target::ALL {
            let out_file = tmp.path("out");
            // These have no threads at all, which is another error.
            if code == "E3060" && ["wasi", "wasi2", "component"].contains(&target) {
                continue;
            }
            // Only a page must not wait, and only an export of WebAssembly cannot test every condition
            // and has one linear value: everywhere else the program builds.
            let only = match code.as_str() {
                "E3060" => Some("web"),
                "E3056" | "E4048" if !["wasi", "component"].contains(&target) => Some("wasm"),
                _ => None,
            };
            let target = if let Some(only) = only.filter(|only| *only != target) {
                let b = vow(&["build", s(p), "--target", target, "-o", s(&tmp.path("fine"))]);
                assert_eq!(b.status, Some(0), "{}: {}", p.display(), b.stderr);
                only
            } else {
                target
            };
            // A component has no `main`: without an export it is refused for that.
            let code = if target == "component" && c.status == Some(0) && !text.contains("export ") { "E3900" } else { &code };
            let b = vow(&["build", s(p), "--target", target, "-o", s(&out_file), "--json"]);
            assert_eq!(b.status, Some(1), "{}: {}", p.display(), b.stdout);
            assert!(!out_file.exists(), "{}: an output was written", p.display());
            let codes = node_json(&b.stdout, "j.ok + ' ' + j.diagnostics.map(d => d.code).join(',')");
            assert_eq!(codes, format!("false {code}"), "{}", p.display());
            // The human form names the code and points into the file.
            let h = vow(&["build", s(p), "--target", target, "-o", s(&out_file)]);
            assert_eq!(h.status, Some(1));
            assert!(h.stderr.contains(&format!("error[{code}]")), "{}", h.stderr);
            assert!(!out_file.exists());
        }
        // It is neither a page nor WebAssembly.
        if ["E3056", "E3060", "E4048"].contains(&code.as_str()) {
            assert_eq!(vow(&["run", s(p)]).status, Some(0), "{}", p.display());
            covered.insert(code);
            continue;
        }
        // `vow run` reports a program that does not build with 125, never with a status
        // the program itself could have produced as easily as 1.
        let r = vow(&["run", s(p)]);
        assert_eq!(r.status, Some(125), "{}", r.stderr);
        covered.insert(code);
    }
    for (code, _) in vow_lower::codes::ALL {
        // Only a package may call C: the programs for this one are in `ffi.rs`.
        if ![vow_lower::codes::E_INTERNAL, vow_lower::codes::E_FOREIGN_FUNCTION].contains(code) {
            assert!(covered.contains(*code), "no rejected program for {code}");
        }
    }
}

#[test]
fn a_hole_reports_its_goal_and_context_in_text_and_json() {
    let p = examples().join("rejected/hole.vow");
    let out = vow(&["check", s(&p)]);
    assert_eq!(out.status, Some(1));
    let e = &out.stderr;
    assert!(e.contains("hole.vow:12:19: error[E2001]: hole"), "{e}");
    assert!(e.contains("    i64.div(a, b, ?)\n"), "{e}");
    assert!(e.contains("  = goal: not (b == 0)\n  = a: i64\n  = b: i64\n  = ghost h: not (b == 0)\n"), "{e}");
    assert!(e.contains("error[E2002]: type mismatch"), "{e}");
    assert!(e.contains("  = expected: not (b == 0)\n  = actual: not false"), "{e}");
    let j = vow(&["check", s(&p), "--json"]);
    assert_eq!(j.status, Some(1));
    assert_eq!(j.stdout.lines().count(), 1, "one JSON document: {}", j.stdout);
    let first = node_json(
        &j.stdout,
        "[j.ok, j.diagnostics.length, j.diagnostics[0].code, j.diagnostics[0].line, j.diagnostics[0].col, \
         j.diagnostics[0].end_line, j.diagnostics[0].end_col, j.diagnostics[0].file.endsWith('hole.vow'), \
         j.diagnostics[0].notes.join('|'), typeof j.declarations, typeof j.reused, Array.isArray(j.axioms)].join(';')",
    );
    assert_eq!(
        first,
        "false;2;E2001;12;19;12;20;true;goal: Eq(Bool, b == 0, false)|a: i64|b: i64|ghost h: Eq(Bool, b == 0, false);number;number;true"
    );
}

#[test]
fn json_output_parses_for_success_failure_and_odd_paths() {
    let dir = TempDir::new("json");
    // A path with a quote, a backslash, a tab and non-ASCII characters.
    let odd = dir.path("we\"ird\\ \tü😀.vow");
    std::fs::write(&odd, "fn f(x: i64) -> Bool {\n  x\n}\n").expect("write");
    let out = vow(&["check", s(&odd), "--json"]);
    assert_eq!(out.status, Some(1));
    let file = node_json(&out.stdout, "j.diagnostics[0].file");
    assert_eq!(file, s(&odd));
    let ok = vow(&["check", s(&examples().join("bounded.vow")), "--json", "--no-cache"]);
    assert_eq!(ok.status, Some(0));
    let summary = node_json(&ok.stdout, "[j.ok, j.diagnostics.length, j.declarations > 0, j.reused, j.axioms.join(',')].join(';')");
    // The standard library's order lemmas are theorems, so this program uses no axiom.
    assert_eq!(summary, "true;0;true;0;");
    // A parse error in JSON, and a build in JSON.
    std::fs::write(dir.path("bad.vow"), "fn (").expect("write");
    let bad = vow(&["check", s(&dir.path("bad.vow")), "--json"]);
    assert_eq!(bad.status, Some(1));
    assert_eq!(node_json(&bad.stdout, "j.ok"), "false");
    let b = vow(&["build", s(&examples().join("div.vow")), "--target", "wasm", "-o", s(&dir.path("d.wasm")), "--json"]);
    assert_eq!(b.status, Some(0), "{}", b.stderr);
    assert_eq!(node_json(&b.stdout, "j.ok"), "true");
}

#[test]
fn axioms_listed_are_only_those_the_program_uses() {
    let fib = vow(&["check", s(&examples().join("fib.vow"))]);
    assert!(fib.stdout.contains("axioms used: none"), "{}", fib.stdout);
    let misc = vow(&["check", s(&fixtures().join("misc.vow"))]);
    assert!(misc.stdout.contains("axioms used: lt_irrefl\n"), "{}", misc.stdout);
    // An axiom named like a library law is still the user's.
    let dir = TempDir::new("axiom-name");
    let p = dir.path("a.vow");
    std::fs::write(
        &p,
        "axiom Bytes.set_ok: Eq(Bool, 16 < 3, true);\nfn nonneg(ghost s: Str) -> Eq(Bool, 0 <= Str.len(s), true) { Str.len_nonneg(s) }\n",
    )
    .expect("write");
    let c = vow(&["check", s(&p)]);
    assert!(c.stdout.ends_with("axioms used: Bytes.set_ok; library laws used: std.mem.nonneg\n"), "{}", c.stdout);
    let c = vow(&["check", s(&p), "--json"]);
    assert_eq!(node_json(&c.stdout, "[j.axioms.join(','), j.laws.join(',')].join(';')"), "Bytes.set_ok;std.mem.nonneg");
}

#[test]
fn build_writes_nothing_on_error() {
    let dir = TempDir::new("nowrite");
    let kernel_err = dir.path("k.vow");
    std::fs::write(&kernel_err, "proc main() -> i64 { true }\n").expect("write");
    let parse_err = dir.path("p.vow");
    std::fs::write(&parse_err, "proc main() -> i64 { 1 + }\n").expect("write");
    let lower_err = root().join("crates/cli/tests/rejected/E3005_recursive.vow");
    for src in [&kernel_err, &parse_err, &lower_err] {
        for target in ["wasm", native()] {
            let out = dir.path("out.bin");
            let r = vow(&["build", s(src), "--target", target, "-o", s(&out)]);
            assert_eq!(r.status, Some(1), "{}", r.stderr);
            assert!(!out.exists(), "{} wrote {}", src.display(), out.display());
            // An existing file is left untouched.
            std::fs::write(&out, b"old").expect("write");
            let r = vow(&["build", s(src), "--target", target, "-o", s(&out)]);
            assert_eq!(r.status, Some(1));
            assert_eq!(std::fs::read(&out).expect("read"), b"old");
            std::fs::remove_file(&out).expect("rm");
        }
    }
    // Nothing but the inputs is left in the directory (no temporary files).
    let mut left: Vec<String> =
        std::fs::read_dir(&dir.0).expect("ls").map(|e| e.expect("entry").file_name().to_string_lossy().into_owned()).collect();
    left.sort();
    assert_eq!(left, ["k.vow", "p.vow"]);
}

#[test]
fn exit_statuses_and_output_modes() {
    use std::os::unix::fs::PermissionsExt;
    assert_eq!(vow(&[]).status, Some(2));
    assert_eq!(vow(&["frobnicate", "x.vow"]).status, Some(2));
    assert_eq!(vow(&["check"]).status, Some(2));
    assert_eq!(vow(&["check", "/nonexistent/file.vow"]).status, Some(2));
    assert_eq!(vow(&["check", "a.vow", "--bogus"]).status, Some(2));
    let div = examples().join("div.vow");
    assert_eq!(vow(&["build", s(&div), "--target", "arm"]).status, Some(2));
    let dir = TempDir::new("exit");
    // Without a target it is the one of this machine.
    let [own, named] = ["own", "named"].map(|name| dir.path(name));
    assert_eq!(vow(&["build", s(&div), "-o", s(&own)]).status, Some(0));
    assert_eq!(vow(&["build", s(&div), "--target", native(), "-o", s(&named)]).status, Some(0));
    assert!(std::fs::read(&own).expect("read") == std::fs::read(&named).expect("read"), "another target than {}", native());
    let bad_out = dir.path("missing-dir/out");
    assert_eq!(vow(&["build", s(&div), "--target", "wasm", "-o", s(&bad_out)]).status, Some(2));
    let c = vow(&["check", s(&div), "--no-cache"]);
    assert_eq!(c.status, Some(0));
    assert!(c.stdout.contains("declarations, 0 reused from cache"), "{}", c.stdout);
    let exe = dir.path("div");
    let b = vow(&["build", s(&div), "--target", native(), "-o", s(&exe)]);
    assert_eq!(b.status, Some(0));
    let mode = std::fs::metadata(&exe).expect("meta").permissions().mode() & 0o777;
    assert_eq!(mode, 0o755);
    // `run` forwards output and exit status and leaves no file behind.
    let tmp = dir.path("tmp");
    std::fs::create_dir(&tmp).expect("a directory for the program");
    let run = |file: &Path| run_cmd(Command::new(vow_bin()).args(["run", s(file)]).env("TMPDIR", &tmp), Duration::from_secs(120));
    let r = run(&div);
    assert_eq!(r.status, Some(42));
    assert_eq!(r.stdout, "3\n0\n-4\n-1\n-9223372036854775808\n20\n");
    assert_eq!(r.stderr, "");
    let r = run(&examples().join("rejected/hole.vow"));
    assert_eq!(r.status, Some(125));
    assert!(r.stdout.is_empty());
    assert_eq!(std::fs::read_dir(&tmp).expect("the directory").count(), 0);
}

#[test]
fn diagnostics_point_at_the_source_with_carets() {
    let dir = TempDir::new("caret");
    let f = dir.path("t.vow");
    std::fs::write(&f, "fn f(x: i64) -> Bool {\n  x\n}\n").expect("write");
    let out = vow(&["check", s(&f)]);
    assert_eq!(out.status, Some(1));
    let want = format!("{}:2:3: error[E2002]: type mismatch\n  |\n2 |   x\n  |   ^\n  = expected: Bool\n  = actual: i64\n", s(&f));
    assert!(out.stderr.starts_with(&want), "{}", out.stderr);
}

/// The summary's `N declarations, R reused from cache` numbers.
fn counts(out: &Out) -> (usize, usize) {
    let line = out.stdout.lines().find(|l| l.starts_with("ok: ")).unwrap_or_else(|| panic!("no summary: {}", out.stdout));
    let nums: Vec<usize> =
        line.split(|c: char| !c.is_ascii_digit()).filter(|w| !w.is_empty()).map(|w| w.parse().expect("number")).collect();
    (nums[0], nums[1])
}

fn vow_with_cache(cache: &Path, args: &[&str]) -> Out {
    run_cmd(Command::new(vow_bin()).args(args).env(vow_cli::CACHE_DIR_VAR, cache), Duration::from_secs(120))
}

#[test]
fn cache_reuses_unchanged_declarations_and_nothing_else() {
    let dir = TempDir::new("cache");
    let cache = dir.path("cache");
    let file = dir.path("p.vow");
    let source = "fn inc(a: i64) -> i64 { a + 1 }\nfn twice(a: i64) -> i64 { inc(inc(a)) }\nfn other(a: i64) -> i64 { a * 2 }\nproc main() -> i64 { twice(other(20)) }\n";
    std::fs::write(&file, source).expect("write");

    let cold = vow_with_cache(&cache, &["check", s(&file)]);
    assert_eq!(cold.status, Some(0), "{}{}", cold.stdout, cold.stderr);
    let (total, reused) = counts(&cold);
    assert_eq!(reused, 0, "a fresh cache directory reuses nothing");

    let warm = vow_with_cache(&cache, &["check", s(&file)]);
    assert_eq!(counts(&warm), (total, total), "an unchanged program is reused entirely");

    let none = vow_with_cache(&cache, &["check", s(&file), "--no-cache"]);
    assert_eq!(counts(&none), (total, 0), "--no-cache checks everything");

    // Changing `inc` invalidates `inc`, `twice` and `main`, and leaves `other` and the
    // standard library reusable.
    std::fs::write(&file, source.replace("a + 1", "a + 2")).expect("write");
    let edited = vow_with_cache(&cache, &["check", s(&file)]);
    assert_eq!(counts(&edited), (total, total - 3));
    let exe = dir.path("p");
    let built = vow_with_cache(&cache, &["build", s(&file), "--target", native(), "-o", s(&exe)]);
    assert_eq!(built.status, Some(0), "{}", built.stderr);
    assert_eq!(run_cmd(&mut Command::new(&exe), Duration::from_secs(10)).status, Some(44), "a warm build compiles the edited program");

    // A rejected program is rejected again on a warm cache, and its error is not stored.
    std::fs::write(&file, source.replace("a * 2", "true")).expect("write");
    for _ in 0..2 {
        let bad = vow_with_cache(&cache, &["check", s(&file)]);
        assert_eq!(bad.status, Some(1));
        assert!(bad.stdout.contains("E2002") || bad.stderr.contains("E2002"), "{}{}", bad.stdout, bad.stderr);
    }

    // The JSON report carries the same count.
    std::fs::write(&file, source).expect("write");
    let json = vow_with_cache(&cache, &["check", s(&file), "--json"]);
    assert!(
        json.stdout.contains(&format!("\"reused\":{total}")) || json.stdout.contains(&format!("\"reused\": {total}")),
        "{}",
        json.stdout
    );
}

#[test]
fn run_reports_an_executable_it_cannot_write_with_126() {
    let out = run_cmd(
        Command::new(vow_bin()).args(["run", s(&examples().join("div.vow"))]).env("TMPDIR", "/nonexistent/vow-tmp"),
        Duration::from_secs(120),
    );
    assert_eq!(out.status, Some(126), "{}", out.stderr);
    assert!(out.stderr.contains("cannot write"), "{}", out.stderr);
}

#[test]
fn build_refuses_to_overwrite_its_input() {
    let dir = TempDir::new("same");
    let src = dir.path("prog.vow");
    let text = std::fs::read_to_string(examples().join("div.vow")).expect("read");
    std::fs::write(&src, &text).expect("write");
    std::os::unix::fs::symlink(&src, dir.path("link")).expect("symlink");
    std::fs::hard_link(&src, dir.path("hard")).expect("hard link");
    std::fs::create_dir(dir.path("sub")).expect("mkdir");
    let roundabout = format!("{}/sub/../prog.vow", s(&dir.0));
    for out in [s(&src).to_string(), roundabout, s(&dir.path("link")).to_string(), s(&dir.path("hard")).to_string()] {
        for target in ["wasm", native()] {
            let r = vow(&["build", s(&src), "--target", target, "-o", &out]);
            assert_eq!(r.status, Some(2), "-o {out}: {}", r.stderr);
            assert!(r.stderr.contains("is the input file"), "{}", r.stderr);
            assert_eq!(std::fs::read_to_string(&src).expect("read"), text, "the source was overwritten via {out}");
        }
    }
    // The default output of a file without an extension is the file itself.
    let bare = dir.path("bare");
    std::fs::write(&bare, &text).expect("write");
    let r = vow(&["build", s(&bare), "--target", native()]);
    assert_eq!(r.status, Some(2), "{}", r.stderr);
    assert_eq!(std::fs::read_to_string(&bare).expect("read"), text);
}

#[test]
fn build_can_write_to_a_device() {
    for target in ["wasm", native()] {
        let r = vow(&["build", s(&examples().join("div.vow")), "--target", target, "-o", "/dev/null"]);
        assert_eq!(r.status, Some(0), "{}", r.stderr);
    }
    // Still a device: the build wrote through it instead of replacing it.
    use std::os::unix::fs::FileTypeExt;
    assert!(std::fs::metadata("/dev/null").expect("dev null").file_type().is_char_device());
}

#[test]
fn user_files_cannot_declare_names_under_std() {
    let dir = TempDir::new("std");
    let f = dir.path("t.vow");
    std::fs::write(&f, "fn std.foo() -> i64 { 1 }\nproc main() -> i64 { std.foo() }\n").expect("write");
    let out = vow(&["check", s(&f)]);
    assert_eq!(out.status, Some(1));
    assert!(out.stderr.contains("t.vow:1:4: error[E1011]"), "{}", out.stderr);
    // Using the library's names is fine.
    std::fs::write(&f, "proc main() -> i64 { if std.not(false) { 1 } else { 0 } }\n").expect("write");
    assert_eq!(vow(&["check", s(&f)]).status, Some(0));
}

#[cfg(debug_assertions)]
fn vow_rejecting(cache: &Path, reject: &str, args: &[&str]) -> Out {
    let mut cmd = Command::new(vow_bin());
    cmd.args(args).env(vow_cli::CACHE_DIR_VAR, cache).env(vow_cli::testing::REJECT_VAR, reject);
    run_cmd(&mut cmd, Duration::from_secs(120))
}

#[cfg(debug_assertions)]
fn cache_entries(cache: &Path) -> usize {
    let mut n = 0;
    for dir in std::fs::read_dir(cache).into_iter().flatten().flatten() {
        n += std::fs::read_dir(dir.path())
            .into_iter()
            .flatten()
            .flatten()
            .filter(|e| !e.file_name().to_string_lossy().starts_with('.'))
            .count();
    }
    n
}

/// The path where the kernel accepts a declaration and the second checker rejects it,
/// driven by the debug-build hook that makes the second checker reject one name.
#[cfg(debug_assertions)]
#[test]
fn a_second_checker_rejection_fails_the_run_and_is_not_cached() {
    let dir = TempDir::new("disagree");
    let cache = dir.path("cache");
    let file = dir.path("p.vow");
    let source = "fn inc(a: i64) -> i64 { a + 1 }\nfn twice(a: i64) -> i64 { inc(inc(a)) }\nfn other(a: i64) -> i64 { a * 2 }\nproc main() -> i64 { twice(other(20)) }\n";
    std::fs::write(&file, source).expect("write");

    for round in 0..2 {
        let out = vow_rejecting(&cache, "inc", &["check", s(&file)]);
        assert_eq!(out.status, Some(1), "round {round}: {}{}", out.stdout, out.stderr);
        assert!(!out.stdout.contains("ok: "), "{}", out.stdout);
        assert!(out.stderr.contains("error[E2602]"), "{}", out.stderr);
        assert!(out.stderr.contains("the kernel accepted `inc`") && out.stderr.contains("compiler bug"), "{}", out.stderr);
        assert!(out.stderr.contains("1 error(s)"), "only `inc` is an error, not its dependents: {}", out.stderr);
    }
    // Nothing is stored for `inc`, `twice` or `main`; everything else is.
    let json = vow_rejecting(&cache, "inc", &["check", s(&file), "--json"]);
    assert_eq!(json.status, Some(1));
    let decls: usize = node_json(&json.stdout, "j.declarations").parse().expect("n");
    let summary = node_json(&json.stdout, "[j.ok, j.diagnostics.length, j.diagnostics[0].code, j.reused, j.rechecked].join(';')");
    assert_eq!(summary, format!("false;1;E2602;{};0", decls - 3));
    assert_eq!(cache_entries(&cache), decls - 3);

    // No output file, and `run` does not start the program.
    let out = dir.path("p.wasm");
    let b = vow_rejecting(&cache, "inc", &["build", s(&file), "--target", "wasm", "-o", s(&out)]);
    assert_eq!(b.status, Some(1), "{}", b.stderr);
    assert!(!out.exists(), "no output file");
    let r = vow_rejecting(&cache, "inc", &["run", s(&file)]);
    assert_eq!(r.status, Some(125), "{}", r.stderr);
    assert!(r.stdout.is_empty());

    // The hook only affects the second checker: with it off, the program checks.
    let off = vow_rejecting(&cache, "inc", &["check", s(&file), "--no-recheck", "--no-cache"]);
    assert_eq!(off.status, Some(0), "{}", off.stderr);
    assert!(off.stdout.contains(", second checker off; "), "{}", off.stdout);
}

#[test]
fn the_summary_and_json_count_re_checked_declarations() {
    let dir = TempDir::new("rechecked");
    let cache = dir.path("cache");
    let file = examples().join("div.vow");
    let cold = vow_with_cache(&cache, &["check", s(&file)]);
    assert_eq!(cold.status, Some(0), "{}", cold.stderr);
    let (total, reused) = counts(&cold);
    assert!(cold.stdout.contains(&format!(", {} re-checked by the second checker; ", total - reused)), "{}", cold.stdout);
    let warm = vow_with_cache(&cache, &["check", s(&file), "--json"]);
    assert_eq!(node_json(&warm.stdout, "[j.recheck, j.reused, j.rechecked].join(';')"), format!("true;{total};0"));
    // Entries stored by both checkers are not reused by the kernel alone, nor the reverse.
    let alone = vow_with_cache(&cache, &["check", s(&file), "--no-recheck", "--json"]);
    assert_eq!(node_json(&alone.stdout, "[j.ok, j.recheck, j.reused, j.rechecked].join(';')"), "true;false;0;0");
    let alone = vow_with_cache(&cache, &["check", s(&file), "--no-recheck"]);
    assert_eq!(counts(&alone), (total, total));
    let both = vow_with_cache(&cache, &["check", s(&file), "--json"]);
    assert_eq!(node_json(&both.stdout, "[j.reused, j.rechecked].join(';')"), format!("{total};0"));
}

/// `vow check` and `vow build` agree on the host interface rules (LANGUAGE.md 9.4): an
/// `extern` that would claim a proof of `true = false` does not check, reached or not.
#[test]
fn check_applies_the_host_interface_rules() {
    let dir = TempDir::new("interface");
    let file = dir.path("p.vow");
    let main = "proc main() -> i64 { 0 }\n";
    let bad_extern = "extern proc ep(x: i64) -> Eq(Bool, true, false) = \"m\" \"n\";\n";
    let bad_export = "export fn f(x: Unit) -> Eq(Bool, true, true) { refl(Bool, true) }\n";
    for (decl, code) in [(bad_extern, "E3014"), (bad_export, "E3015")] {
        // Without a `main` too: `check` does not require one.
        for src in [format!("{decl}{main}"), decl.to_string()] {
            std::fs::write(&file, &src).expect("write");
            // Cold, then with every declaration reused from the cache.
            for _ in 0..2 {
                let c = vow(&["check", s(&file), "--json"]);
                assert_eq!(c.status, Some(1), "{src}: {}", c.stdout);
                assert_eq!(
                    node_json(&c.stdout, "[j.ok, j.diagnostics.map(d => d.code), j.diagnostics[0].line].join(';')"),
                    format!("false;{code};1")
                );
            }
        }
        std::fs::write(&file, format!("{decl}{main}")).expect("write");
        for target in ["wasm", native()] {
            let out = dir.path("out");
            let b = vow(&["build", s(&file), "--target", target, "-o", s(&out)]);
            assert_eq!(b.status, Some(1), "{}", b.stderr);
            assert!(b.stderr.contains(&format!("error[{code}]")) && b.stderr.contains("1 error(s)"), "{}", b.stderr);
            assert!(!out.exists());
        }
    }
    // A legal interface still checks.
    std::fs::write(&file, format!("extern proc ep(x: i64) -> i64 = \"m\" \"n\";\nexport proc f(x: i64) -> i64 {{ ep(x) }}\n{main}"))
        .expect("write");
    let c = vow(&["check", s(&file)]);
    assert_eq!(c.status, Some(0), "{}", c.stderr);
}
