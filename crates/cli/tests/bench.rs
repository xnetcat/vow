//! `vow bench` (docs/TOOLS.md): what a `bench` block means, what is said about one that measures nothing, a slower program found by
//! `--against`, and whole programs. No test here depends on how long something takes, but for factors that no noise reaches.

mod common;
use common::*;

use std::process::Command;
use std::time::Duration;

use vow_cli::CACHE_DIR_VAR;

fn bench(dir: &TempDir, args: &[&str]) -> Out {
    let mut c = Command::new(vow_bin());
    c.arg("bench").args(args).current_dir(&dir.0).env(CACHE_DIR_VAR, dir.path("cache"));
    run_cmd(&mut c, Duration::from_secs(120))
}

fn write(dir: &TempDir, name: &str, text: &str) {
    std::fs::write(dir.path(name), text).expect("write");
}

const SUMS: &str = r#"import "std/bench.vow";
import "std/vec.vow";

proc fill(n: i64) -> vec.Vec(i64) {
  loop (i: i64 = 0, v: vec.Vec(i64) = vec.new()) -> vec.Vec(i64) {
    if i < n { continue(i + 1, vec.push(v, i)) } else { break(v) }
  }
}

bench "a whole block" {
  let v = fill(500);
  let n = vec.len(v);
  vec.drop(v);
  n
}

bench "each: with a vector" {
  let v = fill(500);
  bench.each(
    proc(i) => loop (j: i64 = 0, s: i64 = i) -> i64 where 0 <= j {
      if j < vec.len(v) { continue(j + 1, i64.xor(s *% 3, v[j])) } else { break(s) }
    },
  );
  vec.drop(v);
}

bench "fresh" { bench.fresh(proc(i) => fill(500), proc(v) => vec.drop(v)); }
"#;

#[test]
fn blocks_are_measured() {
    let dir = TempDir::new("bench-blocks");
    write(&dir, "b.vow", SUMS);
    let out = bench(&dir, &["b.vow", "--seconds", "0.2", "--json"]);
    assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
    assert_eq!(
        node_json(&out.stdout, "[j.ok, j.errors.length, j.benches.map(b => b.file + ':' + b.name)].join()"),
        "true,0,b.vow:a whole block,b.vow:each: with a vector,b.vow:fresh"
    );
    let fine = "j.benches.every(b => b.ok && b.low <= b.ns && b.ns <= b.high && b.p10 <= b.ns && b.ns <= b.p90 && b.samples.length >= 1 \
                && b.samples.every(p => p.length >= 3) && b.against === null && b.notes.length == 0)";
    assert_eq!(node_json(&out.stdout, fine), "true", "{}", out.stdout);
    // 500 rounds of a loop cost between a fraction and a hundred of nanoseconds each, and freeing a vector less than filling one.
    let sizes = "j.benches.map(b => b.ns > (b.name == 'fresh' ? 1 : 100) && b.ns < 1e6).join() + (j.benches[2].ns < j.benches[0].ns)";
    assert_eq!(node_json(&out.stdout, sizes), "true,true,truetrue", "{}", out.stdout);
    // Where instructions are counted, they are those of a round, and of nothing that is prepared.
    let counts =
        "j.benches.map(b => b.instructions === null || b.name != 'fresh' && b.instructions > 500 && b.instructions < 50000).join()";
    assert_eq!(node_json(&out.stdout, counts), "true,true,true", "{}", out.stdout);
    // The text has a line for each.
    let out = bench(&dir, &["b.vow", "--seconds", "0.1", "--filter", "each"]);
    let lines: Vec<&str> = out.stdout.lines().collect();
    assert!(lines[0] == "b.vow" && lines[1].starts_with("  each: with a vector  ") && lines[1].contains('±'), "{lines:?}");
    assert_eq!(bench(&dir, &["b.vow", "--filter", "nope"]).stdout, "no measurement: 3 filtered out\n");
    // `vow check` checks the blocks, and a build has none of them.
    let text = format!("{SUMS}\nproc main() {{ print_line(\"built\"); }}\n");
    write(&dir, "main.vow", &text);
    assert_eq!(vow(&["run", s(&dir.path("main.vow"))]).stdout, "built\n");
}

#[test]
fn what_measures_nothing_is_told() {
    let dir = TempDir::new("bench-nothing");
    write(
        &dir,
        "b.vow",
        r#"import "std/bench.vow";
proc deep(n: i64) -> i64 { deep(n + 1) + deep(n + 2) }
proc helper() { bench.each(proc(i) => i); }
bench "never" { if 1 < 0 { bench.each(proc(i) => i); } }
bench "twice" { bench.each(proc(i) => i * i); bench.each(proc(i) => i); }
bench "inside" { helper() }
bench "overflows" { deep(0) }
bench "constant" { 5 }
bench "too large" { bench.each(proc(i) => (9223372036854775807 - i) + 2 * i); }
"#,
    );
    let out = bench(&dir, &["b.vow", "--seconds", "0.05", "--json"]);
    assert_eq!(out.status, Some(1), "{}{}", out.stdout, out.stderr);
    let got = node_json(
        &out.stdout,
        "j.benches.map(b => b.name + '=' + (b.reason ?? b.notes.join()).replace(/^b\\.vow:\\d+:\\d+: /, '').split(':')[0]).join('\\n')",
    );
    let want = "never=it measures nothing\ntwice=it measures two things\ninside=it measures two things\noverflows=stack overflow\n\
                constant=this costs no more than the loop around it\ntoo large=the sum does not fit into an `i64` (status 134)";
    assert_eq!(got, want);
    // An error is one of the file, as in `vow check`.
    write(&dir, "bad.vow", "bench \"x\" { 1 }\nbench \"\" { 2 }\n");
    let out = bench(&dir, &["bad.vow"]);
    assert!(
        out.status == Some(1) && out.stderr.contains("error[E5100]") && out.stderr.contains("import \"std/bench.vow\";"),
        "{}",
        out.stderr
    );
}

/// A loop that is four times as long is slower, whatever else the machine does, and the same program is not.
#[test]
fn a_slower_program_is_found() {
    let dir = TempDir::new("bench-against");
    write(&dir, "b.vow", SUMS);
    let run = |args: &[&str]| bench(&dir, &[&["b.vow", "--filter", "each", "--seconds", "0.5"], args].concat());
    let out = run(&["--save", "old"]);
    assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
    let verdict = |out: &Out| node_json(&out.stdout, "j.benches.map(b => b.against.verdict).join()");
    let out = run(&["--against", "old", "--json"]);
    assert!(["same", "unclear"].contains(&verdict(&out).as_str()), "{}", out.stdout);
    write(&dir, "b.vow", &SUMS.replace("fill(500)", "fill(2000)"));
    let out = run(&["--against", "old", "--json"]);
    assert_eq!((out.status, verdict(&out).as_str()), (Some(1), "slower"), "{}", out.stdout);
    // Four times the work. What the time says of it depends on what else the machine does.
    let work = "(b => b.against.ratio > 1.5 && (b.instructions === null || Math.abs(b.instructions / b.against.instructions - 4) < 0.5))(j.benches[0])";
    assert_eq!(node_json(&out.stdout, work), "true", "{}", out.stdout);
    write(&dir, "b.vow", &SUMS.replace("fill(500)", "fill(100)"));
    let out = run(&["--against", "old"]);
    assert!(out.status == Some(0) && out.stdout.contains("  faster by "), "{}{}", out.stdout, out.stderr);
    // The same file under another name for it, and what was not there before.
    let path = dir.path("b.vow").display().to_string();
    let out = bench(&dir, &[&path, "--filter", "each", "--seconds", "0.5", "--against", "old"]);
    assert!(out.stdout.contains("  faster by "), "{}{}", out.stdout, out.stderr);
    write(&dir, "c.vow", SUMS);
    let out = bench(&dir, &["c.vow", "--filter", "each", "--seconds", "0.5", "--against", "old"]);
    assert!(out.stdout.contains("not compared, it is not among the saved ones: "), "{}{}", out.stdout, out.stderr);
    // Nothing of somebody else is deleted, and nothing outside of the directory is run.
    assert_eq!(run(&["--save", "old", "--against", "old"]).status, Some(2));
    write(&dir, "old/mine", "text");
    assert_eq!(run(&["--save", "old"]).status, Some(2));
    assert_eq!(std::fs::read_to_string(dir.path("old/mine")).expect("still there"), "text");
    std::fs::remove_file(dir.path("old/mine")).expect("remove");
    let index = std::fs::read_to_string(dir.path("old/bench.json")).expect("index");
    for other in ["../b0", "/bin/true", "b", "bench.json"] {
        write(&dir, "old/bench.json", &index.replace("\"b0\"", &format!("\"{other}\"")));
        let out = run(&["--against", "old"]);
        assert!(out.status == Some(2) && out.stderr.contains("a measurement without a program"), "{other}: {}", out.stderr);
    }
    write(&dir, "old/bench.json", "{");
    assert_eq!(run(&["--against", "old"]).status, Some(2));
    assert_eq!(run(&["--save", "old"]).status, Some(0));
}

/// The second run takes half a second, as one does that the system held up. Among five runs it left the answer open.
#[test]
fn one_run_that_was_held_up_does_not_decide() {
    let dir = TempDir::new("bench-one-apart");
    write(&dir, "n", "0\n");
    let quick = "read n < n; echo $((n+1)) > n; [ $n != 1 ] || sleep 0.5";
    let out = bench(&dir, &["--seconds", "0.01", "--json", "--", "sh", "-c", quick, "--", "sh", "-c", "sleep 0.2"]);
    assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
    let got = "[j.among[0].verdict, j.benches[0].samples.length].join()";
    assert_eq!(node_json(&out.stdout, got), "slower,8", "{}", out.stdout);
}

#[test]
fn whole_programs_are_compared() {
    let dir = TempDir::new("bench-programs");
    let slow = "i=0; while [ $i -lt 60000 ]; do i=$((i+1)); done";
    // `sh` takes 30 ms to start on Windows, and the first time half a second: with five samples that one alone leaves the answer open.
    let seconds = if cfg!(windows) { "2" } else { "0.5" };
    let out = bench(&dir, &["--seconds", seconds, "--json", "--", "sh", "-c", "true", "--", "sh", "-c", slow]);
    assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
    // How many runs agree is up to the machine, on which other tests run, too; the rule has a test of its own beside `programs`.
    let verdict = "['slower', 'unclear'].includes(j.among[0].verdict)";
    // Windows counts the time of a processor in steps of 16 ms.
    let least = if cfg!(windows) { ">=" } else { ">" };
    let got =
        format!("[{verdict}, j.among[0].ratio > 2, j.benches.every(b => b.memory > 1e5 && b.cpu {least} 0 && b.file === null)].join()");
    assert_eq!(node_json(&out.stdout, &got), "true,true,true", "{}", out.stdout);
    let out = bench(&dir, &["--seconds", "0.1", "--", "true", "--", "false", "--", "./nothing-here"]);
    assert_eq!(out.status, Some(1));
    assert!(
        out.stdout.contains("FAIL false: ended with status 1") && out.stdout.contains("FAIL ./nothing-here: cannot be started"),
        "{}",
        out.stdout
    );
    for bad in [&["--", "true", "--"][..], &["b.vow", "--", "true"], &["--save", "x", "--", "true"]] {
        assert_eq!(bench(&dir, bad).status, Some(2), "{bad:?}");
    }
}

/// Without files: those of the package that have a block. The names belong to `vow bench`, in the package and not in its dependencies.
#[test]
fn a_package_has_measurements() {
    let dir = TempDir::new("bench-package");
    write(&dir, "vow.pkg", "package app\nversion 0.1.0\n");
    write(&dir, "app.vow", "fn app.f(x: i64) -> i64 { x * 3 }\n");
    write(&dir, "speed.vow", "import \"std/bench.vow\";\nimport \"app.vow\";\nbench \"f\" { bench.each(proc(i) => app.f(i)) }\n");
    let out = bench(&dir, &["--seconds", "0.05"]);
    assert!(out.status == Some(0) && out.stdout.starts_with("speed.vow\n  f  "), "{}{}", out.stdout, out.stderr);
}
