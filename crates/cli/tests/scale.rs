//! Build time must grow about linearly with program size: a proc with thousands of
//! statements and a file with thousands of small declarations build quickly, even in a
//! debug build. (Lowering once renormalised the whole context per binder, which was
//! cubic: 320 statements took about 12 s.)

mod common;
use common::*;

use std::fmt::Write;
use std::process::Command;
use std::time::{Duration, Instant};

const LIMIT: Duration = Duration::from_secs(20);

fn build_and_run(name: &str, src: &str) -> (Duration, String, Option<i32>) {
    let dir = TempDir::new(name);
    let file = dir.path(&format!("{name}.vow"));
    std::fs::write(&file, src).expect("write");
    let exe = dir.path(name);
    let start = Instant::now();
    let b = vow(&["build", s(&file), "--target", "linux-x86_64", "-o", s(&exe), "--no-cache"]);
    let took = start.elapsed();
    assert_eq!(b.status, Some(0), "{}", b.stderr);
    let w = vow(&["build", s(&file), "--target", "wasm", "-o", s(&dir.path("p.wasm")), "--no-cache"]);
    assert_eq!(w.status, Some(0), "{}", w.stderr);
    let r = run_cmd(&mut Command::new(&exe), Duration::from_secs(60));
    (took, r.stdout, r.status)
}

/// Each statement nests one `let` deeper, and a declaration's core term may be at most
/// 4000 deep (LANGUAGE.md section 3.7), so this is about the longest proc there can be.
const STATEMENTS: usize = 3990;

#[test]
fn a_proc_with_almost_4000_statements_builds_quickly() {
    let mut src = String::from("proc main() -> i64 {\n");
    for i in 0..STATEMENTS {
        let _ = writeln!(src, "  io.print_i64({i});");
    }
    src.push_str("  7\n}\n");
    let (took, out, status) = build_and_run("long", &src);
    eprintln!("{STATEMENTS} statements: {took:?}");
    assert!(took < LIMIT, "building {STATEMENTS} statements took {took:?}");
    assert_eq!(out.lines().count(), STATEMENTS);
    assert_eq!(out.lines().last(), Some(format!("{}", STATEMENTS - 1).as_str()));
    assert_eq!(status, Some(7));
}

#[test]
fn a_file_with_thousands_of_declarations_builds_quickly() {
    let n = 1000;
    let mut src = String::new();
    for i in 0..n {
        let _ = writeln!(src, "type T{i} {{ a, b(x: i64) }}");
        let _ = writeln!(src, "fn fun{i}(t: T{i}) -> i64 {{ match t {{ a => {i}, b(x) => x }} }}");
        let _ = writeln!(src, "fn g{i}(y: i64) -> i64 {{ fun{i}(T{i}.b(y + 1)) }}");
    }
    src.push_str("proc main() -> i64 {\n  let x0 = 0;\n");
    for i in 0..n {
        let _ = writeln!(src, "  let x{} = g{i}(x{i});", i + 1);
    }
    let _ = writeln!(src, "  io.print_i64(x{n});\n  x{n} - fun0(T0.a)\n}}");
    let (took, out, status) = build_and_run("many", &src);
    eprintln!("{} declarations: {took:?}", 3 * n + 1);
    assert!(took < LIMIT, "building {} declarations took {took:?}", 3 * n + 1);
    assert_eq!(out, format!("{n}\n"));
    assert_eq!(status, Some(n & 0xff));
}
