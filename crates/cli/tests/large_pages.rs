//! What a program tells Linux about large pages for its heap (`crates/backend/src/large.rs`), as `/proc/self/smaps` has it: `hg` in the flags of
//! the heap as long as it asks for them, `nh` when it stopped. With `PR_SET_THP_DISABLE` a process gets none whatever the machine is like.
#![cfg(target_os = "linux")]

#[path = "common/mod.rs"]
mod common;
use common::*;

use std::os::unix::process::CommandExt;
use std::process::Command;

/// Fills `n` texts of a size at the same time, and prints the flags of the largest range that can be written and is not the stack.
const PROGRAM: &str = r#"
import "std/env.vow";
import "std/fs.vow";
import "std/io.vow";
import "std/option.vow";
import "std/text.vow";

proc filled(n: i64) -> Str {
  loop (i: i64 = 0, s: Str = text.with_capacity(n)) -> Str {
    if i < n { continue(i + 1, Str.push(s, 'x')) } else { break(s) }
  }
}

proc main() -> i64 {
  let ok(args) = env.args() else { error(code) => code };
  let given = text.nth(args, 0, "");
  text.drop_list(args);
  let bytes = option.or(text.parse_i64(given), 0);
  Str.drop(given);
  par let a = filled(bytes), b = filled(bytes);
  print_line($"{Str.len(a) + Str.len(b)}");
  Str.drop(a);
  Str.drop(b);
  match fs.read("/proc/self/smaps") {
    ok(s) => { print(s); Str.drop(s); 0 },
    error(code) => code,
  }
}
"#;

extern "C" {
    fn prctl(option: i32, a: u64, b: u64, c: u64, d: u64) -> i32;
}

/// The flags of the heap: those of the ranges that one of the two was asked for.
fn heap(smaps: &str) -> Vec<&str> {
    let flags = smaps.lines().filter_map(|l| l.strip_prefix("VmFlags:"));
    let mut found: Vec<&str> = flags.flat_map(|l| l.split_whitespace()).filter(|f| matches!(*f, "hg" | "nh")).collect();
    found.sort();
    found.dedup();
    found
}

#[test]
fn a_heap_without_large_pages_stops_asking_for_them() {
    if !std::path::Path::new("/sys/kernel/mm/transparent_hugepage").exists() {
        return;
    }
    let dir = TempDir::new("large-pages");
    let (source, exe) = (dir.path("p.vow"), dir.path("p"));
    std::fs::write(&source, PROGRAM).expect("a file");
    let out = vow(&["build", s(&source), "-o", s(&exe)]);
    assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
    let run = |bytes: &str, none: bool| {
        let mut command = Command::new(&exe);
        command.arg(bytes);
        if none {
            // SAFETY: one call of the system, between fork and exec.
            unsafe {
                command.pre_exec(|| if prctl(41, 1, 0, 0, 0) == 0 { Ok(()) } else { Err(std::io::Error::last_os_error()) });
            }
        }
        let out = command.output().expect("start");
        assert_eq!(out.status.code(), Some(0), "{}", String::from_utf8_lossy(&out.stderr));
        String::from_utf8(out.stdout).expect("text")
    };
    // Nothing of 2 MB: nothing is asked, whatever the machine is like.
    for none in [false, true] {
        let text = run("1000", none);
        assert!(text.starts_with("2000\n") && heap(&text).contains(&"hg"), "{text}");
    }
    // The first one is looked at, by the thread that is first.
    let text = run("30000000", true);
    assert!(text.starts_with("60000000\n"), "{text}");
    assert!(!heap(&text).contains(&"hg"), "{text}");
    // It works with and without large pages.
    assert!(run("30000000", false).starts_with("60000000\n"));
}
