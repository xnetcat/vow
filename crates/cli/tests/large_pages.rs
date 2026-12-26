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

/// The process gets no large pages, whatever it asks for.
fn without_large_pages(command: &mut Command) {
    // SAFETY: one call of the system, between fork and exec.
    unsafe {
        command.pre_exec(|| if prctl(41, 1, 0, 0, 0) == 0 { Ok(()) } else { Err(std::io::Error::last_os_error()) });
    }
}

/// Prints two words of the state of a program for x86-64 (`crates/backend/src/state.rs`), then lets the heap grow by `n` bytes at once, prints
/// them again, and adds numbers in a loop that is there twice, with AVX2 and without.
#[cfg(target_arch = "x86_64")]
const STATE: &str = r#"
import "std/env.vow";
import "std/fs.vow";
import "std/io.vow";
import "std/option.vow";
import "std/text.vow";
import "std/vec.vow";

proc shown(at: i64) {
  match fs.open("/proc/self/mem") {
    error(code) => print_line($"error {code}"),
    ok(h) => {
      match fs.seek(h, at) {
        error(code) => print_line($"error {code}"),
        ok(_) => match io.read_text_once(h, "", 16) {
          error(s, code) => { Str.drop(s); print_line($"error {code}") },
          ok(s, _) => {
            print_line($"avx2 {text.byte_at(s, 0)} wish {text.byte_at(s, 8)}");
            Str.drop(s);
          },
        },
      };
      io.close(h);
    },
  }
}

proc filled(n: i64) -> vec.Vec(i64) {
  loop (i: i64 = 0, v: vec.Vec(i64) = vec.new()) -> vec.Vec(i64) {
    if i < n { continue(i + 1, vec.push(v, i * 3)) } else { break(v) }
  }
}

proc sum(ref v: vec.Vec(i64)) -> i64 {
  loop (i: i64 = 0, s: i64 = 0) -> i64 where 0 <= i {
    if i < vec.len(v) { continue(i + 1, s + v[i]) } else { break(s) }
  }
}

proc main() -> i64 {
  let ok(args) = env.args() else { error(code) => code };
  let given = text.nth(args, 0, "");
  text.drop_list(args);
  let n = option.or(text.parse_i64(given), 0);
  Str.drop(given);
  shown(536866848);
  let small = filled(1000);
  print_line($"{sum(small)}");
  if 0 <= n { Str.drop(Str.push(text.with_capacity(n), 'x')) };
  shown(536866848);
  let large = filled(1000000);
  print_line($"{sum(small)} {sum(large)}");
  shown(536866848);
  vec.drop(small);
  vec.drop(large);
  0
}
"#;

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
            without_large_pages(&mut command);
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

/// Which of two bodies of a loop runs is decided by a byte that is next to the word for the heap: it is what the processor says, before the
/// heap looked for large pages and after that, whether it found some or none.
#[cfg(target_arch = "x86_64")]
#[test]
fn a_heap_that_grows_leaves_the_flag_of_the_processor_alone() {
    let dir = TempDir::new("large-pages-state");
    let (source, exe) = (dir.path("p.vow"), dir.path("p"));
    std::fs::write(&source, STATE).expect("a file");
    let out = vow(&["build", s(&source), "-o", s(&exe)]);
    assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
    // `cmp byte [AVX2], 0`: there is a loop that looks at it.
    let code = std::fs::read(&exe).expect("the program");
    assert!(code.windows(8).any(|w| w == [0x80, 0x3C, 0x25, 0x20, 0xF0, 0xFF, 0x1F, 0]), "no loop asks for AVX2");
    let has = u8::from(std::is_x86_feature_detected!("avx2"));
    for none in [false, true] {
        for _ in 0..3 {
            let mut command = Command::new(&exe);
            command.arg("30000000");
            if none {
                without_large_pages(&mut command);
            }
            let out = command.output().expect("start");
            let text = String::from_utf8_lossy(&out.stdout);
            assert_eq!(out.status.code(), Some(0), "{text}{}", String::from_utf8_lossy(&out.stderr));
            let lines: Vec<&str> = text.lines().collect();
            assert_eq!((lines[0], lines[1], lines[3]), (&*format!("avx2 {has} wish 0"), "1498500", "1498500 1499998500000"));
            for line in [lines[2], lines[4]] {
                let wish = line.strip_prefix(&format!("avx2 {has} wish ")).unwrap_or_else(|| panic!("large pages {}: {text}", !none));
                // Without large pages the first look ends it; else that depends on the machine.
                assert!(if none { wish == "2" } else { ["0", "1", "2"].contains(&wish) }, "{text}");
            }
        }
    }
}
