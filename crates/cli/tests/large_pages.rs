//! What a program tells Linux about large pages for its heap (`crates/backend/src/large.rs`), as `/proc/self/smaps` has it: `hg` in the flags of
//! the heap as long as it asks for them, `nh` when it stopped. With `PR_SET_THP_DISABLE` a process gets none whatever the machine is like, and with
//! `RLIMIT_DATA` less memory than the heap opens ahead.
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
/// them again, and adds numbers in a loop that is there twice, with AVX2 and without. Then it grows again, first as it is, and then as if it
/// had stopped asking at the time 2, long ago.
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
            print_line($"avx2 {text.byte_at(s, 0)} wish {if 16 <= Str.len(s) { text.word(s, 8) } else { -1 }}");
            Str.drop(s);
          },
        },
      };
      io.close(h);
    },
  }
}

/// Sets a word of the program.
proc set(at: i64, x: i64) {
  match fs.open_with("/proc/self/mem", 1, 0) {
    error(code) => print_line($"error {code}"),
    ok(h) => {
      match fs.seek(h, at) { error(code) => print_line($"error {code}"), ok(_) => Unit.unit };
      let word = text.push_word("", x);
      match io.write_all(h, word) { error(code) => print_line($"error {code}"), ok => Unit.unit };
      Str.drop(word);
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
  if 0 <= n {
    let more = Str.push(text.with_capacity(n * 3), 'x');
    shown(536866848);
    set(536866856, 2);
    let most = Str.push(text.with_capacity(n * 9), 'x');
    shown(536866848);
    Str.drop(more);
    Str.drop(most)
  };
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
            let wish = |k: usize| -> i64 {
                let wish = lines[k].strip_prefix(&format!("avx2 {has} wish ")).unwrap_or_else(|| panic!("large pages {}: {text}", !none));
                wish.parse().unwrap_or_else(|_| panic!("{text}"))
            };
            let (first, unchanged, soon, later) = (wish(2), wish(4), wish(5), wish(6));
            // Without large pages the first look ends it, and the word is the time; else that depends on the machine.
            assert!(!none || first > 2, "{text}");
            assert_eq!(first, unchanged, "{text}");
            // Whoever stopped does not try again so soon, but long after that. This try is as much in vain as the first one.
            assert!(first < 2 || soon == first, "{text}");
            assert!(if none { later > first } else { later != 2 }, "{text}");
        }
    }
}

/// Makes a tree of 2 million blocks of 32 bytes, one after the other, and prints what `/proc` says about its memory.
const TREE: &str = r#"
import "std/fs.vow";
import "std/io.vow";

type Tree : Own { leaf, node(left: Tree, right: Tree) }

proc make(depth: i64) -> Tree { if depth == 0 { Tree.leaf } else { Tree.node(make(depth - 1), make(depth - 1)) } }

proc count(t: Tree) -> i64 { match t { leaf => 1, node(l, r) => count(l) + count(r) } }

proc main() -> i64 {
  let t = make(20);
  match fs.read("/proc/self/smaps") { ok(s) => { print(s); Str.drop(s) }, error(code) => print_line($"error {code}") };
  print_line($"{count(t)}");
  0
}
"#;

/// A program that is told the time and what `mincore` found: the processor stops at each `rdtsc` (`PR_SET_TSC`), and this process, which traces it,
/// answers. So nothing depends on the memory of the machine or on how fast it is.
#[cfg(target_arch = "x86_64")]
mod told {
    use std::os::unix::process::{CommandExt, ExitStatusExt};
    use std::process::{Command, ExitStatus, Stdio};

    extern "C" {
        fn ptrace(what: i64, process: i32, at: usize, data: usize) -> i64;
        fn prctl(option: i32, a: u64, b: u64, c: u64, d: u64) -> i32;
        fn waitpid(process: i32, status: *mut i32, options: i32) -> i32;
    }

    const PEEK: i64 = 2;
    const POKE: i64 = 5;
    const GET_REGISTERS: i64 = 12;
    const SET_REGISTERS: i64 = 13;
    const GO_ON: i64 = 24; // to the next call of the system
                           // In `struct user_regs_struct`:
    const RAX: usize = 10;
    const RDX: usize = 12;
    const NUMBER: usize = 15;
    const RIP: usize = 16;

    #[derive(Debug, PartialEq)]
    pub enum Does {
        Asks,
        Stops,
        Looks,
    }
    use Does::*;

    /// What the program does about large pages. `clock(k)` is what it reads the `k`th time, and `large` what every look finds.
    #[allow(clippy::zombie_processes)] // It is `waitpid` that waits.
    pub fn run(exe: &std::path::Path, large: bool, clock: impl Fn(u64) -> u64) -> Vec<Does> {
        let mut command = Command::new(exe);
        command.stdout(Stdio::null());
        // SAFETY: two calls of the system, between fork and exec.
        unsafe {
            command.pre_exec(|| {
                if prctl(26, 2, 0, 0, 0) == 0 && ptrace(0, 0, 0, 0) == 0 {
                    Ok(())
                } else {
                    Err(std::io::Error::last_os_error())
                }
            });
        }
        let child = command.spawn().expect("start");
        let id = child.id() as i32;
        let (mut does, mut reads) = (Vec::new(), 0);
        let mut entered = false;
        loop {
            let mut status = 0;
            // SAFETY: `id` is a child that this thread traces, and it stands still after `waitpid` said so. The registers have the size that
            // the system writes, and the addresses in the program are its own.
            unsafe {
                assert_eq!(waitpid(id, &mut status, 0), id);
                let end = ExitStatus::from_raw(status);
                if end.code().is_some() || end.signal().is_some() {
                    assert_eq!(end.code(), Some(0), "{end:?} after {does:?}");
                    return does;
                }
                let mut r = [0u64; 27];
                assert_eq!(ptrace(GET_REGISTERS, id, 0, r.as_mut_ptr() as usize), 0);
                let signal = match end.stopped_signal() {
                    Some(11) if ptrace(PEEK, id, r[RIP] as usize, 0) & 0xFFFF == 0x310F => {
                        let now = clock(reads);
                        reads += 1;
                        (r[RAX], r[RDX]) = (now & 0xFFFF_FFFF, now >> 32);
                        r[RIP] += 2;
                        assert_eq!(ptrace(SET_REGISTERS, id, 0, r.as_ptr() as usize), 0);
                        0
                    }
                    Some(5) => {
                        // The first stop is `execve`, which is no call that begins.
                        entered = !entered && r[RAX] as i64 == -38;
                        match (r[NUMBER], entered) {
                            (28, true) if r[RDX] == 14 => does.push(Asks),
                            (28, true) if r[RDX] == 15 => does.push(Stops),
                            (27, false) => {
                                does.push(Looks);
                                assert_eq!(ptrace(POKE, id, r[RDX] as usize, usize::from(large)), 0);
                            }
                            _ => {}
                        }
                        0
                    }
                    other => other.expect("a signal"),
                };
                assert_eq!(ptrace(GO_ON, id, 0, signal as usize), 0);
            }
        }
    }

    #[test]
    fn a_heap_asks_as_long_as_it_pays() {
        let dir = super::TempDir::new("large-pages-told");
        let (source, exe) = (dir.path("p.vow"), dir.path("p"));
        std::fs::write(&source, super::TREE).expect("a file");
        let out = super::vow(&["build", super::s(&source), "-o", super::s(&exe)]);
        assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
        const SLOW: u64 = 4 << 20;
        const LATER: u64 = 1 << 35;
        // Large pages at once: it asks to the end.
        let fine = run(&exe, true, |k| 1000 * k);
        assert_eq!(fine[0], Asks);
        assert!(fine.len() > 8 && fine[1..].iter().all(|d| *d == Looks), "{fine:?}");
        assert_eq!(run(&exe, true, |k| (SLOW - 1) * k), fine);
        // One slow page may be bad luck, two in a row are not, and then it does nothing any more.
        assert_eq!(run(&exe, true, |k| if k == 0 { 0 } else { SLOW + 1000 * k }), fine);
        assert_eq!(run(&exe, true, |k| SLOW * k), [Asks, Looks, Looks, Stops]);
        // Small pages: one is enough, however fast it was.
        assert_eq!(run(&exe, false, |k| 1000 * k), [Asks, Looks, Stops]);
        // The third reading is the time at which it stopped. A little too early for another try:
        let since = |later: u64| move |k: u64| if k < 3 { 1000 * k } else { 2002 + later + 1000 * (k - 3) };
        assert_eq!(run(&exe, false, since(LATER - 100_000)), [Asks, Looks, Stops]);
        // Now it is time. In vain:
        assert_eq!(run(&exe, false, since(LATER)), [Asks, Looks, Stops, Asks, Looks, Stops]);
        // And in vain each time, when it takes long from one to the next.
        let never = run(&exe, false, |k| LATER * k);
        assert_eq!(never[0], Asks);
        assert!(never.len() > 9 && never[1..].chunks(3).all(|c| c.starts_with(&[Looks, Stops])), "{never:?}");
        // Slow pages: two before it stops, and one after it tried again.
        let slow = run(&exe, true, |k| LATER * k);
        assert_eq!(slow[..4], [Asks, Looks, Looks, Stops]);
        assert!(slow.len() > 9 && slow[4..].chunks(3).all(|c| c == [Asks, Looks, Stops]), "{slow:?}");
    }
}

/// A heap that grows by the blocks of a tree, each of 32 bytes, asks for large pages as one does that grows at once, and it stops asking, too.
#[test]
fn a_heap_that_grows_by_little_asks_for_large_pages() {
    if !std::path::Path::new("/sys/kernel/mm/transparent_hugepage").exists() {
        return;
    }
    let dir = TempDir::new("large-pages-tree");
    let (source, exe) = (dir.path("p.vow"), dir.path("p"));
    std::fs::write(&source, TREE).expect("a file");
    let out = vow(&["build", s(&source), "-o", s(&exe)]);
    assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
    for none in [false, true] {
        let mut command = Command::new(&exe);
        if none {
            without_large_pages(&mut command);
        }
        let out = command.output().expect("start");
        let text = String::from_utf8_lossy(&out.stdout);
        assert_eq!(out.status.code(), Some(0), "{text}{}", String::from_utf8_lossy(&out.stderr));
        assert!(text.ends_with("\n1048576\n"), "{text}");
        assert!(!none || !heap(&text).contains(&"hg"), "{text}");
    }
}

/// What the heap opens ahead can be more than a system gives that counts what it promised. Then it is what is needed that decides.
#[test]
fn a_heap_opens_no_more_than_it_may() {
    const PROGRAM: &str = r#"
import "std/io.vow";
import "std/text.vow";

proc grow(s: Str, mb: i64) -> i64 {
  if mb == 0 { Str.drop(s); 0 } else {
    let part = Str.push(text.with_capacity(900000), 'x');
    let n = grow(part, mb - 1) + 1;
    print_line($"{n}");
    Str.drop(s);
    n
  }
}

proc main() -> i64 { grow("", 40); 0 }
"#;
    #[repr(C)]
    struct Limit(u64, u64);
    extern "C" {
        fn setrlimit(what: i32, limit: *const Limit) -> i32;
    }
    let dir = TempDir::new("large-pages-limit");
    let (source, exe) = (dir.path("p.vow"), dir.path("p"));
    std::fs::write(&source, PROGRAM).expect("a file");
    let out = vow(&["build", s(&source), "-o", s(&exe)]);
    assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
    let run = |mb: u64| {
        let mut command = Command::new(&exe);
        // SAFETY: one call of the system, between fork and exec. 2 is `RLIMIT_DATA`.
        unsafe {
            command.pre_exec(move || {
                let most = Limit(mb << 20, mb << 20);
                if setrlimit(2, &most) == 0 {
                    Ok(())
                } else {
                    Err(std::io::Error::last_os_error())
                }
            });
        }
        command.output().expect("start")
    };
    // 40 blocks of 0.9 MB, and what else a program has.
    let out = run(41);
    assert_eq!(out.status.code(), Some(0), "{}", String::from_utf8_lossy(&out.stderr));
    assert!(String::from_utf8_lossy(&out.stdout).ends_with("\n40\n"));
    let out = run(30);
    assert_eq!((out.status.code(), &*String::from_utf8_lossy(&out.stderr)), (Some(134), "out of memory\n"));
}
