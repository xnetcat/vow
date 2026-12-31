//! Programs that run on threads: `par let`, `spawn`, `std/chan.vow` and `std/par.vow` as
//! native executables and as WebAssembly, many times, on one processor and on several, with pauses of random
//! length, more branches than processors, faults and signals. The rules are in `threads.rs`,
//! the order in which threads meet is explored in `crates/lower/tests/chan.rs`, and what a host in JavaScript
//! does with such a module is in `wasm_threads.rs`.

// Windows has no signals.
#![cfg_attr(windows, allow(unused_imports))]

mod common;
use common::*;
use std::io::{BufRead, BufReader};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

const LIMIT: Duration = Duration::from_secs(120);

/// A program built by both emitters.
struct Built {
    name: String,
    dir: TempDir,
}

/// The processors to run a program on: one, and several. Only Linux can choose.
const PROCESSORS: &[&str] = if cfg!(target_os = "linux") { &["0", "0-3"] } else { &["any"] };
const SEVERAL: &str = PROCESSORS[PROCESSORS.len() - 1];

const MODES: [&str; 2] = ["fast", "plain"];
/// The same as WebAssembly.
const MODULES: [&str; 2] = ["fast.wasm", "plain.wasm"];

fn built(name: &str, src: &str) -> Built {
    let dir = TempDir::new(name);
    let file = dir.path("p.vow");
    std::fs::write(&file, src).expect("write");
    let build =
        |mode: &str, flag: &[&str], target: &str| vow(&[&["build", s(&file), "--target", target, "-o", s(&dir.path(mode))], flag].concat());
    for (mode, flag) in MODES.iter().zip([&[][..], &["--no-opt"]]) {
        let out = build(mode, flag, native());
        assert_eq!(out.status, Some(0), "{name}: {}{}", out.stdout, out.stderr);
        let module = dir.path(&format!("{mode}.wasm"));
        let out = vow(&[&["build", s(&file), "--target", "wasm", "--threads", "-o", s(&module)], flag].concat());
        assert_eq!(out.status, Some(0), "{name}: {}{}", out.stdout, out.stderr);
    }
    Built { name: name.into(), dir }
}

impl Built {
    /// The command that runs the program on the processors `cpus`.
    fn on(&self, mode: &str, cpus: &str) -> Command {
        let file = self.dir.path(mode);
        on_processors(cpus, if mode.ends_with(".wasm") { in_engine("node", &file) } else { Command::new(file) })
    }

    /// The command that runs the program on the processors `cpus`, with at most `kib` of memory. It ends with a status as a
    /// shell gives it.
    fn within(&self, mode: &str, cpus: &str, kib: u64) -> Command {
        let exe = self.dir.path(mode);
        let limit = limited(&self.dir.path("p.vow"), &exe, mode == MODES[0], kib);
        if cfg!(windows) {
            return Command::new(exe);
        }
        let on = if cpus == "any" { String::new() } else { format!("taskset -c {cpus} ") };
        let mut c = Command::new("sh");
        c.arg("-c").arg(format!("{limit}{on}'{}'; exit $?", exe.display()));
        c
    }

    /// Runs both modules in Node on one processor and on four, and in the other engines, with at most
    /// `pages` of memory: how each ended.
    fn modules(&self, pages: usize, mut check: impl FnMut(Out, &str)) {
        for mode in MODULES {
            for (engine, cpus) in engines().iter().map(|e| (e, SEVERAL)).chain([(&"node", PROCESSORS[0])]) {
                let mut c = on_processors(cpus, in_engine(engine, &self.dir.path(mode)));
                let out = run_cmd(c.env("VOW_PAGES", pages.to_string()).env("VOW_LIVE", "1"), LIMIT);
                let what = format!("{} ({mode} in {engine}, processors {cpus})", self.name);
                assert!(!out.timed_out, "{what} hangs");
                check(out, &what);
            }
        }
    }

    /// What `modules` finds is this, and nothing is left in memory.
    fn modules_print(&self, pages: usize, status: i32, stdout: &str) {
        self.modules(pages, |out, what| {
            assert_eq!((out.status, &*out.stdout), (Some(status), stdout), "{what}: {}", out.stderr);
            assert_eq!(out.stderr, "live: {\"blocks\":0,\"bytes\":0}\n", "{what}");
        });
    }

    /// Runs both executables `times` times on one processor and on four, and both modules, and compares.
    fn prints(&self, times: usize, status: i32, stdout: &str) {
        self.executables_print(times, status, stdout);
        self.modules_print(MOST, status, stdout);
    }

    fn executables_print(&self, times: usize, status: i32, stdout: &str) {
        for mode in MODES {
            for cpus in PROCESSORS {
                for i in 0..times {
                    let out = run_cmd(&mut self.on(mode, cpus), LIMIT);
                    let what = format!("{} ({mode}, processors {cpus}, run {i})", self.name);
                    assert!(!out.timed_out, "{what} hangs");
                    assert_eq!((out.status, &*out.stdout), (Some(status), stdout), "{what}: {}", out.stderr);
                }
            }
        }
    }
}

/// 1 GiB in pages of WebAssembly: enough for every program here.
const MOST: usize = 16384;

/// The command `c`, on the processors `cpus`.
fn on_processors(cpus: &str, c: Command) -> Command {
    if cpus == "any" {
        return c;
    }
    let mut on = Command::new("taskset");
    on.args(["-c", cpus]).arg(c.get_program()).args(c.get_args());
    on
}

/// `pause(seed)` takes a time between nothing and some tens of microseconds, or now and then
/// gives the processor away. `mix` makes the next seed.
const PAUSE: &str = "
import \"std/time.vow\";
import \"std/text.vow\";
fn mix(x: i64) -> i64 {
  let x = i64.xor(x, i64.shl(x, 13));
  let x = i64.xor(x, i64.shr_u(x, 7));
  i64.xor(x, i64.shl(x, 17))
}
proc pause(seed: i64) -> i64 {
  let r = i64.and(mix((seed *% 7919) +% 12345), 65535);
  if r < 200 {
    match time.sleep(r * 100) { ok => 0, error(code) => 0 }
  } else {
    loop (i: i64 = i64.and(r, 4095), x: i64 = seed) -> i64 {
      if 0 < i { continue(i - 1, mix(x)) } else { break(if x == 0 { 1 } else { 0 }) }
    }
  }
}
";

// ----- par let -----

/// About 15 million forks, each with nothing to do.
#[test]
fn ten_million_forks() {
    let src = "
proc fib(n: i64) -> i64 { if n < 2 { n } else { par let a = fib(n - 1), b = fib(n - 2); a + b } }
proc main() -> i64 { io.print_i64(fib(35)); 0 }";
    built("forks", src).prints(3, 0, "9227465\n");
}

/// Branches that take random times and allocate, in a tree of random shape. Every node checks
/// what its branches gave it.
#[test]
fn a_tree_with_random_pauses() {
    let src = format!(
        "{PAUSE}
proc grow(depth: i64, seed: i64) -> Str {{
  let slow = pause(seed);
  if depth < 1 {{ Str.from_i64(i64.and(seed, 1023) + slow) }} else {{
    let a = mix(seed);
    let b = mix(a);
    let c = mix(b);
    par let x = grow(depth - 1 - i64.and(a, 1), a), y = grow(depth - 1, b), z = grow(depth - 2, c);
    let s = Str.concat(Str.concat(x, y), z);
    Str.drop(y);
    Str.drop(z);
    s
  }}
}}
proc sum(ref s: Str) -> i64 {{
  loop (i: i64 = 0, h: i64 = 7) -> i64 {{
    if i < Str.len(s) with more {{ continue(i + 1, (h *% 31) +% text.byte_at(s, i)) }} else {{ break(h) }}
  }}
}}
proc rounds(n: i64, h: i64) -> i64 {{
  if n < 1 {{ h }} else {{
    let s = grow(8, n);
    let k = sum(s);
    Str.drop(s);
    rounds(n - 1, i64.xor(h, k + n))
  }}
}}
proc main() -> i64 {{ io.print_i64(rounds(5, 0)); 0 }}"
    );
    let b = built("random-tree", &src);
    let alone = run_cmd(&mut b.on("plain", PROCESSORS[0]), LIMIT);
    assert_eq!(alone.status, Some(0), "{}", alone.stderr);
    b.prints(8, 0, &alone.stdout);
}

/// One statement with 200 branches, each of which has one with 5.
#[test]
fn more_branches_than_processors() {
    let list = |n: usize, f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<Vec<_>>();
    let src = format!(
        "
proc spin(n: i64) -> i64 {{ loop (i: i64 = 0, h: i64 = n) -> i64 {{ if i < 200 {{ continue(i + 1, i64.and((h * 31) + i, 65535)) }} else {{ break(h) }} }} }}
proc five(n: i64) -> i64 {{ par let {}; {} }}
proc all(n: i64) -> i64 {{ par let {}; {} }}
proc main() -> i64 {{
  io.print_i64(loop (i: i64 = 0, h: i64 = 0) -> i64 {{ if i < 100 {{ continue(i + 1, h + all(i)) }} else {{ break(h) }} }});
  0
}}",
        list(5, &|i| format!("a{i} = spin(n + {i})")).join(", "),
        list(5, &|i| format!("(a{i} * {})", i + 1)).join(" + "),
        list(200, &|i| format!("a{i} = five(n + {i})")).join(", "),
        list(200, &|i| format!("(a{i} * {})", i + 1)).join(" + "),
    );
    let spin = |n: i64| (0..200).fold(n, |h, i| (h * 31 + i) & 65535);
    let five = |n: i64| (0..5).map(|i| spin(n + i) * (i + 1)).sum::<i64>();
    let all = |n: i64| (0..200).map(|i| five(n + i) * (i + 1)).sum::<i64>();
    built("branches", &src).prints(5, 0, &format!("{}\n", (0..100).map(all).sum::<i64>()));
}

/// More than 1024 branches wait at once: a statement that finds no room makes its calls in order.
#[test]
fn more_waiting_branches_than_there_is_room_for() {
    let src = "
proc leaf(n: i64) -> i64 { if n < 0 { leaf(n + 1) } else { 1 } }
proc chain(n: i64) -> i64 { if n < 1 { 0 } else { par let a = chain(n - 1), b = leaf(n); a + b } }
proc main() -> i64 { io.print_i64(chain(20000)); io.print_i64(chain(20000)); 0 }";
    built("chain", src).executables_print(5, 0, "20000\n20000\n");
    // A thread of a module has a smaller stack in some engines, and room for 512.
    built("short-chain", &src.replace("20000", "4000")).modules_print(MOST, 0, "4000\n4000\n");
}

/// `par` in a function that `par` calls, which was given as an argument.
#[test]
fn par_in_par_in_a_callback() {
    let src = "
import \"std/par.vow\";
fn plus(a: i64, b: i64) -> i64 { a + b }
fn square(n: i64) -> i64 { n * n }
proc inner(ref v: vec.Vec(i64), i: i64) -> i64 {
  par let a = par.fold_vec(i64, i64, v, 3, 0, fn(j: i64, ref x: i64) => x * i, fn(a: i64, b: i64) => a + b),
    b = par.fold(vec.Vec(i64), i64, v, 0, i, 2, 0, fn(ref v: vec.Vec(i64), j: i64) => j, fn(a: i64, b: i64) => a + b);
  a + b
}
proc twice(ref v: vec.Vec(i64), f: proc(ref v: vec.Vec(i64), i: i64) -> i64) -> i64 {
  par let a = par.fold(vec.Vec(i64), i64, v, 0, 50, 4, 0, f, plus), b = par.fold(vec.Vec(i64), i64, v, 50, 100, 7, 0, f, plus);
  a + b
}
proc main() -> i64 {
  let v = loop (i: i64 = 0, v: vec.Vec(i64) = vec.new(i64)) -> vec.Vec(i64) {
    if i < 30 { continue(i + 1, vec.push(i64, v, square(i))) } else { break(v) }
  };
  let n = loop (k: i64 = 0, n: i64 = 0) -> i64 { if k < 200 { let m = twice(v, inner); continue(k + 1, n + m) } else { break(n) } };
  io.print_i64(n);
  vec.drop(i64, v);
  0
}";
    let squares: i64 = (0..30).map(|i| i * i).sum();
    let want: i64 = (0..100).map(|i| squares * i + (0..i).sum::<i64>()).sum();
    built("callback", src).prints(5, 0, &format!("{}\n", want * 200));
}

// ----- Output -----

/// What one print writes stays in one piece, whether it is short, fills what is held back, or
/// is longer than that. Each branch's prints keep their order.
#[test]
fn prints_stay_whole() {
    let src = "
import \"std/text.vow\";
proc line(n: i64, k: i64) -> Str {
  let s = std.push_i64(\"\", n);
  let s = loop (i: i64 = 0, s: Str = s) -> Str { if i < k { continue(i + 1, text.push_byte(s, 65 + n)) } else { break(s) } };
  std.push_newline(s)
}
proc lines(n: i64, i: i64) -> Unit {
  if i < 400 {
    let s = line(n, i64.rem(i * 37, 150, auto));
    io.print_str(s);
    Str.drop(s);
    lines(n, i + 1)
  } else { Unit.unit }
}
proc long(n: i64, i: i64) -> Unit {
  if i < 6 { let s = line(n, 90000 + i); io.print_str(s); Str.drop(s); long(n, i + 1) } else { Unit.unit }
}
proc main() -> i64 {
  par let a = lines(1, 0), b = lines(2, 0), c = long(3, 0), d = lines(4, 0), e = long(5, 0);
  7
}";
    let lines = |n: usize| -> Vec<String> {
        let ks: Vec<usize> = match n {
            0 => vec![],
            3 | 5 => (0..6).map(|i| 90000 + i).collect(),
            _ => (0..400).map(|i| i * 37 % 150).collect(),
        };
        ks.iter().map(|k| format!("{n}{}", ((b'A' + n as u8) as char).to_string().repeat(*k))).collect()
    };
    let want: Vec<Vec<String>> = (0..6).map(lines).collect();
    let b = built("whole-prints", src);
    let mut mixed = 0;
    for mode in MODES.into_iter().chain(MODULES) {
        for i in 0..if MODULES.contains(&mode) { 3 } else { 10 } {
            let out = run_cmd(&mut b.on(mode, SEVERAL), LIMIT);
            assert_eq!(out.status, Some(7), "{mode} run {i}: {}", out.stderr);
            let mut got: Vec<Vec<String>> = vec![vec![]; 6];
            let lines: Vec<&str> = out.stdout.split_terminator('\n').collect();
            for l in &lines {
                got[(l.as_bytes()[0] - b'0') as usize].push(l.to_string());
            }
            assert!(got == want, "{mode} run {i}: a print was torn, lost or out of order");
            mixed += lines.windows(2).any(|w| w[0].as_bytes()[0] > w[1].as_bytes()[0]) as usize;
        }
    }
    assert!(mixed > 0, "the branches never ran at the same time, so this shows nothing");
}

// ----- The end of a program -----

/// A stack overflow in a branch, wherever it runs, ends the program as anywhere else: what
/// was printed comes out once, then the message and the status.
#[test]
fn a_stack_overflow_in_a_branch() {
    let src = "
proc deep(n: i64) -> i64 { if n == 0 { 0 } else { let r = deep(n + 1); if n < r { r + 1 } else { r * 2 } } }
proc busy(n: i64, acc: i64) -> i64 { if n < 1 { acc } else { busy(n - 1, i64.and((acc * 3) + n, 65535)) } }
proc main() -> i64 {
  io.print_i64(7);
  par let a = busy(30000000, 0), b = deep(1), c = deep(2), d = busy(30000000, 1);
  io.print_i64(a + b + c + d);
  0
}";
    ends("par-deep", src, 139, "stack overflow: ");
    // Both at the same time: the second one must not end the program in another way, as it did on macOS.
    let src = "
proc deep(n: i64) -> i64 { if n == 0 { 0 } else { let r = deep(n + 1); if n < r { r + 1 } else { r * 2 } } }
proc main() -> i64 { io.print_i64(7); par let a = deep(1), b = deep(2); io.print_i64(a + b); 0 }";
    ends("par-both", src, 139, "stack overflow: ");
    // In a thread of its own, while `main` waits for it.
    let src = "
import \"std/chan.vow\";
proc deep(n: i64) -> i64 { if n == 0 { 0 } else { let r = deep(n + 1); if n < r { r + 1 } else { r * 2 } } }
proc run(s: chan.Sender(i64)) -> Unit { let sent = chan.put(i64, s, deep(1)); chan.close(i64, s) }
proc main() -> i64 {
  io.print_i64(7);
  match chan.new(i64, 1, auto) { ends(s, r) => {
    spawn run(s);
    match chan.recv(i64, r) { closed => io.print_i64(1), got(x) => io.print_i64(x) };
    chan.drop(i64, r);
    0
  } }
}";
    ends("spawn-deep", src, 139, "stack overflow: ");
}

/// Runs both executables until they end with `status`, as a shell gives it, after printing 7 and
/// saying `message` once.
fn ends(name: &str, src: &str, status: i32, message: &str) {
    let b = built(name, src);
    // What Windows gives for a signal: a full stack, and an instruction that there is not.
    let there = match status {
        139 if cfg!(windows) => 0xC00000FD_u32 as i32,
        132 if cfg!(windows) => 0xC000001D_u32 as i32,
        _ => status,
    };
    for mode in MODES {
        for cpus in PROCESSORS {
            let mut program = b.within(mode, cpus, 2_000_000);
            for i in 0..4 {
                let out = run_cmd(&mut program, LIMIT);
                let what = format!("{name} ({mode}, processors {cpus}, run {i})");
                assert!(!out.timed_out, "{what} hangs");
                assert_eq!((out.status, &*out.stdout), (Some(there), "7\n"), "{what}: {}", out.stderr);
                assert_eq!(out.stderr.matches(message).count(), 1, "{what}: {}", out.stderr);
            }
        }
    }
    b.modules(MOST / 4, |out, what| {
        assert_eq!((out.status, &*out.stdout), (Some(status), "7\n"), "{what}: {}", out.stderr);
        assert_eq!(out.stderr.lines().next().map(|l| l.contains(message)), Some(true), "{what}: {}", out.stderr);
        assert_eq!(out.stderr.lines().count(), 2, "{what}: {}", out.stderr);
    });
}

/// Memory runs out in several branches at once.
#[test]
fn out_of_memory_in_a_branch() {
    let src = "
proc twice(ref s: Str) -> Str { Str.concat(Str.concat(\"\", s), s) }
proc eat(s: Str, n: i64) -> Str { if n < 1 { s } else { let t = twice(s); Str.drop(s); eat(t, n - 1) } }
proc main() -> i64 {
  io.print_i64(7);
  par let a = eat(\"0123456789\", 40), b = eat(\"0123456789\", 40), c = eat(\"0123456789\", 40);
  io.print_i64(Str.len(a) + Str.len(b) + Str.len(c));
  Str.drop(a); Str.drop(b); Str.drop(c);
  0
}";
    ends("par-memory", src, 134, "out of memory");
}

/// The program ends when `main` returns, whatever its threads do: compute, print, wait or allocate.
#[test]
fn the_end_of_main_ends_the_program() {
    let src = "
import \"std/chan.vow\";
import \"std/time.vow\";
proc spin(n: i64) -> Unit { loop (i: i64 = n) -> Unit { if i == 0 { break(Unit.unit) } else { continue(i64.or(i *% 3, 1)) } } }
proc talk(n: i64) -> Unit { loop (i: i64 = n) -> Unit { if i == 0 { break(Unit.unit) } else { std.print_line(\"abcdefghijklmnopqrstuvwxyz\"); continue(i) } } }
proc churn(n: i64) -> Unit { loop (i: i64 = n) -> Unit { if i == 0 { break(Unit.unit) } else { let s = Str.from_i64(i); Str.drop(s); continue(i64.or(i *% 3, 1)) } } }
proc wait(r: chan.Receiver(i64)) -> Unit { match chan.recv(i64, r) { closed => Unit.unit, got(x) => io.print_i64(x) }; chan.drop(i64, r) }
proc main() -> i64 {
  match chan.new(i64, 1, auto) { ends(s, r) => {
    spawn spin(1); spawn talk(1); spawn churn(1); spawn wait(r); spawn talk(2);
    match time.sleep(3000000) { ok => Unit.unit, error(code) => io.print_i64(code) };
    chan.close(i64, s);
    std.print_line(\"last\");
    5
  } }
}";
    let b = built("end", src);
    for mode in MODES.into_iter().chain(MODULES) {
        for cpus in PROCESSORS {
            for i in 0..if MODULES.contains(&mode) { 2 } else { 8 } {
                let out = run_cmd(&mut b.on(mode, cpus), LIMIT);
                let what = format!("{mode}, processors {cpus}, run {i}");
                assert!(!out.timed_out, "{what} hangs");
                assert_eq!(out.status, Some(5), "{what}: {}", out.stderr);
                assert_eq!(out.stderr, "", "{what}");
                assert!(out.stdout.ends_with('\n'), "{what}: the output is cut");
                let last = out.stdout.lines().filter(|l| *l == "last").count();
                assert_eq!(last, 1, "{what}");
                assert!(out.stdout.lines().all(|l| l == "last" || l == "abcdefghijklmnopqrstuvwxyz"), "{what}: a torn line");
            }
        }
    }
}

/// Threads that wait are stopped, continued and interrupted, and wait on.
#[cfg(unix)]
#[test]
fn signals_do_not_disturb() {
    let src = "
import \"std/chan.vow\";
proc fib(n: i64) -> i64 { if n < 2 { n } else { par let a = fib(n - 1), b = fib(n - 2); a + b } }
proc give(s: chan.Sender(i64), n: i64) -> Unit {
  loop (i: i64 = 0) -> Unit { if i < n { let sent = chan.put(i64, s, fib(8)); continue(i + 1) } else { break(Unit.unit) } };
  chan.close(i64, s)
}
proc main() -> i64 {
  match chan.new(i64, 2, auto) { ends(s, r) => {
    let t = chan.clone_sender(i64, s);
    spawn give(s, 100000);
    spawn give(t, 100000);
    let n = loop (n: i64 = 0) -> i64 { match chan.recv(i64, r) { closed => break(n), got(x) => continue(n + x) } };
    chan.drop(i64, r);
    io.print_i64(n + fib(30));
    0
  } }
}";
    let b = built("signals", src);
    let signal = |pid: u32, name: &str| {
        let _ = Command::new("kill").args([&format!("-{name}"), &pid.to_string()]).stderr(Stdio::null()).status();
    };
    for mode in MODES {
        let mut child = b.on(mode, PROCESSORS[PROCESSORS.len() - 1]).stdout(Stdio::piped()).spawn().expect("spawn");
        let start = Instant::now();
        // `STOP` interrupts every system call that waits; `CONT` lets it go on.
        while child.try_wait().expect("wait").is_none() {
            assert!(start.elapsed() < LIMIT, "{mode} hangs");
            signal(child.id(), "STOP");
            signal(child.id(), "CONT");
            signal(child.id(), "WINCH");
        }
        let out = child.wait_with_output().expect("output");
        assert_eq!((out.status.code(), &*String::from_utf8_lossy(&out.stdout)), (Some(0), "5032040\n"), "{mode}");
        // One that ends a program ends all of its threads.
        let mut child = b.on(mode, PROCESSORS[PROCESSORS.len() - 1]).stdout(Stdio::piped()).spawn().expect("spawn");
        std::thread::sleep(Duration::from_millis(20));
        signal(child.id(), "TERM");
        let start = Instant::now();
        while child.try_wait().expect("wait").is_none() {
            assert!(start.elapsed() < LIMIT, "{mode} does not end");
            std::thread::sleep(Duration::from_millis(1));
        }
    }
}

// ----- Channels -----

/// Several senders and receivers with random pauses, room from 1 to 64. Every value arrives
/// once: the sums of what was sent and received are equal.
#[test]
fn every_value_arrives_once() {
    let src = format!(
        "import \"std/chan.vow\";{PAUSE}
proc give(s: chan.Sender(Str), n: i64, seed: i64) -> Unit {{
  loop (i: i64 = 0) -> Unit {{
    if i < n {{
      let slow = pause(seed + i);
      match chan.send(Str, s, Str.from_i64(1000 + i)) {{ sent => Unit.unit, refused(v) => {{ std.print_line(\"refused\"); Str.drop(v) }} }};
      continue(i + 1)
    }} else {{ break(Unit.unit) }}
  }};
  chan.close(Str, s)
}}
proc value(ref s: Str) -> i64 {{
  loop (i: i64 = 0, n: i64 = 0) -> i64 {{
    if i < Str.len(s) with more {{ continue(i + 1, (n * 10) + (text.byte_at(s, i) - 48)) }} else {{ break(n) }}
  }}
}}
proc free(s: Str) -> Unit {{ Str.drop(s) }}
proc take(r: chan.Receiver(Str), out: chan.Sender(i64), seed: i64) -> Unit {{
  let n = loop (n: i64 = 0) -> i64 {{
    match chan.recv(Str, r) {{
      closed => break(n),
      got(s) => {{ let slow = pause(seed + n); let k = value(s); Str.drop(s); continue(n + k) }},
    }}
  }};
  chan.finish(Str, r, free);
  let sent = chan.put(i64, out, n);
  chan.close(i64, out)
}}
proc round(room: i64, ghost some: Eq(Bool, 0 < room, true), seed: i64) -> i64 {{
  match chan.new(Str, room, auto) {{ ends(s, r) => match chan.new(i64, 1, auto) {{ ends(out, sums) => {{
    spawn give(chan.clone_sender(Str, s), 300, seed);
    spawn give(chan.clone_sender(Str, s), 300, seed * 3);
    spawn give(s, 300, seed * 5);
    spawn take(chan.clone_receiver(Str, r), chan.clone_sender(i64, out), seed * 7);
    spawn take(r, out, seed * 11);
    let n = loop (n: i64 = 0) -> i64 {{ match chan.recv(i64, sums) {{ closed => break(n), got(x) => continue(n + x) }} }};
    chan.drop(i64, sums);
    n
  }} }} }}
}}
proc main() -> i64 {{
  io.print_i64(round(1, auto, 1));
  io.print_i64(round(2, auto, 2));
  io.print_i64(round(7, auto, 3));
  io.print_i64(round(64, auto, 4));
  0
}}"
    );
    let one = 3 * (0..300).map(|i| 1000 + i).sum::<i64>();
    built("channels", &src).prints(5, 0, &format!("{one}\n").repeat(4));
}

/// When the receivers are gone, `send` gives the value back, also to senders that wait; what
/// was not received can be freed.
#[test]
fn senders_learn_that_nobody_is_left() {
    let src = "
import \"std/chan.vow\";
proc give(s: chan.Sender(Str), told: chan.Sender(i64)) -> Unit {
  let n = loop (n: i64 = 0) -> i64 {
    match chan.send(Str, s, Str.from_i64(n)) { sent => continue(n + 1), refused(v) => { Str.drop(v); break(n) } }
  };
  chan.close(Str, s);
  let sent = chan.put(i64, told, n);
  chan.close(i64, told)
}
proc take(ref r: chan.Receiver(Str), n: i64) -> i64 {
  loop (i: i64 = 0) -> i64 {
    if i < n { match chan.recv(Str, r) { closed => break(0 - 1), got(s) => { Str.drop(s); continue(i + 1) } } } else { break(i) }
  }
}
proc rest(r: chan.Receiver(Str), n: i64) -> i64 {
  match chan.stop(Str, r) { stopped => n, left(s, r) => { Str.drop(s); rest(r, n + 1) } }
}
proc main() -> i64 {
  match chan.new(Str, 3, auto) { ends(s, r) => match chan.new(i64, 4, auto) { ends(told, sums) => {
    let also = chan.clone_receiver(Str, r);
    spawn give(chan.clone_sender(Str, s), chan.clone_sender(i64, told));
    spawn give(s, told);
    let a = take(r, 1000);
    // The other receiver is still there, so nothing is refused.
    let none = rest(r, 0);
    let b = take(also, 1000);
    let left = rest(also, 0);
    let n = loop (n: i64 = 0) -> i64 { match chan.recv(i64, sums) { closed => break(n), got(x) => continue(n + x) } };
    chan.drop(i64, sums);
    io.print_i64(n - left - none);
    0
  } } }
}";
    built("refused", src).prints(15, 0, "2000\n");
}

/// Blocks that one thread allocates and another frees come back to the first: 450 MB go through
/// a channel in a process that may not have 300.
#[test]
fn a_producer_and_a_consumer_stay_small() {
    let src = "
import \"std/chan.vow\";
proc copy(ref s: Str) -> Str { Str.concat(\"\", s) }
proc give(s: chan.Sender(Str), n: i64) -> Unit {
  let text = loop (i: i64 = 0, t: Str = \"0123456789\") -> Str { if i < 890 { continue(i + 1, Str.push(t, 65, auto, auto)) } else { break(t) } };
  loop (i: i64 = 0) -> Unit {
    if i < n {
      match chan.send(Str, s, copy(text)) { sent => continue(i + 1), refused(v) => { Str.drop(v); break(Unit.unit) } }
    } else { break(Unit.unit) }
  };
  Str.drop(text);
  chan.close(Str, s)
}
proc main() -> i64 {
  match chan.new(Str, 100, auto) { ends(s, r) => {
    spawn give(s, 500000);
    let n = loop (n: i64 = 0) -> i64 { match chan.recv(Str, r) { closed => break(n), got(x) => { let k = Str.len(x); Str.drop(x); continue(n + k) } } };
    chan.finish(Str, r, proc(s: Str) => Str.drop(s));
    io.print_i64(n);
    0
  } }
}";
    let b = built("small", src);
    for mode in MODES {
        for cpus in PROCESSORS {
            let out = run_cmd(&mut b.within(mode, cpus, 300_000), LIMIT);
            assert_eq!((out.status, &*out.stdout), (Some(0), "450000000\n"), "{mode}, processors {cpus}: {}", out.stderr);
        }
    }
    b.modules_print(300_000_000 / 65536, 0, "450000000\n");
}

/// What a thread freed as blocks of one size is there again for blocks of another: each of
/// five trees needs more than 64 MB, and all of them together would not fit.
#[test]
fn freed_memory_serves_other_sizes() {
    let sizes = [2, 4, 6, 8, 10];
    let mut src = String::from("proc none() -> i64 { loop (i: i64 = 0) -> i64 { if i < 1000 { continue(i + 1) } else { break(0) } } }\n");
    let mut main = String::from("proc main() -> i64 {\n  par let a = none(), b = none();\n  io.print_i64(a + b");
    for n in sizes {
        // `n` words and a header; so many nodes that every tree has about the same size.
        let depth = if n == 2 { 20 } else { 19 };
        let extra: String = (2..n).map(|k| format!(", x{k}: i64")).collect();
        let (values, names): (String, String) = ((2..n).map(|_| ", d").collect(), (2..n).map(|k| format!(", x{k}")).collect());
        src += &format!("type T{n} : Own {{ leaf{n}, node{n}(l: T{n}, r: T{n}{extra}) }}\n");
        src += &format!("proc make{n}(d: i64) -> T{n} {{ if d == 0 {{ T{n}.leaf{n} }} else {{ T{n}.node{n}(make{n}(d - 1), make{n}(d - 1){values}) }} }}\n");
        src += &format!("proc free{n}(t: T{n}) -> i64 {{ match t {{ leaf{n} => 1, node{n}(l, r{names}) => {{ let a = free{n}(l); a + free{n}(r) }} }} }}\n");
        main += &format!(" + free{n}(make{n}({depth}))");
    }
    main += ");\n  0\n}\n";
    src += &main;
    let b = built("sizes", &src);
    for mode in MODES {
        let out = run_cmd(&mut b.within(mode, PROCESSORS[0], 300_000), LIMIT);
        assert_eq!((out.status, &*out.stdout), (Some(0), "3145728\n"), "{mode}: {}", out.stderr);
    }
    b.modules_print(300_000_000 / 65536, 0, "3145728\n");
}

/// Where there is no more memory, small blocks go into the holes that larger ones left, although none has room for as much as a thread
/// takes at once elsewhere. Of 55 MB in blocks of 20 KB every sixth is freed, and 7.7 MB in small ones are asked for: together more than 64 MB.
#[test]
fn small_blocks_fit_where_larger_ones_were() {
    let src = r#"
import "std/vec.vow";
proc blocks(n: i64, size: i64) -> vec.Vec(vec.Vec(i64)) {
  let empty: vec.Vec(vec.Vec(i64)) = if 0 <= n { vec.with_capacity(n) } else { vec.new() };
  loop (i: i64 = 0, t: vec.Vec(vec.Vec(i64)) = empty) -> vec.Vec(vec.Vec(i64)) {
    if i < n && 0 <= size { continue(i + 1, vec.push(t, vec.push(vec.with_capacity(i64, size), i))) } else { break(t) }
  }
}
proc sum(t: vec.Vec(vec.Vec(i64))) -> i64 {
  loop (t: vec.Vec(vec.Vec(i64)) = t, s: i64 = 0) -> i64 {
    if 0 < vec.len(t) {
      let taken(t, v) = vec.pop(t);
      let one = vec.fold(v, 0, fn(s, x) => s + x);
      vec.drop(v);
      continue(t, s + one)
    } else { vec.drain(t, proc(v) => vec.drop(v)); break(s) }
  }
}
// Frees every sixth.
proc holes(t: vec.Vec(vec.Vec(i64))) -> vec.Vec(vec.Vec(i64)) {
  loop (t: vec.Vec(vec.Vec(i64)) = t, r: vec.Vec(vec.Vec(i64)) = vec.with_capacity(2750), i: i64 = 0) -> vec.Vec(vec.Vec(i64)) {
    if 0 < vec.len(t) {
      let taken(t, v) = vec.pop(t);
      if i == 5 { vec.drop(v); continue(t, r, 0) } else { continue(t, vec.push(r, v), i + 1) }
    } else { vec.drain(t, proc(v) => vec.drop(v)); break(r) }
  }
}
proc nothing() { Unit.unit }
proc main() -> i64 {
  spawn nothing();
  let large = holes(blocks(2750, 2500));
  let small = blocks(120000, 6);
  io.print_i64(sum(large) + sum(small));
  0
}
"#;
    let b = built("holes", src);
    // Of 0 to 2749 without 2744, 2738, .., 2: 458 numbers.
    let want = format!("{}\n", 2749 * 2750 / 2 - 458 * (2744 + 2) / 2 + 119_999_i64 * 120_000 / 2);
    for mode in MODES {
        // On x86-64 a program with so much room for addresses may have 64 MB.
        let out = run_cmd(&mut b.within(mode, PROCESSORS[0], 200_000), LIMIT);
        assert_eq!((out.status, out.stdout), (Some(0), want.clone()), "{mode}: {}", out.stderr);
    }
    b.modules_print((62 << 20) / 65536, 0, &want);
}

/// A new buffer of zeros holds zeros, as `Bytes.get_new` says, also where something else was before: a large
/// buffer full of 255, freed just now. The lengths are those around which blocks become large ones.
#[test]
fn new_memory_is_cleared_in_a_program_with_threads() {
    let lengths: Vec<i64> = (952..=1032).step_by(8).collect();
    let src = r#"
proc sum(ghost n: i64, ref b: Bytes(n)) -> i64 {
  loop (i: i64 = 0, s: i64 = 0, ghost lo: Eq(Bool, 0 <= i, true)) -> i64 {
    if i < Bytes.len(n, b) { continue(i + 1, s + Bytes.get(n, b, i)) } else { break(s) }
  }
}
proc hold(n: i64, k: i64, ghost lo: Eq(Bool, 0 <= n, true)) -> i64 {
  if k <= 0 { 0 } else {
    let b = Bytes.new(n, 0);
    let s = sum(n, b);
    let rest = hold(n, k - 1);
    Bytes.drop(n, b);
    s + rest
  }
}
proc main() -> i64 {
  par let x = hold(8, 1), y = hold(8, 1);
  let big = Bytes.new(3000000, 255);
  Bytes.drop(3000000, big);
  io.print_i64(x + y + hold(LENGTH, 400));
  0
}
"#;
    // Only what comes after the first large buffer can find one: a program for each length.
    for n in lengths {
        let b = built(&format!("cleared{n}"), &src.replace("LENGTH", &n.to_string()));
        for mode in MODES {
            let out = run_cmd(&mut b.on(mode, SEVERAL), LIMIT);
            assert_eq!((out.status, &*out.stdout), (Some(0), "0\n"), "{n} bytes, {mode}: {}", out.stderr);
        }
        if [976, 984].contains(&n) {
            b.modules_print(MOST, 0, "0\n");
        }
    }
}

/// The example with a thread that owns what others share.
#[test]
fn the_example_with_workers() {
    let src = std::fs::read_to_string(root().join("examples/workers.vow")).expect("the example");
    let digits: usize = (0..20000).map(|n: i32| n.to_string().len()).sum();
    built("workers", &src).prints(10, 0, &format!("{digits}\n"));
}

/// Threads whose channels have an order (`std/order.vow`): the shapes, which need no level, and all that there is for channels with levels.
#[test]
fn channels_in_an_order() {
    let read = |name: &str| std::fs::read_to_string(root().join("crates/cli/tests/order").join(name)).expect(name);
    let squares: String = (1..=9).map(|n: i32| format!("{};", n * n)).collect();
    built("shapes", &read("shapes.vow")).prints(10, 0, &format!("4890\n5\n{squares}\n100\n5050\n100\n"));
    let (b, sum) = (built("levels", &read("levels.vow")), "499500\n2330\n");
    b.executables_print(10, 0, sum);
    // One of its threads may still have its channel when `main` returns.
    b.modules(MOST, |out, what| assert_eq!((out.status, &*out.stdout), (Some(0), sum), "{what}: {}", out.stderr));
}

/// A cell of `std/shared.vow` whose value has a stored function, which the threads call and replace, in procs that
/// call each other. A half done change would show as a log of another length than the count.
#[test]
fn a_cell_that_several_threads_use() {
    let src = r#"
import "std/shared.vow";
import "std/fun.vow";

// A cell that holds a table of stored functions with an environment, used and replaced by threads; the threads
// run procs that call each other.
type Table : Own { table(f: fun.Proc(i64, i64), calls: i64, log: Str) }

proc plus(k: i64) -> fun.Proc(i64, i64) {
  fun.new(Str, i64, i64, Str.from_i64(k), proc(ref s: Str, x: i64) => x + k + Str.len(s) - Str.len(s), proc(s: Str) => Str.drop(s))
}
proc tables.free(t: Table) -> Unit { let table(f, calls, log) = t; fun.drop(i64, i64, f); Str.drop(log) }

rec {
  proc even(c: shared.Cell(Table), k: i64, n: i64) -> i64 {
    if n == 0 { shared.drop(Table, c, tables.free); 0 } else {
      let r = shared.use(Table, i64, i64, c, k, proc(t: Table, k: i64) => {
        let table(f, calls, log) = t;
        let r = fun.call(i64, i64, f, 1000);
        fun.drop(i64, i64, f);
        shared.Did.did(Table, i64, Table.table(plus(k), calls + 1, Str.push(log, 'x')), if 1000 <= r && r <= 1003 { 1 } else { 0 })
      });
      r + odd(c, k, n - 1)
    }
  }
  proc odd(c: shared.Cell(Table), k: i64, n: i64) -> i64 {
    if n == 0 { shared.drop(Table, c, tables.free); 0 } else {
      let r = shared.read(Table, i64, i64, c, k, proc(ref t: Table, k: i64) => if Str.len(t.log) == t.calls { 1 } else { 0 });
      r + even(c, k, n - 1)
    }
  }
}
proc main() -> i64 {
  let c = shared.new(Table, Table.table(plus(0), 0, ""));
  par let x = even(shared.clone(Table, c), 1, 2000), y = odd(shared.clone(Table, c), 2, 2000), z = even(shared.clone(Table, c), 3, 2000);
  io.print_i64(x + y + z);
  io.print_i64(shared.read(Table, Unit, i64, c, Unit.unit, proc(ref t: Table, u: Unit) => t.calls));
  shared.drop(Table, c, tables.free);
  0
}
"#;
    built("cells", src).prints(5, 0, "6000\n3000\n");
}

/// Where a module has no sockets, as in a browser, a server says so and ends. Node has them: `net.rs` and `http.rs`.
#[test]
fn a_server_without_sockets() {
    let src = std::fs::read_to_string(root().join("examples/http_server.vow")).expect("the example");
    let dir = TempDir::new("no-sockets");
    let (file, module) = (dir.path("p.vow"), dir.path("p.wasm"));
    std::fs::write(&file, src).expect("write");
    let out = vow(&["build", s(&file), "--target", "wasm", "-o", s(&module)]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    let web = dir.path("web");
    std::fs::create_dir(&web).expect("a directory");
    for name in ["vow.js", "vow-threads.js", "vow-worker.js"] {
        let mut text = std::fs::read_to_string(root().join("web").join(name)).expect(name);
        if name == "vow.js" {
            let loads = "(typeof process === \"object\" && process.getBuiltinModule ? await import(\"./vow-net.js\") : {})";
            assert_eq!(text.matches(loads).count(), 1);
            text = text.replace(loads, "{}");
        }
        std::fs::write(web.join(name), text).expect("write");
    }
    let out = run_cmd(in_engine("node", &module).env("VOW_WEB", &web), LIMIT);
    assert!(!out.timed_out);
    assert_eq!((out.status, &*out.stdout, &*out.stderr), (Some(1), "", "listening: not supported here\n"));
}

/// A program that uses a channel and starts no thread.
#[test]
fn a_channel_on_one_thread() {
    let src = "
import \"std/chan.vow\";
proc main() -> i64 {
  match chan.new(i64, 2, auto) { ends(s, r) => {
    io.print_i64(if chan.put(i64, s, 5) { 1 } else { 0 });
    io.print_i64(if chan.put(i64, s, 6) { 1 } else { 0 });
    match chan.recv(i64, r) { closed => io.print_i64(0), got(x) => io.print_i64(x) };
    let t = chan.clone_sender(i64, s);
    chan.close(i64, s);
    io.print_i64(if chan.put(i64, t, 7) { 1 } else { 0 });
    chan.close(i64, t);
    match chan.recv(i64, r) { closed => io.print_i64(0), got(x) => io.print_i64(x) };
    match chan.recv(i64, r) { closed => io.print_i64(0), got(x) => io.print_i64(x) };
    match chan.recv(i64, r) { closed => io.print_i64(0), got(x) => io.print_i64(x) };
    chan.drop(i64, r);
    0
  } }
}";
    built("one-thread", src).prints(1, 0, "1\n1\n5\n1\n6\n7\n0\n");
}

/// Threads that end, one after the other and many at a time: their stacks and free lists are used again.
#[test]
fn many_short_threads() {
    let src = "
import \"std/chan.vow\";
proc one(s: chan.Sender(Str), n: i64) -> Unit {
  match chan.send(Str, s, Str.from_i64(n)) { sent => Unit.unit, refused(v) => Str.drop(v) };
  chan.close(Str, s)
}
proc start(ref s: chan.Sender(Str), n: i64) -> Unit { if n < 1 { Unit.unit } else { spawn one(chan.clone_sender(Str, s), n); start(s, n - 1) } }
proc round(k: i64, total: i64) -> i64 {
  if k < 1 { total } else {
    match chan.new(Str, 4, auto) { ends(s, r) => {
      start(s, 20);
      chan.close(Str, s);
      let n = loop (n: i64 = 0) -> i64 { match chan.recv(Str, r) { closed => break(n), got(x) => { let l = Str.len(x); Str.drop(x); continue(n + l) } } };
      match chan.stop(Str, r) { stopped => Unit.unit, left(x, r) => { Str.drop(x); chan.finish(Str, r, proc(x: Str) => Str.drop(x)) } };
      round(k - 1, total + n)
    } }
  }
}
proc main() -> i64 { io.print_i64(round(300, 0)); 0 }";
    let b = built("short-threads", src);
    b.prints(3, 0, &format!("{}\n", 300 * (9 + 22)));
}

// ----- The system from several threads -----

/// Several threads wait for connections at one address. Each connection wakes them all and one gets it; the
/// others wait on, no longer than their time limit. Then the end of listening ends them all, with a limit
/// and without.
#[test]
fn threads_that_accept_at_one_address() {
    let src = "
import \"std/net.vow\";
import \"std/chan.vow\";
import \"std/time.vow\";
proc waits(l: net.Listener, s: chan.Sender(i64), silent: i64) -> Unit {
  let code = loop (left: i64 = silent) -> i64 {
    match net.accept(l) {
      ok(h) => { io.close(h); chan.put(i64, s, 1); continue(silent) },
      error(code) => if code == io.timed_out() { if left == 1 { break(code) } else { continue(left - 1) } } else { break(code) },
    }
  };
  net.close_listener(l);
  chan.put(i64, s, code);
  chan.close(i64, s)
}
proc start(ref l: net.Listener, ref s: chan.Sender(i64), n: i64, silent: i64) -> Unit {
  if n < 1 { Unit.unit } else {
    match net.share_listener(l) { ok(l) => { spawn waits(l, chan.clone_sender(i64, s), silent); Unit.unit }, error(code) => { chan.put(i64, s, 1000 * code); Unit.unit } };
    start(l, s, n - 1, silent)
  }
}
proc connects(a: net.Address, n: i64) -> i64 {
  if n < 1 { 0 } else {
    if i64.rem(n, 10, auto) == 0 { time.sleep(1000000); Unit.unit } else { Unit.unit };
    match net.connect(a, 5000000000) { ok(h) => { io.close(h); connects(a, n - 1) }, error(code) => code }
  }
}
proc sum(ref r: chan.Receiver(i64), n: i64, t: i64) -> i64 {
  if n == 0 { t } else { match chan.recv(i64, r) { closed => t, got(x) => sum(r, n - 1, t + x) } }
}
// `limit` is the time limit, or 0; with `silent` the threads end after so many in a row.
proc try(limit: i64, silent: i64, stop: Bool) -> i64 {
  match net.listen(net.local(0)) {
    error(code) => code,
    ok(l) => match chan.new(i64, 64, auto) { ends(s, r) => {
      net.set_accept_timeout(l, limit);
      start(l, s, 4, silent);
      chan.close(i64, s);
      let code = match net.listener_address(l) { ok(a) => connects(a, 60), error(code) => code };
      let served = sum(r, 60, 0);
      if stop { net.stop_listening(l); Unit.unit } else { Unit.unit };
      let ends = sum(r, -1, 0);
      net.close_listener(l);
      chan.drop(i64, r);
      io.print_i64(code); io.print_i64(served); io.print_i64(ends);
      0
    } }
  }
}
proc main() -> i64 {
  try(5000000, 200, false) + try(0, 0, true) + try(5000000, 0, true) + try(100000000000, 0, true)
}";
    let b = built("accept-together", src);
    // Four times what ends a thread: 11 is a limit that is over, 22 an address where nobody listens. WebAssembly has no sockets.
    b.executables_print(3, 0, "0\n60\n44\n0\n60\n88\n0\n60\n88\n0\n60\n88\n");
}

/// What the runtime keeps about the files of a process is for all its threads: where the system has no `/proc`, the
/// files that stand for it are its own.
#[test]
fn threads_that_read_what_the_program_was_given() {
    let src = "
import \"std/env.vow\";
import \"std/chan.vow\";
import \"std/text.vow\";
proc length(ref name: Str) -> i64 { match env.var(name) { value(s) => { let n = Str.len(s); Str.drop(s); n }, missing => 0, error(code) => 0 - (1000000 * code) } }
proc reads(s: chan.Sender(i64), n: i64) -> Unit {
  let name = \"VOW_TEST_LONG\";
  let sum = loop (i: i64 = 0, sum: i64 = 0) -> i64 { if i < n { let k = length(name); continue(i + 1, sum + k) } else { break(sum) } };
  Str.drop(name);
  chan.put(i64, s, sum);
  chan.close(i64, s)
}
proc start(ref s: chan.Sender(i64), n: i64) -> Unit { if n < 1 { Unit.unit } else { spawn reads(chan.clone_sender(i64, s), 200); start(s, n - 1) } }
proc main() -> i64 {
  match chan.new(i64, 4, auto) { ends(s, r) => {
    start(s, 4);
    chan.close(i64, s);
    let n = loop (n: i64 = 0) -> i64 { match chan.recv(i64, r) { closed => break(n), got(x) => continue(n + x) } };
    chan.drop(i64, r);
    io.print_i64(n);
    0
  } }
}";
    let b = built("environment-together", src);
    for mode in MODES {
        for i in 0..5 {
            let out = run_cmd(b.on(mode, PROCESSORS[PROCESSORS.len() - 1]).env("VOW_TEST_LONG", "x".repeat(5000)), LIMIT);
            assert_eq!((out.status, &*out.stdout), (Some(0), "4000000\n"), "{mode}, run {i}: {}", out.stderr);
        }
    }
}

// ----- std/par.vow -----

/// Every function of the module against what it says, for empty, short and long ranges and all
/// kinds of grain sizes, with elements that must be freed.
#[test]
fn the_functions_of_par() {
    let src = "
import \"std/par.vow\";
import \"std/text.vow\";
fn plus(a: i64, b: i64) -> i64 { a + b }
fn text(i: i64, x: i64) -> Str { Str.from_i64(x + i) }
proc make(n: i64, seed: i64) -> vec.Vec(i64) {
  loop (i: i64 = 0, x: i64 = seed, v: vec.Vec(i64) = vec.new(i64)) -> vec.Vec(i64) {
    if i < n { continue(i + 1, i64.and((x * 1103515245) + 12345, 1023), vec.push(i64, v, x)) } else { break(v) }
  }
}
proc show(ref v: vec.Vec(i64)) -> i64 { par.fold_vec(i64, i64, v, 10, 0, fn(i: i64, ref x: i64) => x * (i + 1), plus) }
proc join(a: Str, b: Str) -> Str { let s = Str.concat(a, b); Str.drop(b); s }
proc digits(u: i64, lo: i64, hi: i64) -> Str {
  loop (i: i64 = lo, s: Str = \"\") -> Str { if i < hi { continue(i + 1, std.push_i64(s, i)) } else { break(s) } }
}
proc case(n: i64, grain: i64) -> Unit {
  let u = 3;
  io.print_i64(par.fold(i64, i64, u, 0 - n, n, grain, 0, fn(ref u: i64, i: i64) => (i * i) + u, plus));
  // Not commutative: the pieces are put together in order.
  let s = par.blocks(i64, Str, u, 0, n, grain, digits, join);
  let h = loop (i: i64 = 0, h: i64 = 0) -> i64 {
    if i < Str.len(s) { continue(i + 1, i64.and((h * 31) + text.byte_at(s, i), 16777215)) } else { break(h) }
  };
  io.print_i64(h);
  Str.drop(s);
  let v = make(n, 77);
  match par.map(i64, Str, v, grain, text) { sized(w, len) => {
    io.print_i64(vec.len(Str, w));
    io.print_i64(par.fold_vec(Str, i64, w, grain, 0, fn(i: i64, ref s: Str) => Str.len(s) * i, plus));
    vec.free_all(Str, w, fn(s: Str) => Str.drop(s))
  } };
  match par.sort(i64, v, grain, fn(x: i64, y: i64) => x <= y) { sized(w, len) => { io.print_i64(show(w)); vec.drop(i64, w) } }
}
proc table(n: i64, grain: i64) -> Unit {
  if 0 <= n with some {
    match par.tabulate(i64, n, grain, fn(i: i64, ghost l: Eq(Bool, 0 <= i, true), ghost h: Eq(Bool, i < n, true)) => (i * 3) + 1, some) {
      sized(w, len) => { io.print_i64(vec.len(i64, w)); io.print_i64(show(w)); vec.drop(i64, w) }
    }
  } else { Unit.unit }
}
proc main() -> i64 {
  SIZES
  let u = 5;
  par.each(i64, u, 0, 1, 10, proc(ref u: i64, i: i64) => io.print_i64(u + i));
  // An empty range that is written the wrong way round.
  io.print_i64(par.fold(i64, i64, u, 10, 0 - 10, 1, 0, fn(ref u: i64, i: i64) => 1, plus));
  0
}";
    let mut calls = String::new();
    let mut want = String::new();
    for n in [0i64, 1, 2, 3, 7, 64, 1000, 5000] {
        for grain in [-4i64, 0, 1, 2, 3, 63, 64, 1_000_000] {
            calls += &format!("case({n}, {}); table({n}, {});\n", if grain < 0 { "0 - 4".into() } else { grain.to_string() }, grain.max(0));
            let mut line = |x: i64| want += &format!("{x}\n");
            line((-n..n).map(|i| i * i + 3).sum());
            let s: String = (0..n).map(|i| i.to_string()).collect();
            line(s.bytes().fold(0i64, |h, b| (h * 31 + b as i64) & 16_777_215));
            let mut x = 77i64;
            let mut v = vec![];
            for _ in 0..n {
                v.push(x);
                x = x.wrapping_mul(1_103_515_245).wrapping_add(12345) & 1023;
            }
            line(n);
            line(v.iter().zip(0..).map(|(x, i)| (x + i).to_string().len() as i64 * i).sum());
            v.sort_unstable();
            line(v.iter().zip(1..).map(|(x, i)| x * i).sum());
            line(n);
            line((0..n).map(|i| (i * 3 + 1) * (i + 1)).sum());
        }
    }
    want += "5\n0\n";
    built("par-module", &src.replace("SIZES", &calls)).prints(3, 0, &want);
}

/// Ranges whose length is more than the largest number, and empty ones for which the difference
/// of the two ends wraps to a positive number: the pieces are what they should be, in order, and
/// there is an end.
#[test]
fn ranges_of_every_size() {
    let src = "
import \"std/par.vow\";
proc join(a: Str, b: Str) -> Str { let s = Str.concat(a, b); Str.drop(b); s }
proc piece(u: i64, lo: i64, hi: i64) -> Str { std.push_newline(std.push_i64(Str.push(std.push_i64(\"\", lo), 32, auto, auto), hi)) }
fn plus(a: i64, b: i64) -> i64 { a + b }
proc pieces(lo: i64, hi: i64, grain: i64) -> Unit {
  let u = 0;
  std.print_line(par.blocks(i64, Str, u, lo, hi, grain, piece, join))
}
proc nothing(lo: i64, hi: i64, grain: i64) -> Unit {
  let u = 0;
  par.each(i64, u, lo, hi, grain, proc(ref u: i64, i: i64) => io.print_i64(i));
  io.print_i64(par.fold(i64, i64, u, lo, hi, grain, 0, fn(ref u: i64, i: i64) => 1, plus))
}
proc main() -> i64 {
  CALLS
  0
}";
    fn pieces(lo: i64, hi: i64, grain: i64, into: &mut String) {
        let n = i128::from(hi) - i128::from(lo);
        if n <= i128::from(grain) || n < 2 {
            *into += &format!("{lo} {hi}\n");
        } else {
            let middle = (i128::from(lo) + n / 2) as i64;
            pieces(lo, middle, grain, into);
            pieces(middle, hi, grain, into);
        }
    }
    let (most, least) = (i64::MAX, i64::MIN);
    let mut calls = String::new();
    let mut want = String::new();
    for (lo, hi, grain) in [
        (least, most, 1i64 << 61),
        (least, most, most),
        (-6_000_000_000_000_000_000, 6_000_000_000_000_000_001, 1_000_000_000_000_000_000),
        (least, 0, most),
        (-1, most, most),
        (most - 5, most, 2),
        (least, least + 7, 0),
        (-3, 4, least),
    ] {
        calls += &format!("pieces({lo}, {hi}, {grain});\n");
        pieces(lo, hi, grain, &mut want);
        want += "\n";
    }
    for (lo, hi) in
        [(most, least), (6_000_000_000_000_000_000, -6_000_000_000_000_000_000), (0, least), (most, -2), (most, most), (least, least)]
    {
        for grain in [least, 0, 1, most] {
            calls += &format!("nothing({lo}, {hi}, {grain});\n");
            want += "0\n";
        }
    }
    built("ranges", &src.replace("CALLS", &calls)).prints(2, 0, &want);
}

/// Sorting values that own memory, with many that are equal.
#[test]
fn sorting_strings() {
    let src = "
import \"std/par.vow\";
import \"std/text.vow\";
fn less(ref a: Str, ref b: Str) -> Bool { text.compare(a, b) <= 0 }
proc make(n: i64) -> vec.Vec(Str) {
  loop (i: i64 = 0, x: i64 = 1, v: vec.Vec(Str) = vec.new(Str)) -> vec.Vec(Str) {
    if i < n { continue(i + 1, i64.and((x * 1103515245) + 12345, 65535), vec.push(Str, v, Str.from_i64(x))) } else { break(v) }
  }
}
proc print(v: vec.Vec(Str)) -> i64 {
  loop (v: vec.Vec(Str) = v) -> i64 {
    ghost let some = vec.len_nonneg(Str, v);
    if 0 < vec.len(Str, v) with more {
      match vec.take_last(Str, v, auto) { removed(rest, s, len) => { std.print_line(s); continue(rest) } }
    } else { vec.free(Str, v, auto); break(0) }
  }
}
proc main() -> i64 {
  match par.sort(Str, make(3000), 16, less) { sized(w, len) => print(w) }
}";
    let mut x = 1i64;
    let mut v = vec![];
    for _ in 0..3000 {
        v.push(x.to_string());
        x = x.wrapping_mul(1_103_515_245).wrapping_add(12345) & 65535;
    }
    v.sort();
    v.reverse();
    built("sort-strings", src).prints(3, 0, &(v.join("\n") + "\n"));
}

/// `std/task.vow` (its order of threads is explored in `crates/lower/tests/task.rs`): groups that borrow, the first error and the first result
/// while the others wait for something that never comes, a queue whose jobs add jobs, a deadline, and a channel with a token.
#[test]
fn groups_and_stopping() {
    let src = "
import \"std/task.vow\";
import \"std/chan.vow\";
import \"std/shared.vow\";
import \"std/vec.vow\";
import \"std/text.vow\";
type Job : Own { job(n: i64, name: Str) } derive (free)
proc drop_text(r: task.Result(Str, Str)) -> Unit { match r { ok(s) => Str.drop(s), error(s) => Str.drop(s) } }
proc sum(v: vec.Vec(i64)) -> i64 { let n = vec.fold(i64, i64, v, 0, fn(a: i64, ref x: i64) => a + x); vec.drop(i64, v); n }
// Every thread waits for a value that nobody sends, until the token ends that.
proc waits(ref r: chan.Receiver(i64), ref s: task.Stop) -> i64 {
  match task.recv(i64, r, s) { stopped => 1, closed => 100, got(x) => 1000 }
}
proc round(ref all: task.Stop, words: Str) -> Unit {
  let ends(send, come) = chan.new(i64, 1);
  // Many more tasks than threads, and each borrows the text.
  io.print_i64(sum(task.all(i64, 1000, 7, proc(i: i64) => i + Str.len(words))));
  match task.all_ok(Str, Str, 40, 8, all, proc(i: i64, ref s: task.Stop) =>
    if i == 5 { task.Result.error(Str, Str, \"five\") } else if i < 5 { task.Result.ok(Str, Str, Str.clone(words)) }
    else { let n = waits(come, s); task.Result.ok(Str, Str, Str.from_i64(n)) }, drop_text) {
    ok(v) => { vec.free_all(Str, v, Str.drop); io.print_i64(0) },
    error(e) => { io.print_str(e); io.print_str(\"\\n\"); Str.drop(e) }
  };
  let first = task.race(i64, 6, all, proc(i: i64, ref s: task.Stop) => if i == 4 { 4 } else { waits(come, s); 0 }, proc(x: i64) => Unit.unit);
  // Another one is first only when the token was stopped, and that is what 4 does.
  io.print_i64(first);
  let made = shared.new(i64, 0);
  let first = vec.push(Job, vec.new(Job), Job.job(0, \"root\"));
  let whole = task.jobs(Job, first, 4, all, proc(j: Job, ref q: task.Queue(Job)) => {
    let job(n, name) = j;
    if n < 9 { task.add(Job, q, Job.job(n + 1, Str.push(Str.clone(name), 'l'))); task.add(Job, q, Job.job(n + 1, Str.push(Str.clone(name), 'r'))) }
    shared.use(i64, i64, Unit, made, Str.len(name), proc(t: i64, n: i64) => shared.Did.did(i64, Unit, t + n, Unit.unit));
    Str.drop(name)
  }, Job.free);
  io.print_i64(if whole { 1 } else { 0 });
  io.print_i64(shared.read(i64, Unit, i64, made, Unit.unit, proc(ref n: i64, u: Unit) => n));
  shared.drop(i64, made, proc(n: i64) => Unit.unit);
  io.print_i64(task.within(i64, 3000000, all, proc(ref s: task.Stop) => sum(task.all(i64, 5, 5, proc(i: i64) => waits(come, s)))));
  chan.close(i64, send);
  io.print_i64(waits(come, all));
  chan.drop(i64, come);
  Str.drop(words)
}
proc main() -> i64 {
  let all = task.new();
  loop (n: i64 = 20) -> Unit { if n == 0 { break(Unit.unit) } else { round(all, \"some words\"); continue(n - 1) } };
  task.stop(all);
  // A stopped token takes nothing and gives nothing.
  let ends(send, come) = chan.new(i64, 1);
  chan.put(i64, send, 7);
  io.print_i64(waits(come, all));
  chan.close(i64, send);
  chan.drop(i64, come);
  task.drop(all);
  0
}";
    let names: i64 = (0..10).map(|n| (1i64 << n) * (4 + n)).sum();
    let round = format!("{}\nfive\n4\n1\n{names}\n5\n100\n", 999 * 500 + 10_000);
    built("groups", src).prints(5, 0, &(round.repeat(20) + "1\n"));
}

/// Loops that write nothing and ask in every round whether they are to stop: each hears it, though the optimiser knows no store that
/// could change the word. The other thread stops a token only after the loop's thread has said that it is about to begin, and some time
/// later, so a loop that asks once in front of its first round never ends (a finding in 0.2.1).
#[test]
fn a_loop_that_writes_nothing_hears_a_stop() {
    let src = "
import \"std/task.vow\";
import \"std/chan.vow\";
import \"std/vec.vow\";
proc stopper(come: chan.Receiver(i64), s: task.Stop) -> Unit {
  let t = task.new();
  match chan.recv(i64, come) { closed => Unit.unit, got(ns) => { let _ = task.sleep(t, ns); Unit.unit } };
  chan.drop(i64, come);
  task.drop(t);
  task.stop(s);
  task.drop(s)
}
// Only asks.
proc asks(ref s: task.Stop) -> i64 {
  loop (n: i64 = 0) -> i64 { if task.flag(s) { break(n) } else { continue(n +% 1) } }
}
// Works meanwhile, and could end by itself, after years.
proc works(ref s: task.Stop) -> i64 {
  loop (i: i64 = 0, x: i64 = 7) -> i64 {
    if task.flag(s) { break(x) } else if i == 1000000000000000000 { break(0 - 1) } else { continue(i +% 1, i64.xor(x, i)) }
  }
}
// Asks one token after the other; the first is never stopped.
proc asks_two(ref never: task.Stop, ref s: task.Stop) -> i64 {
  loop (n: i64 = 0) -> i64 {
    if task.flag(never) { break(0 - 1) } else if task.stopped(s) { break(n) } else { continue(n +% 1) }
  }
}
// Asks in the outer one of two loops, and the inner one only reads memory.
proc adds(ref s: task.Stop, ref v: vec.Vec(i64)) -> i64 {
  loop (sum: i64 = 0) -> i64 {
    if task.flag(s) { break(sum) } else { continue(sum +% vec.fold(i64, i64, v, 0, fn(a: i64, ref x: i64) => a +% x)) }
  }
}
proc round(which: i64, ref never: task.Stop, ref v: vec.Vec(i64)) -> Unit {
  let s = task.new();
  let ends(send, come) = chan.new(i64, 1);
  spawn stopper(come, task.share(s));
  chan.put(i64, send, 60000000);
  let n = if which == 0 { asks(s) } else if which == 1 { works(s) } else if which == 2 { asks_two(never, s) } else { adds(s, v) };
  io.print_i64(which);
  // What the loop gives is used.
  if n == 0 - 1 { io.print_str(\"it ended by itself\\n\") } else { Unit.unit };
  chan.close(i64, send);
  task.drop(s)
}
proc main() -> i64 {
  let never = task.new();
  let v = vec.push(i64, vec.push(i64, vec.push(i64, vec.new(i64), 3), 4), 6);
  loop (which: i64 = 0) -> Unit { if which == 4 { break(Unit.unit) } else { round(which, never, v); continue(which + 1) } };
  vec.drop(i64, v);
  task.drop(never);
  0
}";
    let program = built("asks", src);
    let want = "0\n1\n2\n3\n";
    program.executables_print(1, 0, want);
    // Nothing waits for the last thread, which may still have its tokens when `main` ends: what is left in memory says nothing here.
    program.modules(MOST, |out, what| assert_eq!((out.status, &*out.stdout), (Some(0), want), "{what}: {}", out.stderr));
    // With other instructions for vectors.
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    if std::arch::is_x86_feature_detected!("avx2") {
        let out = vow(&["build", s(&program.dir.path("p.vow")), "--target", native(), "--cpu", "avx2", "-o", s(&program.dir.path("avx2"))]);
        assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
        let out = run_cmd(&mut program.on("avx2", SEVERAL), LIMIT);
        assert!(!out.timed_out, "with AVX2 it hangs");
        assert_eq!((out.status, &*out.stdout), (Some(0), want), "{}", out.stderr);
    }
}

/// A program that has freed large blocks gives their pages to the system while it runs on, and can use the addresses again.
#[test]
fn memory_goes_back_to_the_system() {
    const SOURCE: &str = r#"
import "std/io.vow";
import "std/vec.vow";

proc numbers(k: i64) -> vec.Vec(i64) {
  loop (i: i64 = 0, v: vec.Vec(i64) = vec.with_capacity(i64, 1024)) -> vec.Vec(i64) {
    if i < 2000000 { continue(i + 1, vec.push(v, i + k)) } else { break(v) }
  }
}

proc table(k: i64) -> vec.Vec(vec.Vec(i64)) {
  loop (i: i64 = 0, all: vec.Vec(vec.Vec(i64)) = vec.with_capacity(8)) -> vec.Vec(vec.Vec(i64)) {
    if i < 8 { continue(i + 1, vec.push(all, numbers(k + i))) } else { break(all) }
  }
}

proc sum(ref v: vec.Vec(i64)) -> i64 {
  loop (i: i64 = 0, s: i64 = 0) -> i64 where 0 <= i {
    if i < vec.len(v) { continue(i + 1, s + v[i]) } else { break(s) }
  }
}

proc clear(all: vec.Vec(vec.Vec(i64))) -> i64 {
  let s = loop (i: i64 = 0, s: i64 = 0) -> i64 where 0 <= i {
    if i < vec.len(all) { continue(i + 1, s + sum(all[i])) } else { break(s) }
  };
  vec.drain(all, proc(v) => vec.drop(v));
  s
}

proc round() -> i64 { BOTH; clear(a) + clear(b) }

proc main() -> i64 {
  io.print_i64(round());
  match io.read_stdin() { ok(s) => Str.drop(s), error(code) => Unit.unit };
  io.print_i64(round());
  0
}
"#;
    // 16 vectors of 16 MiB.
    let sum = (2 * 8 * (0..2_000_000i64).sum::<i64>() + 2_000_000 * (0..8).map(|i| i + i + 10).sum::<i64>()).to_string();
    let mut programs: Vec<(&str, String, String)> =
        [("back-one", "let a = table(0); let b = table(10)"), ("back-two", "par let a = table(0), b = table(10)")]
            .map(|(name, both)| (name, SOURCE.replace("BOTH", both), sum.clone()))
            .into();
    // Six arrays in turn give way to ones twice as large, up to 32 MiB each: they take 1.3 times as much memory from the system as
    // they have in the end. That is new memory, so it does not use up what the program may give back.
    let mut arrays: String = (0..6).map(|a| format!("  let a{a}_0 = Array.new(131072, k);\n")).collect();
    for r in 1..=5 {
        for a in (0..6).rev() {
            arrays += &format!("  let a{a}_{r} = Array.new({}, k); Array.drop(a{a}_{});\n", 131072 << r, r - 1);
        }
    }
    arrays.extend((0..6).map(|a| format!("  Array.drop(a{a}_5);\n")));
    let main = &SOURCE[SOURCE.find("proc main").expect("the program begins there")..];
    let grown = |arrays: &str| {
        format!("import \"std/io.vow\";\n\nproc grown(k: i64) -> i64 {{\n{arrays}  k\n}}\n\n{}", main.replace("round()", "grown(7)"))
    };
    programs.push(("back-doubled", grown(&arrays), "7".into()));
    // Arrays that grow by a quarter each time, up to 96 MiB in all: they take five times that on the way, mostly memory that was free
    // before. That must not use up what the program may give back when it drops them. The second program makes all copies of one
    // size before it drops the old ones, so less and less is in use for a while, although it grows.
    for (name, count) in [("back-quarter", 1), ("back-together", 8)] {
        let mut sizes = vec![(96 << 17) / count];
        while sizes[0] > 1 << 17 {
            sizes.insert(0, sizes[0] / 5 * 4);
        }
        let mut arrays = String::new();
        for (r, size) in sizes.iter().enumerate() {
            arrays.extend((0..count).map(|a| format!("  let a{a}_{r} = Array.new({size}, k);\n")));
            arrays.extend((0..count).filter(|_| r > 0).map(|a| format!("  Array.drop(a{a}_{});\n", r - 1)));
        }
        arrays.extend((0..count).map(|a| format!("  Array.drop(a{a}_{});\n", sizes.len() - 1)));
        programs.push((name, grown(&arrays), "7".into()));
    }
    // One array that grows by a quarter to 96 MiB. After each step, 16 MiB are taken and dropped three times, so it is looked twice with
    // exactly as much in use, and before the third time a small array is dropped. Less than before is in use then, but the program still grows.
    let mut sizes = vec![96 << 17];
    while sizes[0] > 1 << 17 {
        sizes.insert(0, sizes[0] / 5 * 4);
    }
    let mut arrays = String::new();
    for (r, size) in sizes.iter().enumerate() {
        arrays += &format!("  let a{r} = Array.new({size}, k); let small{r} = Array.new(65536, k);\n");
        if r > 0 {
            arrays += &format!("  Array.drop(a{});\n", r - 1);
        }
        for turn in 0..3 {
            if turn == 2 {
                arrays += &format!("  Array.drop(small{r});\n");
            }
            arrays += &format!("  let t{r}_{turn} = Array.new(2097152, k); Array.drop(t{r}_{turn});\n");
        }
    }
    arrays += &format!("  Array.drop(a{});\n", sizes.len() - 1);
    programs.push(("back-scratch", grown(&arrays), "7".into()));
    // 32 MiB stay in use, and 64 MiB are filled and dropped before a pause and after it. The pause pays for the second time.
    let source = r#"
import "std/io.vow";
import "std/time.vow";

proc turn(k: i64) -> i64 { let a = Array.new(8388608, k); Array.drop(a); k }

proc main() -> i64 {
  let steady = Array.new(4194304, 7);
  turn(7);
  match time.sleep(600000000) { ok => Unit.unit, error(code) => io.print_i64(code) };
  io.print_i64(turn(7));
  match io.read_stdin() { ok(s) => Str.drop(s), error(code) => Unit.unit };
  io.print_i64(turn(7));
  Array.drop(steady);
  0
}
"#;
    programs.push(("back-pause", source.into(), "7".into()));
    for (name, source, sum) in programs {
        let built = built(name, &source);
        for mode in MODES {
            let mut child =
                Command::new(built.dir.path(mode)).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().expect("the program starts");
            let mut lines = BufReader::new(child.stdout.take().expect("a pipe")).lines();
            assert_eq!(lines.next().expect("a line").expect("text"), sum, "{name}, {mode}");
            #[cfg(windows)]
            let kib = pages(&child).1 >> 10;
            #[cfg(unix)]
            let ps = Command::new("ps").args(["-o", "rss=", "-p", &child.id().to_string()]).output().expect("ps");
            #[cfg(unix)]
            let kib: u64 = String::from_utf8_lossy(&ps.stdout).trim().parse().expect("a number");
            drop(child.stdin.take());
            assert_eq!(lines.next().expect("a line").expect("text"), sum, "{name}, {mode}");
            assert!(child.wait().expect("the end").success());
            assert!((1..64 << 10).contains(&kib), "{name}, {mode}: {kib} KiB are still there");
        }
    }
}

/// How often `child` got a page of memory from the system, and how many bytes it has.
#[cfg(windows)]
fn pages(child: &std::process::Child) -> (u64, u64) {
    use std::os::windows::io::{AsRawHandle, RawHandle};
    /// `PROCESS_MEMORY_COUNTERS`.
    #[repr(C)]
    #[derive(Default)]
    struct Counters {
        size: u32,
        faults: u32,
        most: usize,
        now: usize,
        others: [usize; 6],
    }
    extern "system" {
        fn K32GetProcessMemoryInfo(process: RawHandle, to: *mut Counters, size: u32) -> i32;
    }
    let size = std::mem::size_of::<Counters>() as u32;
    let mut c = Counters { size, ..Default::default() };
    // SAFETY: the handle is open as long as `child` is there, and `c` has the size that is said.
    let ok = unsafe { K32GetProcessMemoryInfo(child.as_raw_handle(), &mut c, size) };
    assert!(ok != 0, "{}", std::io::Error::last_os_error());
    (c.faults.into(), c.now as u64)
}

/// A loop that takes and drops the same large block gets its pages from the system again only now and then.
#[test]
fn a_loop_keeps_its_memory() {
    const SOURCE: &str = r#"
import "std/io.vow";

proc main() -> i64 {
  let s = loop (k: i64 = 1, s: i64 = 0) -> i64 {
    if k <= 20 { let a = Array.new(8388608, k); let x = Array.get(a, 7); Array.drop(a); continue(k + 1, s + x) } else { break(s) }
  };
  io.print_i64(s);
  match io.read_stdin() { ok(s) => Str.drop(s), error(code) => Unit.unit };
  0
}
"#;
    const BYTES: u64 = 8 << 23;
    let built = built("back-loop", SOURCE);
    let program = built.dir.path("fast");
    let start = std::time::Instant::now();
    // How often a page came from the system, and the size of one.
    let (faults, page) = if cfg!(any(target_os = "macos", target_os = "freebsd")) {
        let o = Command::new("/usr/bin/time").arg("-l").arg(program).stdin(Stdio::null()).output().expect("time");
        assert_eq!(String::from_utf8_lossy(&o.stdout), "210\n");
        let text = String::from_utf8_lossy(&o.stderr).into_owned();
        let line = text.lines().find(|l| l.ends_with("page reclaims")).expect("a line for them").trim();
        (line.split(' ').next().expect("a word").parse::<u64>().expect("a number"), if cfg!(target_os = "macos") { 16384 } else { 4096 })
    } else {
        let mut child = Command::new(program).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().expect("the program starts");
        let mut lines = BufReader::new(child.stdout.take().expect("a pipe")).lines();
        assert_eq!(lines.next().expect("a line").expect("text"), "210");
        #[cfg(windows)]
        let faults = pages(&child).0;
        #[cfg(unix)]
        let stat = std::fs::read_to_string(format!("/proc/{}/stat", child.id())).expect("its numbers");
        drop(child.stdin.take());
        assert!(child.wait().expect("the end").success());
        // The name, in brackets, is the second of the words, and `minflt` the tenth.
        #[cfg(unix)]
        let faults = stat.rsplit(')').next().expect("the rest").split_whitespace().nth(7).expect("a word").parse().expect("a number");
        (faults, 4096)
    };
    let ms = start.elapsed().as_millis() as u64;
    // The first time, once more, and then once for each four nanoseconds that a byte costs. How often that is depends on
    // the machine (3.0 on a busy Mac), so the limit is well above it, and below the 20 times of a loop that keeps nothing.
    let times = faults * page * 10 / BYTES;
    assert!(times <= 80 + 10 * ms / 260, "the memory came from the system {}.{} times in {ms} ms", times / 10, times % 10);
}
