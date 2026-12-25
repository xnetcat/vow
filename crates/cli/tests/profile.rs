//! `vow profile` (docs/TOOLS.md) and `vow build --symbols`: that the time is found where it is spent, that every allocation is counted
//! once, also with threads and with more of them than the log holds, and that a program does the same as without being looked at.

mod common;
use common::*;

use std::process::Command;
use std::time::Duration;

use vow_cli::CACHE_DIR_VAR;

fn vow_in(dir: &TempDir, args: &[&str]) -> Out {
    let mut c = Command::new(vow_bin());
    c.args(args).current_dir(&dir.0).env(CACHE_DIR_VAR, dir.path("cache"));
    run_cmd(&mut c, Duration::from_secs(120))
}

fn write(dir: &TempDir, name: &str, text: &str) {
    std::fs::write(dir.path(name), text).expect("write");
}

const BUSY: &str = r#"proc mixing(n: i64) -> i64 {
  loop (i: i64 = 0, x: i64 = n) -> i64 {
    if i < n { continue(i + 1, i64.xor(x * 6364136223846793005 + 1, i64.shr_u(x, 7))) } else { break(x) }
  }
}

fn fib(n: i64) -> i64 where 0 <= n decreases n { if n < 2 { n } else { fib(n - 1) + fib(n - 2) } }

proc little() -> i64 { mixing(1000) + 1 }

proc much() -> i64 { mixing(ROUNDS) + 1 }

proc main() -> i64 {
  let a = little() + much();
  let b = fib(20);
  std.print("done\n");
  if a + b == 0 { 1 } else { 7 }
}
"#;

/// Some tenths of a second for a program that is optimised.
const ROUNDS: u64 = 400_000_000;

fn busy(rounds: u64) -> String {
    BUSY.replace("ROUNDS", &rounds.to_string())
}

/// `vow profile` looks at programs of this system alone.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod looked_at {
    use super::*;

    /// What the test asks of a profile: the share of a function with what it calls, and the edge from its caller.
    const SHARE: &str = "const at = n => j.functions.findIndex(f => f.name === n);
const share = n => j.functions[at(n)] ? j.functions[at(n)].total / j.times : 0;
const calls = (a, b) => j.stacks.some(s => s.frames.some((f, i) => f === at(a) && s.frames[i + 1] === at(b)));";

    fn ask(json: &str, expr: &str) -> String {
        node_json(json, &format!("(() => {{ {SHARE} return {expr}; }})()"))
    }

    #[test]
    fn the_time_is_found_where_it_is_spent() {
        let dir = TempDir::new("profile-time");
        for more in [&[][..], &["--no-opt", "--seconds", "1.5"]] {
            // The second one is ended by `--seconds`, on every machine.
            write(&dir, "b.vow", &busy(if more.is_empty() { ROUNDS } else { 1000 * ROUNDS }));
            let out = vow_in(&dir, &[&["profile", "b.vow", "--json"], more].concat());
            assert_eq!(out.status, Some(0), "{}", out.stderr);
            let seen = ask(
            &out.stdout,
            "[j.ok, j.kind, j.times >= 20, share('main') > 0.95, share('much') > 0.8, share('mixing') > 0.8, share('little') < 0.1, \
             calls('main', 'much'), calls('much', 'mixing'), j.functions[at('much')].file, j.functions[at('much')].line, j.functions[at('mixing')].line].join()",
        );
            assert_eq!(seen, "true,time,true,true,true,true,true,true,true,b.vow,11,1", "{more:?}: {}", out.stdout);
            if more.is_empty() {
                // Its output does not get into the document, and its status is told.
                assert_eq!(out.stderr, "done\n");
                assert_eq!(ask(&out.stdout, "[j.status, j.end].join()"), "7,its exit status is 7");
            } else {
                assert_eq!(ask(&out.stdout, "String(j.status) + (j.seconds < 10)"), "nulltrue", "{}", out.stdout);
            }
            let page = std::fs::read_to_string(dir.path("b.profile.html")).expect("the page");
            assert!(page.starts_with("<!doctype html>") && page.contains("Where b.vow spends its time") && !page.contains("{{"));
            assert!(!page.contains("://") && !page.contains("src=") && !page.contains("href="), "the page asks for nothing");
        }
    }

    #[test]
    fn the_table_goes_beside_the_output() {
        let dir = TempDir::new("profile-table");
        write(&dir, "b.vow", &busy(ROUNDS));
        let out = vow_in(&dir, &["profile", "b.vow", "-o", "here.html"]);
        assert_eq!((out.status, out.stdout.as_str()), (Some(0), "done\n"), "{}", out.stderr);
        assert!(out.stderr.contains("its exit status is 7\n  itself with all  function\n"), "{}", out.stderr);
        assert!(out.stderr.lines().any(|l| l.contains(" %  mixing") && l.ends_with("b.vow:1")), "{}", out.stderr);
        assert!(out.stderr.ends_with("wrote here.html\n") && dir.path("here.html").exists());
    }

    /// A program that calls C has the tables of the loader before its code. What C does has a name of its own, and who called it is known.
    #[test]
    fn a_program_that_calls_c() {
        let dir = TempDir::new("profile-c");
        write(&dir, "vow.pkg", "package t\nversion 0.1.0\nffi\n");
        write(
            &dir,
            "b.vow",
            r#"extern "C" proc t.find(ref s: Str, what: c.int, n: c.size) -> c.address where n <= Str.len(s) = "c" "memchr";

proc twice(s: Str) -> Str { let one = Str.clone(s); let two = Str.concat(s, one); Str.drop(one); two }

proc search(ref s: Str, times: i64) -> i64 {
  for _ in 0..times with n: i64 = 0 { i64.or(n, t.find(s, 98, Str.len(s))) }
}

proc main() -> i64 {
  let s = for _ in 0..20 with s: Str = Str.clone("a") { twice(s) };
  let n = search(s, 20000);
  Str.drop(s);
  n
}
"#,
        );
        for more in [&[][..], &["--no-opt"]] {
            let out = vow_in(&dir, &[&["profile", "b.vow", "--json"], more].concat());
            assert_eq!(out.status, Some(0), "{}", out.stderr);
            let seen = ask(
                &out.stdout,
                "[j.status, j.times >= 20, share('main') > 0.9, share('search') > 0.8, share('(C)') > 0.8, calls('main', 'search'), \
                 calls('search', '(C)') || calls('search.loop1', '(C)'), \
                 j.stacks.every(s => s.frames.every((f, i) => f !== s.frames[i + 1]))].join()",
            );
            assert_eq!(seen, "0,true,true,true,true,true,true,true", "{more:?}: {}", out.stdout);
        }
        let out = vow_in(&dir, &["profile", "b.vow", "--heap", "--json"]);
        assert_eq!(out.status, Some(0), "{}", out.stderr);
        assert_eq!(
            ask(&out.stdout, "[j.status, j.times >= 20, share('twice') > 0.8, calls('main.loop1', 'twice')].join()"),
            "0,true,true,true",
            "{}",
            out.stdout
        );
    }

    const HEAP: &str = r#"import "std/par.vow";
import "std/vec.vow";

fn word(i: i64) -> Str { Str.from_i64(1000 + i) }

proc one_by_one(n: i64) -> i64 {
  loop (i: i64 = 0, s: i64 = 0) -> i64 {
    if i < n {
      let w = word(i);
      let l = Str.len(w);
      Str.drop(w);
      continue(i + 1, s + l)
    } else { break(s) }
  }
}

proc deep(n: i64) -> i64 {
  if n <= 0 { one_by_one(3) } else { let r = deep(n - 1); r + 1 }
}

proc together() -> i64 {
  match par.tabulate(5000, 50, fn(i, ghost l, ghost h) => word(i)) {
    sized(words, len) => {
      let n = vec.len(words);
      vec.drain(words, proc(w) => Str.drop(w));
      n
    }
  }
}

proc main() -> i64 {
  let a = one_by_one(200000);
  let b = deep(1000);
  let c = together();
  if a + b + c == 0 { 1 } else { 0 }
}
"#;

    #[test]
    fn every_allocation_is_counted_once() {
        let dir = TempDir::new("profile-heap");
        write(&dir, "h.vow", HEAP);
        let out = vow_in(&dir, &["profile", "h.vow", "--heap", "--json"]);
        assert_eq!(out.status, Some(0), "{}", out.stderr);
        // Each word is one block of 48 bytes or less. 200000 records do not fit in the log at once, and the words of `together` are made by threads.
        let sum = "const times = n => j.stacks.filter(s => s.frames.includes(at(n)) && s.frames.includes(at('word'))).reduce((a, s) => a + s.times, 0);";
        let seen = node_json(
        &out.stdout,
        &format!(
            "(() => {{ {SHARE} {sum} const w = j.functions[at('word')];
              return [j.kind, w.total, w.total_bytes % w.total, w.total_bytes / w.total <= 48, times('one_by_one'), times('deep'), at('(deeper)') >= 0,
                      calls('one_by_one', 'one_by_one.loop1') || calls('one_by_one', 'word'), j.functions.some(f => f.name.startsWith('rt.alloc')), j.status].join() }})()"
        ),
    );
        // Of the stack of `deep`, only the 400 innermost calls are there.
        assert_eq!(seen, "heap,205003,0,true,200003,3,true,true,false,0", "{}", out.stderr);
    }

    /// A program that needs more stack than the system gives it gets one of its own (`vow check --stack`), here too. The functions on that
    /// one are found, and what writes down an allocation at its deepest point fits.
    #[test]
    fn a_program_has_the_stack_that_it_needs() {
        let dir = TempDir::new("profile-stack");
        let text = "proc word(n: i64) -> i64 { let w = Str.from_i64(1000 + n); let l = Str.len(w); Str.drop(w); l }
fn down(n: i64) -> i64 where 0 <= n, n <= 2000000 decreases n { if n <= 0 { 7 } else { i64.xor(down(n - 1), n) } }
proc main() -> i64 {
  let x = for i in 0..200 with x: i64 = 0 { i64.xor(x, down(2000000 - i)) };
  i64.and(x, 0) + word(1)
}
";
        write(&dir, "d.vow", text);
        for more in [&[][..], &["--no-opt"]] {
            let out = vow_in(&dir, &[&["profile", "d.vow", "--json"], more].concat());
            let seen =
                ask(&out.stdout, "[j.status, j.times >= 20, share('down') > 0.9, calls('down', 'down'), at('(deeper)') >= 0].join()");
            assert_eq!(seen, "4,true,true,true,true", "{more:?}: {}", out.stderr);
        }
        let deepest = "proc deep(n: i64) -> i64 where 0 <= n, n <= 1000000 { word(n) }
fn under(n: i64) -> i64 where 0 <= n, n <= 1000000 decreases n { if n <= 0 { Str.len(Str.from_i64(1)) } else { i64.xor(under(n - 1), n) } }
proc main() -> i64 { i64.and(under(1000000), 0) + deep(5) }
";
        write(&dir, "h.vow", &format!("{}\n{deepest}", text.lines().next().unwrap()));
        let out = vow_in(&dir, &["profile", "h.vow", "--heap", "--json"]);
        assert_eq!(node_json(&out.stdout, "j.status"), "4", "{}", out.stderr);
    }

    /// The log is full again and again, and mostly the thread that notices it is not the first one, which does something else then.
    #[test]
    fn any_thread_can_fill_the_log() {
        let dir = TempDir::new("profile-threads");
        write(&dir, "t.vow", &HEAP.replace("par.tabulate(5000,", "par.tabulate(400000,").replace("one_by_one(200000)", "one_by_one(3)"));
        let out = vow_in(&dir, &["profile", "t.vow", "--heap", "--json"]);
        assert_eq!(out.status, Some(0), "{}", out.stderr);
        let seen = node_json(&out.stdout, "[j.functions.find(f => f.name === 'word').total, j.status].join()");
        assert_eq!(seen, "400006,0", "{}", out.stderr);
    }

    #[test]
    fn a_program_that_does_not_end_well_has_a_profile() {
        let dir = TempDir::new("profile-ends");
        write(&dir, "c.vow", "axiom broken(n: i64) -> n == n + 1;\n\nproc main() -> i64 { std.abort() }\n");
        let ran = vow_in(&dir, &["profile", "c.vow", "--json"]);
        let checks = vow_in(&dir, &["check", "c.vow"]);
        if checks.status == Some(0) {
            assert_eq!(ran.status, Some(0), "{}", ran.stderr);
        } else {
            assert_eq!((ran.status, node_json(&ran.stdout, "j.ok + ':' + (j.diagnostics.length > 0)")), (Some(1), "false:true".into()));
        }
        // Without end, and asleep: there is nothing to see, and it is stopped in time.
        write(&dir, "s.vow", "import \"std/time.vow\";\nproc main() -> i64 { time.sleep(100000000000); 0 }\n");
        let out = vow_in(&dir, &["profile", "s.vow", "--seconds", "0.5"]);
        assert_eq!(out.status, Some(0), "{}", out.stderr);
        assert!(out.stderr.contains("it was stopped when the time was up\n"), "{}", out.stderr);
    }

    #[test]
    fn nothing_is_overwritten_that_is_not_a_profile() {
        let dir = TempDir::new("profile-files");
        write(&dir, "p.vow", "proc main() -> i64 { 0 }\n");
        write(&dir, "p.profile.html", "mine\n");
        let refused = |args: &[&str], why: &str| {
            let out = vow_in(&dir, args);
            assert!(out.status == Some(2) && out.stderr.contains(why), "{args:?}: {}", out.stderr);
        };
        refused(&["profile", "p.vow"], "p.profile.html is there already and is not from `vow profile`");
        refused(&["profile", "p.vow", "-o", "p.vow"], "is a file of the program");
        refused(&["profile"], "missing FILE");
        refused(&["profile", "p.vow", "--seconds", "0"], "`0` is no number of seconds");
        refused(&["profile", "p.vow", "x"], "what follows `--` is for the program");
        refused(&["profile", "none.vow"], "cannot read none.vow");
        refused(&["build", "p.vow", "--symbols", "--target", "wasm"], "--symbols is an option of the targets linux-x86_64 and linux-arm64");
        assert_eq!(std::fs::read_to_string(dir.path("p.profile.html")).expect("read"), "mine\n");
        write(&dir, "p.profile.html", "<!doctype html><!-- vow profile -->\nold");
        assert_eq!(vow_in(&dir, &["profile", "p.vow"]).status, Some(0));
        assert_ne!(std::fs::read_to_string(dir.path("p.profile.html")).expect("read").lines().last(), Some("old"));
    }
}

/// Elsewhere it says so, before it reads or writes anything.
#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
#[test]
fn another_system_is_refused() {
    let dir = TempDir::new("profile-elsewhere");
    write(&dir, "b.vow", &busy(ROUNDS));
    let out = vow_in(&dir, &["profile", "b.vow"]);
    assert!(out.status == Some(2) && out.stderr.contains("runs on Linux on x86-64 only"), "{}", out.stderr);
    assert_eq!(std::fs::read_dir(&dir.0).expect("it reads").count(), 1);
    assert_eq!(vow_in(&dir, &["profile"]).status, Some(2));
}

/// The names of the functions in the symbol table of an ELF file, and the code of each.
fn functions(elf: &[u8]) -> Vec<(String, &[u8])> {
    let word = |at: usize| u64::from_le_bytes(elf[at..at + 8].try_into().expect("eight bytes"));
    let half = |at: usize| u32::from_le_bytes(elf[at..at + 4].try_into().expect("four bytes"));
    let headers = word(40) as usize;
    let section = |n: usize| (half(headers + 64 * n + 4), word(headers + 64 * n + 24) as usize, word(headers + 64 * n + 32) as usize);
    let count = u16::from_le_bytes([elf[60], elf[61]]) as usize;
    // The first section says where in the file the code is that has an address.
    let (address, offset) = (word(headers + 64 + 16), word(headers + 64 + 24));
    let (_, table, size) = (0..count).map(section).find(|s| s.0 == 2).expect("a symbol table");
    let (_, names, _) = (0..count).map(section).find(|s| s.0 == 3).expect("names");
    (table + 24..table + size)
        .step_by(24)
        .map(|at| {
            let name = &elf[names + half(at) as usize..];
            let name = name.split(|b| *b == 0).next().expect("a name");
            let start = (word(at + 8) - address + offset) as usize;
            (String::from_utf8_lossy(name).into_owned(), &elf[start..start + word(at + 16) as usize])
        })
        .collect()
}

#[test]
fn symbols_are_added_behind_the_same_program() {
    let dir = TempDir::new("symbols");
    write(&dir, "b.vow", &busy(ROUNDS));
    for (target, plain) in [("linux-x86_64", false), ("linux-x86_64", true), ("linux-arm64", false), ("linux-arm64", true)] {
        let mut args = vec!["build", "b.vow", "--target", target, "-o", "without"];
        args.extend(plain.then_some("--no-opt"));
        assert_eq!(vow_in(&dir, &args).status, Some(0));
        args[5] = "with";
        args.push("--symbols");
        assert_eq!(vow_in(&dir, &args).status, Some(0));
        let read = |name: &str| std::fs::read(dir.path(name)).expect("read");
        let (without, mut with) = (read("without"), read("with"));
        let all = functions(&with);
        let names: Vec<&str> = all.iter().map(|f| f.0.as_str()).collect();
        assert!(names.contains(&"main") && names.contains(&"fib"), "{target}: {names:?}");
        // Each begins as a function does.
        for (name, code) in &all {
            match (target, plain) {
                ("linux-x86_64", true) => assert!(code.starts_with(&[0x55, 0x48, 0x89, 0xE5]) && code.ends_with(&[0xC3]), "{name}"),
                ("linux-x86_64", false) => assert!(!code.is_empty(), "{name}"),
                _ => assert!(code.len() >= 4 && code.len() % 4 == 0, "{name}"),
            }
        }
        // `fib` is the one that calls itself.
        if target == "linux-x86_64" {
            let calls_itself = |code: &[u8]| {
                code.windows(5)
                    .enumerate()
                    .any(|(i, w)| w[0] == 0xE8 && i32::from_le_bytes([w[1], w[2], w[3], w[4]]) as i64 + i as i64 + 5 == 0)
            };
            let own: Vec<&str> = all.iter().filter(|(_, code)| calls_itself(code)).map(|f| f.0.as_str()).collect();
            assert!(own.contains(&"fib") && !own.contains(&"main"), "{own:?}");
        }
        // But for where the sections are.
        with[40..48].copy_from_slice(&without[40..48]);
        with[60..64].copy_from_slice(&without[60..64]);
        assert!(with.starts_with(&without), "{target} {plain}: the program itself is another one");
    }
    let out = vow_in(&dir, &["build", "b.vow", "--symbols", "-o", "b"]);
    if cfg!(target_os = "macos") {
        assert!(out.status == Some(2) && out.stderr.contains("--symbols is an option of the targets"), "{}", out.stderr);
        return;
    }
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    let ran = run_cmd(&mut Command::new(dir.path("b")), Duration::from_secs(60));
    assert_eq!((ran.status, ran.stdout.as_str()), (Some(7), "done\n"));
}

/// A program that calls C has a loader and its tables in the file, too.
#[test]
fn symbols_of_a_program_that_calls_c() {
    let dir = TempDir::new("symbols-c");
    write(&dir, "vow.pkg", "package t\nversion 0.1.0\nffi\n");
    write(
        &dir,
        "b.vow",
        &format!(
            "extern \"C\" proc t.abs(n: c.int) -> c.int = \"c\" \"abs\";\n{}",
            busy(ROUNDS).replace("proc main() -> i64 {", "proc main() -> i64 {\n  print(t.abs(-5));")
        ),
    );
    for target in ["linux-x86_64", "linux-arm64"] {
        for plain in [&[][..], &["--no-opt"]] {
            let build = |out: &str, more: &[&str]| {
                let out = vow_in(&dir, &[&["build", "b.vow", "--target", target, "-o", out], plain, more].concat());
                assert_eq!(out.status, Some(0), "{}{}", out.stdout, out.stderr);
            };
            build("without", &[]);
            build("with", &["--symbols"]);
            let read = |name: &str| std::fs::read(dir.path(name)).expect("read");
            let (without, mut with) = (read("without"), read("with"));
            let all = functions(&with);
            let main = all.iter().find(|f| f.0 == "main").expect("`main`");
            match (target, plain) {
                ("linux-x86_64", [_]) => assert!(main.1.starts_with(&[0x55, 0x48, 0x89, 0xE5]) && main.1.ends_with(&[0xC3])),
                _ => assert!(main.1.len() > 8),
            }
            if vow_cli::Target::host().is_some_and(|h| h.name() == target) {
                let ran = run_cmd(&mut Command::new(dir.path("with")), Duration::from_secs(60));
                assert_eq!((ran.status, ran.stdout.as_str()), (Some(7), "5done\n"), "{}", ran.stderr);
            }
            with[40..48].copy_from_slice(&without[40..48]);
            with[60..64].copy_from_slice(&without[60..64]);
            assert!(with.starts_with(&without), "{target} {plain:?}: the program itself is another one");
        }
    }
    let out = vow_in(&dir, &["build", "b.vow", "--symbols", "--emit", "obj", "--target", "linux-x86_64"]);
    assert!(out.status == Some(2) && out.stderr.contains("--emit makes a library"), "{}", out.stderr);
}
