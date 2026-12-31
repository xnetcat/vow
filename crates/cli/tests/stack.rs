//! `vow check --stack`: what it says of programs, and that a program gets as much stack as it says.

mod common;
use common::*;

use vow_lsp::json::{parse, Value};

/// `vow check --stack` of a program of one file, with more options.
fn check(text: &str, more: &[&str]) -> Out {
    let dir = TempDir::new("stack");
    let file = dir.path("t.vow");
    std::fs::write(&file, text).unwrap();
    let file = file.to_str().unwrap();
    vow(&[&["check", file, "--stack"], more].concat())
}

fn said(text: &str) -> String {
    let out = check(text, &[]);
    assert_eq!(out.status, Some(0), "{}\n{text}", out.stderr);
    out.stdout
}

fn json(text: &str, more: &[&str]) -> Value {
    let out = check(text, &[&["--json"], more].concat());
    parse(&out.stdout).unwrap_or_else(|e| panic!("{e:?}: {}", out.stdout))
}

/// The optimiser makes no loop of this one.
const FIB: &str = "fn fib(n: i64) -> i64 where n <= 25 decreases n { if n < 2 { n } else { fib(n - 1) + i64.xor(fib(n - 2), n) } }\n";

#[test]
fn a_program_whose_recursion_has_a_bound() {
    let out = said(&format!("{FIB}proc main() -> i64 {{ io.print_i64(fib(25)); 0 }}"));
    assert!(out.contains("stack of main (") && out.contains(": at most "), "{out}");
    assert!(out.contains("fib ") && out.contains(" x 26"), "{out}");
    assert!(!out.contains("no bound") && !out.contains("other thread"), "{out}");
}

#[test]
fn what_has_no_bound_is_named_with_the_reason() {
    let out = said(
        "type Tree: Own { leaf, node(l: Tree, x: i64, r: Tree) }
fn total(t: Tree) -> i64 { match t { leaf => 0, node(l, x, r) => total(l) + x + total(r) } }
fn free(n: i64) -> i64 decreases n { if n < 2 { n } else { free(n - 1) + i64.xor(free(n - 2), n) } }
proc down(n: i64) -> i64 { if n <= 0 { 0 } else { let r = down(n - 1); i64.xor(r * 3, n) + 1 } }
proc main() -> i64 { let d = down(3); total(Tree.node(Tree.leaf, 1, Tree.leaf)) + free(3) + d }
",
    );
    assert!(out.contains("): no bound"), "{out}");
    let lines: Vec<&str> = out.lines().filter(|l| l.starts_with("no bound: ")).collect();
    assert_eq!(lines.len(), 3, "{out}");
    assert!(lines[0].contains("`total`") && lines[0].contains("t.vow:2:1") && lines[0].contains("the data"), "{out}");
    assert!(lines[1].contains("`free`") && lines[1].contains("t.vow:3:1") && lines[1].contains("`where`"), "{out}");
    assert!(lines[2].contains("`down`") && lines[2].contains("t.vow:4:1") && lines[2].contains("proc"), "{out}");
}

/// Procs that call each other, and one that calls itself through a function that it is passed.
#[test]
fn attack_a_circle_that_is_hidden() {
    let out = said(
        "rec {
proc even(n: i64) -> Bool { if n == 0 { true } else { let r = odd(n - 1); io.print_i64(n); !r } }
proc odd(n: i64) -> Bool { if n == 0 { false } else { let r = even(n - 1); io.print_i64(n); !r } }
}
proc main() -> i64 { if even(4) { 0 } else { 1 } }
",
    );
    let passed = said(
        "proc through(n: i64, f: proc(x: i64) -> i64) -> i64 { let r = f(n); io.print_i64(r); r }
proc again(n: i64) -> i64 { if n <= 0 { 0 } else { let r = through(n - 1, proc(x: i64) => again(x)); r + 1 } }
proc main() -> i64 { again(3) }
",
    );
    assert!(passed.lines().any(|l| l.starts_with("no bound: ") && l.contains("`again")), "{passed}");
    // The optimiser may put one of the two into the other.
    assert!(out.lines().any(|l| l.starts_with("no bound: ") && (l.contains("`even`") || l.contains("`odd`"))), "{out}");
}

/// A state machine of procs that only jump takes one frame, and that is large enough for the proc that needs the most: here
/// `large`, which has 40 numbers that it still needs after a call. The first one needs next to nothing.
#[test]
fn a_jump_takes_the_frame_of_the_largest() {
    let names = |f: &dyn Fn(usize) -> String, by: &str| (0..40).map(f).collect::<Vec<_>>().join(by);
    let lets = names(&|i| format!("let a{i} = i64.xor(n *% {}, m);", 2 * i + 3), " ");
    let sum = names(&|i| format!("a{i} *% r"), " +% ");
    let machine = format!(
        "{FIB}rec {{
proc small(n: i64, m: i64) -> i64 {{ if n <= 0 {{ m }} else {{ large(n - 1, m) }} }}
proc large(n: i64, m: i64) -> i64 {{ {lets} let r = fib(i64.shr_u(m, 60) + 1); small(n - 1, {sum}) }}
}}
"
    );
    let doc = |main: &str| json(&format!("{machine}proc main() -> i64 {{ {main} }}"), &[]);
    let bytes = |d: &Value, who: &str| d.get("stack").get(who).get("bytes").as_int();
    let jumps = doc("io.print_i64(small(1_000_001, 5)); 0");
    let largest = jumps.at(&["stack", "main", "way"]).items().iter().filter_map(|s| s.get("bytes").as_int()).max();
    assert!(largest.is_some_and(|b| (200..5_000).contains(&b)), "{jumps:?}");
    assert!(!jumps.at(&["stack", "unbounded"]).is_null() && jumps.at(&["stack", "unbounded"]).items().is_empty(), "{jumps:?}");
    assert!(bytes(&jumps, "main").is_some());
    // A thread has just what it was promised, with a page below that nothing may touch. A million steps with a frame each take more.
    let text = format!(
        "{machine}proc main() -> i64 {{ par let a = small(1_000_001, 5), b = small(1_000_000, 6); io.print_i64(a); io.print_i64(b); 0 }}"
    );
    assert!(bytes(&json(&text, &[]), "threads").is_some_and(|b| b < 200_000));
    // The same steps in Rust: no number of one frame may have got lost on the way.
    fn fib(n: i64) -> i64 {
        if n < 2 {
            n
        } else {
            fib(n - 1) + (fib(n - 2) ^ n)
        }
    }
    let steps = |mut n: i64, mut m: i64| {
        while n > 0 {
            let r = fib((m as u64 >> 60) as i64 + 1);
            m = (0..40).fold(0i64, |all, i| all.wrapping_add(((n - 1).wrapping_mul(2 * i + 3) ^ m).wrapping_mul(r)));
            n -= 2;
        }
        m
    };
    let right = format!("{}\n{}\n", steps(1_000_001, 5), steps(1_000_000, 6));
    let dir = TempDir::new("stack-jumps");
    std::fs::write(dir.path("t.vow"), &text).unwrap();
    for more in [&[][..], &["--no-opt"]] {
        let exe = dir.path("t");
        let built = vow(&[&["build", dir.path("t.vow").to_str().unwrap(), "-o", exe.to_str().unwrap()], more].concat());
        assert_eq!(built.status, Some(0), "{}", built.stderr);
        let ran = run_cmd(&mut std::process::Command::new(&exe), std::time::Duration::from_secs(60));
        assert_eq!((ran.status, &ran.stdout), (Some(0), &right), "{more:?}: {}", ran.stderr);
    }
}

#[test]
fn threads_have_an_answer_of_their_own() {
    let text = format!(
        "{FIB}proc main() -> i64 {{
  par let a = fib(25), b = fib(24);
  io.print_i64(a + b);
  0
}}
"
    );
    let out = said(&text);
    assert!(out.contains("stack of every other thread (") && !out.contains("no bound"), "{out}");
    let doc = json(&text, &[]);
    for who in ["main", "threads"] {
        let bytes = doc.get("stack").get(who).get("bytes").as_int().unwrap_or(0);
        assert!((4_000..1_000_000).contains(&bytes), "{who}: {bytes}");
    }
}

#[test]
fn more_than_is_allowed_is_an_error() {
    let small = format!("{FIB}proc main() -> i64 {{ io.print_i64(fib(25)); 0 }}");
    let out = check(&small, &["--most", "8M"]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    let out = check(&small, &["--most", "4096"]);
    assert_eq!(out.status, Some(1));
    assert!(out.stderr.contains("E2701") && out.stderr.contains("4096 are allowed"), "{}", out.stderr);
    let out = check("proc main() -> i64 { let r = main(); let s = main(); i64.xor(r + 1, s) }", &["--most", "1G"]);
    assert_eq!(out.status, Some(1));
    assert!(out.stderr.contains("E2700"), "{}", out.stderr);
    for bad in [&["--most", "x"][..], &["--most", "99999999999999999999"], &["--most", "18446744073709551615K"], &["--most"]] {
        assert_eq!(check(&small, bad).status, Some(2), "{bad:?}");
    }
    let dir = TempDir::new("stack-most");
    std::fs::write(dir.path("t.vow"), &small).unwrap();
    assert_eq!(vow(&["check", dir.path("t.vow").to_str().unwrap(), "--most", "1M"]).status, Some(2));
}

#[test]
fn a_program_with_an_error_or_without_main() {
    let out = check("proc main() -> i64 { true }", &[]);
    assert!(out.status == Some(1) && !out.stdout.contains("stack"), "{}{}", out.stdout, out.stderr);
    let out = check("fn f() -> i64 { 1 }", &[]);
    assert!(out.status == Some(1) && out.stderr.contains("E3001"), "{}", out.stderr);
}

/// Its functions run on the stack of whoever calls them, so each has a number, and there is no `main`.
#[test]
fn a_library_has_a_number_for_each_function() {
    let library = format!(
        "{FIB}export fn small(n: i64) -> i64 {{ i64.xor(n, 5) }}
export fn deep(n: i64) -> i64 where n <= 25 {{ fib(n) }}
export proc words(ref s: Str) -> Str {{ $\"{{s}}{{s}}\" }}
"
    );
    let out = said(&library);
    for name in ["small", "deep", "words"] {
        assert!(out.contains(&format!("stack of {name}, called by C (")), "{out}");
    }
    // `words` gives a copy that `malloc` made.
    assert!(!out.contains("no bound") && !out.contains("stack of main"), "{out}");
    let doc = json(&library, &[]);
    let stack = doc.get("stack");
    assert!(stack.get("main").is_null(), "{out}");
    let bytes = |name: &str| {
        let one = stack.get("exports").items().iter().find(|e| e.get("name").as_str() == Some(name)).expect("the function");
        one.get("bytes").as_int().expect("a number")
    };
    assert!(bytes("deep") > bytes("small") + 20 * 16, "{out}");
    let out = check(&library, &["--most", "1K"]);
    assert!(out.status == Some(1) && out.stderr.contains("E2701") && out.stderr.contains("`small` may need"), "{}", out.stderr);
    let out = check("proc work(n: i64) -> Unit { io.print_i64(n) }\nexport proc f(n: i64) -> i64 { spawn work(n); n }", &[]);
    assert!(out.status == Some(1) && out.stderr.contains("a library for C cannot use threads"), "{}", out.stderr);
    // Neither the search in the list of the arrays that C lent nor the tests of the elements are deep.
    let out = said("type Even = i64 where i64.rem(self, 2) == 0\nexport proc f(n: i64, ref a: Array(Even, n)) -> i64 { Array.len(a) }\n");
    assert!(out.contains("stack of f, called by C (") && !out.contains("no bound"), "{out}");
    // One without a bound is named, and the others keep their numbers.
    let out = said(
        "export proc down(n: i64) -> i64 { if n <= 0 { 0 } else { let r = down(n - 1); i64.xor(r * 3, n) + 1 } }
export fn small(n: i64) -> i64 { i64.xor(n, 5) }
",
    );
    assert!(out.contains("a proc may call itself") && out.contains("stack of small, called by C ("), "{out}");
    assert_eq!(out.matches("): at most ").count(), 1, "{out}");
}

/// AppKit calls the program back, and on Linux the window speaks to the screen by functions of C: nobody knows how much stack that takes.
#[test]
fn a_window_has_no_bound() {
    use vow_cli::{check_loaded, load, new_checker, stack::Report, window_host, Target, FIRST_USER_FILE};
    let page = root().join("crates/cli/tests/ui/window.vow");
    let page = page.to_str().unwrap();
    let check = |targets: [Target; 2]| {
        let loaded = load::load_window(page, FIRST_USER_FILE, window_host(targets[0]).unwrap(), "w").expect("load");
        let checked = check_loaded(new_checker(true, false), &loaded);
        assert!(checked.ok(), "{:?}", checked.diags);
        for target in targets {
            assert_eq!(window_host(target), window_host(targets[0]));
            let report = Report::of(&checked, target, true, true).unwrap_or_else(|d| panic!("{d:?}"));
            let (need, way) = report.main.as_ref().expect("a thread for the window");
            let text = report.text(&checked);
            assert!(need.is_none() && !way.is_empty() && report.exports.is_empty() && report.threads.is_none(), "{text}");
            assert_eq!(report.check(1 << 40).iter().map(|d| d.code).collect::<Vec<_>>(), ["E2700"], "{text}");
            assert!(text.starts_with(&format!("stack of main ({}): no bound\n", target.name())), "{text}");
            assert!(text.contains("nobody knows how much stack the function of C takes"), "{text}");
        }
    };
    let mac = std::thread::scope(|s| {
        let mac = s.spawn(|| vow_kernel::with_big_stack(|| check([Target::MacosArm64, Target::MacosX86_64])));
        vow_kernel::with_big_stack(|| check([Target::LinuxX86_64, Target::LinuxArm64]));
        mac.join()
    });
    assert!(mac.is_ok());
    // There are no windows of `std/ui` on Windows and FreeBSD yet.
    if cfg!(any(windows, target_os = "freebsd")) {
        let out = vow(&["check", "--window", "--stack", page]);
        assert!(out.status == Some(2) && out.stdout.is_empty() && out.stderr.contains("--window is for macOS and Linux"), "{}", out.stderr);
        return;
    }
    // By the command: the window has an answer, and a page without a `main` is no library for C.
    let out = vow(&["check", "--window", "--stack", page]);
    assert!(
        out.status == Some(0) && out.stdout.contains("no bound") && !out.stdout.contains("called by C"),
        "{}{}",
        out.stdout,
        out.stderr
    );
    let out = vow(&["check", "--window", "--stack", "--most", "8M", page]);
    assert!(out.status == Some(1) && out.stderr.contains("error[E2700]"), "{}{}", out.stdout, out.stderr);
    let dir = TempDir::new("stack-page");
    let alone = dir.path("page.vow");
    let text = std::fs::read_to_string(page).unwrap();
    assert_eq!(text.matches("proc main() {}").count(), 1);
    std::fs::write(&alone, text.replace("proc main() {}", "")).unwrap();
    let out = vow(&["check", "--stack", alone.to_str().unwrap()]);
    assert!(out.status == Some(2) && out.stdout.is_empty() && out.stderr.contains("--window --stack"), "{}{}", out.stdout, out.stderr);
}

/// A module of WebAssembly runs on the stack of its host.
#[test]
fn a_module_is_refused() {
    let text = format!("{FIB}proc main() -> i64 {{ fib(25) }}");
    for target in ["wasm", "wasi", "component", "web"] {
        for more in [&["--target", target][..], &["--target", target, "--most", "1M"]] {
            let out = check(&text, more);
            assert!(
                out.status == Some(2) && out.stdout.is_empty() && out.stderr.contains("stack of its host"),
                "{}{}",
                out.stdout,
                out.stderr
            );
        }
    }
    // What only a host in JavaScript has is no number of this machine either.
    let out = check("extern proc now() -> i64 = \"js\" \"now\";\nproc main() -> i64 { now() }", &["--most", "1M"]);
    assert!(out.status == Some(1) && out.stderr.contains("error[E3900]"), "{}{}", out.stdout, out.stderr);
}

/// 80 MB of frames: far more than the system gives to `main`.
const DEEP: &str = "fn down(n: i64) -> i64 where 0 <= n, n <= 5000000 decreases n {
  if n <= 0 { 0 } else { i64.xor(down(n - 1), n) }
}
";

/// Every way to make a program gives it the stack that it needs: with tables for `perf`, and several tests in one.
#[test]
fn whatever_builds_a_program_gives_it_its_stack() {
    let dir = TempDir::new("stack-ways");
    let file = dir.path("t.vow");
    std::fs::write(&file, format!("{DEEP}proc main() -> i64 {{ print_line(down(5000000)); 0 }}\nproc test.a() -> Bool {{ down(5000000) != 1 }}\nproc test.b() -> Bool {{ down(4999999) != 1 }}\n")).unwrap();
    let file = file.to_str().unwrap();
    let out = vow(&["check", "--stack", file]);
    assert!(out.stdout.contains(" x 5000001"), "{}{}", out.stdout, out.stderr);
    let want = (1..=5000000).fold(0i64, |x, n| x ^ n);
    let out = vow(&["run", file]);
    assert_eq!((out.status, out.stdout), (Some(0), format!("{want}\n")), "{}", out.stderr);
    if cfg!(target_os = "linux") {
        let exe = dir.path("p");
        let out = vow(&["build", file, "--symbols", "-o", exe.to_str().unwrap()]);
        assert_eq!(out.status, Some(0), "{}", out.stderr);
        let out = run_cmd(&mut std::process::Command::new(&exe), std::time::Duration::from_secs(60));
        assert_eq!((out.status, out.stdout), (Some(0), format!("{want}\n")), "{}", out.stderr);
    }
    let out = vow(&["test", file]);
    assert!(out.status == Some(0) && out.stdout.contains("2 passed"), "{}{}", out.stdout, out.stderr);
}

/// Procs that call each other last are no recursion, whether they end or not (LANGUAGE.md 5.12, 9.1). With another call around the circle there is
/// no bound, though each has a measure and ends: `--stack` and `--ends` say so both.
#[test]
fn a_circle_of_procs_with_measures() {
    let group = |ends: &str, call: &str| {
        format!(
            "rec {{
  proc even(n: i64) -> i64 where n <= 100{ends} {{ if n <= 0 {{ 1 }} else {{ {call} }} }}
  proc odd(n: i64) -> i64 where n <= 100{ends} {{ if n <= 0 {{ 0 }} else {{ even(n - 1) }} }}
}}
proc main() -> i64 {{ io.print_i64(even(99)); 0 }}
"
        )
    };
    let unbounded =
        |d: &Value| d.at(&["stack", "unbounded"]).items().iter().map(|c| c.get("why").as_str().map(String::from)).collect::<Vec<_>>();
    let ends = |d: &Value| d.get("ends").items().iter().map(|p| p.get("ends").as_str().map(String::from)).collect::<Vec<_>>();
    let said = |s: &str| Some(s.to_string());
    // What each says of its end, the call of `odd`, what is in the way of a bound, and whether the two end.
    let cases = [
        (" ends by n", "odd(n - 1)", None, "ends"),
        ("", "odd(n - 1)", None, "unknown"),
        (" ends by n", "let r = odd(n - 1); r", None, "ends"),
        (" ends by n", "1 + odd(n - 1)", None, "ends"),
        ("", "1 + odd(n - 1)", Some("proc"), "unknown"),
        (" ends by n", "1 + even(n - 1) + odd(n - 1)", None, "ends"),
    ];
    for (measure, call, why, end) in cases {
        let text = group(measure, call);
        let doc = json(&text, &["--ends"]);
        assert_eq!(unbounded(&doc), why.map(said).into_iter().collect::<Vec<_>>(), "{text}");
        assert_eq!(doc.at(&["stack", "main", "bytes"]).as_int().is_some(), why.is_none(), "{text}");
        assert_eq!(ends(&doc)[..2], [said(end), said(end)], "{text}");
    }
    // They end, and nothing says how large `n` can be.
    let text = group(" ends by n", "1 + odd(n - 1)").replace(" where n <= 100", "");
    let doc = json(&text, &["--ends"]);
    assert_eq!((unbounded(&doc), &ends(&doc)[..2]), (vec![said("measure")], &[said("ends"), said("ends")][..]), "{text}");
}
