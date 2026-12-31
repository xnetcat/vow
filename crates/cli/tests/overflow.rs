//! `+`, `-` and `*` where a result may not be an `i64` (docs/LANGUAGE.md 5.13): what a package says about it, what a
//! program does that goes too far, on each target, and that nobody gets around it.

mod common;
use common::*;

use std::path::Path;
use std::process::Command;
use std::time::Duration;

const MAX: &str = "9223372036854775807";
const MIN: &str = "-9223372036854775808";

/// Writes the files and gives the directory.
fn files(name: &str, files: &[(&str, &str)]) -> TempDir {
    let dir = TempDir::new(name);
    for (path, text) in files {
        let path = dir.path(path);
        std::fs::create_dir_all(path.parent().expect("a directory")).expect("mkdir");
        std::fs::write(path, text).expect("write");
    }
    dir
}

/// A package whose manifest says `line`, with `main` in it.
fn package(name: &str, line: &str, main: &str) -> TempDir {
    files(name, &[("vow.pkg", &format!("package app\nversion 1.0.0\n{line}\n")), ("main.vow", main)])
}

fn check(dir: &TempDir) -> Out {
    vow(&["check", s(&dir.path("main.vow")), "--no-cache"])
}

/// The diagnostics: `LINE:COL: error[CODE]: TEXT`.
fn errors(out: &Out) -> Vec<String> {
    out.stderr.lines().filter_map(|l| Some(l.split_once("main.vow:")?.1.to_string())).collect()
}

/// What the program does natively, optimised and not, and as WebAssembly: its output, what it says at the end and its status.
fn everywhere(dir: &TempDir) -> Out {
    let main = dir.path("main.vow");
    let run = |args: &[&str]| vow(&[&["run", s(&main), "--no-cache"], args].concat());
    let out = run(&[]);
    let plain = run(&["--no-opt"]);
    assert_eq!((&plain.stdout, &plain.stderr, plain.status), (&out.stdout, &out.stderr, out.status), "without the optimiser");
    let module = dir.path("m.wasm");
    let built = vow(&["build", s(&main), "--target", "wasm", "-o", s(&module), "--no-cache"]);
    assert_eq!(built.status, Some(0), "{}", built.stderr);
    let runner = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/run_wasm.mjs");
    let wasm = run_cmd(Command::new("node").arg(runner).arg(&module), Duration::from_secs(60));
    if out.status == Some(0) {
        assert_eq!((wasm.stdout, wasm.status), (format!("{}main: 0\n", out.stdout), Some(0)), "as WebAssembly: {}", wasm.stderr);
    } else {
        assert_eq!(wasm.stdout, out.stdout, "as WebAssembly: {}", wasm.stderr);
        // By lines: on Windows Node ends them with `\r\n`.
        let said = format!("vow abort 134: {}", out.stderr.trim());
        assert!(wasm.stderr.lines().any(|l| l.ends_with(&said)), "as WebAssembly: {}", wasm.stderr);
    }
    out
}

/// `app.main()` of `web/vow.js` ends as the native program does, and says why, also where the sum is in another thread.
#[test]
fn a_module_in_every_engine() {
    let sum = "fn far(n: i64) -> i64 { n + 4611686018427387904 }\n";
    let alone = "proc main() { print_line(far(1)); print_line(far(4611686018427387904)); }\n";
    let threads = "proc main() {\n  par let a = far(4611686018427387904), b = far(1);\n  print_line(a);\n  print_line(b);\n}\n";
    for (name, main, more) in [("engine", alone, &[][..]), ("engine-threads", threads, &["--threads"])] {
        let main = format!("{sum}{main}");
        let dir = files(name, &[("main.vow", &main)]);
        let native = vow(&["run", s(&dir.path("main.vow")), "--no-cache"]);
        assert_eq!(native.status, Some(134), "{name}: {}", native.stderr);
        assert!(native.stderr.ends_with("the sum does not fit into an `i64`\n"), "{name}: {}", native.stderr);
        let module = dir.path("m.wasm");
        let main = dir.path("main.vow");
        let built = vow(&[&["build", s(&main), "--target", "wasm", "-o", s(&module), "--no-cache"], more].concat());
        assert_eq!(built.status, Some(0), "{}", built.stderr);
        for engine in engines() {
            let out = run_cmd(&mut in_engine(engine, &module), Duration::from_secs(60));
            assert_eq!(
                (out.stdout, out.stderr, out.status),
                (native.stdout.clone(), native.stderr.clone(), native.status),
                "{name}: {engine}"
            );
        }
    }
}

/// The three operations, and the negation, at the first number for which they do not fit. The arguments are not known to the
/// compiler: they are lengths of texts that grow.
#[test]
fn a_program_ends_where_a_result_does_not_fit() {
    let cases = [
        ("n + (MAX - 4)", 4, format!("{MAX}\n"), "3:34: the sum does not fit into an `i64`"),
        ("(MIN + 4) - n", 4, format!("{MIN}\n"), "3:34: the difference does not fit into an `i64`"),
        ("n * 2305843009213693952", 3, "6917529027641081856\n".into(), "3:34: the product does not fit into an `i64`"),
        ("n * -2305843009213693952", 4, format!("{MIN}\n"), "3:34: the product does not fit into an `i64`"),
        ("-((MIN + 4) -% n)", 3, format!("{MAX}\n"), "3:34: the difference does not fit into an `i64`"),
    ];
    for (i, (sum, last, printed, message)) in cases.into_iter().enumerate() {
        let sum = sum.replace("(MAX - 4)", "9223372036854775803").replace("(MIN + 4)", "(-9223372036854775804)");
        let text = |n: i64| {
            format!(
                "proc size(s: Str) -> i64 {{ let n = Str.len(s); Str.drop(s); n }}\n\n\
                 proc f(n: i64) -> Unit {{ let r = {sum}; print_line(r) }}\n\
                 proc main() {{ print_line(1); f(size(\"{}\")); print_line(2); }}\n",
                "x".repeat(n as usize)
            )
        };
        let dir = files(&format!("overflow-end-{i}"), &[("main.vow", &text(last))]);
        let out = everywhere(&dir);
        assert_eq!((out.stdout, out.stderr, out.status), (format!("1\n{printed}2\n"), String::new(), Some(0)), "{sum}");
        std::fs::write(dir.path("main.vow"), text(last + 1)).expect("write");
        let out = everywhere(&dir);
        assert_eq!((out.stdout.as_str(), out.status), ("1\n", Some(134)), "{sum}: {}", out.stderr);
        assert!(out.stderr.trim().ends_with(&format!("main.vow:{message}")), "{sum}: {}", out.stderr);
    }
}

const GROWS: &str = "proc f(a: i64, b: i64) -> i64 { a + b }\nproc main() { print_line(f(9223372036854775807, 1)); }\n";

#[test]
fn a_package_says_what_happens() {
    let out = everywhere(&package("overflow-wrap", "overflow wrap", GROWS));
    assert_eq!((out.stdout, out.status), (format!("{MIN}\n"), Some(0)));
    for line in ["overflow trap", ""] {
        let out = everywhere(&package("overflow-trap", line, GROWS));
        assert_eq!((out.stdout.as_str(), out.status), ("", Some(134)), "`{line}`");
        assert!(out.stderr.contains("main.vow:1:33: the sum does not fit"), "{}", out.stderr);
    }
    let out = check(&package("overflow-prove", "overflow prove", GROWS));
    assert_eq!((errors(&out), out.status), (vec!["1:33: error[E1150]: this sum may not fit into an `i64`".into()], Some(1)));
    for word in ["bound the numbers", "option.try_add(a, b)", "std.sat_add(a, b)", "a +% b", "i64.add_or_stop(a, b)"] {
        assert!(out.stderr.contains(word), "{word} in {}", out.stderr);
    }
}

/// What `prove` takes as it is, and what each of the other ways looks like.
#[test]
fn a_package_that_proves() {
    let good = r#"import "std/option.vow";
type Percent = i64 where self in 0..=100
type Money = i64 where self in -1000000000000..=1000000000000
fn middle(lo: i64, hi: i64) -> i64 where 0 <= lo, lo <= hi { lo + i64.div(hi - lo, 2) }
fn part(m: Money, p: Percent) -> i64 { i64.div(m * p, 100) }
fn next(i: i64, n: i64) -> i64 where i < n { i + 1 }
fn clamped(a: i64, b: i64) -> i64 { if a in 0..1000 && b in 0..1000 { a * b + a - b } else { 0 } }
fn tested(a: i64, b: i64) -> i64 { if i64.mul_fits(a, b) { a * b } else { -1 } }
fn mixed(h: i64, x: i64) -> i64 { (h +% x) *% 6364136223846793005 }
proc sum(ref s: Str) -> i64 {
  let n = Str.len(s);
  loop (i: i64 = 0, odd: i64 = 0) -> i64 { if i < n { continue(i + 1, 1 - i64.and(odd, 1)) } else { break(odd) } }
}
proc main() {
  print_line(middle(9223372036854775801, 9223372036854775807));
  print_line(part(-1000000000000, 99));
  print_line(next(9223372036854775806, 9223372036854775807));
  print_line(clamped(999, 1));
  print_line(tested(4294967296, 4294967296));
  print_line(mixed(1, 8));
  print_line(sum("abc"));
  print_line(std.sat_mul(-4294967296, 4294967296));
  match option.try_sub(-2, 9223372036854775807) { some(x) => print_line(x), none => print_line("none") }
  print_line(i64.add_or_stop(3, 4));
}
"#;
    let out = everywhere(&package("overflow-good", "overflow prove", good));
    let lines = ["9223372036854775804", "-990000000000", MAX, "1997", "-1", "1936993793492482197", "1", MIN, "none", "7"];
    assert_eq!((out.stdout.lines().collect::<Vec<_>>(), out.status), (lines.to_vec(), Some(0)), "{}", out.stderr);
}

/// Each of these goes wrong for some numbers, though it looks like one of those above.
#[test]
fn what_is_not_proved() {
    let bad = [
        "fn f(lo: i64, hi: i64) -> i64 where lo <= hi { hi - lo }",
        "fn f(a: i64) -> i64 where a < 100 { a * a }",
        "fn f(a: i64) -> i64 where 0 <= a { a + 1 }",
        "fn f(i: i64, n: i64) -> i64 where i <= n { i + 1 }",
        "fn f(a: i64) -> i64 { -a }",
        "fn f(a: i64) -> i64 { if 0 < a + 1 with h { 1 } else { 0 } }",
        "fn f(a: i64, b: i64) -> i64 { if i64.add_fits(a, b) { a - b } else { 0 } }",
        "fn f(a: i64, b: i64) -> i64 { if i64.add_fits(a, b) { 0 } else { a + b } }",
        "fn f(a: i64, b: i64) -> i64 { if i64.mul_fits(a, b) { a * (b + 1) } else { 0 } }",
        // The condition is true because the sum wraps around in it.
        "fn f(a: i64) -> i64 where a + 1 < 0 { a + 1 }",
        "type Some = i64 where self in 0..=4294967296\nfn f(a: Some) -> i64 { a * a }",
        "fn f(a: i64, ghost h: Eq(Bool, false, true)) -> i64 { i64.add_exact(a, 1, h) }\nfn g(a: i64) -> i64 { a + 1 }",
        "proc f(n: i64) -> i64 { loop (i: i64 = 0, s: i64 = 0) -> i64 { if i < n { continue(i + 1, s + i) } else { break(s) } } }",
    ];
    for (i, f) in bad.iter().enumerate() {
        let dir = package(&format!("overflow-bad-{i}"), "overflow prove", &format!("{f}\nproc main() {{ print_line(1); }}\n"));
        let out = check(&dir);
        assert_eq!(out.status, Some(1), "{f}");
        let errors = errors(&out);
        assert!(errors.iter().all(|e| e.contains("error[E1150]") || e.contains("error[E2")), "{f}: {errors:?}");
        assert!(errors.iter().any(|e| e.contains("E1150") || f.contains("add_exact")), "{f}: {errors:?}");
    }
}

/// A result that never fits is a mistake whatever the package says; only `wrap` says that it is meant.
#[test]
fn a_result_that_never_fits() {
    let main = format!("proc main() {{ print_line({MAX} + 1); }}\n");
    for line in ["", "overflow trap", "overflow prove"] {
        let out = check(&package("overflow-never", line, &main));
        assert_eq!(errors(&out), ["1:26: error[E1150]: this sum does not fit into an `i64`"], "`{line}`");
    }
    let out = everywhere(&package("overflow-never", "overflow wrap", &main));
    assert_eq!(out.stdout, format!("{MIN}\n"));
}

/// The line holds for the package it is in: neither for one that it uses nor for one that uses it.
#[test]
fn a_dependency_has_its_own_line() {
    let library = "fn a.next(x: i64) -> i64 { x + 1 }\n";
    let main = format!("import \"pkg:a/a.vow\";\nproc main() {{ print_line(a.next({MAX})); print_line(a.next({MAX}) -% 1); }}\n");
    for (own, other, stops) in [("prove", "wrap", false), ("wrap", "trap", true), ("wrap", "", true), ("trap", "wrap", false)] {
        let theirs = if other.is_empty() { String::new() } else { format!("overflow {other}\n") };
        let dir = files(
            "overflow-dependency",
            &[
                ("app/vow.pkg", &format!("package app\nversion 1.0.0\noverflow {own}\ndep a path \"../a\"\n")),
                ("app/main.vow", &main),
                ("a/vow.pkg", &format!("package a\nversion 1.0.0\n{theirs}")),
                ("a/a.vow", library),
            ],
        );
        let app = dir.path("app");
        let vow_in = |args: &[&str]| run_cmd(Command::new(vow_bin()).args(args).current_dir(&app), Duration::from_secs(60));
        let out = vow_in(&["fetch"]);
        assert_eq!(out.status, Some(0), "{}", out.stderr);
        let out = vow_in(&["run", "main.vow", "--no-cache"]);
        if stops {
            assert_eq!((out.stdout.as_str(), out.status), ("", Some(134)), "{own}, {other}: {}", out.stderr);
            assert!(out.stderr.contains("a.vow:1:28: the sum does not fit"), "{}", out.stderr);
        } else {
            assert_eq!((out.stdout, out.status), (format!("{MIN}\n{MAX}\n"), Some(0)), "{own}, {other}: {}", out.stderr);
        }
    }
}

#[test]
fn a_line_that_is_wrong() {
    for line in
        ["overflow", "overflow maybe", "overflow \"trap\"", "overflow trap wrap", "overflow trap\noverflow trap", "overflow trap\nallow fs"]
    {
        let out = check(&package("overflow-line", line, "proc main() { print_line(1); }\n"));
        assert_eq!(out.status, Some(1), "`{line}`: {}", out.stdout);
        assert!(out.stderr.contains("vow.pkg:"), "`{line}`: {}", out.stderr);
    }
}

/// A changed line changes what is checked, though no program text changed and the results are kept.
#[test]
fn the_line_is_part_of_what_is_kept() {
    let dir = package("overflow-kept", "overflow wrap", GROWS);
    let run = || {
        let mut c = Command::new(vow_bin());
        c.arg("run").arg(dir.path("main.vow")).env(vow_cli::CACHE_DIR_VAR, dir.path("cache"));
        run_cmd(&mut c, Duration::from_secs(60)).status
    };
    let mut seen = Vec::new();
    for line in ["wrap", "trap", "prove", "wrap", "trap"] {
        std::fs::write(dir.path("vow.pkg"), format!("package app\nversion 1.0.0\noverflow {line}\n")).expect("write");
        seen.extend([run(), run()]);
    }
    assert_eq!(seen, [0, 0, 134, 134, 125, 125, 0, 0, 134, 134].map(Some));
}

/// In a proof and in a type nothing is computed: `+` is the operation that wraps around there, and all of them are equal.
#[test]
fn proofs_do_not_see_a_difference() {
    let text = r#"
fn same(a: i64, b: i64) -> Eq(i64, a + b, a +% b) { refl(i64, a +% b) }
fn stops(a: i64, b: i64) -> Eq(i64, i64.mul_or_stop(a, b), a *% b) { auto }
fn exact(a: i64, b: i64, ghost h: Eq(Bool, i64.sub_fits(a, b), true)) -> Eq(i64, i64.sub_exact(a, b, h), a - b) { auto }
fn need(a: i64, b: i64, ghost h: Eq(Bool, a + b < 10, true)) -> i64 { 3 }
proc main() { let n = 4; print_line(need(n, n, auto)); let sum = n + n; if sum < 10 with h { print_line(need(n, n, h)) } else { } }
"#;
    for line in ["overflow prove", "overflow trap", "overflow wrap"] {
        let out = everywhere(&package("overflow-proofs", line, text));
        assert_eq!((out.stdout.as_str(), out.status), ("3\n3\n", Some(0)), "{line}: {}", out.stderr);
    }
}

/// Functions of the library whose numbers go to the ends of what there is: none of them may stop there.
#[test]
fn the_library_at_the_ends() {
    let main = r#"
import "std/bigint.vow";
import "std/decimal.vow";
import "std/fs.vow";
import "std/gen.vow";
import "std/json.vow";
import "std/math.vow";
import "std/option.vow";
import "std/protobuf.vow";
import "std/semver.vow";
import "std/text.vow";
import "std/time.vow";
import "std/uuid.vow";

proc back(x: i64) {
  if gen.of_code(gen.code_of(x)) != x { print_line("not the same number"); }
  let b = bigint.of(x);
  if option.or(bigint.to_i64(b), 7) != x { print_line("not the same number"); }
  bigint.free(b);
}

proc json_back(s: Str) {
  match json.parse(s) {
    ok(v) => { print_line(json.push("", v)); json.free(v) },
    error(_) => print_line("no JSON"),
  };
  Str.drop(s);
}

proc main() {
  back(0); back(1); back(-1); back(4611686018427387904); back(-4611686018427387904);
  back(9223372036854775807); back(-9223372036854775807); back(-9223372036854775808);
  print_line(time.after(5, 9223372036854775807));
  print_line(time.after(-5, -9223372036854775808));
  match time.sleep(-9223372036854775808) { ok => print_line("slept"), error(c) => print_line(c) };
  print_line(time.rfc3339(-9223372036854775808));
  print_line(time.rfc3339(9223372036854775807));
  print_line(math.sin(1.0e300));
  match text.find_byte("abcdefghijklmnopqrst\xc3", 195, 0) { some(n) => print_line(n), none => print_line("none") };
  match decimal.parse_exp("1.5e-9223372036854775807") { some(d) => { print_line("some"); decimal.free(d) }, none => print_line("none") };
  match uuid.parse("ffffffff-ffff-4fff-bfff-ffffffffffff") { some(id) => print_line(uuid.text(id)), none => print_line("none") };
  json_back("[9223372036854775807, -9223372036854775808, 1e-9223372036854775807]");
  let most = protobuf.unsigned(-1);
  print_line(json.push("", most));
  json.free(most);
}
"#;
    let dir = files("overflow-library", &[("main.vow", main)]);
    let out = everywhere(&dir);
    let want =
        "9223372036854775807\n-9223372036854775808\nslept\n1677-09-21T00:12:43Z\n2262-04-11T23:47:16Z\n-0.8178819121159085\n20\nnone\n\
                ffffffff-ffff-4fff-bfff-ffffffffffff\n[9223372036854775807,-9223372036854775808,0.0]\n\"18446744073709551615\"\n";
    assert_eq!((out.stdout.as_str(), out.status), (want, Some(0)), "{}", out.stderr);
}

/// No block of memory is so large that the lengths of two vectors do not fit together. An array of elements that take no room
/// can have any length. The number that is printed in between makes the program read the length again.
#[test]
fn lengths_of_arrays_of_nothing() {
    let n = "5_000_000_000_000_000_000";
    let main = format!(
        "type One {{ one }}\nproc main() {{\n  let a = Array.new(One, {n}, One.one);\n  print_line(1);\n  let n = Array.len(One, {n}, a);\n  Array.drop(One, {n}, a);\n  print_line(n);\n  print_line(n + n);\n}}\n"
    );
    let out = everywhere(&files("overflow-lengths", &[("main.vow", &main)]));
    assert_eq!((out.stdout.as_str(), out.status), ("1\n5000000000000000000\n", Some(134)), "{}", out.stderr);
    assert!(out.stderr.contains("main.vow:8:14: the sum does not fit into an `i64`"), "{}", out.stderr);
}

/// The value of a constant is part of its statement, which is read from the text a second time: with a proof or a test in it, it
/// is still what the file says.
#[test]
fn constants_and_tables() {
    let text = "import \"std/vec.vow\";\nconst LIMIT: i64 = 4 * 1024 - 1;\nconst BIG: i64 = i64.shl(3, 40);\n\
                const FAR: i64 = BIG + LIMIT * 2;\nconst BELOW: i64 = -BIG;\n\
                const NS: vec.Table(i64, _) = [BIG - 1, 2 * 3 + 1, 5 *% 5];\n\
                fn at(i: i64) -> i64 where i in 0..vec.len(NS) { NS[i] }\n\
                proc main() { print_line(LIMIT); print_line(FAR); print_line(BELOW); print_line(at(0) + at(1) + at(2)); }\n";
    for (i, policy) in ["", "overflow trap", "overflow wrap"].into_iter().enumerate() {
        let dir = package(&format!("overflow-const-{i}"), policy, text);
        let out = everywhere(&dir);
        assert_eq!(
            (out.stdout.as_str(), out.status),
            ("4095\n3298534891518\n-3298534883328\n3298534883359\n", Some(0)),
            "{policy}: {}",
            out.stderr
        );
    }
}

/// A function that C calls ends the process like a program of its own: with the place in the text, in every kind of file.
#[test]
fn a_library_for_c() {
    if native() == "macos-x86_64" || cfg!(windows) {
        return; // The first has no libraries, and there is no `cc` on the other.
    }
    let text = "export fn t.next(a: i64) -> i64 { a + 1 }\nexport fn t.wraps(a: i64) -> i64 { a +% 1 }\n";
    let c = "#include <stdint.h>\n#include <stdio.h>\nint64_t t_next(int64_t); int64_t t_wraps(int64_t);\n\
             int main(void) { printf(\"%d %d\\n\", (int)t_next(41), t_wraps(INT64_MAX) == INT64_MIN); fflush(stdout); return (int)t_next(INT64_MAX); }\n";
    let dir = files("overflow-c", &[("t.vow", text), ("main.c", c)]);
    let minute = Duration::from_secs(60);
    for kind in ["obj", "shared"] {
        for options in [&[][..], &["--no-opt"]] {
            let built = vow(&[&["build", s(&dir.path("t.vow")), "--emit", kind, "--no-cache"], options].concat());
            assert_eq!(built.status, Some(0), "{}", built.stderr);
            let file = match kind {
                "obj" => "t.o",
                _ if cfg!(target_os = "macos") => "libt.dylib",
                _ => "libt.so",
            };
            let (exe, here) = (dir.path("main"), format!("-Wl,-rpath,{}", s(&dir.path(""))));
            let linked = run_cmd(Command::new("cc").arg(dir.path("main.c")).arg(dir.path(file)).arg(here).arg("-o").arg(&exe), minute);
            assert_eq!(linked.status, Some(0), "{}", linked.stderr);
            let out = run_cmd(&mut Command::new(&exe), minute);
            let says = "t.vow:1:35: the sum does not fit into an `i64`\n";
            assert_eq!((out.stdout.as_str(), out.status), ("42 1\n", Some(134)), "{kind} {options:?}: {}", out.stderr);
            assert!(out.stderr.ends_with(says), "{kind} {options:?}: {}", out.stderr);
        }
    }
}

/// Every target has what ends such a program, with the optimiser and without it.
#[test]
fn every_target_is_built() {
    let dir = files("overflow-targets", &[("main.vow", GROWS)]);
    let (main, to) = (dir.path("main.vow"), dir.path("out"));
    for target in ["linux-x86_64", "linux-arm64", "macos-arm64", "macos-x86_64", "windows-x86_64", "windows-arm64", "wasm"] {
        for options in [&[][..], &["--no-opt"]] {
            let args = ["build", s(&main), "--target", target, "-o", s(&to), "--no-cache"];
            let built = vow(&[&args[..], options].concat());
            assert_eq!(built.status, Some(0), "{target} {options:?}: {}", built.stderr);
            let bytes = std::fs::read(&to).expect("read");
            let says = b"does not fit into an `i64`";
            assert!(bytes.windows(says.len()).any(|w| w == says), "{target} {options:?}: the message is not in the file");
        }
    }
}

/// A recursion that adds a constant to its result is a loop, with a test of `n - 1` in it too, and what ends it is what ends the
/// recursion: that test where it comes first, and else the sum. What it starts from may be any number.
#[test]
fn a_recursion_that_counts() {
    let count_from = |part: &str, from: &str, x: &str| {
        let text = format!(
            "proc f(n: i64, x: i64) -> i64 {{ if n == 0 {{ x }} else {{ {part} + f(n - 1, x) }} }}\n\
             proc main() {{ print_line(1); print_line(f({from}, {x})); }}\n"
        );
        files("overflow-count", &[("main.vow", &text)])
    };
    let count = |part: &str, from: &str| count_from(part, from, "0");
    for (part, from, stdout, says) in [
        ("3", "1000", "1\n3000\n", ""),
        ("2147483648", "-9223372036854775805", "1\n", "difference"),
        ("4000000000000000000", "2", "1\n8000000000000000000\n", ""),
        ("4000000000000000000", "3", "1\n", "sum"),
        ("4000000000000000000", "-9223372036854775805", "1\n", "difference"),
        ("-1", "1000", "1\n-1000\n", ""),
    ] {
        let out = everywhere(&count(part, from));
        assert_eq!(
            (out.stdout.as_str(), out.status),
            (stdout, Some(if says.is_empty() { 0 } else { 134 })),
            "{part} {from}: {}",
            out.stderr
        );
        assert!(out.stderr.contains(says), "{part} {from}: {}", out.stderr);
    }
    for (from, x, ends) in
        [("5", MIN, Some("-9223372036854775803")), ("5", "9223372036854775802", Some(MAX)), ("6", "9223372036854775802", None)]
    {
        let out = everywhere(&count_from("1", from, x));
        let want = ends.map_or("1\n".to_string(), |end| format!("1\n{end}\n"));
        assert_eq!((out.stdout, out.status), (want, Some(if ends.is_some() { 0 } else { 134 })), "{from} from {x}: {}", out.stderr);
    }
    // Deeper than any stack.
    for x in ["0", "-7"] {
        let dir = count_from("1", "20000000", x);
        let out = vow(&["run", s(&dir.path("main.vow"))]);
        let end = 20_000_000 + x.parse::<i64>().expect("a number");
        assert_eq!((out.stdout, out.status), (format!("1\n{end}\n"), Some(0)), "{}", out.stderr);
    }
}

/// Loops that the optimiser once got wrong: the bound of a sum that itself did not fit, a sum that is the next value of two
/// variables where the other side keeps only one of them, and a test whose result nothing reads, computed in a register that held
/// something else. `crates/backend/tests/sums.rs` makes such loops at random.
#[test]
fn loops_that_were_wrong() {
    const NUM: &str = "import \"std/text.vow\";\nimport \"std/option.vow\";\n\
        proc num(s: Str) -> i64 { let r = option.or(text.parse_i64(s), 0); Str.drop(s); r }\n";
    let fits_not = |at: &str| (Some(134), format!("main.vow:{at}: the sum does not fit into an `i64`"));
    let prints = |n: i64| (Some(0), n.to_string());
    let cases = [
        (
            "a bound that did not fit",
            r#"proc f(p: i64, x: i64, y: i64, z: i64, s: i64, rounds: i64, stop: i64) -> i64 { if 1 <= x && 1 <= y && 1 <= z && 0 <= p && 0 <= s && s <= 144115188075855872 { loop (c: i64 = 0, k: i64 = 0, sum: i64 = 0) -> i64 { if c < 100 && k != rounds { let t = loop (j: i64 = -9223372036854775808, acc: i64 = c) -> i64 { if j < 9223372036854775807 && j != stop { continue(j + 1, acc +% p) } else { break(acc) } }; continue(t +% x +% y +% z, k +% 1, sum + s) } else { break(sum) } } } else { -1 } }
proc main() -> i64 { io.print_i64(f(num("5"), num("9223372036854775807"), num("9223372036854775807"), num("2"), num("144115188075855872"), num("80"), num("-9223372036854775808"))); 0 }"#,
            fits_not("4:437"),
        ),
        (
            "a sum for two variables",
            r#"proc both(n: i64, m: i64) -> i64 { loop (i: i64 = 0, a: i64 = 0, b: i64 = 0) -> i64 { if i == n { break(a * 1000 + b) } else if i < 5 { continue(i + 1, a + 1, a + 1) } else { continue(i + 1, a, m) } } }
proc main() -> i64 { io.print_i64(both(num("6"), num("7"))); 0 }"#,
            prints(5007),
        ),
        (
            "a test alone",
            r#"proc f(p: i64, x: i64) -> i64 { loop (i: i64 = 0, c: i64 = p) -> i64 { if i < p { if 0 > p { continue(i + 1, c - 1) } else { continue(i + 1, i +% x) } } else { break(c) } } }
proc main() -> i64 { io.print_i64(f(num("18"), num("100"))); 0 }"#,
            prints(117),
        ),
        (
            "a sum for two variables, one of them the counter",
            r#"proc f0(p_1: i64, p_2: i64, p_3: i64) -> i64 { let v_4 = if ((-1) +% p_2) <= p_2 { (p_2 - 1) } else { i64.shr_s(p_3, 63) }; let v_5 = loop (i_6: i64 = p_3, i_7: i64 = p_3, i_8: i64 = 0) -> i64 { if (i_6 < v_4) || ((p_1 + 2) <= i_6) { if (v_4 != i_7) && ((-3) <= p_2) { continue(i_8, i_8, v_4) } else { let v_9 = (i_8 + 1); continue(v_9, p_2, v_9) } } else { break((v_4 * v_4)) } }; if (p_3 != v_5) && (v_5 != p_1) { std.min((p_3 + (-3)), i64.and(v_5, 2147483647)) } else { p_1 } }
proc main() -> i64 { io.print_i64(f0(num("9223372036854775806"), num("9"), num("2"))); 0 }"#,
            fits_not("4:216"),
        ),
        (
            "a test alone, in a loop that did not end",
            r#"proc g6(p: i64, x: i64) -> i64 { loop (i: i64 = 0, v0: i64 = 0) -> i64 { if i < p { if (v0 -% v0) > p { let s = p - p; continue(i + 1, v0 - 1) } else { if i64.and(v0, 0) == 1 { let s = x - 1; continue(i + 1, x) } else { let s = p - p; continue(i + 1, i - x) } } } else { break(v0) } } }
proc main() -> i64 { io.print_i64(g6(num("18"), num("100"))); 0 }"#,
            prints(-83),
        ),
    ];
    for (i, (what, text, want)) in cases.into_iter().enumerate() {
        let out = everywhere(&files(&format!("overflow-loops-{i}"), &[("main.vow", &format!("{NUM}{text}\n"))]));
        let said = if out.status == Some(0) { out.stdout.trim() } else { out.stderr.trim() };
        assert!(out.status == want.0 && said.ends_with(&want.1), "{what}: {:?} {said}, not {want:?}", out.status);
    }
}

/// A condition says something about sums that wrap around. What is made of a type or a test computes them like that: no value from
/// outside ends the program by its condition, and with `overflow prove` there is nothing to prove.
#[test]
fn conditions_that_are_computed() {
    let told = r#"import "std/derive.vow";
proc app.told(ref d: derive.Data) -> derive.Made {
  let code = for c in d.ctors with out: Str = "" {
    std.append(out, $"fn {d.name}.told(start: i64, nights: i64) -> Bool {{ {c.fact} }}\n")
  };
  derive.Made.made("", code)
}
"#;
    let text = r#"import "std/json.vow";
import "std/option.vow";
import "std/gen.vow";
import "told.vow";

type Stay { stay(start: i64, nights: i64) where 0 < nights && start + nights <= 365 } derive (json, gen, show)
type Safe { safe(start: i64, nights: i64) where start in 0..366 && nights in 1..366 && start + nights <= 365 } derive (json)
type Half = i64 where self * 2 - 1 < 1000 && -self < 5
type Less { less(a: i64, b: i64) where -(a - b) * 2 <= 10 } derive (json)

type Trip { trip(start: i64, nights: i64) where 0 < nights && start + nights <= 365 } derive (app.told)

proc read(from: proc(ref v: json.Value) -> Str, s: Str) {
  let parsed = json.parse(s);
  Str.drop(s);
  match parsed {
    ok(v) => {
      let said = from(v);
      print_line(said);
      Str.drop(said);
      json.free(v);
    },
    error(_) => print_line("no JSON"),
  }
}

proc stay(ref v: json.Value) -> Str { match Stay.from_json(v) { ok(_) => "read", error(why) => why } }
proc safe(ref v: json.Value) -> Str { match Safe.from_json(v) { ok(_) => "read", error(why) => why } }
proc less(ref v: json.Value) -> Str { match Less.from_json(v) { ok(_) => "read", error(why) => why } }
proc half(n: i64) { match Half.check(n) { some(_) => print_line("half"), none => print_line("none") } }

proc main() {
  let largest = "{\"start\": 9223372036854775807, \"nights\": 1}";
  read(stay, Str.clone(largest));
  read(safe, largest);
  read(stay, "{\"start\": 300, \"nights\": 100}");
  read(less, "{\"a\": -9223372036854775808, \"b\": 1}");
  half(-9223372036854775808);
  half(9223372036854775807);
  half(501);
  print_line(Trip.told(9223372036854775807, 1));
}

proc test.near(a: i64) -> Bool where a + 1 < 1000 { a < 999 || a == 9223372036854775807 }
proc test.stay(s: Stay) -> Bool { let stay(start, nights) = s; start +% nights <= 365 }
"#;
    for line in ["overflow trap", "overflow prove", "overflow wrap"] {
        let manifest = format!("package app\nversion 1.0.0\n{line}\n");
        let dir = files("overflow-conditions", &[("vow.pkg", &manifest), ("told.vow", told), ("main.vow", text)]);
        let out = if line == "overflow trap" { everywhere(&dir) } else { vow(&["run", s(&dir.path("main.vow"))]) };
        // The sum that wraps is below 366, as the condition of `Stay` has it. That of `Safe` says what is meant.
        let want = [
            "read",
            "this does not hold: start in 0..366 && nights in 1..366 && start + nights <= 365",
            "this does not hold: 0 < nights && start + nights <= 365",
            "read",
            "half",
            "half",
            "none",
            "true",
        ];
        assert_eq!((out.stdout.lines().collect::<Vec<_>>(), out.status), (want.to_vec(), Some(0)), "{line}: {}", out.stderr);
        let out = vow(&["test", s(&dir.path("main.vow"))]);
        assert!(out.status == Some(0) && out.stdout.contains("2 passed, 0 failed"), "{line}: {}{}", out.stdout, out.stderr);
    }
}

/// `fn`s in a group `rec { .. }`: their sums are tested and proved as others are, their measures are not computed, and their lemmas
/// `f.unfold` speak of the sums as they stand in the bodies.
#[test]
fn functions_that_call_each_other() {
    let text = r#"rec {
  // The sum of the numbers up to `n`, every other one here.
  fn odd_sum(n: i64) -> i64 decreases n { if n <= 0 { 0 } else { n + even_sum(n - 1) } }
  fn even_sum(n: i64) -> i64 decreases n { if n <= 0 { 0 } else { odd_sum(n - 1) + n } }
}

// Of a circle with the same number the measures differ.
rec {
  fn up(n: i64) -> i64 where 0 <= n, n < 1000000 decreases 2 * n + 1 { 1 + down(n) }
  fn down(n: i64) -> i64 where 0 <= n, n < 1000000 decreases 2 * n { if n == 0 { 0 } else { up(n - 1) * 2 } }
}

fn unfolded(n: i64) -> Eq(i64, odd_sum(n), if n <= 0 { 0 } else { n + even_sum(n - 1) }) { odd_sum.unfold(n) }

rec {
  fn odd_is(n: i64) -> Eq(i64, 2 * odd_sum(n), n * (n + 1)) where 0 <= n decreases n {
    let h = odd_sum.unfold(n);
    if n <= 0 { auto } else { let g = even_is(n - 1); auto }
  }
  fn even_is(n: i64) -> Eq(i64, 2 * even_sum(n), n * (n + 1)) where 0 <= n decreases n {
    let h = even_sum.unfold(n);
    if n <= 0 { auto } else { let g = odd_is(n - 1); auto }
  }
}

rec {
  fn left(n: i64, x: i64) -> i64 decreases n { if n <= 0 { x } else { right(n - 1, x * 3) - 1 } }
  fn right(n: i64, x: i64) -> i64 decreases n { if n <= 0 { x } else { left(n - 1, x + 5) } }
}

proc main() {
  print_line(odd_sum(10));
  print_line(odd_sum(1001));
  print_line(up(20));
  print_line(left(9, 7));
  print_line(up(61));
  print_line(up(63));
}
"#;
    let shown = "55\n501501\n2097151\n2296\n4611686018427387903\n";
    let far = "main.vow:10:93: the product does not fit into an `i64`\n";
    let dir = package("group", "", text);
    let out = everywhere(&dir);
    assert_eq!((&out.stdout[..], out.status), (shown, Some(134)), "{}", out.stderr);
    assert!(out.stderr.ends_with(far), "{}", out.stderr);
    let out = everywhere(&package("group-wraps", "overflow wrap", text));
    assert_eq!((out.stdout, out.status), (format!("{shown}-1\n"), Some(0)), "{}", out.stderr);

    let out = everywhere(&package(
        "group-proves",
        "overflow prove",
        r#"type Small = i64 where self in 0..=1000

rec {
  // The bound of the result comes from the type of the other one.
  fn a(n: i64) -> Small where n <= 30 decreases n { if n <= 0 { 0 } else { let x = b(n - 1); if x < 900 { x + 1 } else { x } } }
  fn b(n: i64) -> Small where n <= 30 decreases n { if n <= 0 { 1 } else { let x = a(n - 1); if x < 900 { x + 2 } else { x } } }
}
rec {
  fn c(n: i64) -> i64 where 0 <= n, n < 1000 decreases 2 * n + 1 { i64.div(d(n), 2) + n * 3 }
  fn d(n: i64) -> i64 where 0 <= n, n < 1000 decreases 2 * n { if n == 0 { 7 } else { c(n - 1) } }
}
fn seen(n: i64) -> Eq(i64, a(n), a(n)) where n <= 30 { let h = a.unfold(n); auto }
proc main() { print_line(a(30)); print_line(c(999)); }
"#,
    ));
    assert_eq!((&out.stdout[..], out.status), ("45\n5988\n", Some(0)), "{}", out.stderr);
    let out = check(&package(
        "group-unproved",
        "overflow prove",
        r#"rec {
  fn a(n: i64) -> i64 decreases n { if n <= 0 { 0 } else { n + b(n - 1) } }
  fn b(n: i64) -> i64 decreases n { if n <= 0 { 0 } else { a(n - 1) *% 2 } }
}
proc main() { print_line(a(3)); }
"#,
    ));
    assert_eq!(errors(&out), ["2:60: error[E1150]: this sum may not fit into an `i64`"]);
}

/// Each `+` of a long sum looks at the one before it: when it computed its value anew, this took the square of its length and was
/// given up (`E2038`).
#[test]
fn a_long_sum_with_large_operands() {
    let product = "mul(ten(), mul(ten(), ten()))";
    let ten = format!("{}Nat.zero{}", "Nat.succ(".repeat(10), ")".repeat(10));
    let sum = vec![format!("same(refl(Nat, {product}))"); 150].join(" + ");
    let text = format!(
        "type Nat {{ zero, succ(n: Nat) }}
fn add(n: Nat, m: Nat) -> Nat {{ match n {{ zero => m, succ(k) => Nat.succ(add(k, m)) }} }}
fn mul(n: Nat, m: Nat) -> Nat {{ match n {{ zero => Nat.zero, succ(k) => add(m, mul(k, m)) }} }}
fn ten() -> Nat {{ {ten} }}
fn same(ghost h: Eq(Nat, {product}, mul(mul(ten(), ten()), ten()))) -> i64 {{ 1 }}
fn long() -> i64 {{ {sum} }}
"
    );
    let out = check(&package("long", "", &text));
    assert_eq!(out.status, Some(0), "{}", out.stderr);
}
