//! What a proof knows behind a sum that was tested (docs/LANGUAGE.md 5.13): the programs that both checkers accept because of it, those
//! that must be refused because the test has not run where the fact is wanted, and that the program does what it did.

mod common;
use common::*;

use std::path::Path;
use std::process::Command;
use std::time::Duration;

/// `need(a, b)` checks only where it is known that `a + b` fits.
const NEED: &str = "fn need(a: i64, b: i64) -> i64 where i64.add_fits(a, b) { 0 }\n\
                    fn need_product(a: i64, b: i64) -> i64 where i64.mul_fits(a, b) { 0 }\n\
                    fn need_difference(a: i64, b: i64) -> i64 where i64.sub_fits(a, b) { 0 }\n\
                    proc say(n: i64) -> i64 { print_line(n); n }\n";

/// Checks each program, eight at a time, and gives what was said about it.
fn checked(name: &str, manifest: &str, programs: &[(&str, &str)]) -> Vec<Out> {
    let dir = TempDir::new(name);
    let one = |i: usize, text: &str| {
        let at = dir.path(&format!("p{i}"));
        std::fs::create_dir_all(&at).expect("mkdir");
        std::fs::write(at.join("vow.pkg"), format!("package app\nversion 1.0.0\n{manifest}")).expect("write");
        std::fs::write(at.join("main.vow"), format!("{NEED}{text}\n")).expect("write");
        vow(&["check", s(&at.join("main.vow")), "--no-cache"])
    };
    let mut out = Vec::new();
    for (n, some) in programs.chunks(8).enumerate() {
        std::thread::scope(|scope| {
            let running: Vec<_> = some.iter().enumerate().map(|(i, (_, text))| scope.spawn(move || one(8 * n + i, text))).collect();
            out.extend(running.into_iter().map(|r| r.join().expect("checked")));
        });
    }
    out
}

fn refused(name: &str, manifest: &str, code: &str, programs: &[(&str, &str)]) {
    let all = programs.iter().zip(checked(name, manifest, programs));
    let wrong = all.filter(|(_, out)| out.status != Some(1) || !out.stderr.contains(&format!("error[{code}]")));
    let wrong: Vec<String> = wrong.map(|((what, text), out)| format!("{what}:\n{text}\n{}{}", out.stdout, out.stderr)).collect();
    assert!(wrong.is_empty(), "not refused with {code}:\n\n{}", wrong.join("\n"));
}

/// Where the sum has not run, or not that sum, or need not have.
#[test]
fn a_test_that_did_not_run_is_no_fact() {
    refused(
        "tested-refused",
        "",
        "E2035",
        &[
            ("before the sum", "proc f(a: i64, b: i64) -> i64 { let x = need(a, b); let c = a + b; c + x }"),
            ("in the same statement, before the sum", "proc f(a: i64, b: i64) -> i64 { let x = need(a, b) +% (a + b); x }"),
            ("in one arm, behind the if", "proc f(a: i64, b: i64, k: Bool) -> i64 { let c = if k { a + b } else { 0 }; need(a, b) +% c }"),
            ("in the other arm", "proc f(a: i64, b: i64, k: Bool) -> i64 { if k { say(a + b) } else { need(a, b) } }"),
            ("in an arm of a match", "proc f(a: i64, b: i64, k: Bool) -> i64 { let c = match k { true => a + b, false => 1 }; need(a, b) +% c }"),
            ("right of &&", "proc f(a: i64, b: i64) -> i64 { let c = a == 1 && a + b == 2; if c { 1 } else { need(a, b) } }"),
            ("right of ||", "proc f(a: i64, b: i64) -> i64 { let c = a == 1 || a + b == 2; if c { need(a, b) } else { 1 } }"),
            ("in a lambda", "proc f(a: i64, b: i64) -> i64 { let g = fn(x: i64) => x + (a + b); need(a, b) }"),
            ("in a proc lambda", "proc f(a: i64, b: i64) -> i64 { let g: proc(x: i64) -> i64 = proc(x: i64) => say(a + b); need(a, b) }"),
            ("in a function that has a function", "fn on(f: (i64) -> i64) -> i64 { 0 }\nproc f(a: i64, b: i64) -> i64 { let g = on(fn(x) => a + b); need(a, b) }"),
            ("a sum that wraps", "proc f(a: i64, b: i64) -> i64 { let c = a +% b; need(a, b) +% c }"),
            ("a sum of a ghost let", "proc f(a: i64, b: i64) -> i64 { ghost let c = a + b; need(a, b) }"),
            ("a sum in a ghost argument", "fn g(ghost c: i64) -> i64 { 0 }\nproc f(a: i64, b: i64) -> i64 { let c = g(a + b); need(a, b) }"),
            ("a sum in a condition of a call", "fn g(n: i64) -> i64 where n <= n { 0 }\nproc f(a: i64, b: i64) -> i64 where a + b < 10 { need(a, b) }"),
            ("another operation", "proc f(a: i64, b: i64) -> i64 { let c = a - b; need(a, b) +% c }"),
            ("a product for a sum", "proc f(a: i64, b: i64) -> i64 { let c = a * b; need(a, b) +% c }"),
            ("a sum for a product", "proc f(a: i64, b: i64) -> i64 { let c = a + b; need_product(a, b) +% c }"),
            ("the other difference", "proc f(a: i64, b: i64) -> i64 { let c = a - b; need_difference(b, a) +% c }"),
            ("other operands", "proc f(a: i64, b: i64, d: i64) -> i64 { let c = a + d; need(a, b) +% c }"),
            ("one more than the sum", "proc f(a: i64, b: i64) -> i64 { let c = a + b; need(a, b +% 1) +% c }"),
            ("a variable of the same name", "proc f(a: i64, b: i64) -> i64 { let c = a + b; let a = say(5); need(a, b) +% c }"),
            ("the round before", "proc f(b: i64) -> i64 { loop (a: i64 = 0) -> i64 { if a == 100 { break(a) } else { let c = a + b; continue(say(c)) } } }\nproc g(b: i64) -> i64 { loop (a: i64 = 0) -> i64 { let x = need(a, b); let c = a + b; if c == x { break(c) } else { continue(say(c)) } } }"),
            ("a loop that may not get there", "proc f(a: i64, b: i64, n: i64) -> i64 { let c = loop (i: i64 = 0) -> i64 { if i >= n { break(i) } else { let d = a + b; print_line(d); continue(i +% 1) } }; need(a, b) +% c }"),
            ("one branch in the other", "proc f(a: i64, b: i64) -> i64 { par let c = say(a + b), d = need(a, b); c +% d }"),
            ("a call that tests", "proc g(a: i64, b: i64) -> i64 { a + b }\nproc f(a: i64, b: i64) -> i64 { let c = g(a, b); need(a, b) +% c }"),
            ("a function that tests", "fn g(a: i64, b: i64) -> i64 { a + b }\nproc f(a: i64, b: i64) -> i64 { let c = g(a, b); need(a, b) +% c }"),
        ],
    );
}

/// A `fn` may be called in a proof, where nothing runs and no test ends anything. So a sum in it says nothing, not even behind it.
#[test]
fn a_function_knows_nothing_of_its_tests() {
    refused(
        "tested-functions",
        "",
        "E2035",
        &[
            ("behind a let", "fn f(a: i64, b: i64) -> i64 { let c = a + b; need(a, b) +% c }"),
            ("in its result", "fn f(a: i64, b: i64) -> Eq(Bool, i64.add_fits(a, b), true) { let c = a + b; auto }"),
            (
                "in a recursion",
                "fn f(a: i64, b: i64) -> i64 decreases b { if b <= 0 { 0 } else { let c = a + b; need(a, b) +% f(a, b - 1) } }",
            ),
            ("in a lambda of a proc", "proc f(a: i64, b: i64) -> i64 { let g = fn(x: i64) => { let c = x + b; need(x, b) }; g(a) }"),
        ],
    );
}

/// `i64.add_must_fit` by name, in the ways that would make a proof of something that nobody tested.
#[test]
fn the_test_by_its_name() {
    let fact = "Eq(Bool, i64.add_fits(a, b), true)";
    let in_fn = format!("fn f(a: i64, b: i64) -> {fact} {{ i64.add_must_fit(a, b) }}");
    let in_ghost = "proc f(a: i64, b: i64) -> i64 { ghost let h = i64.add_must_fit(a, b); need(a, b) }".to_string();
    let wrong = |name: &str, code: &str, text: &str| refused(name, "", code, &[(name, text)]);
    wrong("tested-in-fn", "E1010", &in_fn);
    wrong("tested-in-ghost", "E1010", &in_ghost);
    let used = |call: &str| format!("proc f(a: i64, b: i64) -> i64 {{ let h = i64.add_must_fit(a, b); {call} }}");
    for (i, call) in
        ["i64.sub_exact(a, b, h)", "i64.mul_exact(a, b, h)", "i64.add_exact(b, a, h)", "i64.add_exact(a, 1, h)"].iter().enumerate()
    {
        wrong(&format!("tested-exact-{i}"), "E2002", &used(call));
    }
    wrong("tested-lambda", "E1010", "proc f(a: i64, b: i64) -> i64 { let g = fn(x: i64) => i64.add_must_fit(a, b); need(a, b) }");
}

/// Where sums wrap around there is no test.
#[test]
fn a_package_whose_sums_wrap() {
    refused(
        "tested-wrap",
        "overflow wrap\n",
        "E2035",
        &[
            ("a sum", "proc f(a: i64, b: i64) -> i64 { let c = a + b; need(a, b) + c }"),
            ("a product", "proc f(a: i64, b: i64) -> i64 { let c = a * b; need_product(a, b) + c }"),
        ],
    );
}

#[test]
fn what_is_known_behind_a_test() {
    let programs = [
        ("a let", "proc f(a: i64, b: i64) -> i64 { let c = a + b; need(a, b) +% c }"),
        ("a product and a difference", "proc f(a: i64, b: i64) -> i64 { let c = a * b; let d = a - b; need_product(a, b) +% need_difference(a, b) +% c +% d }"),
        ("later in the same statement", "proc f(a: i64, b: i64) -> i64 { let x = (a + b) +% need(a, b); x }"),
        ("a sum of a sum", "proc f(a: i64, b: i64, c: i64) -> i64 { let x = a + b + c; need(a +% b, c) +% need(a, b) +% x }"),
        ("the argument of a proc", "proc f(a: i64, b: i64) -> i64 { let c = say(a + b); need(a, b) +% c }"),
        ("a statement without a name", "proc f(a: i64, b: i64) -> i64 { print_line(a + b); need(a, b) }"),
        ("the condition of an if", "proc f(a: i64, b: i64) -> i64 { if a + b < 10 { need(a, b) } else { need(a, b) +% 1 } }"),
        ("left of &&", "proc f(a: i64, b: i64) -> i64 { if a + b < 10 && need(a, b) == 0 { need(a, b) } else { 1 } }"),
        ("in the arm of the sum", "proc f(a: i64, b: i64, k: Bool) -> i64 { if k { let c = a + b; say(need(a, b) +% c) } else { 0 } }"),
        ("a smaller sum", "proc f(a: i64, b: i64) -> i64 { let c = a + b; if 1 < b { need(a, 1) +% c } else { c } }"),
        ("an index", "proc f(ref s: Str, a: i64) -> i64 { let c = a + 1; if 0 <= a && a + 1 < Str.len(s) { s[a + 1] +% c } else { c } }"),
        ("a loop that counts", "proc f(n: i64) -> i64 { loop (i: i64 = 0) -> i64 where 0 <= i { if i * i == 49 { break(i) } else { print_line(i); continue(i + 1) } } }"),
        ("a sum before a loop", "proc f(a: i64, b: i64) -> i64 { let c = a + b; loop (i: i64 = 0) -> i64 { if i >= 3 { break(c) } else { print_line(need(a, b)); continue(i +% 1) } } }"),
        ("the start of a loop", "proc f(a: i64, b: i64) -> i64 { loop (i: i64 = a + b) -> i64 { if i >= 3 { break(need(a, b)) } else { continue(say(i +% 1)) } } }"),
        ("a lambda behind it", "proc f(a: i64, b: i64) -> i64 { let c = a + b; let g = fn(x: i64) => need(a, b) +% x; g(c) }"),
        ("a branch behind it", "proc f(a: i64, b: i64) -> i64 { let c = a + b; par let x = say(c), y = need(a, b); x +% y }"),
        ("a proof", "proc f(a: i64, b: i64) -> i64 { let c = a + b; ghost let h: Eq(Bool, i64.add_fits(a, b), true) = auto; c }"),
        ("by its name", "proc f(a: i64, b: i64) -> i64 { let h = i64.add_must_fit(a, b); i64.add_exact(a, b, h) }"),
        ("a field", "type P : Own { p(x: i64, y: i64) }\nproc f(ref q: P) -> i64 { let c = q.x + q.y; need(q.x, q.y) +% c }"),
    ];
    let wrong = programs.iter().zip(checked("tested-accepted", "", &programs)).filter(|(_, out)| out.status != Some(0));
    let wrong: Vec<String> = wrong.map(|((what, text), out)| format!("{what}:\n{text}\n{}{}", out.stdout, out.stderr)).collect();
    assert!(wrong.is_empty(), "refused:\n\n{}", wrong.join("\n"));
}

/// Runs `main.vow` natively, optimised and not, and as WebAssembly. All give the same output, end and message, which is the result.
fn everywhere(name: &str, text: &str) -> Out {
    let dir = TempDir::new(name);
    let main = dir.path("main.vow");
    std::fs::write(&main, format!("{NEED}{text}\n")).expect("write");
    let out = vow(&["run", s(&main), "--no-cache"]);
    let plain = vow(&["run", s(&main), "--no-cache", "--no-opt"]);
    assert_eq!((&plain.stdout, &plain.stderr, plain.status), (&out.stdout, &out.stderr, out.status), "without the optimiser");
    let module = dir.path("m.wasm");
    let built = vow(&["build", s(&main), "--target", "wasm", "-o", s(&module), "--no-cache"]);
    assert_eq!(built.status, Some(0), "{}", built.stderr);
    let runner = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/run_wasm.mjs");
    let wasm = run_cmd(Command::new("node").arg(runner).arg(&module), Duration::from_secs(60));
    let ended = if out.status == Some(0) { "main: 0\n" } else { "" };
    assert_eq!(wasm.stdout, format!("{}{ended}", out.stdout), "as WebAssembly: {}", wasm.stderr);
    out
}

/// The test stands in front of the statement now. What was printed before it, and what the program says at the end, is the same.
#[test]
fn a_program_ends_at_the_same_sum() {
    let max = "9223372036854775807";
    for (name, body, printed, status) in [
        ("used", "let c = a + b; print_line(7); print_line(need(a, b) +% c)", "", 134),
        ("unused", "let c = a + b; print_line(need(a, b))", "", 134),
        ("after-output", "print_line(7); let c = a + b; print_line(need(a, b) +% c)", "7\n", 134),
        ("argument", "print_line(8); print_line(a + b); print_line(need(a, b))", "8\n", 134),
        ("second", "let d = 1 + b; let c = (d + 1) + (a + b); print_line(need(a, b) +% c)", "", 134),
        // The test is a call in front of `g`, although the proof is for a parameter that does not run.
        ("by-name", "print_line(g(a, b, i64.add_must_fit(a, b)))", "", 134),
        // `s[a + 1]` reads outside of `s` unless the sum fits, and neither changes in the loop.
        ("a-load", "print_line(if 0 <= a && a +% 1 < 5 { read(\"hello\", a) } else { 0 })", "", 134),
        ("fits", "let c = b + b; print_line(need(b, b) +% c)", "2\n", 0),
        ("condition", "if b + b == 2 { print_line(need(b, b)) } else { print_line(9) }", "0\n", 0),
    ] {
        let more = "fn g(a: i64, b: i64, ghost h: Eq(Bool, i64.add_fits(a, b), true)) -> i64 { 0 }\n\
                    proc read(ref s: Str, a: i64) -> i64 where 0 <= a, a +% 1 < Str.len(s) {\n  loop (i: i64 = 0) -> i64 {\n    \
                    let k = i + 7;\n    let c = a + 1;\n    let x = s[a + 1];\n    if i >= 100 { break(x +% c +% k) } else { continue(i +% 1) }\n  }\n}\n";
        let text = format!("{more}proc f(a: i64, b: i64) {{ {body} }}\nproc main() {{ f(say({max}), say(1)) }}");
        let out = everywhere(&format!("tested-runs-{name}"), &text);
        assert_eq!((out.stdout.as_str(), out.status), (format!("{max}\n1\n{printed}").as_str(), Some(status)), "{name}: {}", out.stderr);
        assert_eq!(out.stderr.contains("the sum does not fit into an `i64`"), status == 134, "{name}: {}", out.stderr);
    }
}
