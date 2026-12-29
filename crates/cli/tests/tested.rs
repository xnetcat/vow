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
            ("in a proof", "fn one(x: i64) -> Eq(i64, 1, 1) { auto }\nproc f(a: i64, b: i64) -> i64 { let h = one(a + b); need(a, b) }"),
            ("in a proof beside it", "fn one(x: i64) -> Eq(i64, 1, 1) { auto }\nfn k(h: Eq(i64, 1, 1), x: i64) -> i64 { x }\nproc f(a: i64, b: i64) -> i64 { let c = k(one(a + b), need(a, b)); c }"),
            ("in a proof of a type that is given", "fn one(x: i64) -> Eq(i64, 1, 1) { auto }\nfn id(ghost T: Type, x: T) -> T { x }\nproc f(a: i64, b: i64) -> i64 { let c = id(Eq(i64, 1, 1), one(a + b)); need(a, b) }"),
            ("for a function of an unknown type", "proc f(ghost T: Type, g: (i64) -> T, a: i64, b: i64) -> i64 { let c = g(a + b); need(a, b) }"),
            ("in a proc that proves", "proc f(a: i64, b: i64) -> Eq(i64, 1, 1) { print_line(1); let c = a + b; let d = need(a, b); auto }"),
            ("behind a text that is copied", "fn size(s: Str) -> i64 { let n = Str.len(s); Str.drop(s); n }\nproc f(a: i64, b: i64) -> i64 { let c = size(\"abc\") +% (a + b); need(a, b) +% c }"),
            ("behind a value with a block", "type L : Own { end, more(rest: L, n: i64) }\nfn size(l: L) -> i64 { match l { end => 0, more(rest, n) => size(rest) } }\nproc f(a: i64, b: i64) -> i64 { let c = size(L.more(L.end, 1)) +% (a + b); need(a, b) +% c }"),
            ("behind a start of a loop that may end the program", "fn g(x: i64) -> i64 { x * 4 }\nproc f(a: i64, b: i64) -> i64 { loop (x: i64 = g(a), y: i64 = a + b) -> i64 { if x >= 3 { break(need(a, b)) } else { continue(say(x +% 1), y) } } }"),
            ("behind a call that may end the program", "fn g(x: i64) -> i64 { x * 4 }\nproc f(a: i64, b: i64) -> i64 { let c = g(a) +% (a + b); need(a, b) +% c }"),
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
        ("behind a call that ends", "fn g(x: i64) -> i64 { x *% 4 }\nproc f(a: i64, b: i64) -> i64 { let c = g(a) +% (a + b); need(a, b) +% c }"),
        ("a call in the sum", "fn g(x: i64) -> i64 { x * 4 }\nproc f(a: i64, b: i64) -> i64 { let c = g(a) + b; let d = g(a); need(d, b) +% c }"),
        ("behind a text that is only read", "proc f(a: i64, b: i64) -> i64 { let c = Str.len(\"abc\") +% (a + b); need(a, b) +% c }"),
        ("behind a start of a loop", "proc f(a: i64, b: i64) -> i64 { loop (x: i64 = a *% 4, y: i64 = a + b) -> i64 { if x >= 3 { break(need(a, b)) } else { continue(say(x +% 1), y) } } }"),
        ("beside a proof with a sum", "fn one(x: i64) -> Eq(i64, 1, 1) { auto }\nfn k(h: Eq(i64, 1, 1), x: i64) -> i64 { x }\nproc f(a: i64, b: i64) -> i64 { let c = k(one(a + b), (a + b) +% need(a, b)); c }"),
        ("a proc that proves, before a call", "proc f(a: i64, b: i64) -> Eq(i64, 1, 1) { let c = a + b; print_line(need(a, b)); auto }"),
        // The solver finds this without the fact that `b * b` fits, and not with it. The test of it is there for the second `if`.
        ("a proof that a test hides", "proc f(b: i64) -> i64 { let c = b * b; if 3 - c == 3 { b * c } else { 0 } }"),
        ("a proof that a later one hides", "fn cube(b: i64) -> i64 where i64.mul_fits(b, b *% b) { 0 }\nproc f(b: i64) -> i64 { let c = b * b; let d = if 3 -% c == 3 { cube(b) } else { 0 }; need_product(b, b) +% d }"),
        ("sums that rely on one that is forgotten", "fn boom(x: i64) -> i64 { x * 4 }\nproc f(a: i64) -> i64 { if 0 <= a { boom(a) +% (a + 3) +% (a + 2) +% (a + 1) } else { 0 } }"),
        ("more of them than there are tries", "fn boom(x: i64) -> i64 { x * 4 }\nproc f(a: i64) -> i64 { if 0 <= a { boom(a) +% (a + 12) +% (a + 11) +% (a + 10) +% (a + 9) +% (a + 8) +% (a + 7) +% (a + 6) +% (a + 5) +% (a + 4) +% (a + 3) +% (a + 2) +% (a + 1) } else { 0 } }"),
        ("in a proof", "fn one(x: i64) -> Eq(i64, 1, 1) { auto }\nproc f(a: i64) -> i64 { if 0 <= a { let h = one((a + 4) +% (a + 3) +% (a + 2)); 0 } else { 0 } }"),
        ("in calls that ask for memory", "type L : Own { end, more(rest: L, n: i64) }\nfn push(l: L, n: i64) -> L { L.more(l, n) }\nproc f(a: i64) -> L { if 0 <= a { push(push(push(L.end, a + 4), a + 3), a + 2) } else { L.end } }"),
        ("the last branch of a par let", "proc w(n: i64, m: i64) -> i64 { n -% m }\nproc f(a: i64) -> i64 { if 0 <= a { par let x = w(a, a), y = w(a + 2, a + 1); x +% y } else { 0 } }"),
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

/// What the code generator leaves out has no test, and the first sum that does not fit is reported, whatever is proved behind it.
#[test]
fn a_sum_that_is_not_computed_is_not_tested() {
    let more = "type P { mk(x: i64, y: i64) }\n\
                type W { w(x: i64, h: Eq(i64, 1, 1)) }\n\
                fn one(x: i64) -> Eq(i64, 1, 1) { auto }\n\
                fn first(x: i64, h: Eq(i64, 1, 1)) -> i64 { x }\n\
                fn last(h: Eq(i64, 1, 1), x: i64) -> i64 { x }\n\
                fn hidden(ghost g: i64, x: i64) -> i64 { x }\n\
                fn id(ghost T: Type, x: T) -> T { x }\n\
                fn unit(x: i64) -> Unit { Unit.unit }\n\
                fn boom(x: i64) -> i64 { x * 4 }\n\
                fn calls(x: i64) -> i64 { boom(x) +% 1 }\n\
                proc given(ghost T: Type, g: (i64) -> T, a: i64, b: i64) { let c = g(a * b); if 2 < b && 0 < a { print_line(a * 2) } }\n\
                proc proves(a: i64, b: i64) -> Eq(i64, 1, 1) { print_line(1); let c = a * b; if 2 < b && 0 < a { one(a * 2) } else { auto } }\n\
                proc two(a: i64, b: i64) { print_line(a); print_line(b) }\n";
    // Behind each: a sum that is known to fit if `a * b` was tested.
    let behind = "if 2 < b && 0 < a { print_line(a * 2) }";
    let left_out = [
        "one(a * b);",
        "let c = first(5, one(a * b));",
        "let c = W.w(5, one(a * b));",
        "let c = id(Eq(i64, 1, 1), one(a * b));",
        "let c = hidden(a * b, 5);",
        "ghost let c = a * b;",
        "let h = if a * b < 5 { one(1) } else { one(2) };",
        "let h: Eq(i64, 1, 1) = { let c = a * b; one(c) };",
        "let c = if 1 < 2 { 5 } else { a * b };",
        "let c = 2 < 1 && a * b < 5;",
        "let g = fn(x: i64) => x + (a * b);",
        "let c = loop (i: i64 = 0, h: Eq(i64, 1, 1) = one(a * b)) -> i64 { if i >= 3 { break(i) } else { continue(i + 1, h) } };",
        "let c = Eq.elim(i64, 1, 1, fn(y: i64, h: Eq(i64, 1, y)) => i64, one(a * b), a);",
    ];
    let procs: Vec<String> = left_out.iter().enumerate().map(|(i, t)| format!("proc f{i}(a: i64, b: i64) {{ {t} {behind} }}\n")).collect();
    let (big, hundred) = ("4611686018427387900", 100);
    let calls: Vec<String> = (0..procs.len()).map(|i| format!("f{i}(a, b); ")).collect();
    let all = format!(
        "{more}{}proc main() {{ let a = {big}; let b = {hundred}; {}given(Eq(i64, 1, 1), fn(x) => one(x), a, b); let h = proves(a, b); print_line(7) }}",
        procs.concat(),
        calls.concat()
    );
    let out = everywhere("tested-left-out", &all);
    let printed = "9223372036854775800\n".repeat(procs.len() + 1);
    assert_eq!((out.stdout, out.status), (format!("{printed}1\n7\n"), Some(0)), "{}", out.stderr);

    // What is computed although nobody uses it, and where the program ends: the text at the place that is named.
    for (name, statement, at) in [
        ("unused", "let c = a * b;", "a * b"),
        ("unit", "unit(a * b);", "a * b"),
        ("field", "let c = P.mk(a * b, 5).y;", "a * b"),
        ("binder", "let c = match P.mk(a * b, 5) { mk(x, y) => y };", "a * b"),
        ("constant", "let c = if 1 < 2 { a * b } else { 5 };", "a * b"),
        ("id", "let c = id(i64, a * b);", "a * b"),
        ("block", "let c = { let d = a * b; let h = one(d); 5 };", "a * b"),
        ("call", "let c = boom(a) +% a * b;", "x * 4"),
        ("calls", "let c = calls(a) +% a * b;", "x * 4"),
        ("arguments", "two(boom(a), a * b);", "x * 4"),
        ("in-front", "two(a * b, boom(a));", "a * b"),
        ("call-in-sum", "let c = boom(a) + b;", "x * 4"),
        ("proof-first", "let c = last(one(b * a), a * b);", "a * b"),
        ("loop", "loop (x: i64 = boom(a), y: i64 = a * b) -> Unit { if 2 < b && 0 < a { print_line(a * 2); break(Unit.unit) } else { continue(0, y) } }", "x * 4"),
        ("loop-in-front", "loop (y: i64 = a * b, x: i64 = boom(a)) -> Unit { if 2 < b && 0 < a { print_line(a * 2); break(Unit.unit) } else { continue(y, 0) } }", "a * b"),
        ("proof-and-call", "let c = W.w(boom(a), one(a * b)).x;", "x * 4"),
    ] {
        // A loop at the end has nothing behind it.
        let behind = if name.starts_with("loop") { "" } else { behind };
        let text = format!("{more}proc f(a: i64, b: i64) {{ {statement} {behind} }}\nproc main() {{ f({big}, {hundred}) }}");
        let out = everywhere(&format!("tested-computed-{name}"), &text);
        let whole = format!("{NEED}{text}");
        let (line, found) = if at == "x * 4" { ("fn boom", whole.find(at)) } else { ("proc f(", whole.rfind(&format!("{statement} "))) };
        let start = whole.rfind(&format!("\n{line}")).expect("the line") + 1;
        let found = found.expect("the sum") + if at == "x * 4" { 0 } else { statement.find(at).expect("the sum") };
        let place = format!("main.vow:{}:{}: the product does not fit", whole[..start].lines().count() + 1, found - start + 1);
        assert_eq!((out.stdout.as_str(), out.status), ("", Some(134)), "{name}: {}", out.stderr);
        assert!(out.stderr.contains(&place), "{name}: not {place}: {}", out.stderr);
    }
}
