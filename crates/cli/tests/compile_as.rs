//! `compile fn` (docs/LANGUAGE.md 5.15): what runs instead of what, and what is refused.

mod common;
use common::*;

const SUM: &str = "
fn sum(n: i64) -> i64 decreases n { if n <= 0 { 0 } else { sum(n - 1) + n } }
fn sum.onto(n: i64, acc: i64) -> i64 decreases n { if n <= 0 { acc } else { sum.onto(n - 1, acc + n) } }
fn sum.onto_is(n: i64, acc: i64) -> Eq(i64, sum.onto(n, acc), sum(n) + acc) { auto }
fn sum.fast(n: i64) -> i64 { sum.onto(n, 0) }
";
const FAST: &str = "compile fn sum.fast_is(n: i64) -> Eq(i64, sum(n), sum.fast(n)) { auto }\n";

fn write(dir: &TempDir, name: &str, text: &str) -> String {
    let file = dir.path(name);
    std::fs::write(&file, text).unwrap();
    file.to_str().unwrap().to_string()
}

fn run(text: &str, more: &[&str]) -> Out {
    let dir = TempDir::new("compile-as");
    vow(&[&["run", &write(&dir, "t.vow", text)], more].concat())
}

fn prints(text: &str, what: &str) {
    for more in [&[][..], &["--no-opt"]] {
        let out = run(text, more);
        assert_eq!((out.status, out.stdout.as_str()), (Some(0), what), "{more:?}\n{text}\n{}", out.stderr);
    }
}

/// Without `compile` the recursion needs more stack than there is. So where this prints, the loop ran.
#[test]
fn the_fast_one_runs() {
    let main = "proc main() { print_line(sum(30_000_000)); }";
    let out = run(&format!("{SUM}{}{main}", FAST.replace("compile ", "")), &["--no-opt"]);
    assert!(out.status != Some(0) && out.stderr.contains("stack"), "{:?} {}", out.status, out.stderr);
    prints(&format!("{SUM}{FAST}{main}"), "450000015000000\n");
}

/// As an argument, below another function, in a constant's place and through a second lemma.
#[test]
fn wherever_it_is_called() {
    let more = "
fn sum.last(n: i64) -> i64 { if n <= 0 { 0 } else { sum.onto(n, 0) } }
compile fn sum.last_is(n: i64) -> Eq(i64, sum.fast(n), sum.last(n)) { auto }
fn twice(ghost T: Type, f: (x: T) -> T, x: T) -> T { f(f(x)) }
proc each(f: (x: i64) -> i64) -> i64 { f(20_000_000) }
proc main() {
  print_line(twice(i64, sum, 5));
  print_line(each(sum));
  print_line(each(fn(x: i64) => sum(x) - 1));
  print_line(sum.fast(4));
}";
    prints(&format!("{SUM}{FAST}{more}"), "120\n200000010000000\n200000009999999\n10\n");
}

/// Types as arguments, a value that is lent, and constructors that nothing but the fast one makes.
#[test]
fn types_and_loans() {
    let text = r#"
type List(T: Type): Own { nil, cons(head: T, tail: List(T)) }
type Way { slow, fast(times: i64) }
fn len(ghost T: Type, a: List(T)) -> i64 { match a { nil => 0, cons(_, r) => len(T, r) + 1 } }
fn len.onto(ghost T: Type, a: List(T), n: i64) -> i64 { match a { nil => n, cons(_, r) => len.onto(T, r, n + 1) } }
fn len.onto_is(ghost T: Type, ghost a: List(T), n: i64) -> Eq(i64, len.onto(T, a, n), len(T, a) + n) { auto }
fn len.way(ghost T: Type, a: List(T), w: Way) -> i64 { match w { slow => len.onto(T, a, 1) - 1, fast(k) => len.onto(T, a, k) } }
fn len.fast(ghost T: Type, a: List(T)) -> i64 { len.way(T, a, Way.fast(0)) }
compile fn len.fast_is(ghost T: Type, ghost a: List(T)) -> Eq(i64, len(T, a), len.fast(T, a)) { auto }

fn first(ref s: Str) -> i64 { if 0 < Str.len(s) { s[0] } else { 0 - 1 } }
fn first.other(ref s: Str) -> i64 { if Str.len(s) <= 0 { 0 - 1 } else { s[0] } }
compile fn first.other_is(ghost s: Str) -> Eq(i64, first(s), first.other(s)) { auto }

proc main() {
  print_line(len(i64, List.cons(1, List.cons(2, List.nil()))));
  print_line(len(Bool, List.cons(true, List.nil())));
  print_line(first("a") + first(""));
}"#;
    prints(text, "2\n1\n96\n");
}

/// The proofs of the second function may name the first, and those of the program are about the first.
#[test]
fn proofs_see_the_first() {
    let text = "
fn sum(n: i64) -> i64 decreases n { if n <= 0 { 0 } else { sum(n - 1) + n } }
fn keep(x: i64, ghost of: i64, ghost same: Eq(i64, x, sum(of))) -> i64 { x }
fn sum.onto(n: i64, acc: i64) -> i64 decreases n { if n <= 0 { acc } else { sum.onto(n - 1, acc + n) } }
fn sum.onto_is(n: i64, acc: i64) -> Eq(i64, sum.onto(n, acc), sum(n) + acc) { auto }
fn sum.fast(n: i64) -> i64 {
  ghost let was = sum(n);
  ghost let same: Eq(i64, sum.onto(n, 0), sum(n)) = auto;
  keep(sum.onto(n, 0), n, same)
}
compile fn sum.fast_is(n: i64) -> Eq(i64, sum(n), sum.fast(n)) { auto }
fn sum_is(n: i64) -> Eq(i64, 2 * sum(n), n * (n + 1)) where 0 <= n { auto }
proc main() { print_line(sum(20_000_000)); }";
    prints(text, "200000010000000\n");
}

/// The lemma stands in another file than both functions, and holds in all files.
#[test]
fn in_another_file() {
    let dir = TempDir::new("compile-as-files");
    write(&dir, "sum.vow", SUM);
    write(&dir, "fast.vow", &format!("import \"sum.vow\";\n{}", FAST.replace("fn sum.", "fn fast.sum_")));
    write(&dir, "use.vow", "import \"sum.vow\";\nproc use.it(n: i64) -> i64 { sum(n) }\n");
    let main = "import \"use.vow\";\nIMPORTproc main() { print_line(use.it(30_000_000)); }\n";
    let slow = vow(&["run", "--no-opt", &write(&dir, "slow.vow", &main.replace("IMPORT", ""))]);
    assert_ne!(slow.status, Some(0), "{}", slow.stdout);
    // Nothing is kept from the program without it, and the second time it comes from the cache.
    let main = write(&dir, "main.vow", &main.replace("IMPORT", "import \"fast.vow\";\n"));
    for _ in 0..2 {
        let out = vow(&["run", "--no-opt", &main]);
        assert_eq!((out.status, out.stdout.as_str()), (Some(0), "450000015000000\n"), "{}", out.stderr);
    }
}

/// An `export` that is replaced keeps its name, and both WebAssembly and the machine call the fast one.
#[test]
fn exports() {
    let dir = TempDir::new("compile-as-export");
    let text = format!("{}{FAST}", SUM.replacen("fn sum(", "export fn sum(", 1));
    let (file, module) = (write(&dir, "t.vow", &text), dir.path("t.wasm"));
    let out = vow(&["build", &file, "--target", "wasm", "--no-opt", "-o", s(&module)]);
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    let script = format!(
        "WebAssembly.instantiate(require('fs').readFileSync({:?}), {{ vow: new Proxy({{}}, {{ get: () => () => 0n }}) }}).then(m => console.log(String(m.instance.exports.sum(30000000n))))",
        s(&module)
    );
    let out = run_cmd(std::process::Command::new("node").args(["-e", &script]), std::time::Duration::from_secs(60));
    assert_eq!(out.stdout, "450000015000000\n", "{}", out.stderr);
}

const REFUSED: &[(&str, &str, &str)] = &[
    ("no equation", "E2720", "compile fn t(n: i64) -> n <= n { auto }"),
    ("not a function", "E2720", "compile fn t(n: i64) -> Eq(i64, n, n) { auto }"),
    ("a sum of two", "E2720", "compile fn t(n: i64) -> Eq(i64, f(n) + 0, g(n)) { auto }"),
    ("a condition", "E2720", "compile fn t(n: i64) -> Eq(i64, f(n), g(n)) where 0 <= n { auto }"),
    ("not for every argument", "E2720", "compile fn t() -> Eq(i64, f(3), g(3)) { auto }"),
    ("one variable for two", "E2720", "compile fn t(a: i64) -> Eq(i64, two(a, a), owt(a, a)) { auto }"),
    ("the other order", "E2720", "compile fn t(a: i64, b: i64) -> Eq(i64, two(a, b), owt(b, a)) { auto }"),
    ("a parameter too many", "E2720", "compile fn t(n: i64, m: i64) -> Eq(i64, f(n), g(n)) { auto }"),
    ("itself", "E2720", "compile fn t(n: i64) -> Eq(i64, f(n), f(n)) { auto }"),
    ("a builtin", "E2720", "compile fn t(a: i64, b: i64) -> Eq(i64, two(a, b), i64.add(a, b)) { auto }"),
    ("a constructor", "E2720", "type W { w(n: i64) }\nfn mk(n: i64) -> W { W.w(n) }\ncompile fn t(n: i64) -> Eq(W, mk(n), W.w(n)) { auto }"),
    ("a ghost for a value", "E2720", "fn h(ghost n: i64) -> i64 { 7 }\nfn k(n: i64) -> i64 { 7 }\ncompile fn t(n: i64) -> Eq(i64, k(n), h(n)) { auto }"),
    ("lent and given", "E2720", "fn h(ref s: Str) -> i64 { 7 }\nfn k(s: Str) -> i64 { Str.drop(s); 7 }\ncompile fn t(ghost s: Str) -> Eq(i64, k(s), h(s)) { auto }"),
    ("not equal", "E2035", "fn h(n: i64) -> i64 { n + 2 }\ncompile fn t(n: i64) -> Eq(i64, f(n), h(n)) { auto }"),
    ("equal but for one", "E2035", "fn h(n: i64) -> i64 { if n == 77777 { 0 } else { n + 1 } }\ncompile fn t(n: i64) -> Eq(i64, f(n), h(n)) { auto }"),
    ("no proof", "E2001", "compile fn t(n: i64) -> Eq(i64, f(n), g(n)) { ? }"),
    ("not a proc", "E0100", "compile proc t(n: i64) -> i64 { n }"),
    ("with export", "E0100", "compile export fn t(n: i64) -> Eq(i64, f(n), g(n)) { auto }"),
    ("in a circle of two", "E3070", "compile fn t(n: i64) -> Eq(i64, f(n), g(n)) { auto }\ncompile fn u(n: i64) -> Eq(i64, g(n), f(n)) { auto }"),
    (
        "through the replacement of what it calls",
        "E3070",
        "fn h(n: i64) -> i64 { n }\nfn h2(n: i64) -> i64 { f(n) - 1 }\nfn k(n: i64) -> i64 { h(n) + 1 }
compile fn t(n: i64) -> Eq(i64, f(n), k(n)) { auto }\ncompile fn u(n: i64) -> Eq(i64, h(n), h2(n)) { auto }",
    ),
    (
        "as an argument",
        "E3070",
        "fn at(f: (x: i64) -> i64, n: i64) -> i64 { f(n) }\nfn h(n: i64) -> i64 { at(f, n) }\ncompile fn t(n: i64) -> Eq(i64, f(n), h(n)) { auto }",
    ),
];

#[test]
fn what_is_refused() {
    let dir = TempDir::new("compile-as-refused");
    for (i, (what, code, text)) in REFUSED.iter().enumerate() {
        let text = format!(
            "fn f(n: i64) -> i64 {{ n + 1 }}\nfn g(n: i64) -> i64 {{ 1 + n }}\nfn two(a: i64, b: i64) -> i64 {{ a + b }}
fn owt(a: i64, b: i64) -> i64 {{ b + a }}\n{text}\nproc main() {{ print_line(f(1) + two(1, 2)); }}\n"
        );
        let file = write(&dir, &format!("t{i}.vow"), &text);
        for command in ["check", "run"] {
            let out = vow(&[command, &file]);
            assert!(out.status != Some(0) && out.stderr.contains(&format!("error[{code}]")), "{what}, {command}:\n{text}\n{}", out.stderr);
        }
    }
}

/// `{name}` for a type `T` without a function, if `s` is there while the function that `k` gets is used.
fn keeps(name: &str, kept: bool) -> String {
    let (last, borrowed) = if kept { ("Str.drop(s); use(r)", "Str.len(s)") } else { ("use(r)", "m") };
    let first = if kept { "" } else { "let m = Str.len(s); Str.drop(s); " };
    format!(
        "fn {name}(ghost T: Type, k: (f: (n: i64) -> i64) -> T, use: (x: T) -> i64) -> i64 {{
  let s = Str.clone(\"7\"); {first}let r = k(fn(n: i64) => {borrowed} + n); {last}
}}\n"
    )
}

/// The lemma that `from` and `to` of [`keeps`] are the same.
fn same(name: &str, from: &str, to: &str) -> String {
    format!(
        "compile fn {name}(ghost T: Type, k: (f: (n: i64) -> i64) -> T, use: (x: T) -> i64) -> Eq(i64, {from}(T, k, use), {to}(T, k, use)) {{
  refl(i64, {from}(T, k, use))
}}\n"
    )
}

/// Callers are asked for what the function that they name needs of its types (7.2, rule 9), so the one that runs must not need more.
#[test]
fn what_the_second_needs_of_its_types() {
    let call = "proc main() { print_line(CALL); }\n";
    let (slow, fast) = (keeps("slow", false), keeps("fast", true));
    let out = run(
        &format!(
            "{slow}{fast}{}{}",
            same("fast_is", "slow", "fast"),
            call.replace("CALL", "slow((n: i64) -> i64, fn(f) => f, fn(f) => f(1))")
        ),
        &[],
    );
    let says = "`fast` is right only where `T` has no function in it (7.2, rule 9), and callers of `slow` are not asked for that";
    assert!(out.stderr.contains("error[E2720]") && out.stderr.contains(says), "{}", out.stderr);
    // The other way round, and with two that need the same, callers are asked.
    let back = format!("{slow}{fast}{}", same("slow_is", "fast", "slow"));
    prints(&format!("{back}{}", call.replace("CALL", "fast(i64, fn(f) => f(1), fn(x) => x)")), "2\n");
    let two = format!("{fast}{}{}", keeps("other", true), same("other_is", "fast", "other"));
    prints(&format!("{two}{}", call.replace("CALL", "fast(i64, fn(f) => f(1), fn(x) => x)")), "2\n");
    for text in [back, two] {
        let out = run(&format!("{text}{}", call.replace("CALL", "fast((n: i64) -> i64, fn(f) => f, fn(f) => f(1))")), &[]);
        assert!(out.stderr.contains("error[E2509]") && out.stderr.contains("`fast` is right only where"), "{}", out.stderr);
    }
}

/// The same for what it keeps of the functions that it is given.
#[test]
fn what_the_second_keeps() {
    let both = "type Box { box(f: (n: i64) -> i64) }
fn stores(f: (n: i64) -> i64) -> i64 { match Box.box(f) { box(g) => g(1) } }
fn asks(f: (n: i64) -> i64) -> i64 { f(1) }\n";
    let lemma =
        |from: &str, to: &str| format!("compile fn is(f: (n: i64) -> i64) -> Eq(i64, {from}(f), {to}(f)) {{ refl(i64, asks(f)) }}\n");
    let call = |name: &str, f: &str| format!("proc main() {{ let s = Str.clone(\"7\"); print_line({name}({f})); Str.drop(s); }}\n");
    let (borrows, plain) = ("fn(n: i64) => n + Str.len(s)", "fn(n: i64) => n + 1");
    let dir = TempDir::new("compile-as-keeps");
    let check = |text: String| vow(&["check", &write(&dir, "t.vow", &text)]);
    for f in [borrows, plain] {
        let out = check(format!("{both}{}{}", lemma("asks", "stores"), call("asks", f)));
        assert!(out.stderr.contains("error[E2720]"), "{}", out.stderr);
    }
    // The other way round a caller of `stores` is asked for more than what runs needs.
    let out = check(format!("{both}{}{}", lemma("stores", "asks"), call("stores", plain)));
    assert_eq!(out.status, Some(0), "{}", out.stderr);
    let out = check(format!("{both}{}{}", lemma("stores", "asks"), call("stores", borrows)));
    assert!(out.stderr.contains("error[E2521]"), "{}", out.stderr);
}

/// The same where the second function is in another package, and the caller in a third. What was found of them comes from the cache then.
#[test]
fn what_the_second_needs_in_another_package() {
    let dir = TempDir::new("compile-as-needs");
    put(&dir, "a/vow.pkg", "package a\nversion 0.1.0\n");
    put(&dir, "a/a.vow", &format!("{}{}", keeps("a.fast", true), keeps("a.slow", false)));
    put(&dir, "b/vow.pkg", "package b\nversion 0.1.0\ndep a path \"../a\"\n");
    put(&dir, "app/vow.pkg", "package app\nversion 0.1.0\ndep b path \"../b\"\n");
    let b = |kept: bool, other: &str| format!("import \"pkg:a/a.vow\";\n{}{}", keeps("b.own", kept), same("b.own_is", "b.own", other));
    let app = |call: &str| format!("import \"pkg:b/b.vow\";\nproc main() {{ print_line(b.own({call})); }}\n");
    let (function, number) = ("(n: i64) -> i64, fn(f) => f, fn(f) => f(1)", "i64, fn(f) => f(1), fn(x) => x");
    put(&dir, "b/b.vow", &b(false, "a.fast"));
    put(&dir, "app/main.vow", &app(number));
    for package in ["b", "app"] {
        assert_eq!(vow_at(&dir, package, &["fetch"]).status, Some(0));
    }
    let refused = |package: &str, file: &str, code: &str, says: &str| {
        for _ in 0..2 {
            let out = vow_at(&dir, package, &["check", file]);
            assert!(out.stderr.contains(&format!("error[{code}]")) && out.stderr.contains(says), "{package}: {}{}", out.stdout, out.stderr);
        }
    };
    let says = "`a.fast` is right only where `T` has no function in it (7.2, rule 9), and callers of `b.own` are not asked for that";
    refused("b", "b.vow", "E2720", says);
    refused("app", "main.vow", "E2720", says);
    // Callers in a third package are asked for what both need, or for what only the one needs that they name.
    for other in ["a.fast", "a.slow"] {
        put(&dir, "b/b.vow", &b(true, other));
        put(&dir, "app/main.vow", &app(function));
        refused("app", "main.vow", "E2509", "`b.own` is right only where a `T` has no function in it");
        put(&dir, "app/main.vow", &app(number));
        let out = vow_at(&dir, "app", &["run", "main.vow"]);
        assert_eq!((out.status, out.stdout.as_str()), (Some(0), "2\n"), "{other}: {}", out.stderr);
    }
}

/// The type in the statement is that of the numbers in the results.
#[test]
fn results_with_a_condition() {
    let text = "type S = i64 where self in 0..=9\nfn a(n: i64) -> S { 3 }\nfn b(n: i64) -> S { 1 + 2 }
compile fn t(n: i64) -> Eq(TYPE, a(n), b(n)) { auto }\nproc main() { print_line(a(1)); }";
    prints(&text.replace("TYPE", "S"), "3\n");
    let out = run(&text.replace("TYPE", "i64"), &[]);
    let says = "the type in `Eq` has to be that of the results: `Eq(S, a(n), b(n))`";
    assert!(out.stderr.contains("error[E2720]") && out.stderr.contains(says), "{}", out.stderr);
    // Here another type in the statement would not help.
    let out = run(&text.replace("TYPE", "i64").replace("fn b(n: i64) -> S", "fn b(n: i64) -> i64"), &[]);
    assert!(out.stderr.contains("error[E2720]") && !out.stderr.contains(says), "{}", out.stderr);
}

/// A condition can be a `ghost` parameter of all three.
#[test]
fn a_condition_as_a_parameter() {
    let text = "
fn f(n: i64, ghost h: 0 <= n) -> i64 { if n < 0 { 7 } else { n } }
fn g(n: i64, ghost h: 0 <= n) -> i64 { n }
compile fn g_is(n: i64, ghost h: 0 <= n) -> Eq(i64, f(n, h), g(n, h)) { auto }
proc main() { print_line(f(5, auto)); }";
    prints(text, "5\n");
}

const ABS: &str = "fn my.abs(a: i64) -> i64 { if a < 0 { 0 -% a } else { a } }\n";
const LEAST: &str = "proc main() { print_line(my.abs(-9223372036854775808)); }\n";

/// Where the first function gives a number for every argument, the second must not end the program.
#[test]
fn what_can_end_the_program() {
    let is = "compile fn my.other_is(a: i64) -> Eq(i64, my.abs(a), my.other(a)) { auto }\n";
    let refused = [
        // Itself, through another function, in a lambda, with the name of the operation, and in an instance.
        ("fn my.other(a: i64) -> i64 { if a < 0 { 0 - a } else { a } }", "my.other"),
        ("fn less(a: i64) -> i64 { 0 - a }\nfn my.other(a: i64) -> i64 { if a < 0 { less(a) } else { a } }", "less"),
        ("fn at(f: (x: i64) -> i64, a: i64) -> i64 { f(a) }\nfn my.other(a: i64) -> i64 { if a < 0 { at(fn(x: i64) => 0 - x, a) } else { a } }", "my.other"),
        ("fn my.other(a: i64) -> i64 { if a < 0 { i64.sub_or_stop(0, a) } else { a } }", "my.other"),
        (
            "interface Less(T: Type) { fn less(a: T) -> T; }\ninstance Less(i64) { fn less(a) { 0 - a } }
fn at(ghost T: Type, a: T) -> T where T: Less { Less.less(a) }\nfn my.other(a: i64) -> i64 { if a < 0 { at(a) } else { a } }",
            "i64.Less.less",
        ),
    ];
    for (other, at) in refused {
        let out = run(&format!("{ABS}{other}\n{is}{LEAST}"), &[]);
        let says = format!("`my.other` can end the program where `my.abs` cannot: a sum of `{at}` may not fit");
        assert!(out.stderr.contains("error[E3072]") && out.stderr.contains(&says), "{other}\n{}", out.stderr);
        assert_eq!(out.stdout, "");
    }
    let allowed = [
        "fn my.other(a: i64) -> i64 { if a < 0 { 0 -% a } else { a } }",
        // The sum is proved to fit.
        "fn my.other(a: i64) -> i64 { if a == -9223372036854775808 { a } else if a < 0 { 0 - a } else { a } }",
        // It is only there for a proof.
        "fn my.other(a: i64) -> i64 { ghost let b = 0 - a; if a < 0 { 0 -% a } else { a } }",
    ];
    for other in allowed {
        prints(&format!("{ABS}{other}\n{is}{LEAST}"), "-9223372036854775808\n");
    }
    // Here both can, but it is not the sum of the first that ends it.
    let both =
        "fn my.abs(a: i64) -> i64 { if a < 0 { 0 - a } else { a } }\nfn my.other(a: i64) -> i64 { if 0 <= a { a } else { 0 - a } }\n";
    let out = run(&format!("{both}{is}{LEAST}"), &[]);
    assert!(out.status != Some(0) && out.stderr.contains("t.vow:2:53: the difference does not fit"), "{}", out.stderr);
}

/// What a function does because of another replacement does not excuse one: each is compared as it is written.
#[test]
fn replacements_do_not_excuse_each_other() {
    let text = "
rec {
  fn a(n: i64) -> i64 decreases n { if n <= 0 { 0 } else { b(n - 1) } }
  fn b(n: i64) -> i64 decreases n { if n <= 0 { 0 } else { a(n - 1) } }
}
fn none(n: i64) -> i64 { let m = n + n; 0 }
fn a2(n: i64) -> i64 { none(n) }
fn b2(n: i64) -> i64 { none(n) }
rec {
  fn a_is(n: i64) -> Eq(i64, a(n), 0) decreases n { if n <= 0 { auto } else { b_is(n - 1); auto } }
  fn b_is(n: i64) -> Eq(i64, b(n), 0) decreases n { if n <= 0 { auto } else { a_is(n - 1); auto } }
}
compile fn a2_is(n: i64) -> Eq(i64, a(n), a2(n)) { a_is(n); auto }
compile fn b2_is(n: i64) -> Eq(i64, b(n), b2(n)) { b_is(n); auto }
proc main() { print_line(a(1) + b(1)); }";
    let out = run(text, &[]);
    assert_eq!(out.stderr.matches("error[E3072]").count(), 2, "{}", out.stderr);
}

/// `vow` in `dir`, with the cache there.
fn vow_at(dir: &TempDir, at: &str, args: &[&str]) -> Out {
    run_cmd(std::process::Command::new(vow_bin()).args(args).current_dir(dir.path(at)), std::time::Duration::from_secs(120))
}

fn put(dir: &TempDir, name: &str, text: &str) {
    let file = dir.path(name);
    std::fs::create_dir_all(file.parent().unwrap()).unwrap();
    std::fs::write(file, text).unwrap();
}

/// A file that is imported for something else does not change what the library does.
#[test]
fn functions_of_the_library() {
    let main = "import \"lib.vow\";\nproc main() { print_line(lib.one() + std.abs(-9223372036854775808)); }\n";
    for (minus, codes) in [("-", &["E3071", "E3072"][..]), ("-%", &["E3071"])] {
        let dir = TempDir::new("compile-as-library");
        let lib = format!(
            "fn lib.one() -> i64 {{ 0 }}\nfn lib.abs(a: i64) -> i64 {{ if a < 0 {{ 0 {minus} a }} else {{ a }} }}
compile fn lib.abs_is(a: i64) -> Eq(i64, std.abs(a), lib.abs(a)) {{ auto }}\n"
        );
        put(&dir, "lib.vow", &lib);
        put(&dir, "main.vow", main);
        // The second time from the cache.
        for command in ["check", "run", "check", "run"] {
            let out = vow_at(&dir, "", &[command, "main.vow"]);
            assert!(out.status != Some(0) && out.stdout.is_empty(), "{}", out.stdout);
            assert_eq!(out.stderr.matches("error[").count(), codes.len(), "{}", out.stderr);
            assert!(codes.iter().all(|c| out.stderr.contains(&format!("error[{c}]"))), "{}", out.stderr);
            assert!(out.stderr.contains("`lib.abs_is` replaces `std.abs`, which belongs to the library"), "{}", out.stderr);
        }
    }
}

/// Each package replaces its own functions, for all that use it, and nobody else's.
#[test]
fn functions_of_packages() {
    for own in ["", "overflow prove\n", "overflow wrap\n"] {
        let dir = TempDir::new("compile-as-packages");
        let lib = "fn lib.abs(a: i64) -> i64 { if a < 0 { 0 -% a } else { a } }\nfn lib.slow(n: i64) -> i64 decreases n { if n <= 0 { 0 } else { lib.slow(n - 1) +% 1 } }
fn lib.fast(n: i64) -> i64 { if n <= 0 { 0 } else { n } }\nfn lib.same(n: i64) -> Eq(i64, lib.slow(n), lib.fast(n)) decreases n { if n <= 0 { auto } else { lib.same(n - 1); auto } }
compile fn lib.fast_is(n: i64) -> Eq(i64, lib.slow(n), lib.fast(n)) { lib.same(n); auto }\n";
        put(&dir, "lib/vow.pkg", &format!("package lib\nversion 0.1.0\n{own}"));
        put(&dir, "lib/lib.vow", lib);
        put(&dir, "app/vow.pkg", &format!("package app\nversion 0.1.0\n{own}dep lib path \"../lib\"\n"));
        assert_eq!(vow_at(&dir, "app", &["fetch"]).status, Some(0));
        let main =
            "import \"pkg:lib/lib.vow\";\nproc main() { print_line(lib.slow(30_000_000)); print_line(std.abs(-9223372036854775808)); }\n";
        put(&dir, "app/main.vow", main);
        let out = vow_at(&dir, "app", &["run", "--no-opt", "main.vow"]);
        assert_eq!((out.status, out.stdout.as_str()), (Some(0), "30000000\n-9223372036854775808\n"), "{own}{}", out.stderr);
        // The program replaces a function of the package.
        let mine = "fn app.abs(a: i64) -> i64 { if 0 <= a { a } else { 0 -% a } }\ncompile fn app.abs_is(a: i64) -> Eq(i64, lib.abs(a), app.abs(a)) { auto }\n";
        put(&dir, "app/main.vow", &format!("{main}{mine}"));
        let out = vow_at(&dir, "app", &["check", "main.vow"]);
        assert!(
            out.stderr.contains("error[E3071]") && out.stderr.contains("`lib.abs`, which belongs to package `lib`"),
            "{own}{}",
            out.stderr
        );
        // The package replaces one of the library, and has a sum that can end a program whatever its manifest says.
        let theirs = "fn lib.other(a: i64) -> i64 { if a < 0 { i64.sub_or_stop(0, a) } else { a } }\ncompile fn lib.other_is(a: i64) -> Eq(i64, std.abs(a), lib.other(a)) { auto }\n";
        put(&dir, "app/main.vow", main);
        put(&dir, "lib/lib.vow", &format!("{lib}{theirs}"));
        let out = vow_at(&dir, "app", &["run", "main.vow"]);
        assert!(out.stdout.is_empty() && out.stderr.contains("error[E3071]") && out.stderr.contains("error[E3072]"), "{own}{}", out.stderr);
        // It replaces its own function with that.
        put(&dir, "lib/lib.vow", &format!("{lib}{}", theirs.replace("std.abs", "lib.abs")));
        let out = vow_at(&dir, "app", &["run", "main.vow"]);
        assert!(!out.stderr.contains("error[E3071]") && out.stderr.contains("error[E3072]"), "{own}{}", out.stderr);
    }
}

/// `vow check` tells what runs instead of what: of the program, of each package, and in JSON also of the library. Kept or checked now, it
/// is the same.
#[test]
fn the_reader_sees_them() {
    let dir = TempDir::new("compile-as-listed");
    let own = format!("{SUM}{FAST}proc main() {{ print_line(sum(3)); }}\n");
    put(&dir, "app/main.vow", &own);
    let listed = "\nreplaced by `compile fn` of the program: 1 function\n  sum runs as sum.fast (sum.fast_is)\n";
    for _ in 0..3 {
        let out = vow_at(&dir, "app", &["check", "main.vow"]);
        assert!(out.status == Some(0) && out.stdout.ends_with(listed), "{}{}", out.stdout, out.stderr);
        // Something else changes, so that the file with the lemma is not checked again.
        put(&dir, "app/more.vow", "fn more() -> i64 { 1 }\n");
        put(&dir, "app/main.vow", "import \"own.vow\";\nimport \"more.vow\";\nproc main() { print_line(sum(more())); }\n");
        put(&dir, "app/own.vow", &format!("{SUM}{FAST}"));
    }
    let out = vow_at(&dir, "app", &["build", "main.vow", "-o", "main"]);
    let count = "\nreplaced by `compile fn` of the program: 1 function, which `vow check` lists\n";
    assert!(out.status == Some(0) && out.stdout.contains(count) && !out.stdout.contains("sum runs as"), "{}{}", out.stdout, out.stderr);
    let json = vow_at(&dir, "app", &["check", "--json", "main.vow"]).stdout;
    let mine = "{\"package\":\"\",\"name\":\"sum\",\"runs\":\"sum.fast\",\"lemma\":\"sum.fast_is\",\"file\":\"";
    assert!(json.contains(mine) && json.contains("own.vow\",\"line\":6}"), "{json}");
    // In a row of lemmas the last function runs, for each of those before it.
    let row = "fn sum.last(n: i64) -> i64 { if n <= 0 { 0 } else { sum.onto(n, 0) } }\n\
        compile fn sum.last_is(n: i64) -> Eq(i64, sum.fast(n), sum.last(n)) { auto }\nproc main() { print_line(sum(3)); }\n";
    put(&dir, "app/main.vow", &format!("{SUM}{FAST}{row}"));
    let out = vow_at(&dir, "app", &["check", "main.vow"]);
    let both = "program: 2 functions\n  sum runs as sum.last (sum.fast_is)\n  sum.fast runs as sum.last (sum.last_is)\n";
    assert!(out.status == Some(0) && out.stdout.ends_with(both), "{}{}", out.stdout, out.stderr);
    // Without a `compile fn` there is no line, and JSON has those of the parts of the library that the program loads.
    put(&dir, "app/main.vow", "proc main() { print_line(std.Ord.le(\"a\", \"b\")); }\n");
    let out = vow_at(&dir, "app", &["check", "main.vow"]);
    assert!(out.status == Some(0) && !out.stdout.contains("replaced"), "{}", out.stdout);
    let json = vow_at(&dir, "app", &["check", "--json", "main.vow"]).stdout;
    assert!(json.contains("{\"package\":\"std\",\"name\":\"std.le_str\",") && !json.contains("\"package\":\"\""), "{json}");
    // Those of a package, for a program that has one, too.
    put(&dir, "lib/vow.pkg", "package lib\nversion 0.1.0\n");
    let slow = SUM.replace("sum", "lib.sum");
    put(&dir, "lib/lib.vow", &format!("{slow}{}", FAST.replace("sum", "lib.sum")));
    put(&dir, "app/vow.pkg", "package app\nversion 0.1.0\ndep lib path \"../lib\"\n");
    let app = format!("{}{}", SUM.replace("sum", "app.sum"), FAST.replace("sum", "app.sum"));
    put(&dir, "app/main.vow", &format!("import \"pkg:lib/lib.vow\";\n{app}proc main() {{ print_line(lib.sum(3)); }}\n"));
    assert_eq!(vow_at(&dir, "app", &["fetch"]).status, Some(0));
    let both = "\nreplaced by `compile fn` of package app: 1 function\n  app.sum runs as app.sum.fast (app.sum.fast_is)\nreplaced by `compile fn` of package lib: 1 function\n  lib.sum runs as lib.sum.fast (lib.sum.fast_is)\n";
    let out = vow_at(&dir, "app", &["check", "main.vow"]);
    assert!(out.status == Some(0) && out.stdout.ends_with(both), "{}{}", out.stdout, out.stderr);
}

/// The file with the lemma stays as it is, and what it is about changes. The cache knows the lemma, and hides nothing.
#[test]
fn the_cache_hides_nothing() {
    let dir = TempDir::new("compile-as-cache");
    let refused = |code: &str| {
        for command in ["check", "run"] {
            let out = vow_at(&dir, "app", &[command, "main.vow"]);
            assert!(
                out.status != Some(0) && out.stdout.is_empty() && out.stderr.contains(&format!("error[{code}]")),
                "{code}: {}",
                out.stderr
            );
        }
    };
    let good = || {
        let out = vow_at(&dir, "app", &["run", "main.vow"]);
        assert_eq!((out.status, out.stdout.as_str()), (Some(0), "-9223372036854775808\n"), "{}", out.stderr);
    };
    let other = "fn my.other(a: i64) -> i64 { if 0 <= a { a } else { 0 -% a } }\n";
    let main = format!(
        "import \"abs.vow\";\nimport \"other.vow\";\ncompile fn my.is(a: i64) -> Eq(i64, my.abs(a), my.other(a)) {{ auto }}\n{LEAST}"
    );
    put(&dir, "app/main.vow", &main);
    put(&dir, "app/abs.vow", ABS);
    put(&dir, "app/other.vow", other);
    good();
    // The second function, and back.
    put(&dir, "app/other.vow", &other.replace("-%", "-"));
    refused("E3072");
    // Both can end the program, and then the first cannot again.
    put(&dir, "app/abs.vow", &ABS.replace("-%", "-"));
    let out = vow_at(&dir, "app", &["run", "main.vow"]);
    assert!(out.stderr.contains("other.vow:1:53: the difference does not fit"), "{}", out.stderr);
    put(&dir, "app/abs.vow", ABS);
    refused("E3072");
    put(&dir, "app/other.vow", other);
    good();
    // The first function moves into a package.
    put(&dir, "app/vow.pkg", "package app\nversion 0.1.0\ndep my path \"../my\"\n");
    put(&dir, "app/abs.vow", "import \"pkg:my/abs.vow\";\n");
    put(&dir, "app/other.vow", "import \"pkg:my/other.vow\";\n");
    put(&dir, "my/vow.pkg", "package my\nversion 0.1.0\n");
    put(&dir, "my/abs.vow", ABS);
    put(&dir, "my/other.vow", other);
    assert_eq!(vow_at(&dir, "app", &["fetch"]).status, Some(0));
    refused("E3071");
    // Nothing but the manifest changes, and with it what `-` does.
    let lemma = "import \"abs.vow\";\nimport \"other.vow\";\ncompile fn my.is(a: i64) -> Eq(i64, my.abs(a), my.other(a)) { auto }\n";
    put(&dir, "my/is.vow", lemma);
    put(&dir, "my/other.vow", &other.replace("-%", "-"));
    put(&dir, "my/vow.pkg", "package my\nversion 0.1.0\noverflow wrap\n");
    put(&dir, "app/main.vow", &format!("import \"pkg:my/is.vow\";\n{}", LEAST));
    good();
    put(&dir, "my/vow.pkg", "package my\nversion 0.1.0\noverflow trap\n");
    refused("E3072");
}

/// Elsewhere `compile` is a name like any other.
#[test]
fn the_word_is_a_name() {
    prints("fn compile(n: i64) -> i64 { n + 1 }\nproc main() { let compile = compile(4); print_line(compile); }", "5\n");
}
