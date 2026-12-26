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

/// Elsewhere `compile` is a name like any other.
#[test]
fn the_word_is_a_name() {
    prints("fn compile(n: i64) -> i64 { n + 1 }\nproc main() { let compile = compile(4); print_line(compile); }", "5\n");
}
