//! The front end never panics: random token soup, random bytes, every truncation of the
//! fixtures, and pathologically deep or long inputs.

mod common;
use vow_syntax::{parse_file, Globals, ParseOptions, MAX_NESTING};

/// A small deterministic generator (xorshift64*), so failures reproduce.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

const VOCAB: &[&str] = &[
    "type",
    "fn",
    "proc",
    "axiom",
    "ghost",
    "let",
    "match",
    "with",
    "as",
    "returns",
    "if",
    "else",
    "true",
    "false",
    "Type",
    "(",
    ")",
    "{",
    "}",
    ",",
    ";",
    ":",
    ".",
    "->",
    "=>",
    "=",
    "==",
    "<",
    "<=",
    ">",
    ">=",
    "+",
    "-",
    "*",
    "?",
    "x",
    "y",
    "_",
    "Nat",
    "zero",
    "succ",
    "i64",
    "i64.add",
    "io.print_i64",
    "Eq",
    "refl",
    "Eq.elim",
    "p",
    "f",
    "0",
    "1",
    "42",
    "9223372036854775808",
    "1_0",
    "1__",
    "Bool",
    "Unit.unit",
    "//c\n",
    "\n",
    "$",
    "é",
    "\u{0}",
    "Own",
    "ref",
    "loop",
    "continue",
    "break",
    "auto",
    "import",
    "extern",
    "export",
    "builtin",
    "decreases",
    "\"a.vow\"",
    "\"\\n\\x41\"",
    "\"",
    "\"\\q\"",
    "\"\\x4\"",
    "\"\\",
    "\"é",
    "Str",
    "Array",
    "Array.get",
    "Str.drop",
    "io.print_str",
    "rec",
    "derive",
    "par",
    "spawn",
];

const PRELUDE: &str =
    "type Nat { zero, succ(n: Nat) } proc p(x: i64) -> i64 { x } fn f(x: i64) -> i64 { x }\n";

/// Runs every entry point on `src`: as a library with builtins allowed, as a user file
/// after the standard library with restricted visibility, and `imports`.
fn run(src: &str) {
    let mut globals = Globals::with_builtins();
    let _ = parse_file(&mut globals, 0, src, &ParseOptions::default());
    let mut globals = Globals::with_builtins();
    let lib = ParseOptions {
        allow_builtin: true,
        visible: None,
    };
    let _ = parse_file(&mut globals, 0, src, &lib);
    let imports = vow_syntax::imports(0, src);
    // Whatever follows its import section, a text imports the same.
    let section = vow_syntax::import_section(src);
    let other = vow_syntax::imports(0, &format!("{section}\nfn f() -> i64 {{ 1 }} import \"other.vow\";"));
    assert_eq!(imports.as_ref().ok(), other.as_ref().ok(), "{src}");
    assert_eq!(section, vow_syntax::import_section(section), "{src}");
}

/// Like [`run`], with the standard library loaded and only it visible.
fn run_std(globals: &Globals, src: &str) {
    let visible: std::collections::HashSet<u32> = [0].into();
    let options = ParseOptions {
        allow_builtin: false,
        visible: Some(&visible),
    };
    let _ = parse_file(&mut globals.clone(), 1, src, &options);
}

#[test]
fn random_token_soup() {
    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
    for i in 0..3000 {
        let len = rng.below(80);
        let mut src = String::new();
        if i % 2 == 0 {
            src.push_str(PRELUDE);
            src.push_str(
                [
                    "fn t(x: i64) -> i64 { ",
                    "proc t(n: Nat) -> i64 { ",
                    "type T { ",
                ][rng.below(3)],
            );
        }
        for _ in 0..len {
            src.push_str(VOCAB[rng.below(VOCAB.len())]);
            src.push(' ');
        }
        run(&src);
    }
}

#[test]
fn random_v1_token_soup() {
    // Version 1 forms inside a proc body, after the standard library.
    let globals = common::std_globals();
    let mut rng = Rng(0xD1B5_4A32_D192_ED03);
    let starts = [
        "proc t(n: i64, ref s: Str) -> i64 { loop (i: i64 = 0, ghost h: Eq(Bool, 0 <= i, true) = auto) -> i64 { ",
        "proc t(n: i64) -> i64 { ",
        "fn t(n: i64) -> i64 decreases n { ",
        "import \"",
        "builtin type ",
        "extern proc e(",
        "rec { ",
        "rec { proc a() -> i64 { 1 } ",
        "type T { a(x: i64) } derive (",
    ];
    for i in 0..4500 {
        let mut src = starts[i % starts.len()].to_string();
        for _ in 0..rng.below(60) {
            src.push_str(VOCAB[rng.below(VOCAB.len())]);
            src.push(' ');
        }
        run(&src);
        run_std(&globals, &src);
    }
}

#[test]
fn random_bytes() {
    let mut rng = Rng(12345);
    for _ in 0..1000 {
        let len = rng.below(200);
        let bytes: Vec<u8> = (0..len)
            .map(|_| {
                // Bias towards ASCII punctuation and letters so the parser gets exercised.
                if rng.below(4) == 0 {
                    rng.next() as u8
                } else {
                    b"(){},;:.-=><+*?_ab01 \n"[rng.below(22)]
                }
            })
            .collect();
        run(&String::from_utf8_lossy(&bytes));
    }
}

/// Every file under `tests/fixtures`, recursively, plus the standard library.
fn fixture_sources() -> Vec<String> {
    fn walk(dir: &std::path::Path, out: &mut Vec<String>) {
        for entry in std::fs::read_dir(dir).expect("fixtures") {
            let path = entry.expect("entry").path();
            if path.is_dir() {
                walk(&path, out);
            } else {
                out.push(std::fs::read_to_string(&path).expect("read"));
            }
        }
    }
    let mut out = vec![common::STD.to_string()];
    walk(
        &std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures"),
        &mut out,
    );
    out
}

#[test]
fn every_truncation_of_every_fixture() {
    let mut count = 0;
    for src in fixture_sources() {
        for cut in (0..src.len()).filter(|i| src.is_char_boundary(*i)) {
            run(&src[..cut]);
            count += 1;
        }
    }
    assert!(count > 3000);
}

#[test]
fn mutated_fixtures() {
    // Delete or duplicate one token-sized chunk of each fixture at many positions.
    let mut rng = Rng(777);
    for src in fixture_sources() {
        let bytes = src.as_bytes();
        for _ in 0..300 {
            let at = rng.below(bytes.len());
            let len = rng.below(8);
            let end = (at + len).min(bytes.len());
            let mut m = bytes[..at].to_vec();
            if rng.below(2) == 0 {
                m.extend_from_slice(&bytes[at..end]);
                m.extend_from_slice(&bytes[at..end]);
            }
            m.extend_from_slice(&bytes[end..]);
            run(&String::from_utf8_lossy(&m));
        }
    }
}

fn deep_error(src: &str) {
    let mut globals = Globals::with_builtins();
    let diags = parse_file(&mut globals, 0, src, &ParseOptions::default()).expect_err("too deep");
    assert!(
        diags.iter().any(|d| d.code == "E0103"),
        "{}",
        common::render(&diags)
    );
}

/// Runs `f` with a sixteenth of the smallest stack that the compiler gives itself
/// (`vow_core::stack`, 64 MiB), to show that the limits leave headroom. How much a level takes is up
/// to rustc; the most is on ARM64 Linux, 2.3 MiB for all of them in a build for tests, more than the
/// thread of a test has.
fn on_a_small_stack(f: fn()) {
    let small = std::thread::Builder::new().stack_size(4 << 20);
    small.spawn(f).unwrap().join().unwrap();
}

#[test]
fn pathological_depth_is_an_error_not_a_crash() {
    on_a_small_stack(pathological_depth);
}

fn pathological_depth() {
    let n = 100_000;
    deep_error(&format!(
        "fn t() -> i64 {{ {}1{} }}",
        "(".repeat(n),
        ")".repeat(n)
    ));
    deep_error(&format!(
        "fn t() -> i64 {{ {}1{} }}",
        "{".repeat(n),
        "}".repeat(n)
    ));
    deep_error(&format!("fn t() -> i64 {{ {}1 }}", "-".repeat(n)));
    deep_error(&format!("fn t() -> i64 {{ {}1 }}", "- ".repeat(n)));
    deep_error(&format!("fn t() -> i64 {{ 1{} }}", " + 1".repeat(n)));
    deep_error(&format!("fn t() -> Type {{ {}i64 }}", "i64 -> ".repeat(n)));
    deep_error(&format!("fn t() -> i64 {{ {}1 }}", "f(".repeat(n)));
    deep_error(&format!("fn t() -> i64 {{ f({}) }}", "1, ".repeat(n)));
    deep_error(&format!("fn t() -> i64 {{ f{} }}", "(1)".repeat(n)));
    deep_error(&format!("fn t() -> i64 {{ {}1 }}", "let x = 1; ".repeat(n)));
    deep_error(&format!(
        "fn t() -> i64 {{ {}1 }}",
        "fn(x: i64) => ".repeat(n)
    ));
    deep_error(&format!(
        "fn t() -> i64 {{ {} 1 }}",
        "if true { 1 } else ".repeat(n)
    ));
    deep_error(&format!(
        "fn t(n: Nat) -> i64 {{ {}1 }}",
        "match n { zero => ".repeat(n)
    ));
    deep_error(&format!(
        "fn t() -> Type {{ {}i64 }}",
        "(x: i64) -> ".repeat(n)
    ));
    // Regression: chains inside chains. Each level is shallow for the parser, but the
    // core term would be hundreds of thousands of levels deep.
    let mut e = "1".to_string();
    for _ in 0..200 {
        e = format!("({e}{})", " + 1".repeat(1800));
    }
    deep_error(&format!("fn t() -> i64 {{ {e} }}"));
    let mut e = "1".to_string();
    for _ in 0..200 {
        e = format!("f({e}{})", ", 1".repeat(1800));
    }
    deep_error(&format!("fn t(f: i64) -> i64 {{ {e} }}"));
    let mut e = "1".to_string();
    for _ in 0..200 {
        e = format!("{{ {}{e} }}", "let x = 1; ".repeat(1800));
    }
    deep_error(&format!("fn t() -> i64 {{ {e} }}"));
    // Regression: wide declarations become deep Pi chains and constructor applications
    // in the kernel.
    let params: Vec<String> = (0..n).map(|i| format!("x{i}: i64")).collect();
    deep_error(&format!("fn t({}) -> i64 {{ 0 }}", params.join(", ")));
    deep_error(&format!("type T {{ mk({}) }}", params.join(", ")));
    let binders: Vec<String> = (0..n).map(|i| format!("x{i}")).collect();
    deep_error(&format!(
        "fn t(b: Bool) -> i64 {{ match b {{ mk({}) => 0 }} }}",
        binders.join(", ")
    ));
    let deep_ty = format!("{}i64", "i64 -> ".repeat(1000));
    let params: Vec<String> = (0..3500)
        .map(|i| format!("x{i}: {}", if i == 3400 { &deep_ty } else { "i64" }))
        .collect();
    deep_error(&format!("fn t({}) -> i64 {{ 0 }}", params.join(", ")));
    // Version 1 forms.
    deep_error(&format!(
        "proc t() -> i64 {{ {}break(1) }}",
        "loop () -> i64 { ".repeat(n)
    ));
    deep_error(&format!("proc t() -> i64 {{ {}1 }}", "break(".repeat(n)));
    deep_error(&format!("proc t() -> i64 {{ {}1 }}", "continue(".repeat(n)));
    let vars: Vec<String> = (0..n).map(|i| format!("x{i}: i64 = 0")).collect();
    deep_error(&format!(
        "proc t() -> i64 {{ loop ({}) -> i64 {{ break(0) }} }}",
        vars.join(", ")
    ));
    run(&format!("import {}", "\"a\"; import ".repeat(n)));
    run(&format!("fn t() -> Str {{ \"{}\" }}", "\\x41".repeat(n)));
    // Unterminated constructs at the end of a deep input.
    run(&"(".repeat(n));
    run(&"{".repeat(n));
    run(&format!("fn t() -> i64 {{ {}", "[".repeat(n)));
}

#[test]
fn depth_just_under_the_limit_works() {
    on_a_small_stack(depth_just_under_the_limit);
}

fn depth_just_under_the_limit() {
    let k = MAX_NESTING as usize - 10;
    let src = format!("fn t() -> i64 {{ {}1{} }}", "(".repeat(k), ")".repeat(k));
    common::ok(&src);
    let src = format!("fn t() -> i64 {{ {}1{} }}", "{ ".repeat(k), " }".repeat(k));
    common::ok(&src);
    let src = format!("fn t() -> i64 {{ {}1 }}", "let x = 1; ".repeat(3500));
    common::ok(&src);
    let src = format!("fn t() -> i64 {{ 1{} }}", " + 1".repeat(1900));
    common::ok(&src);
    let src = format!(
        "fn t(x: i64) -> i64 {{ {}{{ x }} }}",
        "if x == 0 { 1 } else ".repeat(k)
    );
    common::ok(&src);
    // Many hoisted calls.
    let src = format!(
        "{PRELUDE} proc t() -> i64 {{ p(1){} }}",
        " + p(1)".repeat(1000)
    );
    common::ok(&src);
    // Deep recursion through the hoister and the resolver in a proc body.
    let src = format!(
        "{PRELUDE} proc t() -> i64 {{ {}1{} }}",
        "p(".repeat(k),
        ")".repeat(k)
    );
    common::ok(&src);
    let src = format!(
        "{PRELUDE} proc t() -> i64 {{ {}p(1){} }}",
        "{ let a = p(1); ".repeat(k),
        " }".repeat(k)
    );
    common::ok(&src);
    let src = format!(
        "{PRELUDE} proc t(n: Nat) -> i64 {{ {}p(1){} }}",
        "match n { zero => 0, succ(n) => ".repeat(k),
        " }".repeat(k)
    );
    common::ok(&src);
    let src = format!(
        "{PRELUDE} fn t() -> i64 -> i64 {{ {}1 }}",
        "fn(x: i64) => ".repeat(k)
    );
    common::ok(&src);
    // Nested loops, each hoisting a proc call out of a `continue` argument.
    let src = format!(
        "{PRELUDE} proc t() -> i64 {{ {}continue(p(1)){} }}",
        "loop (i: i64 = 0) -> i64 { ".repeat(k / 2),
        " }".repeat(k / 2)
    );
    common::ok(&src);
    let vars: Vec<String> = (0..1500).map(|i| format!("x{i}: i64 = p({i})")).collect();
    let src = format!(
        "{PRELUDE} proc t() -> i64 {{ loop ({}) -> i64 {{ break(0) }} }}",
        vars.join(", ")
    );
    common::ok(&src);
}
