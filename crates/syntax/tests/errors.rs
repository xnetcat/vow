//! Every diagnostic code, recovery across declarations and failed declarations that stay
//! visible to later ones.

mod common;
use common::*;
use std::collections::BTreeSet;
use std::sync::Mutex;
use vow_core::builtins::GlobalKind;
use vow_core::Diag;
use vow_syntax::{codes, parse_file, DeriveCall, Derives, Globals, ParseOptions};

static SEEN: Mutex<BTreeSet<&'static str>> = Mutex::new(BTreeSet::new());

const PRELUDE: &str = "type Nat { zero, succ(n: Nat) }
type Pair(A: Type, B: Type) { mk(fst: A, snd: B) }
proc p(x: i64) -> i64 { x }
proc q() -> i64 { 1 }
fn five() -> i64 { 5 }";

const LIBRARY: ParseOptions = ParseOptions { allow_builtin: true, visible: None };

/// Asserts that `src` (after the prelude) fails with exactly `code`, every message says
/// what was expected and what was found, and records the code as covered.
fn only(code: &'static str, src: &str) -> String {
    let diags = errs(&format!("{PRELUDE}\n{src}"));
    assert!(diags.len() == 1 && diags[0].code == code, "expected exactly one {code} for {src:?}, got:\n{}", render(&diags));
    let m = &diags[0].message;
    assert!(m.contains("expected") && m.contains("found"), "message lacks expected/found: {m}");
    assert!(!m.ends_with('.') && !m.contains('\n'), "message must be one line without a period: {m}");
    SEEN.lock().unwrap().insert(code);
    m.clone()
}

#[test]
fn lexer_errors() {
    only("E0001", "fn t() -> i64 { 1 $ 2 }");
    only("E0001", "fn t() -> i64 { é }");
    only("E0001", "fn t() -> i64 { 1 / 2 }");
    only("E0002", "fn t() -> i64 { 9223372036854775808 }");
    only("E0002", "fn t() -> i64 { -9223372036854775809 }");
    only("E0002", "fn t() -> i64 { 99999999999999999999999999 }");
    only("E0003", "fn t() -> i64 { 1__0 }");
    let m = only("E0003", "fn t() -> i64 { 10_ }");
    assert!(m.contains("`10_`"));
}

/// What an editor shows in another way than it is read is an error, in comments and texts too.
#[test]
fn what_an_editor_shows_in_another_way() {
    // A carriage return ends the line for an editor, so the comment ends there as well, and `x` is one name again.
    let m = only("E0001", "fn t() -> i64 { // the code of\r 1 }");
    assert!(m.contains("write `\\r`"), "{m}");
    only("E0001", "// one\r// two\r// three\rfn t() -> i64 { 1 }\r");
    only("E0001", "// at the end\r");
    only("E0001", "fn t() -> i64 { 1 }\r\r\n");
    only("E0001", "fn t() -> i64 { \"\"\"\n  a\r  b\n  \"\"\" }");
    for c in (0x2028..=0x202e).chain(0x2066..=0x2069).filter_map(char::from_u32) {
        let number = format!("{:x}", u32::from(c));
        for src in [
            format!("fn t() -> i64 {{ 1 }} // {c}"),
            format!("fn t() -> i64 {{ \"a{c}b\" }}"),
            format!("fn t() -> i64 {{ r\"a{c}b\" }}"),
            format!("fn t() -> i64 {{ \"\"\"\n  a{c}\n  \"\"\" }}"),
            format!("fn t(x: i64) -> i64 {{ $\"{c}{{x}}\" }}"),
            format!("fn t() -> i64 {{ 1{c} }}"),
        ] {
            let m = only("E0001", &src);
            assert!(m.contains(&format!("`\\u{{{number}}}`")), "{m}");
        }
        // The way out, and neighbours of the characters.
        ok(&format!("fn t() -> i64 {{ \"a\\u{{{number}}}b\" }} // \u{2027}\u{202f}\u{2065}\u{206a}\u{200f}"));
    }
    // Where a block of the search ends.
    for n in 0..70 {
        only("E0001", &format!("// {}\u{202e}", "x".repeat(n)));
        only("E0001", &format!("// {}\rfn t() -> i64 {{ 1 }}", "x".repeat(n)));
        ok(&format!("// {}\r\nfn t() -> i64 {{ 1 }}", "x".repeat(n)));
    }
    let diags = errs("\u{feff}fn t() -> i64 { 1 }");
    assert!(diags.len() == 1 && diags[0].code == "E0001" && diags[0].message.contains("byte order mark"), "{}", render(&diags));
    let diags = errs(&"// \u{202e}\n".repeat(1000));
    assert_eq!(diags.len(), 20);
}

#[test]
fn float_literal_errors() {
    for text in ["1.", "1e5", "1.0e", "1.0e+", "1_.0", "1._5", "1.0_", "1__0.0", "1.0e1_", "1.e5", "0.5.", "1.0f64"] {
        let src = format!("fn t() -> i64 {{ {text} }}");
        let diags = errs(&format!("{PRELUDE}\n{src}"));
        let code = diags[0].code;
        // The last two are a whole literal and something that cannot follow it.
        assert!(if text.ends_with(['.', '4']) && text.len() > 2 { code != "E0008" } else { code == "E0007" }, "{text}: {}", render(&diags));
    }
    let m = only("E0007", "fn t() -> i64 { 1e5 }");
    assert!(m.contains("found `1e5`"), "{m}");
    only("E0008", "fn t() -> i64 { 1.0e309 }");
    only("E0008", "fn t() -> i64 { -1.7976931348623158079372897140530341507993413271003782693617377898045e308 }");
    only("E0008", &format!("fn t() -> i64 {{ 1{}.0 }}", "0".repeat(400)));
    // Where a value is expected there is no literal that starts with a point.
    only("E0007", "fn t() -> i64 { .5 }");
}

#[test]
fn parse_errors() {
    let m = only("E0100", "fn t( -> i64 { 0 }");
    assert_eq!(m, "expected a parameter, found `->`");
    only("E0100", "fn t() -> i64 { 1 ");
    only("E0100", "fn t() -> i64 1");
    only("E0100", "type T() { a }");
    only("E0100", "type T { a() }");
    only("E0100", "type T { a b }");
    only("E0100", "fn t(x: i64) -> i64 { fn() => x }");
    only("E0100", "fn t(x: i64) -> i64 -> i64 { fn(y: i64,) => x }");
    only("E0100", "fn t(n: Nat) -> Nat { match n { zero => n, succ() => n } }");
    only("E0100", "fn t(n: Nat) -> Nat { match n { zero => n, succ(k,,) => n } }");
    only("E0100", "fn t(n: Nat) -> Nat { match n { _ } }");
    only("E0100", "fn t(c: Bool) -> i64 { if c 1 else { 2 } }");
    only("E0100", "fn t(c: Bool) -> i64 { if c { 1 } else 2 }");
    only("E0100", "fn t(c: Bool) -> i64 { if c 1 else { 2 } }");
    only("E0100", "fn t() -> Bool { Bool.true }");
    only("E0100", "fn t() -> Type { Type(i64) }");
    only("E0100", "axiom a: i64");
    only("E0100", "axiom a i64;");
    only("E0100", "fn t(x: i64) -> i64 { (x: i64) }");
    only("E0100", "fn t(x: i64) -> Type { i64 + (y: i64) -> i64 }");
    only("E0100", "fn t() -> i64 { f(,) }");
    only("E0100", "fn t() -> i64 { ghost x = 1; x }");
    only("E0100", "let x = 1;");
    only("E0100", "fn t() -> i64 { 1 } }");
    only("E0100", "fn t(ghost: i64) -> i64 { 1 }");
}

#[test]
fn operator_errors() {
    let m = only("E0101", "fn t(a: i64, b: i64, c: i64) -> Bool { a < b <= c }");
    assert!(m.contains("for both comparisons write `a < b && b <= c`"), "{m}");
    only("E0101", "fn t(a: i64, b: i64, c: i64) -> Bool { a == b < c }");
    only("E0101", "fn t(a: i64, b: i64, c: i64) -> Bool { a == b != c }");
    only("E0101", "fn t(a: i64, b: i64, c: i64) -> Bool { a + 1 == b < c - 1 }");
    only("E0102", "fn t(a: i64, b: i64, c: i64) -> Bool { a + 1 < b < c }");
    only("E0102", "fn t(a: i64, b: i64, c: i64) -> Bool { a < b * 2 + 1 < c }");
    let m = only("E0102", "fn t(a: i64, b: i64, c: i64) -> Bool { a < b < c }");
    assert!(m.contains("for both comparisons write `a < b && b < c`"), "{m}");
    only("E0102", "fn t(a: i64, b: i64, c: i64) -> Bool { a == b == c }");
    only("E0102", "fn t(a: i64, b: i64, c: i64) -> Bool { a != b != c }");
    // `&` and `|` alone are not operators.
    let m = only("E0001", "fn t(a: Bool, b: Bool) -> Bool { a & b }");
    assert!(m.contains("`&&`") && m.contains("`i64.and(a, b)`"), "{m}");
    let m = only("E0001", "fn t(a: Bool, b: Bool) -> Bool { a | b }");
    assert!(m.contains("`||`") && m.contains("`i64.or(a, b)`"), "{m}");
    only("E0100", "fn t(a: Bool, b: Bool) -> Bool { a && }");
    only("E0100", "fn t(a: Bool, b: Bool) -> Bool { && b }");
    only("E0100", "fn t(a: Bool, b: Bool) -> Bool { a ! b }");
}

#[test]
fn depth_and_level_errors() {
    let deep = format!("fn t() -> i64 {{ {}1{} }}", "(".repeat(300), ")".repeat(300));
    only("E0103", &deep);
    let chain = format!("fn t() -> i64 {{ 1{} }}", " + 1".repeat(5000));
    only("E0103", &chain);
    only("E0104", "type T : Type(4294967296) {}");
    // `Type(n)` has type `Type(n + 1)`, so the largest writable level is u32::MAX - 1.
    only("E0104", "type T : Type(4294967295) {}");
    ok("type T : Type(4294967294) {}");
    // Regression: chains nested inside chains build a core term far deeper than either
    // the nesting or any single chain suggests.
    let mut e = "1".to_string();
    for _ in 0..60 {
        e = format!("({e}{})", " + 1".repeat(100));
    }
    only("E0103", &format!("fn t() -> i64 {{ {e} }}"));
    let mut e = "1".to_string();
    for _ in 0..60 {
        e = format!("f({e}{})", ", 1".repeat(100));
    }
    only("E0103", &format!("fn t(f: i64) -> i64 {{ {e} }}"));
    only("E0103", &format!("proc t() -> i64 {{ p(1){} }}", " + p(1)".repeat(1900)));
    only("E0104", "fn t() -> Type(4294967297) { Type(4294967296) }");
}

#[test]
fn resolution_errors() {
    only("E1001", "fn t() -> i64 { nope }");
    only("E1001", "fn t(x: i64) -> i64 { y.x }");
    only("E1001", "fn t() -> i64 { later() } fn later() -> i64 { 1 }");
    only("E1001", "type T { mk(x: T.mk) }");
    only("E1001", "axiom a: a;");
    only("E1001", "fn t() -> i64 { nope(1, 2) }");
    only("E1002", "fn t() -> i64 { let _ = 1; _ }");
    only("E1002", "fn t(_: i64) -> i64 { _ }");
    only("E1002", "fn _() -> i64 { 1 }");
    only("E1002", "fn a._() -> i64 { 1 }");
    only("E1002", "type T { _ }");
    only("E1003", "fn five() -> i64 { 6 }");
    only("E1003", "type Nat { z }");
    only("E1003", "fn i64.add(a: i64) -> i64 { a }");
    only("E1003", "fn Eq(a: i64) -> i64 { a }");
    only("E1003", "axiom refl: i64;");
    only("E1003", "fn T.a() -> i64 { 0 } type T { a }");
    only("E1004", "type T { a, b, a }");
    only("E1005", "fn t(x: Pair(i64, i64)) -> i64 { match x { mk(a, a) => a } }");
    only("E1005", "fn t(x: Pair(i64, i64)) -> i64 { match x with h { mk(h, b) => b } }");
}

#[test]
fn call_shape_errors() {
    only("E1006", "fn t() -> i64 { five }");
    only("E1006", "fn t() -> i64 { five(1) }");
    only("E1006", "proc t() -> i64 { q }");
    only("E1007", "fn t(x: i64 -> i64) -> i64 { x() }");
    let m = only("E1007", "fn t() -> Unit { Unit.unit() }");
    assert!(m.contains("without") || m.contains("no parentheses"), "{m}");
    only("E1007", "fn t() -> i64 { i64.add() }");
    only("E1007", "fn t() -> Type { i64() }");
    only("E1007", "fn t() -> Type { Nat() }");
    only("E1007", "fn t() -> i64 { five()() }");
    only("E1007", "fn t() -> i64 { (fn(x: i64) => x)() }");
    only("E1008", "proc t() -> i64 { p(1, 2) }");
    only("E1008", "proc t() -> i64 { let f = p; 0 }");
    only("E1008", "proc t() -> i64 { p() }");
    only("E1009", "fn t() -> Type { Eq(i64, 1) }");
    only("E1009", "fn t() -> i64 { refl }");
    only("E1009", "fn t() -> i64 { Eq.elim(1) }");
    only("E1009", "fn t() -> i64 { Eq.elim }");
    only("E1009", "fn t() -> Type { Eq() }");
}

#[test]
fn forbidden_proc_call() {
    only("E1010", "fn t() -> i64 { p(1) }");
}

#[test]
fn several_errors_in_one_declaration() {
    let diags = errs(&format!("{PRELUDE}\nfn t() -> i64 {{ let a = nope; let b = _; five }}"));
    let codes: Vec<_> = diags.iter().map(|d| d.code).collect();
    assert_eq!(codes, ["E1001", "E1002", "E1006"]);
}

#[test]
fn recovery_reports_errors_from_several_declarations() {
    let src = "fn a() -> i64 { 1 + }
type B { x, x }
fn c() -> i64 { ( }
proc d() -> i64 { lambda_is_fine(fn(x: i64) => x) }
axiom e: ;
fn ok() -> i64 { 1 }";
    let diags = errs(src);
    let codes: Vec<_> = diags.iter().map(|d| d.code).collect();
    assert_eq!(codes, ["E0100", "E1004", "E0100", "E1001", "E0100"], "{}", render(&diags));
    // Errors are sorted by position and lines up with the declarations.
    let lines: Vec<usize> = diags.iter().map(|d| src[..d.span.start as usize].matches('\n').count()).collect();
    assert_eq!(lines, [0, 1, 2, 3, 4]);
    // Junk before the first declaration is one error, then parsing resumes.
    let diags = errs("1 2 3 } fn ok() -> i64 { nope }");
    assert_eq!(diags.iter().map(|d| d.code).collect::<Vec<_>>(), ["E0100", "E1001"]);
    // A lambda inside a body does not look like a recovery point.
    let diags = errs("fn a() -> i64 { let f = fn(x: i64) => x; 1 + } fn b() -> i64 { nope }");
    assert_eq!(diags.iter().map(|d| d.code).collect::<Vec<_>>(), ["E0100", "E1001"]);
    // A declaration cut short by the next one.
    let diags = errs("fn a() -> i64 { 1\nfn b() -> i64 { nope }");
    assert_eq!(diags.iter().map(|d| d.code).collect::<Vec<_>>(), ["E0100", "E1001"]);
}

#[test]
fn failed_declarations_are_still_registered() {
    // Parse failures: name and parameter count known.
    let mut g = Globals::with_builtins();
    let diags = parse_file(
        &mut g,
        0,
        "fn bad(x: i64) -> i64 { x + }
type T(A: Type) { a, b(x: ) }
proc pr(x: i64, y: i64) -> i64 { ( }
axiom ax: ;
proc good() -> i64 { pr(bad(1), ax) }
fn good2(t: T(i64)) -> T(i64) { T.a(i64) }",
        &ParseOptions::default(),
    )
    .unwrap_err();
    assert_eq!(diags.len(), 4, "{}", render(&diags));
    assert!(diags.iter().all(|d| d.code == "E0100"));
    assert_eq!(g.kind("bad"), Some(GlobalKind::Fn { params: 1 }));
    assert_eq!(g.kind("T"), Some(GlobalKind::Data { params: 1 }));
    assert_eq!(g.kind("T.a"), Some(GlobalKind::Ctor { params: 1, fields: 0 }));
    assert_eq!(g.kind("T.b"), None);
    assert_eq!(g.kind("pr"), Some(GlobalKind::Proc { params: 2 }));
    assert_eq!(g.kind("ax"), Some(GlobalKind::Const));
    assert_eq!(g.kind("good"), Some(GlobalKind::Proc { params: 0 }));
    assert_eq!(g.kind("good2"), Some(GlobalKind::Fn { params: 1 }));

    // Resolution failures.
    let mut g = Globals::with_builtins();
    let diags =
        parse_file(&mut g, 0, "fn bad() -> i64 { nope } type U { u(x: nope) } fn good() -> U { U.u(bad()) }", &ParseOptions::default())
            .unwrap_err();
    assert_eq!(diags.iter().map(|d| d.code).collect::<Vec<_>>(), ["E1001", "E1001"]);
    assert_eq!(g.kind("U.u"), Some(GlobalKind::Ctor { params: 0, fields: 1 }));

    // A failure before the name is known registers nothing.
    let mut g = Globals::with_builtins();
    parse_file(&mut g, 0, "fn (x: i64) -> i64 { x }", &ParseOptions::default()).unwrap_err();
    assert_eq!(g.kind("x"), None);
}

#[test]
fn reserved_prefix_errors() {
    let mut globals = Globals::with_builtins();
    parse_file(&mut globals, 0, "fn std.one() -> i64 { 1 }\ntype std.Unit2 { u }", &ParseOptions::default()).expect("library parses");
    globals.reserve_prefix("std");
    for (src, name) in [
        ("fn std.two() -> i64 { 2 }", "std.two"),
        ("proc std() -> i64 { 0 }", "std"),
        ("type std.T { a }", "std.T"),
        ("axiom std.x.y: i64;", "std.x.y"),
    ] {
        let diags = parse_file(&mut globals.clone(), 1, src, &ParseOptions::default()).expect_err(src);
        assert_eq!(diags.len(), 1, "{src}: {}", render(&diags));
        assert_eq!(diags[0].code, codes::RESERVED_PREFIX, "{src}");
        let m = &diags[0].message;
        assert!(m.contains("expected") && m.contains("found") && m.contains(name), "{m}");
        SEEN.lock().unwrap().insert(codes::RESERVED_PREFIX);
    }
    // Library names stay usable, and names that merely start with the same letters are
    // not reserved.
    let ok = "fn standard() -> i64 { std.one() }\nfn stdx.f(u: std.Unit2) -> i64 { 0 }";
    parse_file(&mut globals.clone(), 1, ok, &ParseOptions::default()).unwrap_or_else(|d| panic!("{}", render(&d)));
}

#[test]
fn string_errors() {
    let m = only("E0004", "fn t() -> i64 { \"abc");
    assert!(m.contains("end of file"), "{m}");
    only("E0004", "fn t() -> i64 { \"abc\\");
    let m = only("E0005", "fn t() -> i64 { \"ab\n }");
    assert!(m.contains("line break"), "{m}");
    only("E0005", "fn t() -> i64 { \"ab\\\n }");
    let m = only("E0006", "fn t() -> i64 { \"a\\qb\" }");
    assert!(m.ends_with("found `\\q`"), "{m}");
    let m = only("E0006", "fn t() -> i64 { \"\\x4g\" }");
    assert!(m.ends_with("found `\\x4`"), "{m}");
    only("E0006", "fn t() -> i64 { \"\\xg\" }");
    only("E0006", "fn t() -> i64 { \"\\X41\" }");
    // A control character is an error by itself, too, and is shown as what it is.
    let diags = errs(&format!("{PRELUDE}\nfn t() -> i64 {{ \"\\\u{7}\" }}"));
    assert!(diags.len() == 2 && diags[0].code == "E0006" && diags[1].code == "E0001", "{}", render(&diags));
    assert!(diags[0].message.ends_with("found `\\\\u{7}`"), "{}", diags[0].message);
    let m = only("E0006", "fn t() -> i64 { \"\\é\" }");
    assert!(m.ends_with("found `\\é`"), "{m}");
    for (escape, found) in [
        ("\\u", "\\u"),
        ("\\u0041", "\\u"),
        ("\\u{}", "\\u{}"),
        ("\\u{41", "\\u{41"),
        ("\\u{ 41}", "\\u{"),
        ("\\u{4_1}", "\\u{4"),
        ("\\u{0000041}", "\\u{0000041}"),
        ("\\u{g}", "\\u{"),
        ("\\u{é}", "\\u{"),
    ] {
        let m = only("E0006", &format!("fn t() -> i64 {{ \"a{escape}\" }}"));
        assert!(m.contains("expected one of") && m.ends_with(&format!("found `{found}`")), "{escape}: {m}");
    }
    // Numbers that are no character: halves of UTF-16 pairs, and those after the last one.
    for escape in ["\\u{d800}", "\\u{DFFF}", "\\u{110000}", "\\u{ffffff}"] {
        let m = only("E0006", &format!("fn t() -> i64 {{ \"a{escape}b\" }}"));
        assert!(m.starts_with("no character has this number") && m.ends_with(&format!("found `{escape}`")), "{m}");
    }
    // The span is the escape alone, and lexing goes on after the literal.
    let src = format!("{PRELUDE}\nfn t() -> i64 {{ \"ab\\qc\" }} fn u() -> i64 {{ nope }}");
    let diags = errs(&src);
    let at = src.find("\\q").unwrap() as u32;
    assert_eq!(diags.iter().map(|d| (d.code, d.span.start, d.span.end)).collect::<Vec<_>>()[0], ("E0006", at, at + 2));
    assert_eq!(diags[1].code, "E1001");
}

#[test]
fn version_1_syntax_errors() {
    let m = only("E0105", "type T { mk(ref x: i64) }");
    assert!(m.contains("a constructor field"), "{m}");
    only("E0105", "type T(ref A: Type) { mk }");
    let m = only("E0106", "proc t(n: i64) -> i64 decreases n { 0 }");
    assert!(m.contains("only a `fn`"), "{m}");
    only("E2704", "fn t(n: i64) -> i64 ends { 0 }");
    only("E2704", "fn t(n: i64) -> i64 where 0 <= n ends by n { 0 }");
    only("E2704", "fn t(n: i64) -> i64 forever { 0 }");
    only("E2705", "proc t() -> i64 { loop (i: i64 = 0) -> i64 ends { break(i) } }");
    only("E0100", "proc t() -> i64 ends forever { 0 }");
    only("E0100", "proc t() -> i64 forever by 3 { 0 }");
    only("E0100", "proc t() -> i64 { loop (i: i64 = 0) -> i64 ends by { break(i) } }");
    only("E0107", "import \"a.vow\";");
    only("E0108", "extern proc e() -> i64 = \"\\xff\" \"n\";");
    only("E0108", "extern proc e() -> i64 = \"m\" \"\\xc3\";");
    // Grammar errors in the new forms.
    only("E0100", "extern fn e() -> i64 = \"m\" \"n\";");
    only("E0100", "extern proc e() -> i64 = \"m\";");
    only("E0100", "extern proc e() -> i64 { 0 }");
    only("E0100", "export type T { a }");
    only("E0100", "export axiom a: i64;");
    only("E0100", "proc t() -> i64 { break(1, 2) }");
    only("E0100", "proc t() -> i64 { continue }");
    only("E0100", "proc t() -> i64 { loop (i: i64) -> i64 { break(i) } }");
    only("E0100", "proc t() -> i64 { loop (i = 0) -> i64 { break(i) } }");
    only("E0100", "proc t() -> i64 { loop (i: i64 = 0) { break(i) } }");
    only("E0100", "proc t() -> i64 { loop -> i64 { break(0) } }");
    only("E0100", "fn t(n: i64) -> i64 decreases { 0 }");
    only("E0100", "type T : Own() { a }");
    only("E0100", "type T : i64 { a }");
    only("E0100", "fn t(ghost ref x: i64) -> i64 { 0 }");
    // A failed `export fn` does not stop recovery at its own `fn`.
    let diags = errs(&format!("{PRELUDE}\nexport fn e( {{ 0 }} fn u() -> i64 {{ nope }}"));
    assert_eq!(diags.iter().map(|d| d.code).collect::<Vec<_>>(), ["E0100", "E1001"]);
}

#[test]
fn version_1_resolution_errors() {
    let m = only("E1012", "builtin fn f(x: i64) -> i64;");
    assert!(m.contains("found `builtin`"), "{m}");
    only("E1012", "builtin type T : Own;");
    only("E1013", "proc t() -> i64 { continue(1) }");
    only("E1013", "proc t() -> i64 { break(0) }");
    only("E1013", "proc t() -> i64 { break() }");
    let m = only("E1013", "proc t() -> i64 { loop () -> i64 { let f = fn(x: i64) => break(x); break(0) } }");
    assert!(m.contains("inside a lambda"), "{m}");
    only("E1014", "proc t() -> i64 { loop (i: i64 = 0) -> i64 { continue(1, 2) } }");
    only("E1010", "fn t() -> i64 { loop () -> i64 { break(0) } }");
    only("E1010", "proc t() -> i64 { loop (i: i64 = 0, ghost g: i64 = 0) -> i64 { continue(1, p(2)) } }");
}

#[test]
fn not_visible_error() {
    let mut globals = Globals::with_builtins();
    parse_file(&mut globals, 0, PRELUDE, &ParseOptions::default()).expect("library parses");
    let hidden = std::collections::HashSet::new();
    let options = ParseOptions { allow_builtin: false, visible: Some(&hidden) };
    for (src, name) in [
        ("fn t(n: Nat) -> i64 { 0 }", "Nat"),
        ("fn t() -> i64 { five() }", "five"),
        ("proc t() -> i64 { p(1) }", "p"),
        ("fn t() -> i64 { let z = Nat.zero; 0 }", "Nat.zero"),
    ] {
        let diags = parse_file(&mut globals.clone(), 1, src, &options).expect_err(src);
        assert_eq!(diags.len(), 1, "{src}: {}", render(&diags));
        assert_eq!(diags[0].code, codes::NOT_VISIBLE, "{src}");
        let m = &diags[0].message;
        assert!(m.contains("expected") && m.contains("found"), "{m}");
        assert!(m.contains("declared in a file that is not imported") && m.contains(&format!("`{name}`")), "{m}");
        SEEN.lock().unwrap().insert(codes::NOT_VISIBLE);
    }
}

#[test]
fn every_code_is_documented_and_unique() {
    let mut seen = BTreeSet::new();
    for (code, desc) in codes::ALL {
        assert!(seen.insert(*code), "duplicate code {code}");
        assert!(!desc.is_empty() && !desc.contains('\n'));
        assert!(
            code.len() == 5
                && (["E0", "E1", "E27", "E404"].iter().any(|c| code.starts_with(c))
                    || [codes::PAR_EARLIER_RESULT, codes::BENCH_NAME, codes::LENDS].contains(code))
        );
    }
}

#[test]
fn pattern_errors() {
    let nat = |arms: &str| format!("fn t(n: Nat) -> i64 {{ match n {{ {arms} }} }}");
    let int = |arms: &str| format!("fn t(n: i64) -> i64 {{ match n {{ {arms} }} }}");
    let m = only("E0110", &nat("Nat.zero => 0, succ(k) => 1"));
    assert!(m.contains("`zero`") && m.contains("`Nat.zero`"), "{m}");
    only("E0110", &nat("succ(Nat.zero()) => 0, _ => 1"));
    only("E0111", &nat("succ(1) => 0, succ(succ(k)) => 1, _ => 2"));
    only("E0111", "fn t(p: Pair(Nat, Nat)) -> i64 { match p { mk(succ(a), _) => 1, mk(succ(a, b), _) => 2, _ => 3 } }");
    only("E0112", &int("_ => 1, 3 => 2"));
    only("E0112", &int("3 => 1, 3 => 2, _ => 3"));
    only("E0112", &nat("succ(k) => 1, succ(zero()) => 2, zero => 3"));
    only("E0113", &int("0 => 1, 1 => 2"));
    only("E0114", "fn t(n: i64) -> i64 { match n with h { 0 => 1, _ => 2 } }");
    let many: String = (0..300).map(|i| format!("{i} => 1, ")).collect();
    only("E0115", &int(&format!("{many}_ => 0")));
}

/// `-> ref T` needs somebody who lends (LANGUAGE.md 7.5).
#[test]
fn lent_result_errors() {
    let m = only("E2550", "fn t(a: Nat) -> ref Nat { a }");
    assert!(m.contains("no") || m.contains("none"), "{m}");
    let m = only("E2550", "fn t(ref a: Nat, b: Nat) -> ref(b) Nat { a }");
    assert!(m.contains("`b`"), "{m}");
    only("E2550", "fn t(ref a: Nat) -> ref(c) Nat { a }");
    only("E2550", "fn t(ref a: Nat) -> ref(a, a) Nat { a }");
    only("E2550", "export fn t(ref a: Nat) -> ref Nat { a }");
    only("E2550", "extern proc t(ref a: Nat) -> ref Nat = \"m\" \"t\";");
    only("E2550", "extern \"C\" proc t(ref a: c.string) -> ref c.string = \"c\" \"t\";");
    only("E2550", "extern \"C\" proc t(f: proc(ref a: c.string) -> ref c.int) = \"c\" \"t\";");
    only("E2550", "service s { get(ref a: Nat) -> ref Nat }");
    only("E0100", "fn t(ref a: Nat) -> ref() Nat { a }");
    only("E0100", "fn t(f: (ref a: Nat) -> ref Nat) -> i64 { 0 }");
}

#[test]
fn par_let_errors() {
    let m = only("E2531", "proc t() -> i64 { par let a = q(), b = p(a); b }");
    assert!(m.contains("`b`") && m.contains("`a`"), "{m}");
    // One error, also where the name is moved in front of the statement.
    only("E2531", "proc t() -> i64 { par let a = q(), b = p(p(a)); b }");
    only("E2531", "proc t() -> i64 { par let a = q(), b: Eq(i64, a, a) = p(1); 1 }");
    // The names in the type of a loop variable are read once, also when there is a measure: twice for each of these is more than the age of the world.
    let ty = (0..60).fold("i64".to_string(), |t, _| format!("loop (x: {t} = 0) -> i64 ends by 0 {{ break(0) }}"));
    assert!(!errs(&format!("{PRELUDE}\nproc t() -> i64 {{ par let a = q(), b = {ty}; 1 }}")).is_empty());
    only("E0100", "proc t() -> i64 { par let a = q(); a }");
    only("E0100", "proc t() -> i64 { par let a = q(), ; a }");
    only("E0100", "proc t() -> i64 { par a = q(), b = q(); a }");
    only("E0100", "proc t() -> i64 { par let = q(), b = q(); a }");
}

/// What each message says is tested where the derived functions are (`vow-lower`).
#[test]
fn derive_errors() {
    only("E1040", "type A { a } derive (copy)");
    only("E1040", "type A { a } derive (free, free)");
    for (code, src) in [
        ("E1041", "type B { b } type A { a(x: B) } derive (eq)"),
        ("E1042", "type A { a(x: (Nat) -> Nat) } derive (eq)"),
        (
            "E1043",
            "type json.Value { int(n: i64) } fn json.put(v: json.Value) -> json.Value { v } type A { a(ghost m: i64) } derive (json)",
        ),
    ] {
        // As a file of the library, whose functions derived code calls.
        let src = format!("{PRELUDE}\n{src}");
        let diags = parse_file(&mut Globals::with_builtins(), 0, &src, &LIBRARY).expect_err(&src);
        assert!(diags.iter().any(|d| d.code == code), "expected {code} for {src:?}, got:\n{}", render(&diags));
        SEEN.lock().unwrap().insert(code);
    }
}

/// Gives the same answer for each type.
struct Says(&'static str);

impl Derives for Says {
    fn run(&self, _: &DeriveCall) -> Result<String, Vec<Diag>> {
        Ok(self.0.to_string())
    }
}

/// A `derive` of the program: what is wrong with it, with its answer or with an option.
#[test]
fn errors_of_a_derive_of_the_program() {
    let library = "type derive.Data { data } type derive.Made { made }";
    let words = "fn size() -> i64 { 1 } fn w.derive(ref d: derive.Data) -> derive.Made { derive.Made.made } fn two.derive(a: i64, b: i64) -> i64 { a }";
    let runs = |answer: Option<&'static str>, src: &str| {
        let mut globals = Globals::with_builtins();
        globals.run_derives_with(answer.map(|a| std::rc::Rc::new(Says(a)) as std::rc::Rc<dyn Derives>));
        parse_file(&mut globals, 0, library, &LIBRARY).expect("the types");
        parse_file(&mut globals, 1, words, &LIBRARY).expect("the functions");
        parse_file(&mut globals, 2, src, &LIBRARY)
    };
    let user = "type A { a(size: i64 @x) } derive (w)";
    for (code, answer, src) in [
        ("E1085", Some("+\n"), "type A { a } derive (two)"),
        ("E1086", None, "type A { a } derive (w)"),
        ("E1088", Some("!9\nno"), "type A { a } derive (w)"),
        ("E1089", Some("+\n"), user),
        ("E1090", Some("+field.x\nfn other() -> i64 { 1 }\n"), user),
        ("E1091", Some("+field.x\nfn A.f(ref a: A) -> i64 { match a { a(size) => size() } }\n"), user),
    ] {
        let diags = runs(answer, src).expect_err(src);
        assert!(diags.iter().any(|d| d.code == code), "expected {code} for {src:?}, got:\n{}", render(&diags));
        SEEN.lock().unwrap().insert(code);
    }
    let made = runs(Some("+field.x\nfn A.f() -> i64 { size() }\n"), user).unwrap_or_else(|d| panic!("{}", render(&d)));
    assert!(made.iter().any(|d| &**d.name() == "A.f"));
}

/// Types and tests for which no values can be made. What a test cannot have is only an error
/// for `vow test`: to all others such a test is a proc like any.
#[test]
fn property_errors() {
    let src = "fn gen.open() -> i64 { 1 } type A : Own { a(x: A) } derive (gen)";
    let diags = parse_file(&mut Globals::with_builtins(), 0, src, &LIBRARY).expect_err(src);
    assert!(diags.iter().any(|d| d.code == "E1060" && d.message.contains("no value of `A` ever ends")), "{}", render(&diags));
    SEEN.lock().unwrap().insert("E1060");
    for (params, why) in [
        ("f: (i64) -> i64", "`f` is a function"),
        ("ghost T: Type, n: i64", "`T` is a type"),
        ("ghost n: i64", "the ghost parameter `n` is no equation"),
        ("_: i64", "each parameter needs a name of its own"),
        ("n: i64, n: i64", "each parameter needs a name of its own"),
    ] {
        let src = format!("proc test.a({params}) -> Bool {{ true }}");
        ok(&src);
        let mut globals = Globals::with_builtins();
        globals.run_tests_of(0);
        let diags = parse_file(&mut globals, 0, &src, &ParseOptions::default()).expect_err(&src);
        assert!(diags.len() == 1 && diags[0].code == "E1061" && diags[0].message.contains(why), "{src}: {}", render(&diags));
        SEEN.lock().unwrap().insert("E1061");
    }
}

/// One error for each mistake in a group, and none in what comes after it or calls a member.
#[test]
fn group_errors() {
    let after = "proc after() -> i64 { let x = a(); let y = b(); x + y }";
    let b = "proc b() -> i64 { a() }";
    let m = only("E1044", &format!("rec {{ fn a() -> i64 {{ 1 }} {b} }} {after}"));
    assert!(m.contains("`fn`") && m.contains("found keyword `proc`"), "{m}");
    only("E1044", "rec { fn a() -> i64 { 1 } type A { a } } fn d() -> i64 { a() }");
    only("E0100", "rec { fn a(n: i64) -> i64 decreases { 1 } fn b(n: i64) -> i64 decreases n { 1 } } fn d() -> i64 { a(b(1)) }");
    only("E1044", &format!("rec {{ {b} export fn a() -> i64 {{ 1 }} }} {after}"));
    only("E1044", "rec { type A { a } proc c() -> i64 { 1 } } proc d() -> i64 { c() }");
    only("E1044", "rec { axiom c: i64; }");
    only("E1044", "rec { extern proc c() -> i64 = \"env\" \"c\"; proc d() -> i64 { c() } } proc e() -> i64 { d() }");
    only("E1044", "rec { } proc e() -> i64 { 1 }");
    // Something wrong inside of a member, of a signature, between members, at the end.
    only("E0100", &format!("rec {{ proc a() -> i64 {{ 1 + }} {b} }} {after}"));
    only("E0100", &format!("rec {{ {b} proc a() -> i64 {{ (1 }} }} {after}"));
    only("E0100", &format!("rec {{ {b} proc a() -> {{ 1 }} }} proc after() -> i64 {{ b() }}"));
    only("E0100", &format!("rec {{ proc a() -> i64 {{ 1 }} ; {b} }} {after}"));
    only("E0100", &format!("rec {{ proc a() -> i64 {{ 1 }} let {b} }} {after}"));
    only("E0100", "rec { export }");
    // An error before a group does not reach into it.
    only(
        "E0100",
        "fn z() -> i64 { 1 + rec { fn a(n: i64) -> i64 decreases n { b(n) } fn b(n: i64) -> i64 decreases n { 1 } } fn d() -> i64 { a(1) }",
    );
    only("E0100", "rec proc c() -> i64 { 1 }");
    only("E0100", "rec { proc c() -> i64 { 1 }");
    // A group is no member, and a word of that name is free everywhere else.
    only("E0100", "rec { rec { proc c() -> i64 { 1 } } }");
    // Names: taken, twice in the group, and a member that is unknown.
    only("E1003", "rec { proc c() -> i64 { d() } proc p(x: i64) -> i64 { c() } proc d() -> i64 { p(1) } }");
    only("E1003", "rec { proc c() -> i64 { 1 } proc c() -> i64 { 2 } }");
    only("E1001", &format!("rec {{ proc a() -> i64 {{ c() }} {b} }} {after}"));
    // The signatures cannot see the group.
    only("E1010", "rec { proc c() -> i64 { 1 } proc d(ghost h: Eq(i64, c(), 1)) -> i64 { 1 } }");
}

/// A proc that is declared further down is what a group is for, and the error says so.
#[test]
fn a_call_of_a_later_proc_says_what_to_do() {
    let note = |src: &str| {
        let d = errs(src);
        assert_eq!((d.len(), d[0].code), (1, "E1001"), "{}", render(&d));
        d[0].notes.join(" ")
    };
    assert!(note("proc a() -> i64 { b() } proc b() -> i64 { a() }").contains("`rec { proc .. proc .. }`"));
    assert!(note("proc a() -> i64 { b() } rec { proc c() -> i64 { b() } proc b() -> i64 { a() } }").contains("`rec { proc .. proc .. }`"));
    // A group of `fn`s needs measures, and nothing else goes in one.
    assert!(note("fn a() -> i64 { b() } fn b() -> i64 { a() }").contains("`rec { fn .. decreases n { .. } fn .. }`"));
    assert!(!note("type A { a(b: B) } type B { b }").contains("rec"));
}

/// The codes of the short forms (LANGUAGE.md 3.7); `light.rs` says more about them.
#[test]
fn short_form_errors() {
    only("E1070", "fn t() -> Str { $\"a } b\" }");
    only("E1071", "fn t(n: i64) -> i64 where i64 { n }");
    only("E1072", "type T { a(n: i64, ok: Bool) where 0 <= n, ok }");
    only("E0003", "fn t() -> i64 { 0x }");
    only("E0003", "fn t() -> i64 { 0x1__0 }");
    only("E0003", "fn t() -> i64 { 0xfg }");
    only("E0002", "fn t() -> i64 { 0x8000000000000000 }");
    only("E0005", "fn t() -> Str { $\"a {1\n}");
    only("E0100", "fn t() -> Str { $\"a {} b\" }");
    only("E0100", "fn t() -> Str { $\"a {1 2} b\" }");
    only("E0100", "fn t(a: i64) -> i64 { a[1 }");
    only("E0100", "proc t(x) { 1 }");
    only("E0100", "fn t(f: proc(x)) -> i64 { 1 }");
    // More of these in `tests/forms.rs`.
    only("E0120", "fn t() -> i64 { \"\"\"a\"\"\" }");
    only("E0121", "fn t(x: i64) -> Bool { x in 3..3 }");
    only("E0122", "type P { p(x: i64) } fn t(p: P) -> P { p with { x = 1, x = 2 } }");
    only("E0123", "type T = i64");
    only("E0124", "proc t() { for i in 0..3 { continue(i) } }");
    only("E0124", "proc t() -> i64 { for i in 0..3 with s: i64 = 0 { continue(1, 2) } }");
    only("E0125", "fn g(n: i64) -> i64 { n } proc t() { for b in g(1) { b; } }");
    only("E0126", "fn g(n: i64) -> i64 { n } fn t() -> i64 { g(m = 1) }");
    only("E0127", "const A: i64 = 1 + A;");
    only("E0127", "fn g() -> i64 { 1 } const A: i64 = 1 + g();");
    only("E0127", "const A: i64 = [1, 2];");
    only("E0128", "const A: i64 = 1; fn f(n: i64) -> i64 { match n { 0 => 1, A => 2 } }");
    only("E0126", "proc t() -> i64 { loop (i: i64 = 0) -> i64 { if i < 3 { continue(j = i) } else { break(i) } } }");
    only("E1005", "proc t() -> i64 { for i in 0..3 with i: i64 = 0 { i } }");
    only("E0100", "proc t() { for i 0..3 {} }");
    only("E0100", "proc t() { for i in 0.. {} }");
    only("E0100", "proc t() { for i in 0..3 with s {} }");
    only("E0100", "type P { p(x: i64) } fn t(p: P) -> P { p with {} }");
    only("E0100", "type P { p(x: i64) } fn t(p: P) -> P { p with { x: 1 } }");
}

const RANK: &str = "interface Rank(T: Own) { fn le(ref a: T, ref b: T) -> Bool; law le_total(a: T, b: T) -> le(a, b) || le(b, a); }
    type P(A: Type) { p(a: A) } type S { s }";

#[test]
fn interface_errors() {
    // About one type, with something to ask for, each once, with names, and about the type.
    only("E1120", "interface A() { fn f(x: i64) -> i64; }");
    only("E1120", "interface A(T: Own, U: Own) { fn f(x: T) -> i64; }");
    only("E1120", "interface A(n: i64) { fn f(a: i64) -> i64; }");
    only("E1120", "interface A(T: Own) {}");
    only("E1120", "interface A(T: Own) { fn f(a: T) -> T; fn f(a: T) -> T; }");
    only("E1120", "interface A(T: Own) { fn zero() -> T; }");
    only("E1001", "interface A(T: Own) { fn f(a: T) -> Q; }");
    only("E1001", "interface A(T: Own) { fn f(a: T) -> T { b } }");
    // A member may only use those before it.
    only("E1120", "interface A(T: Own) { law l(a: T) -> f(a); fn f(ref a: T) -> Bool; }");
}

#[test]
fn bound_errors() {
    let e = |code, src: &str| only(code, &format!("{RANK} {src}"));
    e("E1121", "fn f(T: Type, x: T) -> T where T: Rankk { x }");
    e("E1121", "instance Rnk(i64) { fn le(a, b) { true } }");
    e("E1122", "fn f(x: i64) -> i64 where x: Rank { x }");
    e("E1122", "fn f(T: Type, x: T) -> T where U: Rank { x }");
    e("E1122", "type E(T: Own) : Own { e(x: T) where T: Rank }");
}

/// The interface and the type are in other files.
#[test]
fn an_instance_far_from_both() {
    let far = |names: &str| {
        let mut g = Globals::with_builtins();
        for (file, text) in [(0, RANK), (1, "type far.S { s }")] {
            parse_file(&mut g, file, text, &ParseOptions { allow_builtin: false, visible: None }).expect("a right file");
        }
        parse_file(&mut g, 2, names, &ParseOptions { allow_builtin: false, visible: None }).unwrap_err()
    };
    let diags = far("instance Rank(far.S) { fn le(a, b) { true } }");
    assert!(diags.len() == 1 && diags[0].code == "E1124", "{diags:?}");
    SEEN.lock().unwrap().insert("E1124");
}

#[test]
fn instance_errors() {
    let e = |code, src: &str| only(code, &format!("{RANK} {src}"));
    // The head is a type with parameters that differ, so that no two overlap.
    e("E1123", "instance Rank(P) { fn le(a, b) { true } }");
    e("E1123", "fn Al(A: Type) -> Type { P(A) } instance Rank(Al(A: Type)) { fn le(a, b) { true } }");
    e("E1001", "instance Rank(Nope) { fn le(a, b) { true } }");
    e("E1125", "instance Rank(S) { fn le(a, b) { true } } instance Rank(S) { fn le(a, b) { true } }");
    // Only `by derive` uses a function with the name of what the operators call.
    let shown = "interface std.Show(T: Own) { fn show(ref a: T) -> i64; } type D { d } instance std.Show(D) { fn show(a) { 1 } }";
    assert!(only("E1130", &format!("{shown} fn D.show(ref a: D) -> i64 {{ 2 }}")).contains("std.Show(D)"));
    // Members: missing, unknown, of the other kind, with other parameters.
    let m = e("E1126", "instance Rank(S) { law le_total(a, b) { auto } }");
    assert!(m.contains("`le`"), "{m}");
    e("E1126", "instance Rank(S) { fn le(a, b) { true } fn lt(a, b) { true } }");
    e("E1126", "instance Rank(S) { fn le(a, b) { true } fn le_total(a, b) { auto } }");
    e("E1126", "instance Rank(S) { fn le(a) { true } }");
    e("E1126", "instance Rank(S) { fn le(a, b) { true } fn le(a, b) { false } }");
    e("E1126", "interface Same(T: Own) where T: Rank { fn eq(ref a: T, ref b: T) -> Bool; } instance Same(S) { fn eq(a, b) { true } }");
    e("E1120", "interface Named(T: Own) { fn f(ref _: T, y: i64) -> i64; }");
    e("E1129", "instance Rank(S) by derive");
}

#[test]
fn bench_errors() {
    let long = "x".repeat(101);
    for name in ["", "  ", "a`b", "a\\\"b", "a\\\\b", "a\\nb", &long] {
        only("E5100", &format!("proc bench.each(run: proc(i: i64) -> i64) {{ }} bench \"{name}\" {{ 1 }}"));
    }
    // Its own proc for the round, which the library has.
    only("E1001", "bench \"a\" { 1 }");
    only("E1003", "proc bench.each(run: proc(i: i64) -> i64) { } bench \"a\" { 1 } bench \"a\" { 2 }");
    only("E0100", "bench \"a\" 1");
    // The word is a name elsewhere, and a block never has the name of a proc.
    ok("proc bench.each(run: proc(i: i64) -> i64) { } proc bench(bench: i64) -> i64 { bench } bench \"each\" { bench(1) }");
}

const CLOCK: &str = "service Clock { now() -> i64 = q, sleep(ns: i64) -> i64 = p } service Fake { get() -> i64 }";

#[test]
fn service_errors() {
    let e = |code, src: &str| only(code, &format!("{CLOCK} {src}"));
    // Nobody gives it: an operation, a proc that needs it, in a lambda, in what `provide` gives.
    let m = e("E1050", "proc t() -> i64 { Clock.now() }");
    assert!(m.contains("`needs Clock` on `t`") && m.contains("`provide Clock`"), "{m}");
    e("E1050", "proc a() -> i64 needs Clock { 1 } proc t() -> i64 { a() }");
    e("E1050", "proc t() -> i64 needs Fake { Clock.now() }");
    e("E1050", "proc t() -> i64 { let f: proc(x: i64) -> i64 = proc(x: i64) => Clock.sleep(x); f(1) }");
    e("E1050", "proc t() -> i64 { provide Clock { now() => Clock.now(), sleep(n) => n } { 1 } }");
    e("E1050", "proc t() -> i64 { let n = provide Clock { now() => 1, sleep(n) => n } { Clock.now() }; n + Clock.now() }");
    e("E1050", "proc test.t() -> Bool { Clock.now() == 1 }");
    // Not a service, and a service where a value is meant.
    e("E1051", "proc t() -> i64 needs p { 1 }");
    e("E1051", "proc t() -> i64 { provide Nat { } { 1 } }");
    e("E1051", "proc t() -> i64 needs Clock { let x = Clock; 1 }");
    e("E1051", "proc t() -> i64 needs Clock { Clock(1) }");
    e("E1051", "proc t(x: Clock) -> i64 { 1 }");
    // The wrong arguments, and the same service twice.
    e("E1052", "proc t() -> i64 needs Clock(i64) { 1 }");
    e("E1052", "service Store(T: Type) { get() -> T } proc t() -> i64 needs Store { 1 }");
    e("E1052", "proc t() -> i64 needs Clock, Clock { 1 }");
    e("E1052", "proc t() -> i64 { provide Fake { get() => 1 }, Fake { get() => 1 } { 1 } }");
    // Operations: missing, unknown, twice, with other parameters, and none in the module.
    let m = e("E1053", "proc t() -> i64 { provide Clock { now() => 1 } { 1 } }");
    assert!(m.contains("`sleep`"), "{m}");
    e("E1053", "proc t() -> i64 { provide Fake { get() => 1, put(x) => 1 } { 1 } }");
    e("E1053", "proc t() -> i64 { provide Fake { get() => 1, get() => 2 } { 1 } }");
    e("E1053", "proc t() -> i64 { provide Clock { now() => 1, sleep() => 1 } { 1 } }");
    e("E1053", "proc m.now() -> i64 { 1 } proc t() -> i64 { provide Clock = m { 1 } }");
    // `main`, a test and an export get the real operations, and there must be one.
    let m = e("E1054", "proc main() -> i64 needs Clock, Fake { 1 }");
    assert!(m.contains("`get`"), "{m}");
    // Once, however often it is used.
    e("E1054", "proc go() -> i64 needs Fake { 1 } proc test.t() -> Bool needs Fake { go() == go() }");
    e("E1054", "export proc t() -> i64 needs Fake { 1 }");
    // A `fn` calls no proc.
    e("E1055", "fn t() -> i64 needs Clock { 1 }");
    e("E1055", "fn t() -> i64 { Clock.now() }");
    e("E1055", "proc a() -> i64 needs Clock { 1 } fn t() -> i64 { a() }");
    // What would lose the need: the name as a value, and a call of what is started from outside.
    let m = e(
        "E1056",
        "proc a(x: i64) -> i64 needs Clock { x } proc ap(f: proc(x: i64) -> i64) -> i64 { f(1) } proc t() -> i64 needs Clock { ap(a) }",
    );
    assert!(m.contains("`Clock`"), "{m}");
    e("E1056", "proc main() -> i64 needs Clock { 1 } proc t() -> i64 { main() }");
}

#[test]
fn service_syntax_and_name_errors() {
    let e = |code, src: &str| only(code, &format!("{CLOCK} {src}"));
    e("E0100", "service { now() -> i64 }");
    e("E0100", "service S { now -> i64 }");
    e("E0100", "service S { now() -> }");
    e("E0100", "service S { now() -> i64 = }");
    e("E0100", "service S { 1() -> i64 }");
    e("E0100", "proc t() -> i64 needs { 1 }");
    e("E0100", "proc t() -> i64 { provide Clock { now => 1 } { 1 } }");
    e("E0100", "proc t() -> i64 { provide Clock { now() => 1, sleep(n) => n } }");
    e("E0100", "proc t() -> i64 { provide Clock = m.x() }");
    // Names: taken, unknown, further down, and hidden by nothing.
    e("E1003", "service p { now() -> i64 }");
    e("E1003", "service Clock { a() -> i64 }");
    e("E1004", "service S { a() -> i64, a() -> i64 }");
    e("E1001", "proc t() -> i64 { provide Clock { now() => 1, sleep(n) => m } { 1 } }");
    e("E1001", "proc t() -> i64 needs Clok { 1 }");
    e("E1001", "proc t() -> i64 needs Late { 1 } service Late { a() -> i64 }");
    only("E1005", "service S { a(x: i64, y: i64) -> i64 } proc t() -> i64 { provide S { a(n, n) => 1 } { 1 } }");
}

/// Words of the syntax of services are names everywhere else.
#[test]
fn words_of_services_are_free() {
    let src = "proc needs(provide: i64, service: i64) -> i64 { let needs = provide + service; needs }
proc service() -> i64 { let provide = 1; needs(provide, provide) }";
    assert!(ok(src).contains("needs"));
}

/// Who calls whom down to the operation, and both ways to repair it.
#[test]
fn a_missing_service_says_why_and_what_to_do() {
    let d = errs(&format!(
        "{PRELUDE} {CLOCK}
proc a(n: i64) -> i64 needs Clock {{ Clock.sleep(n) }}
proc b(n: i64) -> i64 needs Fake, Clock {{ a(n) }}
proc c(n: i64) -> i64 needs Fake {{ b(n) }}"
    ));
    assert_eq!((d.len(), d[0].code), (1, "E1050"), "{}", render(&d));
    assert_eq!(
        d[0].notes,
        [
            "`c` calls `b`, which calls `a`, which calls `Clock.sleep`",
            "hint: to let the caller of `c` give it, write `needs Clock` after the result type of `c`",
            "hint: to give it here, write `provide Clock { now() => .., sleep(ns) => .. } { .. }`",
        ]
    );
}

#[test]
fn foreign_errors() {
    let e = |code, src: &str| only(code, &format!("extern \"C\" type H; {src}"));
    let t = |params: &str| e("E4042", &format!("extern \"C\" proc f({params}) = \"c\" \"f\";"));
    // Types without a counterpart in C.
    let m = t("n: Nat");
    assert!(m.contains("`n`"), "{m}");
    t("n: Pair(i64, i64)");
    t("n: Bytes(4)");
    t("s: c.string");
    t("ref n: c.int");
    t("ref h: option.Owned(H)");
    t("n: c.is(five())");
    t("n: c.in(Nat)");
    t("n: c.out(Nat)");
    t("n: c.out(Bytes(4))");
    t("n: c.inout(Nat)");
    t("n: c.inout(c.string)");
    // One name for two results.
    t("result: c.out(c.int), a: c.out(c.int), a: c.out(c.int)");
    e("E4042", "extern \"C\" proc f() -> Nat = \"c\" \"f\";");
    e("E4042", "extern \"C\" proc f(result: c.out(c.int)) -> c.int = \"c\" \"f\";");
    // What stands for the dots.
    t("dots: c.rest, n: c.int");
    t("n: c.int, dots: c.rest, more: c.rest");
    let m = t("n: c.int, dots: c.rest, x: c.float");
    assert!(m.contains("`c.double`"), "{m}");
    // Procs that C calls.
    t("f: proc(n: Nat) -> c.int");
    t("f: proc(n: c.int) -> Nat");
    t("f: proc(n: c.int) -> c.string");
    t("f: proc(s: c.string) -> c.int");
    // Structs.
    e("E4042", "extern \"C\" type S { s(n: Nat) }");
    e("E4042", "extern \"C\" type S { s(h: H) }");
    e("E4042", "extern \"C\" type S { s }");
    // What does not parse is reported once, and does not hide what comes after it.
    for broken in ["proc f(n: ) = \"c\" \"f\";", "type S { s(n: ) }", "5;"] {
        e("E0100", &format!("extern \"C\" {broken} extern \"C\" type R; fn r(ref x: R) -> i64 {{ 1 }}"));
    }
    // A promise that C cannot keep.
    let p = |src: &str| e("E4043", src);
    p("extern \"C\" proc f(n: c.int) -> n < 5 = \"c\" \"f\";");
    p("extern \"C\" proc f(n: c.int, p: Eq(i64, n, 5)) = \"c\" \"f\";");
    p("extern \"C\" proc f(n: c.int) -> Eq(i64, 0, 1) = \"c\" \"f\";");
    p("extern \"C\" proc f(f: proc(ghost n: i64) -> c.int) = \"c\" \"f\";");
    p("extern \"C\" type S { s(n: c.int, ghost p: Eq(i64, n, 5)) }");
    // Memory that C gives is what the caller gave, and nothing in its type is up to C.
    p("extern \"C\" proc f(ghost n: i64) -> c.data(Array(i64, n)) = \"c\" \"f\";");
    p("extern \"C\" proc f() -> c.data(Array(i64, 1000)) = \"c\" \"f\";");
    p("extern \"C\" proc f(ghost T: Own, g: proc(ref d: c.data(T)) -> Unit) = \"c\" \"f\";");
    p("extern \"C\" proc f(ghost T: Own, ref d: c.data(T), g: proc(d: c.data(T)) -> Unit) = \"c\" \"f\";");
    p("extern \"C\" proc f(ghost n: i64, d: c.data(Array(i64, n)), g: proc(n: c.int, ref d: c.data(Array(i64, n))) -> Unit) = \"c\" \"f\";");
    // A type of the program with the name of the one in the library.
    e("E4042", "type option.Owned(T: Own) : Own { none(ghost p: Eq(Bool, 1 <= 0, true)), some(value: T) } extern \"C\" proc f() -> option.Owned(H) = \"c\" \"f\";");
    // C may write any number, and not every type takes any.
    t("ghost n: i64, d: c.inout(Array(Bool, n))");
    t("ghost T: Type, ghost n: i64, d: c.inout(Array(T, n))");
    e(
        "E4042",
        "type B { b(x: i64, ghost p: Eq(Bool, x < 3, true)) } extern \"C\" proc f(ghost n: i64, d: c.inout(Array(B, n))) = \"c\" \"f\";",
    );
    // No name in a declaration takes the place of another, or of a type that the generated declaration mentions.
    let m = t("x: c.uint, x: c.int");
    assert!(m.contains("`x` twice"), "{m}");
    t("ghost n: i64, n: c.int");
    t("f: proc(x: c.uint, x: c.int) -> Unit");
    e("E4042", "extern \"C\" type S { s(x: c.uint, x: c.int) }");
    for name in ["i64", "Bool", "f64", "Unit", "Str", "Bytes", "Array", "I32s", "I16s", "F32s", "Eq", "H"] {
        for ty in ["Unit", "c.int", "c.bool", "c.double", "H", "option.Owned(H)", "option.Owned(c.string)"] {
            e("E4042", &format!("extern \"C\" proc f(ghost {name}: Type) -> {ty} = \"c\" \"f\";"));
        }
        t(&format!("ghost n: i64, {name}: c.int, b: c.inout(Bytes(n))"));
        t(&format!("f: proc({name}: c.int) -> Unit"));
        e("E4042", &format!("extern \"C\" type S {{ s({name}: c.uint) }}"));
    }
    // Names.
    let n = |library: &str, symbol: &str| e("E4044", &format!("extern \"C\" proc f(n: c.int) = \"{library}\" \"{symbol}\";"));
    n("c", "");
    n("c", "a b");
    n("c", "vow.library");
    n("c", "a.b");
    n("c", "4a");
    n("c", "-[Class]");
    n("", "f");
    n("/usr/lib/libz.dylib", "f");
    n("../z", "f");
    // There is no `derive` that could read an option.
    e("E1089", "extern \"C\" type S { s(x: c.int @default(1)) }");
    e("E1089", "extern \"C\" type S { s(x: c.int) @name(\"t\") }");
    // Messages: without an object, and with the wrong number of arguments.
    e("E4042", "extern \"C\" proc f(n: c.int) = \"Foundation\" \"-[NSString length]\";");
    e("E4042", "extern \"C\" proc f(ref h: H, n: c.int) = \"Foundation\" \"-[NSString length]\";");
    e("E4042", "extern \"C\" proc f() -> H = \"Foundation\" \"+[NSString stringWithInt:]\";");
}

/// Test order is not guaranteed, so this test reruns every error test itself and then
/// checks that together they trigger every code in `codes::ALL`.
#[test]
fn every_code_is_exercised() {
    lexer_errors();
    float_literal_errors();
    parse_errors();
    operator_errors();
    depth_and_level_errors();
    resolution_errors();
    call_shape_errors();
    forbidden_proc_call();
    reserved_prefix_errors();
    string_errors();
    version_1_syntax_errors();
    version_1_resolution_errors();
    not_visible_error();
    pattern_errors();
    par_let_errors();
    lent_result_errors();
    derive_errors();
    errors_of_a_derive_of_the_program();
    property_errors();
    group_errors();
    short_form_errors();
    interface_errors();
    bound_errors();
    an_instance_far_from_both();
    instance_errors();
    service_errors();
    service_syntax_and_name_errors();
    bench_errors();
    foreign_errors();
    // Its places are tested in `tests/hoist.rs`.
    only("E1058", "proc t(x: i64) -> i64 { let a = if x < 1 { p(x)? } else { 2 }; a }");
    only("E1016", "proc t() -> i64 { let g = proc(x: i64) => x; 0 }");
    let mut seen = SEEN.lock().unwrap().clone();
    // What runs a `derive` finds it: `crates/cli/tests/made.rs`.
    seen.insert("E1087");
    let all: BTreeSet<&str> = codes::ALL.iter().map(|(c, _)| *c).collect();
    assert_eq!(seen, all);
}
