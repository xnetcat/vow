//! The forms of LANGUAGE.md 5.12, which stand for others: each is the same core term as what it
//! stands for, whatever the names around it are.

mod common;
use common::*;

/// Both texts are the same declarations.
#[track_caller]
fn same(short: &str, long: &str) {
    // A variable has its number beside its name. What is before an `in` is called `tested`.
    let core = |text: &str| ok_std(text).replace("tested", "v");
    assert_eq!(core(short), core(long), "{short}");
}

/// The only diagnostic of `src`: its code, the text it points at and the message.
#[track_caller]
fn one(src: &str) -> (&'static str, String, String) {
    let d = errs_std(src);
    assert_eq!(d.len(), 1, "{src}\n{}", render(&d));
    (d[0].code, src[d[0].span.start as usize..d[0].span.end as usize].to_string(), format!("{} {}", d[0].message, d[0].notes.join(" ")))
}

/// The bytes of the string literal `text`, written in a program.
#[track_caller]
fn string(text: &str) -> String {
    let core = ok_std(&format!("fn t() -> Str {{ {text} }}"));
    let (_, value) = core.rsplit_once(" = ").expect("a body");
    value.trim().to_string()
}

fn bool_fn(body: &str) -> String {
    format!("fn t(x: i64, y: i64, in: i64, tested: i64, ref s: Str, a: Bool) -> Bool {{ {body} }}")
}

#[test]
fn in_a_range_or_a_set_of_bytes() {
    for (short, long) in [
        ("x in 1..9", "1 <= x && x < 9"),
        ("x in 1..=9", "1 <= x && x <= 9"),
        ("x in 'a'..='z'", "97 <= x && x <= 122"),
        ("x in y..y + 2 * x", "y <= x && x < y + 2 * x"),
        ("x in -3..-1", "-3 <= x && x < -1"),
        ("x in 0..0x10", "0 <= x && x < 16"),
        ("x in \"+-\"", "x == '+' || x == '-'"),
        ("x in \"+\"", "x == '+'"),
        ("x in r\"\\\"", "x == '\\\\'"),
        ("x in \"\\n\\0\"", "x == '\\n' || x == 0"),
        ("5 in x..y", "x <= 5 && 5 < y"),
        ("a && x in 1..9", "a && (1 <= x && x < 9)"),
        ("x in 1..9 && a || a", "((1 <= x && x < 9) && a) || a"),
        ("!(x in 1..9)", "!(1 <= x && x < 9)"),
        // It is a name wherever it stands for a value.
        ("in in in..in", "in <= in && in < in"),
        ("in < x", "in < x"),
        // A value is computed once, before the numbers beside it.
        ("x + 1 in 1..9", "{ let v = x + 1; 1 <= v && v < 9 }"),
        ("Str.len(s) in \"ab\"", "{ let v = Str.len(s); v == 'a' || v == 'b' }"),
        // No name of the program is hidden by it.
        ("x + 1 in tested..in", "{ let v = x + 1; tested <= v && v < in }"),
        (
            "x + 1 in y..{ if (y + 1) in 2..3 { 4 } else { 5 } }",
            "{ let v = x + 1; y <= v && v < { if { let v = y + 1; 2 <= v && v < 3 } { 4 } else { 5 } } }",
        ),
    ] {
        same(&bool_fn(short), &bool_fn(long));
        // Where a condition is a type, too. A block does not stand there.
        if long.starts_with('{') {
            continue;
        }
        same(
            &format!("fn t(x: i64, y: i64, in: i64, tested: i64, a: Bool, ref s: Str) -> i64 where {short} {{ 1 }}"),
            &format!("fn t(x: i64, y: i64, in: i64, tested: i64, a: Bool, ref s: Str) -> i64 where {long} {{ 1 }}"),
        );
    }
}

#[test]
fn calls_of_procs_around_an_in() {
    let t = |body: &str| format!("proc p(x: i64) -> i64 {{ x }}\nproc t(x: i64) -> i64 {{ {body} }}");
    same(&t("if p(1) in 0..3 { 1 } else { 2 }"), &t("if { let v = p(1); 0 <= v && v < 3 } { 1 } else { 2 }"));
    // Like the second operand of `&&`: it runs only when the first says yes.
    same(&t("if x in 0..p(3) { 1 } else { 2 }"), &t("if 0 <= x && x < p(3) { 1 } else { 2 }"));
}

#[test]
fn what_no_number_can_be_in() {
    for (src, at) in [("x in 3..3", "3..3"), ("x in 'z'..='a'", "'z'..='a'"), ("x in \"\"", "\"\""), ("x in \"é\"", "\"é\"")] {
        let (code, text, message) = one(&bool_fn(src));
        assert_eq!((code, text.as_str()), ("E0121", at), "{message}");
    }
    assert!(one(&bool_fn("x in 3..3")).2.contains("`..=` includes the last number"));
    for src in ["x in 1..2 in 3..4", "x in 1..2 == a", "x in y", "x in 1", "1..2", "x == 1..2", "s[1..2]", "x in ..2", "x in 1.."] {
        assert_eq!(one(&bool_fn(src)).0, "E0100", "{src}");
    }
    assert_eq!(one(&bool_fn("x in 1...2")).0, "E0001");
}

#[test]
fn raw_strings() {
    for (raw, plain) in [
        (r##"r"a\d\\""##, r##""a\\d\\\\""##),
        (r##"r"""##, "\"\""),
        (r###"r#"say "hi""#"###, r#""say \"hi\"""#),
        (r####"r##"a"#b"##"####, r##""a\"#b""##),
        (r##"r"{x} \n""##, r#""{x} \\n""#),
        ("r\"é\"", "\"é\""),
    ] {
        assert_eq!(string(raw), string(plain), "{raw}");
    }
    assert_eq!(one("fn t() -> Str { r\"abc }").0, "E0004");
    assert_eq!(one("fn t() -> Str { r#\"abc\" }").0, "E0004");
    let d = errs_std("fn t() -> Str { r\"ab\n\" }");
    assert!(d[0].code == "E0005" && d[0].message.contains("r\"\"\""), "{}", d[0].message);
    // `r` is a name like any other.
    ok_std("fn t(r: i64, r2: i64) -> i64 { r + r2 }");
}

#[test]
fn strings_over_several_lines() {
    for (lines, plain) in [
        ("\"\"\"\n    a\n      b\n\n    c\n    \"\"\"", "a\\n  b\\n\\nc"),
        ("\"\"\"\n  a\n\n  \"\"\"", "a\\n"),
        ("\"\"\"\n  \"\"\"", ""),
        ("\"\"\"\n\n  \"\"\"", ""),
        ("\"\"\"\na\n\"\"\"", "a"),
        ("\"\"\"  \n  a\n  \"\"\"", "a"),
        ("\"\"\"\n\ta\n\t\tb\n\t\"\"\"", "a\\n\\tb"),
        // Fewer blanks than the others on an empty line; more stay.
        ("\"\"\"\n    a\n \n      \n    b\n    \"\"\"", "a\\n\\n  \\nb"),
        // Quotes, braces and escapes.
        ("\"\"\"\n  say \"hi\", \"\" {x} \\\\ \\t\\u{41}\\\"\"\"\n  \"\"\"", "say \\\"hi\\\", \\\"\\\" {x} \\\\ \\tA\\\"\\\"\\\""),
        // `\` at the end of a line joins it with the next.
        ("\"\"\"\n  a \\\n  b \\\n    c\\\n  \"\"\"", "a b   c"),
        ("\"\"\"\r\n  a\r\n\r\n  b\r\n  \"\"\"", "a\\n\\nb"),
        ("\"\"\"\n  a // no comment\n  \"\"\"", "a // no comment"),
        ("r\"\"\"\n  a\\n \"b\" \\\n  c\n  \"\"\"", "a\\\\n \\\"b\\\" \\\\\\nc"),
        ("r#\"\"\"\n  a\"\"\"\n  \"\"\"b\n  \"\"\"#", "a\\\"\\\"\\\"\\n\\\"\\\"\\\"b"),
        ("$\"\"\"\n  a {{b}}\n  \"\"\"", "a {b}"),
    ] {
        assert_eq!(string(lines), string(&format!("\"{plain}\"")), "{lines}");
    }
    // The values of a text, also at the ends of lines.
    let t = |text: &str| format!("fn t(x: i64, ref s: Str) -> Str {{ {text} }}");
    same(&t("$\"\"\"\n    {x}\n      b {s} c\n    {x + 1}\n    \"\"\""), &t("$\"{x}\\n  b {s} c\\n{x + 1}\""));
    same(&t("$\"\"\"\n  {\"\\\"\"}{$\"{x}\"}\n  \"\"\""), &t("$\"{\"\\\"\"}{$\"{x}\"}\""));
    // What follows on the line of the closing quotes.
    same("fn t() -> i64 { Str.len(\"\"\"\n  ab\n  \"\"\") + 1 }", "fn t() -> i64 { Str.len(\"ab\") + 1 }");
}

#[test]
fn strings_over_several_lines_that_are_wrong() {
    let e = |text: &str| {
        // Nothing after the string is misread: the second declaration has an error of its own.
        let src = format!("fn t() -> Str {{ {text} }}\nfn u() -> i64 {{ nope }}");
        let d = errs_std(&src);
        (d[0].code, src[d[0].span.start as usize..d[0].span.end as usize].to_string(), d[0].message.clone())
    };
    for (text, at, part) in [
        ("\"\"\"a\n  \"\"\"", "\"\"\"", "starts on the next line"),
        ("\"\"\"a\"\"\"", "\"\"\"", "starts on the next line"),
        ("\"\"\"\n  a\"\"\"", "\"\"\"", "on a line of its own"),
        ("\"\"\"\n    a\n   b\n    \"\"\"", "   b", "expected 4 spaces, found 3 spaces"),
        ("\"\"\"\n\ta\n  b\n\t\"\"\"", "  b", "expected 1 tabs, found 2 spaces"),
        ("$\"\"\"\n    a {1}\n  b\n    \"\"\"", "  b", "expected 4 spaces, found 2 spaces"),
        ("r\"\"\"\n    a\n  b\n    \"\"\"", "  b", "expected 4 spaces, found 2 spaces"),
    ] {
        let (code, found, message) = e(text);
        assert_eq!((code, found.as_str()), ("E0120", at), "{text}: {message}");
        assert!(message.contains(part), "{message}");
    }
    assert_eq!(one("fn t() -> Str { \"\"\"\n  a\n }").0, "E0004");
    assert_eq!(one("fn t() -> Str { \"\"\"").0, "E0004");
    assert_eq!(e("\"\"\"\n  a\\q\n  \"\"\"").0, "E0006");
    // A value of a text ends on its line.
    assert_eq!(one("fn t() -> Str { $\"\"\"\n  a {1\n  }\n  \"\"\" }").0, "E0005");
}
