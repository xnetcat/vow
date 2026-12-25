//! The second reader of statements (docs/LANGUAGE.md 9.6): what was checked for one text is compared with another
//! one. It has to be equal to its own text, and different from every other.

mod common;

use common::{read, repo};
use vow_core::{Decl, Span};
use vow_kernel::Env;
use vow_recheck::statement::{words, Statements};
use vow_syntax::{parse_file_expanding, Globals, ParseOptions};

/// Files that were parsed and checked, with their texts and what `derive` wrote.
#[derive(Clone)]
struct Checked {
    globals: Globals,
    env: Env,
    names: Vec<String>,
    texts: Vec<String>,
    derived: Vec<(Span, String)>,
}

impl Checked {
    fn new() -> Checked {
        Checked { globals: Globals::with_builtins(), env: Env::new(), names: Vec::new(), texts: Vec::new(), derived: Vec::new() }
    }

    fn add(&mut self, text: &str, library: bool) {
        self.try_add(text, library).unwrap_or_else(|e| panic!("{e}\n{text}"));
    }

    fn try_add(&mut self, text: &str, library: bool) -> Result<(), String> {
        let options = ParseOptions { allow_builtin: library, visible: None };
        let file = u32::try_from(self.texts.len()).expect("few files");
        let (decls, derived) = parse_file_expanding(&mut self.globals, file, text, &options).map_err(|e| format!("{e:?}"))?;
        for d in &decls {
            self.env.check_decl(d).map_err(|e| format!("{e:?}"))?;
            self.names.push(d.name().to_string());
        }
        self.texts.push(text.to_string());
        self.derived.extend(derived.into_iter().map(|d| (d.span, d.text)));
        Ok(())
    }

    fn library(names: &[&str]) -> Checked {
        let mut c = Checked::new();
        for name in names {
            c.add(&read(&repo().join(format!("std/{name}.vow"))), true);
        }
        c
    }

    /// The differences between what was checked and `texts`, each with its code.
    fn against(&self, texts: &[String]) -> Vec<String> {
        let mut s = Statements::default();
        for (file, text) in (0..).zip(texts) {
            s.read(file, text);
        }
        for (span, text) in &self.derived {
            s.read_derived(*span, text);
        }
        let declared = |n: &str| self.env.decl(n);
        let mut out: Vec<String> = s.unread().iter().map(|u| format!("unread `{}`: {}", u.name, u.what)).collect();
        for name in &self.names {
            let Some(decl) = self.env.decl(name) else { continue };
            match s.compare(decl, &declared) {
                Ok(unsure) => out.extend(unsure.iter().map(|u| format!("unread `{}`: {}", u.name, u.what))),
                Err(ds) => out.extend(ds.iter().map(|d| format!("{}: {}", d.code, d.message))),
            }
        }
        out.extend(s.missing(&declared).iter().map(|d| format!("{}: {}", d.code, d.message)));
        out
    }
}

/// The library that the programs below use.
fn base() -> Checked {
    Checked::library(&["builtins", "std", "eq", "vec"])
}

/// `text` is equal to what was checked for it, and each text of `changed` is not.
fn pairs(cases: &[(&str, &[&str])]) {
    vow_kernel::with_big_stack(|| {
        let base = base();
        let mut bad = Vec::new();
        for (text, changed) in cases {
            let mut c = base.clone();
            c.add(text, false);
            let mut texts = c.texts.clone();
            let same = c.against(&texts);
            if !same.is_empty() {
                bad.push(format!("a difference where there is none:\n{text}\n{same:?}"));
            }
            for other in *changed {
                *texts.last_mut().expect("one") = other.to_string();
                let found = c.against(&texts);
                if !found.iter().any(|d| d.starts_with("E4109") || d.starts_with("E4110")) {
                    bad.push(format!("no difference:\n{text}\n{other}\n{found:?}"));
                }
            }
        }
        assert!(bad.is_empty(), "{}", bad.join("\n\n"));
    });
}

#[test]
fn the_library_says_what_was_checked() {
    vow_kernel::with_big_stack(|| {
        let c = Checked::library(&["builtins", "std", "eq", "option", "vec", "sort"]);
        assert_eq!(c.against(&c.texts), Vec::<String>::new());
    });
}

#[test]
fn parameters_conditions_and_results() {
    pairs(&[
        (
            "fn f(a: i64, b: i64) -> i64 where a < b { b - a }",
            &[
                "fn f(b: i64, a: i64) -> i64 where a < b { b - a }",
                "fn f(a: i64, b: i64) -> i64 where b < a { b - a }",
                "fn f(a: i64, b: i64) -> i64 where a <= b { b - a }",
                "fn f(a: i64, b: i64) -> i64 where !(a < b) { b - a }",
                "fn f(a: i64, b: i64) -> i64 { b - a }",
                "fn f(a: i64, b: i64) -> i64 where a < b, 0 < b { b - a }",
                "fn f(a: i64, b: i64) -> Bool where a < b { b - a }",
                "proc f(a: i64, b: i64) -> i64 where a < b { b - a }",
                "export fn f(a: i64, b: i64) -> i64 where a < b { b - a }",
                "fn f(a: i64, b: Bool) -> i64 where a < b { b - a }",
                "fn g(a: i64, b: i64) -> i64 where a < b { b - a }",
                "",
            ],
        ),
        (
            "fn f(ghost n: i64, ref v: Bytes(n), ghost h: 8 <= n) -> 0 <= n - 8 { auto }",
            &[
                "fn f(ghost n: i64, v: Bytes(n), ghost h: 8 <= n) -> 0 <= n - 8 { auto }",
                "fn f(n: i64, ref v: Bytes(n), ghost h: 8 <= n) -> 0 <= n - 8 { auto }",
                "fn f(ghost n: i64, ref v: Bytes(8), ghost h: 8 <= n) -> 0 <= n - 8 { auto }",
                "fn f(ghost n: i64, ref v: Bytes(n), ghost h: 8 <= n) -> 0 <= n - 9 { auto }",
                "fn f(ghost n: i64, ref v: Bytes(n), ghost h: 8 <= n) -> 0 <= n + 8 { auto }",
                "fn f(ghost n: i64, ref v: Bytes(n), ghost h: 8 <= n) -> 0 <= 8 - n { auto }",
                "fn f(ghost n: i64, ref v: Bytes(n), ghost h: 8 <= n) -> Eq(Bool, 0 <= n - 8, false) { auto }",
            ],
        ),
        (
            "fn down(n: i64) -> i64 decreases n { if n <= 0 { 0 } else { down(n - 1) } }",
            &[
                "fn down(n: i64) -> i64 { if n <= 0 { 0 } else { down(n - 1) } }",
                "fn down(n: i64) -> i64 decreases n + 1 { if n <= 0 { 0 } else { down(n - 1) } }",
            ],
        ),
    ]);
}

#[test]
fn operators_bind_as_the_reference_says() {
    pairs(&[
        (
            "axiom test.a : (a: i64, b: i64, c: i64) -> Eq(i64, a - b - c, a - (b + c));",
            &[
                "axiom test.a : (a: i64, b: i64, c: i64) -> Eq(i64, a - (b - c), a - (b + c));",
                "axiom test.a : (a: i64, b: i64, c: i64) -> Eq(i64, a - b - c, a - b + c);",
                "axiom test.a : (a: i64, b: i64, c: i64) -> Eq(i64, a - (b + c), a - b - c);",
                "axiom test.a : (a: i64, c: i64, b: i64) -> Eq(i64, a - b - c, a - (b + c));",
            ],
        ),
        (
            "axiom test.b : (a: i64, b: i64, c: i64) -> Eq(Bool, a + b * c < c && a < b || b == c, true);",
            &[
                "axiom test.b : (a: i64, b: i64, c: i64) -> Eq(Bool, (a + b) * c < c && a < b || b == c, true);",
                "axiom test.b : (a: i64, b: i64, c: i64) -> Eq(Bool, a + b * c < c && (a < b || b == c), true);",
                "axiom test.b : (a: i64, b: i64, c: i64) -> Eq(Bool, a + b * c < c || a < b && b == c, true);",
                "axiom test.b : (a: i64, b: i64, c: i64) -> Eq(Bool, a + b * c > c && a < b || b == c, true);",
            ],
        ),
        (
            "axiom test.c : (a: i64, p: Bool) -> Eq(Bool, !p && -a != 1, a == -9223372036854775808);",
            &[
                "axiom test.c : (a: i64, p: Bool) -> Eq(Bool, !(p && -a != 1), a == -9223372036854775808);",
                "axiom test.c : (a: i64, p: Bool) -> Eq(Bool, !p && a != 1, a == -9223372036854775808);",
                "axiom test.c : (a: i64, p: Bool) -> Eq(Bool, !p && -a == 1, a == -9223372036854775808);",
                "axiom test.c : (a: i64, p: Bool) -> Eq(Bool, !p && -a != 1, a == -9223372036854775807);",
                "axiom test.c : (a: i64, p: Bool) -> Eq(Bool, !p && -a != 1, a == 9223372036854775807);",
            ],
        ),
    ]);
}

#[test]
fn types_and_services() {
    pairs(&[
        (
            "type Span(n: i64) { mk(from: i64, to: i64, ghost ok: from <= to, ghost end: to <= n) }",
            &[
                "type Span(n: i64) { mk(to: i64, from: i64, ghost ok: from <= to, ghost end: to <= n) }",
                "type Span(n: i64) { mk(from: i64, to: i64, ghost ok: from <= to, ghost end: to < n) }",
                "type Span(n: i64) { mk(from: i64, to: i64, ghost ok: from <= to) }",
                "type Span(n: i64) { make(from: i64, to: i64, ghost ok: from <= to, ghost end: to <= n) }",
                "type Span(n: i64) : Own { mk(from: i64, to: i64, ghost ok: from <= to, ghost end: to <= n) }",
                "type Span(n: i64) { mk(from: i64, to: i64, ghost ok: from <= to, ghost end: to <= n), none }",
            ],
        ),
        ("type Two { left, right }", &["type Two { right, left }", "type Two { left }"]),
        (
            "fn Rel(T: Own) -> Type { (ref a: T, ref b: T) -> Bool } fn use(ghost T: Own, r: Rel(T), ref x: T) -> Bool { r(x, x) }",
            &[
                "fn Rel(T: Own) -> Type { (ref a: T, ref b: T) -> Bool } fn use(ghost T: Own, r: Rel(i64), ref x: T) -> Bool { r(x, x) }",
                "fn Rel(T: Own) -> Type { (ref a: T, ref b: T) -> Bool } fn use(ghost T: Own, r: (ref a: T) -> Bool, ref x: T) -> Bool { r(x, x) }",
            ],
        ),
        (
            "proc zero(n: i64) -> i64 { n } proc one(n: i64) -> i64 { n }
             service S { get(n: i64) -> i64 = zero, put(n: i64) -> i64 }
             proc user(n: i64) -> i64 needs S { S.put(S.get(n)) }",
            &[
                "proc zero(n: i64) -> i64 { n } proc one(n: i64) -> i64 { n }
                 service S { get(n: i64) -> i64 = one, put(n: i64) -> i64 }
                 proc user(n: i64) -> i64 needs S { S.put(S.get(n)) }",
                "proc zero(n: i64) -> i64 { n } proc one(n: i64) -> i64 { n }
                 service S { get(n: i64) -> i64 = zero }
                 proc user(n: i64) -> i64 needs S { S.put(S.get(n)) }",
                "proc zero(n: i64) -> i64 { n } proc one(n: i64) -> i64 { n }
                 service S { get(n: i64) -> i64 = zero, put(n: i64) -> Bool }
                 proc user(n: i64) -> i64 needs S { S.put(S.get(n)) }",
                "proc zero(n: i64) -> i64 { n } proc one(n: i64) -> i64 { n }
                 service S { get(n: i64) -> i64 = zero, put(n: i64) -> i64 }
                 proc user(n: i64) -> i64 { S.put(S.get(n)) }",
            ],
        ),
        // What is started from outside has no parameters for what it needs, a test with parameters has.
        (
            "proc one(ghost T: Type) -> i64 { 1 }
             service S(T: Type) { get() -> i64 = one }
             export proc a(n: i64) -> i64 needs S(i64) { S.get() + n }
             proc test.b() -> Bool needs S(Bool) { S.get() == 1 }
             proc test.c(n: i64) -> Bool needs S(i64) { S.get() == n }
             proc main() needs S(i64) { }",
            &["proc one(ghost T: Type) -> i64 { 1 }
               service S(T: Type) { get() -> i64 = one }
               export proc a(n: i64) -> i64 needs S(i64) { S.get() + n }
               proc test.b() -> Bool needs S(Bool) { S.get() == 1 }
               proc test.c(n: i64) -> Bool { S.get() == n }
               proc main() needs S(i64) { }"],
        ),
        (
            "extern proc beep(n: i64) -> Unit = \"host\" \"beep\";",
            &["extern proc beep(n: i64) -> Unit = \"host\" \"boop\";", "extern proc beep(n: i64) -> i64 = \"host\" \"beep\";"],
        ),
        ("proc main() { }", &["proc main() -> Bool { true }", "proc main(n: i64) { }"]),
    ]);
}

#[test]
fn a_form_that_it_does_not_know_is_reported() {
    let mut s = Statements::default();
    s.read(0, "fn a() -> i64 { 1 } fn b(x: i64 ~ 3) -> i64 { ~ } fn c() -> i64 { 2 }");
    assert_eq!(s.unread().iter().map(|u| u.name.as_str()).collect::<Vec<_>>(), ["b"]);
    assert!(s.written("a").is_some() && s.written("b").is_none() && s.written("c").is_some());
}

/// Each is equal to its own text: the forms of section 3 that statements of the library do not have.
#[test]
fn every_form_that_a_statement_can_have() {
    let forms = [
        "fn f(ghost h: Eq(i64, 0xff, 2_5_5), ghost i: Eq(i64, 'a', '\\x61'), ghost j: Eq(i64, -5, - 5)) -> i64 { 1 }",
        "fn f(ghost h: Eq(Str, \"a\\n\\u{e9}\", \"a\\né\")) -> i64 { 1 }",
        "fn f(x: f64, ghost h: Eq(Bool, x *. 2.5 -. 1.5e3 <. -1.0 || x ==. x && !(x !=. x), true)) -> i64 { 1 }",
        "fn f(b: Bool, c: Bool, ghost h: b, ghost i: !c, ghost j: b && !c || c) -> i64 { 1 }",
        "fn even(n: i64) -> Bool { i64.rem(n, 2) == 0 } fn f(n: i64) -> i64 where even(n), n != 3 { 1 }",
        "fn f(x: i64) -> { let y = x + 1; ghost let z: i64 = y; Eq(i64, z, x + 1) } { refl(i64, x + 1) }",
        "fn f(b: Bool) -> if b { i64 } else { Bool } { if b { 1 } else { true } }",
        "fn f(b: Bool, c: Bool) -> Eq(i64, if b { 1 } else if c { 2 } else { 3 }, if b { 1 } else { if c { 2 } else { 3 } }) { refl(i64, if b { 1 } else if c { 2 } else { 3 }) }",
        "type N { z, s(n: N) } fn f(n: N) -> match n { z => i64, s(m) => match m { z => Bool, _ => i64 } } { match n as n returns (match n { z => i64, s(m) => match m { z => Bool, _ => i64 } }) { z => 1, s(m) => match m as m returns (match m { z => Bool, _ => i64 }) { z => true, s(k) => 1 } } }",
        "type P { p(a: i64, b: Bool) } type Q { q(p: P, n: i64) } fn f(q: Q, ghost h: Eq(Bool, q.p.b, true), ghost i: 0 < q.p.a + q.n) -> Eq(i64, q.p.a, q.p.a) { refl(i64, q.p.a) }",
        "fn f(ref s: Str, ref v: vec.Vec(i64), i: i64) -> i64 where 0 <= i, i < Str.len(s), i < vec.len(v), s[i] < 7, v[i] == 0 { s[i] }",
        "fn f(ghost T: Own, g: (ref a: T, ghost n: i64) -> (b: i64) -> Bool, h: T -> i64 -> Bool) -> i64 { 1 }",
        "proc f(ghost T: Own, g: proc(x: T, n: i64) -> T where 0 < n, h: proc(n: i64), x: T) -> T { g(x, 1, auto) }",
        "fn f(ghost P: i64 -> Type, ghost h: P(1)) -> Eq(Type, (fn(x: i64) => P(x))(1), P(1)) { refl(Type, P(1)) }",
        "fn k(ghost T: Type, x: T) -> T { x } fn f(x: i64) -> Eq(i64, k(x), k(i64, x)) { refl(i64, x) }",
        "fn f(x: option.Option(i64), ghost h: Eq(option.Option(i64), x, option.Option.none())) -> i64 { 1 }",
        "type B(ghost n: i64) : Own { b(ghost lo: 0 <= n, d: Bytes(n)) } fn f(ghost n: i64, b: B(n)) -> B(n) { b }",
        "rec { proc a(x: i64) -> i64 { if x < 1 { 0 } else { b(x - 1) } } export proc b(y: i64) -> i64 { a(y) } }",
        "type C { c(a: i64, b: i64) where a < b, d(n: i64) where ok: 0 < n } derive(eq)",
        "fn f(n: i64, m: i64) -> Eq(i64, (fn(n: i64) => n + m)(n), n + m) { refl(i64, n + m) }",
        "type Big(T: Type(1)) : Type(1) { big(t: T) } fn f(x: Big(Type)) -> Type { match x { big(t) => t } }",
        "// a comment (\nfn f( // one }\n  a: i64, // two\n) -> i64 { let s = \"}\"; Str.drop(s); '}' }",
    ];
    vow_kernel::with_big_stack(|| {
        let base = Checked::library(&["builtins", "std", "eq", "vec", "option"]);
        let mut bad = Vec::new();
        for text in forms {
            let mut c = base.clone();
            let found = c.try_add(text, false).map_or_else(|e| vec![e], |()| c.against(&c.texts));
            if !found.is_empty() {
                bad.push(format!("{text}\n{found:?}"));
            }
        }
        assert!(bad.is_empty(), "{} of {}:\n{}", bad.len(), forms.len(), bad.join("\n\n"));
    });
}

/// Whatever a file has in it, reading it ends, and nothing is taken for something else.
#[test]
fn strange_texts_are_unread_and_do_no_harm() {
    let long = |a: &str, n: usize, b: &str| format!("fn f() -> {}1{} {{ }}", a.repeat(n), b.repeat(n));
    let n = 100_000;
    let texts = [
        long("(", n, ")"),
        long("-", n, ""),
        long("!", n, ""),
        long("", n, " + 1"),
        long("", n, " && 1"),
        long("", n, "(1)"),
        long("", n, ".a"),
        long("i64 -> ", n, ""),
        long("{ ", n, "; }"),
        long("if a { 1 } else ", n, ""),
        "fn f(x: 9223372036854775808) -> i64 { 1 }".into(),
        "fn f(x: 1 - 99999999999999999999999) -> i64 { 1 }".into(),
        "fn f(x: \"".into(),
        "fn f(".into(),
        "fn".into(),
        "fn f() -> i64 {".into(),
        "type T(".into(),
        "} } }".into(),
        "\u{0}\u{feff} \u{1f600}".into(),
        "rec { fn a() -> i64 { 1 }".into(),
    ];
    for text in &texts {
        vow_kernel::with_big_stack(|| {
            let mut s = Statements::default();
            s.read(0, text);
            assert!(!s.unread().is_empty() || text.starts_with("rec"), "{}", &text[..text.len().min(80)]);
        });
    }
}

#[test]
fn exports_are_told_in_their_own_words() {
    let text = "export proc f(a: i64, // how many\n  s: Str) -> Str { s }\nfn g() -> i64 { 1 }";
    let mut s = Statements::default();
    s.read(0, text);
    let exports: Vec<&str> = s.exports().collect();
    assert_eq!(exports, ["f"]);
    let at = s.written("f").expect("read");
    assert_eq!(words(&text[at.start as usize..at.end as usize]), "export proc f(a: i64, s: Str) -> Str");
}

/// What a changed word of a statement is.
fn changed(word: &str, others: &[&str], pick: usize) -> Option<String> {
    let to = match word {
        "<" => "<=",
        "<=" => "<",
        ">" => ">=",
        ">=" => ">",
        "+" => "-",
        "-" => "+",
        "*" => "+",
        "==" => "!=",
        "!=" => "==",
        "&&" => "||",
        "||" => "&&",
        "true" => "false",
        "false" => "true",
        "ghost" | "ref" => "",
        "Type" => "Own",
        "i64" => "Bool",
        "fn" | "proc" | "type" | "axiom" | "builtin" | "service" | "extern" | "export" | "where" | "decreases" | "needs" | "derive" => {
            return None
        }
        w if w.parse::<u64>().is_ok() => return Some(format!("{}", w.parse::<u64>().ok()?.wrapping_add(1))),
        w if w.starts_with(|c: char| c.is_ascii_alphabetic()) => others.iter().cycle().skip(pick).find(|o| **o != w)?,
        _ => return None,
    };
    Some(to.to_string())
}

/// The words, numbers and operators of a statement, each with where it is.
fn parts(text: &str) -> Vec<(usize, &str)> {
    let mut out = Vec::new();
    let mut at = 0;
    while at < text.len() {
        let rest = &text[at..];
        let c = rest.chars().next().expect("not at the end");
        let long = |f: fn(char) -> bool| rest.find(|c| !f(c)).unwrap_or(rest.len());
        let n = if rest.starts_with("//") {
            rest.find('\n').unwrap_or(rest.len())
        } else if c.is_ascii_alphanumeric() || c == '_' {
            long(|c| c.is_ascii_alphanumeric() || c == '_')
        } else if "<>=!&|+-*".contains(c) {
            long(|c| "<>=!&|+-*.".contains(c))
        } else {
            c.len_utf8()
        };
        if !rest.starts_with("//") && !rest[..n].trim().is_empty() {
            out.push((at, &rest[..n]));
        }
        at += n;
    }
    out
}

/// One word of a statement of the library is changed, and what was checked for the true one is compared with it.
#[test]
fn every_changed_word_is_a_difference() {
    vow_kernel::with_big_stack(|| {
        let c = Checked::library(&["builtins", "std", "eq", "option", "vec", "sort"]);
        let mut whole = Statements::default();
        for (file, text) in (0..).zip(&c.texts) {
            whole.read(file, text);
        }
        let (mut made, mut missed) = (0, Vec::new());
        for name in c.names.iter().flat_map(|n| c.env.decl(n).into_iter().flat_map(Decl::names)) {
            let Some(at) = whole.written(name) else { continue };
            let Some(decl) = c.env.decl(name) else { continue };
            let text = &c.texts[at.file as usize][at.start as usize..at.end as usize];
            let parts = parts(text);
            let words: Vec<&str> = parts.iter().map(|p| p.1).filter(|w| w.starts_with(|c: char| c.is_ascii_lowercase())).collect();
            // Not the word before the name, nor the name.
            for (i, (start, word)) in parts.iter().enumerate().skip(2) {
                // The name of a parameter of a function type or of a lambda says nothing.
                let (before, after) = (&text[..*start], text[start + word.len()..].trim_start());
                let lambda = before.rfind(['(', ')']).is_some_and(|i| before[i..].starts_with('(') && before[..i].ends_with("fn"));
                if after.starts_with(':') || lambda {
                    continue;
                }
                let Some(to) = changed(word, &words, i) else { continue };
                let other = format!("{}{to}{} {{ }}", &text[..*start], &text[start + word.len()..]);
                let declared = |n: &str| c.env.decl(n);
                let mut s = Statements::default();
                s.read(0, &other);
                made += 1;
                let says = |d: &vow_core::Diag| d.message.contains(&format!("`{name}`"));
                if s.unread().is_empty() && !s.compare(decl, &declared).is_err_and(|ds| ds.iter().any(says)) {
                    missed.push(format!("`{word}` -> `{to}` at {start}: {}", vow_recheck::statement::words(&other)));
                }
            }
        }
        println!("{made} made");
        assert!(made > 5_000, "{made}");
        assert!(missed.is_empty(), "{} of {made}:\n{}", missed.len(), missed[..missed.len().min(60)].join("\n"));
    });
}

/// Types that have to be computed: a parameter that exists at run time has in the core term the function type that comes
/// out (5.5). Each is equal to its own text, and every change of what comes out is seen.
#[test]
fn types_that_are_computed() {
    let op = "fn Op(two: Bool) -> Type { if two { (a: i64, b: i64) -> i64 } else { (a: i64) -> i64 } } ";
    let by = "fn By(ghost n: i64, k: Vek(n)) -> Type { (a: Vek(n)) -> i64 } type Vek(n: i64) { v(x: i64) } ".to_string();
    // A type is declared before it is used.
    let by = by.split_once("type").map(|(f, t)| format!("type{t} {f}")).expect("both");
    let cases: Vec<(String, Vec<String>)> = [
        (op, "(f: Op(true))", &["(f: Op(false))", "(f: (a: i64) -> i64)", "(f: i64)", "(ghost f: Op(true))", "(f: Op(1 < 0))"][..]),
        (op, "(f: Op(1 < 2 && 0 <= 0))", &["(f: Op(1 < 2 && 0 < 0))", "(f: Op(!(1 < 2)))"]),
        (op, "(c: Bool, f: (x: i64) -> Op(c || true))", &["(c: Bool, f: (x: i64) -> Op(c && false))", "(c: Bool, f: (x: Bool) -> Op(true))"]),
        (op, "(f: proc(x: i64) -> i64, g: Op(true))", &["(f: proc(x: i64) -> i64, g: Op(false))", "(f: proc(x: i64) -> Bool, g: Op(true))"]),
        // An `if` and a block as the type itself.
        ("", "(f: if 1 < 2 { (a: i64) -> i64 } else { i64 })", &["(f: if 2 < 1 { (a: i64) -> i64 } else { i64 })", "(f: if 1 < 2 { (a: Bool) -> i64 } else { i64 })"]),
        ("", "(f: { let T: Type = i64; (a: T) -> T })", &["(f: { let T: Type = Bool; (a: T) -> T })", "(f: { let T: Type = i64; (a: T) -> Bool })"]),
        ("", "(f: { let T = i64; (a: T, b: T) -> T })", &["(f: { let T = i64; (a: T) -> T })"]),
        // Type functions with a match, a `let`, `where` and `&&`.
        (
            "type K { one, two(n: i64) } fn F(k: K) -> Type { match k { one => (a: i64) -> i64, two(n) => (a: i64, ghost h: Eq(i64, a, n)) -> i64 } } ",
            "(f: F(K.two(7)))",
            &["(f: F(K.two(8)))", "(f: F(K.one))"],
        ),
        ("fn F(T: Type) -> Type { let U = T; (a: U) -> T } ", "(ghost A: Type, f: F(A))", &["(ghost A: Type, f: F(i64))", "(ghost A: Type, f: (a: A) -> i64)"]),
        ("fn F(n: i64) -> Type where 0 <= n { (a: i64) -> Eq(i64, a, n) } ", "(f: F(3))", &["(f: F(4))"]),
        ("fn F(b: Bool, c: Bool) -> Type { if b && c { (a: i64) -> i64 } else { (a: Bool) -> i64 } } ", "(f: F(true, 1 == 1))", &["(f: F(true, 1 == 2))"]),
        ("fn F(T: Own) -> Type { (ref a: T) -> i64 } ", "(f: F(Str))", &["(f: (a: Str) -> i64)", "(f: F(Bytes(3)))"]),
        ("fn F(T: Type) -> Type { (n: i64) -> T } fn G(T: Type) -> Type { F(F(T)) } ", "(f: G(Bool))", &["(f: G(i64))", "(f: F(Bool))"]),
        // A first argument that is left out, from a value and in a computed number.
        (&by, "(k: i64, v: Vek(k + 1), f: By(v))", &["(k: i64, v: Vek(k + 1), f: By(k, Vek.v(1)))", "(k: i64, v: Vek(k), f: By(k + 1, Vek.v(1)))"]),
        ("fn By(ghost T: Type, x: T) -> Type { (a: T) -> i64 } ", "(k: i64, f: By(k + 1))", &["(k: i64, f: By(true))", "(k: i64, f: By(Bool, k == 1))"]),
        // A condition, a parameter behind the first arrows, and one of a lambda in a type.
        ("fn F(n: i64) -> Type { (a: i64, ghost h: a < n) -> i64 } ", "(f: F(5))", &["(f: F(6))"]),
        (op, "(f: (x: i64, ghost h: x < 1 + 1) -> Op(true))", &["(f: (x: i64, ghost h: x < 1 + 2) -> Op(true))"]),
        // A lambda and a field as arguments, and a first argument that only the expected type shows.
        (
            "fn F(g: (x: i64) -> i64) -> Type { (a: i64, ghost h: Eq(i64, g(a), 2)) -> i64 } ",
            "(f: F(fn(x: i64) => x + 1))",
            &["(f: F(fn(x: i64) => x + 2))", "(f: F(fn(x: i64) => 1 + 1))"],
        ),
        (
            "type P { p(n: i64, k: i64) } fn F(n: i64) -> Type { (a: i64, ghost h: a < n) -> i64 } ",
            "(p: P, f: F(p.n))",
            &["(p: P, f: F(p.k))", "(p: P, f: F(3))", "(p: P, f: F(p.n + 1))"],
        ),
        (&by, "(k: i64, f: By(Vek.v(k, 1)))", &["(k: i64, f: By(Vek.v(k + 1, 1)))", "(k: i64, f: By(3, Vek.v(1)))"]),
        // Other terms that are types: a call that returns what it is given, a field, a cast, a name of a `let`, a lambda.
        ("fn id(T: Type(1), x: T) -> T { x } ", "(f: id(Type, (a: i64) -> i64))", &["(f: id(Type, (a: i64) -> Bool))", "(f: id(Type, i64))"]),
        (
            "type B: Type(1) { b(T: Type, n: i64) } ",
            "(f: B.b((a: i64) -> i64, 2).T)",
            &["(f: B.b((a: i64) -> Bool, 2).T)", "(f: B.b(i64, 2).T)"],
        ),
        (
            "",
            "(f: Eq.elim(i64, 1, 1, fn(b: i64, h: Eq(i64, 1, b)) => Type, refl(i64, 1), (a: i64) -> i64))",
            &["(f: Eq.elim(i64, 1, 1, fn(b: i64, h: Eq(i64, 1, b)) => Type, refl(i64, 1), (a: i64) -> Bool))"],
        ),
        (
            op,
            "(ghost h: { let T = Op(false); Eq((f: T) -> i64, fn(f: T) => f(1), fn(f: T) => 2) })",
            &["(ghost h: { let T = Op(true); Eq((f: T) -> i64, fn(f: T) => f(1), fn(f: T) => 2) })"],
        ),
        ("", "(f: (fn(T: Type) => (a: T) -> T)(i64))", &["(f: (fn(T: Type) => (a: T) -> T)(Bool))", "(f: (fn(T: Type) => (a: T) -> i64)(Bool))"]),
        (op, "(ghost h: Eq((x: Op(true)) -> i64, fn(x: Op(true)) => 1, fn(x) => 1))", &["(ghost h: Eq((x: Op(true)) -> i64, fn(x: Op(false)) => 1, fn(x) => 1))"]),
    ]
    .iter()
    .map(|(before, params, others)| {
        let whole = |p: &str| format!("{before}fn use{p} -> i64 {{ 1 }}");
        (whole(params), others.iter().map(|o| whole(o)).collect())
    })
    .collect();
    let others: Vec<Vec<&str>> = cases.iter().map(|c| c.1.iter().map(String::as_str).collect()).collect();
    pairs(&cases.iter().zip(&others).map(|(c, o)| (c.0.as_str(), o.as_slice())).collect::<Vec<_>>());
}

/// What the reader cannot compute is said, and only that part is left out: the rest of such a statement is compared,
/// and a type that is not computed never gets this answer.
#[test]
fn what_is_not_compared_hides_nothing_else() {
    vow_kernel::with_big_stack(|| {
        let mut c = base();
        let text =
            "type K { one, two(n: i64) } fn use(k: K, f: match K.one { one => (a: i64) -> i64, two(n) => i64 }, n: i64) -> i64 { n }";
        c.add(text, false);
        let mut texts = c.texts.clone();
        let mut against = |text: &str| {
            *texts.last_mut().expect("one") = text.to_string();
            c.against(&texts)
        };
        let said = against(text);
        assert!(said.len() == 1 && said[0].starts_with("unread `use`: the type of the parameter `f`"), "{said:?}");
        for (from, to) in
            [("n: i64) -> i64 { n }", "n: Bool) -> i64 { n }"), ("n: i64) -> i64 { n }", "n: i64) -> Bool { n }"), ("k: K", "ghost k: K")]
        {
            let said = against(&text.replace(from, to));
            assert!(said.iter().any(|s| s.starts_with("E4109")), "{to}: {said:?}");
        }
        for f in ["i64", "(a: i64) -> Bool", "(a: Bool) -> i64", "K", "Eq(i64, 1, 1)", "(a: i64, b: i64) -> i64"] {
            let start = text.find("match K.one").expect("there");
            let end = text.find(", n: i64) -> i64 { n }").expect("there");
            let said = against(&format!("{}{f}{}", &text[..start], &text[end..]));
            assert!(said.iter().any(|s| s.starts_with("E4109")), "{f}: {said:?}");
        }
        // Only the argument that is a match is not compared.
        let text = "type K { one, two(n: i64) } fn F(k: i64, n: i64) -> Type { (a: i64, ghost h: a < k, ghost g: a < n) -> i64 } \
             fn use(k: K, f: F(match k { one => 1, two(n) => n }, 3)) -> i64 { 1 }";
        let mut c = base();
        c.add(text, false);
        let mut texts = c.texts.clone();
        let mut against = |text: &str| {
            *texts.last_mut().expect("one") = text.to_string();
            c.against(&texts)
        };
        let said = against(text);
        assert!(said.len() == 1 && said[0].starts_with("unread `use`"), "{said:?}");
        for other in ["n }, 4)", "n }, nothing)", "n }, 3 + 1)"] {
            let said = against(&text.replace("n }, 3)", other));
            assert!(said.iter().any(|s| s.starts_with("E4109")), "{other}: {said:?}");
        }
    });
}

/// `auto` can leave a proof that it searched for (8.3), and a call may leave out what another name of a type shows (3.7).
#[test]
fn proofs_that_were_found_and_types_with_two_names() {
    let flag = "fn flag(b: Bool) -> i64 { if b { 1 } else { 1 } } fn one(n: i64, ghost h: Eq(i64, n, 1)) -> i64 { n } ";
    let names = "type P(V: Type) { p(x: V) } fn M(V: Type) -> Type { P(V) } fn N(V: Type) -> Type { M(V) } fn get(ghost V: Type, ref m: N(V)) -> i64 { 1 } \
                 fn S(n: i64) -> Type { P(i64) } fn size(ghost n: i64, ref m: S(n)) -> i64 { n } ";
    let cases: Vec<(String, Vec<String>)> = [
        (
            flag,
            "(b: Bool) -> Eq(i64, one(flag(b)), one(1))",
            &["(b: Bool) -> Eq(i64, one(flag(true)), one(1))", "(b: Bool) -> Eq(i64, flag(b), one(1))"][..],
        ),
        // An `auto` that is written stands for a proof and for nothing else.
        (
            flag,
            "(b: Bool) -> Eq(i64, one(flag(b), auto), one(1))",
            &["(b: Bool) -> Eq(i64, one(auto, auto), one(1))", "(b: Bool) -> Eq(i64, one(flag(b), auto), auto)"],
        ),
        (
            names,
            "(m: P(i64)) -> Eq(i64, get(m), 1)",
            &["(m: P(i64)) -> Eq(i64, get(P.p(3)), 1)", "(m: P(i64)) -> Eq(i64, get(i64, i64, m), 1)"],
        ),
        (names, "(m: S(3)) -> Eq(i64, size(3, m), 3)", &["(m: S(3)) -> Eq(i64, size(m), 3)", "(m: S(3)) -> Eq(i64, size(4, m), 3)"]),
    ]
    .iter()
    .map(|(before, says, others)| {
        let whole = |p: &str| format!("{before}fn use{p} {{ auto }}");
        (whole(says), others.iter().map(|o| whole(o)).collect())
    })
    .collect();
    let others: Vec<Vec<&str>> = cases.iter().map(|c| c.1.iter().map(String::as_str).collect()).collect();
    pairs(&cases.iter().zip(&others).map(|(c, o)| (c.0.as_str(), o.as_slice())).collect::<Vec<_>>());
}
