//! The second reader of statements (docs/LANGUAGE.md 9.6): what was checked for one text is compared with another
//! one. It has to be equal to its own text, and different from every other.

mod common;

use common::{read, repo};
use std::rc::Rc;
use vow_core::foreign::{CArg, CType, Foreign};
use vow_core::{DataDecl, Decl, FnDecl, Link, Sort, Span, Term};
use vow_kernel::Env;
use vow_recheck::statement::{words, Statements};
use vow_recheck::Rechecker;
use vow_syntax::{parse_file_expanding, Globals, ParseOptions};

/// Files that were parsed and checked, with their texts and what `derive` wrote.
#[derive(Clone)]
struct Checked {
    globals: Globals,
    env: Env,
    names: Vec<String>,
    /// The members of groups after the first, of which each is a declaration of its own in `env`.
    members: Vec<String>,
    texts: Vec<String>,
    derived: Vec<(Span, String)>,
}

impl Checked {
    fn new() -> Checked {
        Checked {
            globals: Globals::with_builtins(),
            env: Env::new(),
            names: Vec::new(),
            members: Vec::new(),
            texts: Vec::new(),
            derived: Vec::new(),
        }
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
            self.members.extend(d.fns().skip(1).map(|f| f.name.to_string()));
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
        for name in self.names.iter().chain(&self.members) {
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
    Checked::library(&["builtins", "std", "operators", "eq", "option", "vec"])
}

/// `text` is equal to what was checked for it, and each text of `changed` is not.
fn pairs(cases: &[(&str, &[&str])]) {
    pairs_in(base, cases);
}

/// The same with another library.
fn pairs_in(library: fn() -> Checked, cases: &[(&str, &[&str])]) {
    vow_kernel::with_big_stack(|| {
        let base = library();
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

/// The members of a group of `fn`s, and what each of them decreases.
#[test]
fn the_members_of_a_group() {
    let b = "fn b(m: i64) -> i64 decreases m { if 0 < m { a(m - 1) } else { 1 } }";
    let with = |a: &str| format!("rec {{ {a} {b} }}");
    let body = "{ if 0 < n { b(n - 1) } else { 0 } }";
    let others: Vec<String> = [
        format!("fn a(n: i64, k: i64) -> i64 decreases n {body}"),
        format!("fn a(n: i64) -> Bool decreases n {body}"),
        format!("export fn a(n: i64) -> i64 decreases n {body}"),
        format!("proc a(n: i64) -> i64 {body}"),
        format!("fn c(n: i64) -> i64 decreases n {body}"),
        format!("fn a(n: i64) -> i64 decreases 2 * n {body}"),
    ]
    .iter()
    .map(|a| with(a))
    .chain([with("")])
    .collect();
    pairs(&[(&with(&format!("fn a(n: i64) -> i64 decreases n {body}")), &others.iter().map(String::as_str).collect::<Vec<_>>())]);
}

/// Of which parameters the result is a part (LANGUAGE.md 7.5). A caller relies on it.
#[test]
fn what_a_result_is_a_part_of() {
    pairs(&[
        (
            "fn f(ref a: Str, ref b: Str) -> ref(a) Str { a }",
            &[
                "fn f(ref a: Str, ref b: Str) -> Str { a }",
                "fn f(ref a: Str, ref b: Str) -> ref Str { a }",
                "fn f(ref a: Str, ref b: Str) -> ref(b) Str { a }",
                "fn f(ref a: Str, ref b: Str) -> ref(a, b) Str { a }",
                "fn f(ref b: Str, ref a: Str) -> ref(a) Str { a }",
            ],
        ),
        ("fn f(ref a: Str, n: i64, ref b: Str) -> ref(a, b) Str { a }", &["fn f(ref a: Str, n: i64, ref b: Str) -> ref(b) Str { a }"]),
        ("proc f(ref a: Str, ref b: Str) -> ref Str { b }", &["proc f(ref a: Str, ref b: Str) -> ref(b) Str { b }"]),
        ("fn f(ref a: Str) -> Str { Str.clone(a) }", &["fn f(ref a: Str) -> ref Str { Str.clone(a) }"]),
        (
            "proc f(ref a: Str, ref b: Str, n: i64) -> ref(a) Str ends by n { a }",
            &[
                "proc f(ref a: Str, ref b: Str, n: i64) -> ref(b) Str ends by n { a }",
                "proc f(ref a: Str, ref b: Str, n: i64) -> ref(a) Str ends by n + 1 { a }",
                "proc f(ref a: Str, ref b: Str, n: i64) -> ref(a) Str ends { a }",
                "proc f(ref a: Str, ref b: Str, n: i64) -> Str ends by n { a }",
                "proc f(ref a: Str, ref b: Str, n: i64) ends by n { a }",
            ],
        ),
    ]);
}

/// A proc without a result gives `Unit` and `main` a status, and neither lends anything: what was checked has to say both.
#[test]
fn no_result_is_not_lent() {
    vow_kernel::with_big_stack(|| {
        let base = base();
        for (name, other) in [("main", "Unit"), ("g", "i64")] {
            let mut c = base.clone();
            c.add(&format!("proc {name}(ref a: Str) {{ }}"), false);
            assert_eq!(c.against(&c.texts), Vec::<String>::new());
            let mut s = Statements::default();
            (0..).zip(&c.texts).for_each(|(file, text)| s.read(file, text));
            let declared = |n: &str| c.env.decl(n);
            let Some(Decl::Fn(f)) = c.env.decl(name) else { panic!("`{name}` is a proc") };
            let found = |f: FnDecl| s.compare(&Decl::Fn(f), &declared).err().unwrap_or_default().iter().map(|d| d.code).collect::<Vec<_>>();
            assert_eq!(found(f.clone()), [""; 0], "{name}");
            assert_eq!(found(FnDecl { lends: Some(vec![0]), ..f.clone() }), ["E4109"], "{name}");
            let ret = Rc::new(Term::Global { name: other.into(), span: Span::NONE });
            assert_eq!(found(FnDecl { ret, ..f.clone() }), ["E4109"], "{name}");
        }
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
        (
            "proc f(n: i64) -> i64 ends { n }",
            &["proc f(n: i64) -> i64 forever { n }", "proc f(n: i64) -> i64 ends by n { n }", "fn f(n: i64) -> i64 { n }"],
        ),
        (
            "proc f(n: i64) -> i64 ends by n { if n <= 0 { 0 } else { f(n - 1) } }",
            &[
                "proc f(n: i64) -> i64 { if n <= 0 { 0 } else { f(n - 1) } }",
                "proc f(n: i64) -> i64 ends { if n <= 0 { 0 } else { f(n - 1) } }",
                "proc f(n: i64) -> i64 ends by n + 1 { if n <= 0 { 0 } else { f(n - 1) } }",
                "proc f(n: i64) -> i64 forever { if n <= 0 { 0 } else { f(n - 1) } }",
            ],
        ),
        (
            "proc f() forever { loop () -> Unit forever { continue() } }",
            &[
                "proc f() ends { loop () -> Unit forever { continue() } }",
                "proc f() -> i64 forever { loop () -> Unit forever { continue() } }",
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
        // The signs that wrap around bind as those without `%`.
        (
            "axiom test.w : (a: i64, b: i64, c: i64) -> Eq(i64, a +% b *% c - a -% 1, a - b);",
            &[
                "axiom test.w : (a: i64, b: i64, c: i64) -> Eq(i64, (a +% b) *% c - a -% 1, a - b);",
                "axiom test.w : (a: i64, b: i64, c: i64) -> Eq(i64, a -% b *% c - a -% 1, a - b);",
                "axiom test.w : (a: i64, b: i64, c: i64) -> Eq(i64, a +% b *% c + a -% 1, a - b);",
                "axiom test.w : (a: i64, b: i64, c: i64) -> Eq(i64, a +% b *% c - (a -% 1), a - b);",
                "axiom test.w : (a: i64, b: i64, c: i64) -> Eq(i64, a +% b *% c - a +% 1, a - b);",
                "axiom test.w : (a: i64, b: i64, c: i64) -> Eq(i64, a +% b +% c - a -% 1, a - b);",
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

/// Proofs know the value of a constant, so it belongs to its statement (3.7).
#[test]
fn constants() {
    pairs(&[
        (
            "const LIMIT: i64 = 4 * 1024;\nfn f(i: i64) -> i64 where i in 0..LIMIT { i }",
            &[
                // Both checkers would prove `i < 4096` from `i < LIMIT`, whatever the file says.
                "const LIMIT: i64 = 4 * 1025;\nfn f(i: i64) -> i64 where i in 0..LIMIT { i }",
                "const LIMIT: i64 = 4 + 1024;\nfn f(i: i64) -> i64 where i in 0..LIMIT { i }",
                "const LIMIT: Bool = 4 * 1024;\nfn f(i: i64) -> i64 where i in 0..LIMIT { i }",
                "fn LIMIT() -> i64 { 4 * 1024 }\nfn f(i: i64) -> i64 where i in 0..LIMIT { i }",
                "const LIMIT: i64 = [4096];\nfn f(i: i64) -> i64 where i in 0..LIMIT { i }",
                "const LIMIT: i64 = 4 * 1024;\nfn f(i: i64) -> i64 where i in 0..4096 { i }",
                "const LIMIT: i64 = 4 * 1024;\nfn f(i: i64) -> i64 where i in 0..=LIMIT { i }",
                "const LIMITS: i64 = 4 * 1024;\nfn f(i: i64) -> i64 where i in 0..LIMIT { i }",
                "fn f(i: i64) -> i64 where i in 0..LIMIT { i }",
            ],
        ),
        ("fn limit() -> i64 { 4 }", &["const limit: i64 = 4;"]),
        (
            "type Month = i64 where self in 1..=12\ntype P { p(m: Month, on: Bool, x: f64) }\ntype L : Own { l(name: Str, n: i64) }\n\
             const MAY: Month = 5;\nconst A: P = P.p(MAY, 1 < 2 && !false, 0.5 *. 3.0);\nconst B: L = L.l(\"b\", -3);\nconst S: Str = \"s\";",
            &[
                "type Month = i64 where self in 1..=12\ntype P { p(m: Month, on: Bool, x: f64) }\ntype L : Own { l(name: Str, n: i64) }\n\
                 const MAY: Month = 6;\nconst A: P = P.p(MAY, 1 < 2 && !false, 0.5 *. 3.0);\nconst B: L = L.l(\"b\", -3);\nconst S: Str = \"s\";",
                "type Month = i64 where self in 1..=12\ntype P { p(m: Month, on: Bool, x: f64) }\ntype L : Own { l(name: Str, n: i64) }\n\
                 const MAY: Month = 5;\nconst A: P = P.p(5, 1 < 2 && !false, 0.5 *. 3.0);\nconst B: L = L.l(\"b\", -3);\nconst S: Str = \"s\";",
                "type Month = i64 where self in 1..=12\ntype P { p(m: Month, on: Bool, x: f64) }\ntype L : Own { l(name: Str, n: i64) }\n\
                 const MAY: Month = 5;\nconst A: P = P.p(MAY, 1 < 2 && false, 0.5 *. 3.0);\nconst B: L = L.l(\"b\", -3);\nconst S: Str = \"s\";",
                "type Month = i64 where self in 1..=12\ntype P { p(m: Month, on: Bool, x: f64) }\ntype L : Own { l(name: Str, n: i64) }\n\
                 const MAY: Month = 5;\nconst A: P = P.p(MAY, 1 < 2 && !false, 0.5 *. 3.5);\nconst B: L = L.l(\"b\", -3);\nconst S: Str = \"s\";",
                "type Month = i64 where self in 1..=12\ntype P { p(m: Month, on: Bool, x: f64) }\ntype L : Own { l(name: Str, n: i64) }\n\
                 const MAY: Month = 5;\nconst A: P = P.p(MAY, 1 < 2 && !false, 0.5 *. 3.0);\nconst B: L = L.l(\"b\", 3);\nconst S: Str = \"s\";",
                "type Month = i64 where self in 1..=12\ntype P { p(m: Month, on: Bool, x: f64) }\ntype L : Own { l(name: Str, n: i64) }\n\
                 const MAY: Month = 5;\nconst A: P = P.p(MAY, 1 < 2 && !false, 0.5 *. 3.0);\nconst B: L = L.l(\"b\", -3);\nconst S: Str = \"t\";",
            ],
        ),
    ]);
}

/// `_` is the number of elements, and each element is compared.
#[test]
fn tables() {
    pairs(&[
        (
            "const T: vec.Table(i64, _) = [2, 3, 5];\nfn f(i: i64) -> i64 where i in 0..vec.len(T) { i }",
            &[
                // The kernel checked a table of three for `_`.
                "const T: vec.Table(i64, _) = [2, 3];\nfn f(i: i64) -> i64 where i in 0..vec.len(T) { i }",
                "const T: vec.Table(i64, _) = [2, 3, 5, 5];\nfn f(i: i64) -> i64 where i in 0..vec.len(T) { i }",
                "const T: vec.Table(i64, _) = [];\nfn f(i: i64) -> i64 where i in 0..vec.len(T) { i }",
                "const T: vec.Table(i64, 4) = [2, 3, 5];\nfn f(i: i64) -> i64 where i in 0..vec.len(T) { i }",
                "const T: vec.Table(i64, 3) = [2, 3];\nfn f(i: i64) -> i64 where i in 0..vec.len(T) { i }",
                "const T: vec.Table(Bool, _) = [2, 3, 5];\nfn f(i: i64) -> i64 where i in 0..vec.len(T) { i }",
                "const T: vec.Vec(i64) = [2, 3, 5];\nfn f(i: i64) -> i64 where i in 0..vec.len(T) { i }",
                "const T: vec.Table(i64, _) = [3, 2, 5];\nfn f(i: i64) -> i64 where i in 0..vec.len(T) { i }",
                "const T: vec.Table(i64, _) = [2, 3, 6];\nfn f(i: i64) -> i64 where i in 0..vec.len(T) { i }",
                "const T: i64 = 3;\nfn f(i: i64) -> i64 where i in 0..vec.len(T) { i }",
            ],
        ),
        ("const T: vec.Table(i64, 3) = [2, 3, 5];", &["const T: vec.Table(i64, 3) = [2, 3, 5, 7];", "const T: vec.Table(i64, 2) = [2, 3, 5];"]),
        ("const T: vec.Table(i64, _) = [];", &["const T: vec.Table(i64, _) = [0];", "const T: vec.Table(i64, 1) = [];"]),
        (
            "type M = i64 where self < 9\ntype L : Own { l(s: Str, m: M) }\nconst T: vec.Table(L, _) = [L.l(\"a\", 1), L.l(\"b\", 2 + 1),];\n\
             const U: vec.Table(M, _) = [1, 2];",
            &[
                "type M = i64 where self < 9\ntype L : Own { l(s: Str, m: M) }\nconst T: vec.Table(L, _) = [L.l(\"a\", 1), L.l(\"b\", 2 + 2),];\n\
                 const U: vec.Table(M, _) = [1, 2];",
                "type M = i64 where self < 9\ntype L : Own { l(s: Str, m: M) }\nconst T: vec.Table(L, _) = [L.l(\"a\", 1), L.l(\"c\", 2 + 1),];\n\
                 const U: vec.Table(M, _) = [1, 2];",
                "type M = i64 where self < 9\ntype L : Own { l(s: Str, m: M) }\nconst T: vec.Table(L, _) = [L.l(\"a\", 1), L.l(\"b\", 2 + 1),];\n\
                 const U: vec.Table(M, _) = [1, 3];",
                "type M = i64 where self < 9\ntype L : Own { l(s: Str, m: M) }\nconst T: vec.Table(L, _) = [L.l(\"a\", 1), L.l(\"b\", 2 + 1),];\n\
                 const U: vec.Table(i64, _) = [1, 2];",
            ],
        ),
    ]);
}

/// Each element of a list in a list is compared, and so is the number that a `_` stands for in the type of the inner one.
#[test]
fn tables_in_tables() {
    pairs(&[
        (
            "const T: vec.Table(vec.Vec(i64), _) = [[2, 3], [], [5]];",
            &[
                "const T: vec.Table(vec.Vec(i64), _) = [[2, 3], [], [6]];",
                "const T: vec.Table(vec.Vec(i64), _) = [[2, 3], [5]];",
                "const T: vec.Table(vec.Vec(i64), _) = [[2], [3], [5]];",
                "const T: vec.Table(vec.Vec(i64), _) = [[2, 3], [], [5, 5]];",
                "const T: vec.Table(vec.Vec(i64), _) = [[], [2, 3], [5]];",
            ],
        ),
        (
            "const T: vec.Table(vec.Table(i64, _), _) = [[2, 3], [5, 7]];",
            &[
                "const T: vec.Table(vec.Table(i64, _), _) = [[2], [5]];",
                "const T: vec.Table(vec.Vec(i64), _) = [[2, 3], [5, 7]];",
                "const T: vec.Table(vec.Table(i64, _), _) = [[2, 3], [7, 5]];",
                "const T: vec.Table(Array(i64, _), _) = [[2, 3], [5, 7]];",
            ],
        ),
        (
            "const T: Array(i64, _) = [2, 3, 5];",
            &["const T: Array(i64, _) = [2, 3];", "const T: Array(i64, _) = [2, 3, 6];", "const T: vec.Table(i64, _) = [2, 3, 5];"],
        ),
        (
            "type R : Own { r(s: Str, xs: vec.Vec(i64), a: Array(i64, 2)) }\nconst T: R = R.r(\"a\", [1, 2], [3, 4]);",
            &[
                "type R : Own { r(s: Str, xs: vec.Vec(i64), a: Array(i64, 2)) }\nconst T: R = R.r(\"a\", [1, 3], [3, 4]);",
                "type R : Own { r(s: Str, xs: vec.Vec(i64), a: Array(i64, 2)) }\nconst T: R = R.r(\"a\", [1, 2], [3, 5]);",
                "type R : Own { r(s: Str, xs: vec.Vec(i64), a: Array(i64, 2)) }\nconst T: R = R.r(\"a\", [1], [3, 4]);",
            ],
        ),
    ]);
}

/// What is long is not unread: the elements stand beside each other.
#[test]
fn a_long_table() {
    let table = |last: &str| format!("const T: vec.Table(i64, _) = [{}{last}];", "1 + 2 * 3, ".repeat(9_999));
    let (text, other) = (table("4"), table("5"));
    pairs(&[(&text, &[&other])]);
}

/// No element is skipped: one other number is found at every place of a list, also where the functions that take several elements begin
/// and end.
#[test]
fn every_element_of_a_table() {
    let table = |n: usize, wrong: Option<usize>| {
        let numbers: Vec<String> = (0..n).map(|i| if Some(i) == wrong { "-1".into() } else { i.to_string() }).collect();
        format!("const T: vec.Table(i64, _) = [{}];", numbers.join(", "))
    };
    vow_kernel::with_big_stack(|| {
        let base = base();
        for (n, places) in [(207, (0..207).collect::<Vec<_>>()), (4_200, [4_031, 4_032, 4_094, 4_095, 4_096, 4_097, 4_199].to_vec())] {
            let mut c = base.clone();
            c.add(&table(n, None), false);
            let mut texts = c.texts.clone();
            assert_eq!(c.against(&texts), Vec::<String>::new());
            for i in places {
                *texts.last_mut().expect("one") = table(n, Some(i));
                let found = c.against(&texts);
                assert!(
                    matches!(&found[..], [d] if d.starts_with("E4109") && d.contains(&format!("the element {i}"))),
                    "{i} of {n}: {found:?}"
                );
            }
        }
    });
}

/// 3.5: a function or a type comes before a variable, and a constant after it.
/// The parts of a statement stand beside each other, too. One that is different among thousands is found.
#[test]
fn a_long_statement() {
    let sum = vec!["x"; 900].join(" + ");
    let facts: Vec<String> = (0..25).map(|i| format!("p{i}: {sum} <= {i} || {i} < {sum}")).collect();
    let text = format!("fn f(x: i64, y: i64) -> i64 where {} {{ x }}\n", facts.join(", "));
    let other = text[..text.rfind("+ x").expect("a sum")].to_string() + "+ y { x }\n";
    pairs(&[(&text, &[&other])]);
}

#[test]
fn a_variable_and_a_constant() {
    const HEAD: &str =
        "type S { s(port: i64, name: i64) }\nconst server.port: i64 = 80;\nconst K: S = S.s(1, 2);\nconst K2.of: S = S.s(1, 2);\n\
                        fn q.port(n: i64) -> i64 { n }\n";
    let of = |s: &str| format!("{HEAD}{s}");
    let cases = [
        // The same words with another variable, which decides what they mean.
        (
            "axiom a : (server: S) -> server.port < 9;",
            vec!["axiom a : (other: S) -> server.port < 9;", "axiom a : (server: S) -> server.name < 9;"],
        ),
        (
            "axiom a : (other: S) -> server.port < 9;",
            vec!["axiom a : (server: S) -> server.port < 9;", "axiom a : (server: i64) -> server.port < 9;"],
        ),
        ("axiom a : (K: S) -> K.port < 9;", vec!["axiom a : (k: S) -> K.port < 9;"]),
        (
            "axiom a : (k: S) -> K.port < 9;",
            vec!["axiom a : (K: S) -> K.port < 9;", "axiom a : (k: S) -> K.name < 9;", "axiom a : (k: S) -> k.port < 9;"],
        ),
        ("axiom a : (k: S) -> K2.of.port < 9;", vec!["axiom a : (k: S) -> K2.of.name < 9;", "axiom a : (k: S) -> K.port < 9;"]),
        ("axiom a : (LIM: i64) -> LIM < 9;\nconst LIM: i64 = 3;", vec!["axiom a : (n: i64) -> LIM < 9;\nconst LIM: i64 = 3;"]),
        ("axiom a : (q: S) -> q.port(1) < 9;", vec!["axiom a : (q: S) -> q.port < 9;"]),
        // The binder of a function value and the name of a `let` hide a function with one word, too.
        (
            "fn len(n: i64) -> i64 { n }\naxiom a : (g: (n: i64) -> i64) -> Eq(i64, { let h = g; len(1) }, 1);",
            vec!["fn len(n: i64) -> i64 { n }\naxiom a : (g: (n: i64) -> i64) -> Eq(i64, { let len = g; len(1) }, 1);"],
        ),
    ];
    let texts: Vec<(String, Vec<String>)> = cases.iter().map(|(t, o)| (of(t), o.iter().map(|o| of(o)).collect())).collect();
    let others: Vec<Vec<&str>> = texts.iter().map(|(_, o)| o.iter().map(String::as_str).collect()).collect();
    let all: Vec<(&str, &[&str])> = texts.iter().zip(&others).map(|((t, _), o)| (t.as_str(), o.as_slice())).collect();
    pairs(&all);
}

/// A function `q.port` of another file is meant only where that file is imported, which is not read here.
#[test]
fn a_field_or_a_function_of_another_file() {
    vow_kernel::with_big_stack(|| {
        let mut c = base();
        c.add("type S { s(port: i64) }\nfn q.port(n: i64) -> i64 { n }\nconst u.port: i64 = 3;", false);
        c.add("fn f(q: S) -> i64 where q.port(1) < 9 { 1 }\nfn g(u: S) -> i64 where u.port < 9 { 1 }\nfn h(r: S) -> i64 where q.port(1) < 9 { 1 }", false);
        assert_eq!(c.against(&c.texts), ["unread `f`: whether `q.port` is a field"]);
        // It is none of both.
        let mut texts = c.texts.clone();
        *texts.last_mut().expect("one") =
            texts.last().expect("one").replace("q: S) -> i64 where q.port(1)", "q: S) -> i64 where q.port(2)");
        assert!(c.against(&texts).iter().any(|d| d.starts_with("E4109") && d.contains("`f`")));
    });
}

/// 3.5: a path with the name of a declaration means that only behind it, and before it the field.
#[test]
fn a_field_with_the_name_of_what_is_declared_later() {
    let a = "type A { a(n: i64, m: i64) }\n";
    let of = |t: &str| format!("{a}{t}");
    // Each with others that say another thing, by another field or by another order.
    let cases = [
        // A constructor of the type itself.
        (
            "type T { n(T: A, ghost h: 0 <= T.n) }",
            vec!["type T { n(T: A, ghost h: 0 <= T.m) }", "fn T.m(k: i64) -> i64 { k }\ntype T { n(T: A, ghost h: 0 <= T.m) }"],
        ),
        (
            "type T { m(k: i64), n(T: A) where 0 <= T.n && T.m <= 3 }",
            vec!["type T { m(k: i64), n(T: A) where 0 <= T.m && T.m <= 3 }", "type T { m(k: i64), n(T: A) where 0 <= T.n && T.n <= 3 }"],
        ),
        ("type T(T: A) { n(ghost h: 0 <= T.n) }", vec!["type T(T: A) { n(ghost h: 0 <= T.m) }"]),
        // The law itself.
        ("axiom a.n : (a: A) -> 0 <= a.n;", vec!["axiom a.n : (a: A) -> 0 <= a.m;"]),
        // The function itself, in its parameters, its result and its measure.
        (
            "fn g.n(g: A, ghost h: 0 <= g.n) -> Eq(Bool, 0 <= g.n, true) decreases g.n { auto }",
            vec![
                "fn g.n(g: A, ghost h: 0 <= g.m) -> Eq(Bool, 0 <= g.n, true) decreases g.n { auto }",
                "fn g.n(g: A, ghost h: 0 <= g.n) -> Eq(Bool, 0 <= g.m, true) decreases g.n { auto }",
                "fn g.n(g: A, ghost h: 0 <= g.n) -> Eq(Bool, 0 <= g.n, true) decreases g.m { auto }",
            ],
        ),
        // Later in the file: a function, a constructor, and the law that a measure makes.
        (
            "fn f(g: A, ghost h: 0 <= g.n) -> i64 { 0 }\nfn g.n(k: i64) -> i64 { k }",
            vec![
                "fn g.n(k: i64) -> i64 { k }\nfn f(g: A, ghost h: 0 <= g.n) -> i64 { 0 }",
                "fn f(g: A, ghost h: 0 <= g.m) -> i64 { 0 }\nfn g.n(k: i64) -> i64 { k }",
            ],
        ),
        (
            "type U { u(T: A, ghost h: 0 <= T.n) }\ntype T { n(k: i64) }",
            vec!["type T { n(k: i64) }\ntype U { u(T: A, ghost h: 0 <= T.n) }"],
        ),
        (
            "type R { r(unfold: i64) }\ntype B { b(n: R) }\nfn f(g: B, ghost h: 0 <= g.n.unfold) -> i64 { 0 }\nfn g.n(k: i64) -> i64 decreases k { if k <= 0 { 0 } else { g.n(k - 1) } }",
            vec!["type R { r(unfold: i64) }\ntype B { b(n: R) }\nfn g.n(k: i64) -> i64 decreases k { if k <= 0 { 0 } else { g.n(k - 1) } }\nfn f(g: B, ghost h: 0 <= g.n.unfold) -> i64 { 0 }"],
        ),
        // The signatures of a group are those before its members (5.9).
        (
            "rec {\n  proc g.a(g: A, ghost h: 0 <= g.n) -> i64 { g.n(1) }\n  proc g.n(k: i64) -> i64 where 0 <= k { k }\n}",
            vec![
                "rec {\n  proc g.a(g: A, ghost h: 0 <= g.m) -> i64 { g.n(1) }\n  proc g.n(k: i64) -> i64 where 0 <= k { k }\n}",
                "proc g.n(k: i64) -> i64 where 0 <= k { k }\nproc g.a(g: A, ghost h: 0 <= g.n) -> i64 { g.n(1) }",
            ],
        ),
        (
            "rec {\n  fn k.m(j: i64) -> i64 decreases j { if j <= 0 { 0 } else { k.a(A.a(1, 1), j - 1) } }\n  fn k.a(k: A, j: i64) -> i64 where k.m == 1 decreases j { if j <= 0 { 0 } else { k.m(j - 1) } }\n}",
            vec!["rec {\n  fn k.m(j: i64) -> i64 decreases j { if j <= 0 { 0 } else { k.a(A.a(1, 1), j - 1) } }\n  fn k.a(k: A, j: i64) -> i64 where k.n == 1 decreases j { if j <= 0 { 0 } else { k.m(j - 1) } }\n}"],
        ),
        // A function that is there comes first (3.5), and so does the type itself.
        (
            "fn g.n(k: i64) -> i64 { k }\nfn f(g: A, ghost h: g.n(2) <= g.m) -> i64 { 0 }",
            vec!["fn f(g: A, ghost h: g.n(2) <= g.m) -> i64 { 0 }\nfn g.n(k: i64) -> i64 { k }"],
        ),
        (
            "type t.S { s(t: A), more(t: A, rest: t.S) }",
            vec!["type t.S { s(t: A), more(t: A, rest: t.n) }"],
        ),
    ];
    let texts: Vec<(String, Vec<String>)> = cases.iter().map(|(t, o)| (of(t), o.iter().map(|o| of(o)).collect())).collect();
    let others: Vec<Vec<&str>> = texts.iter().map(|(_, o)| o.iter().map(String::as_str).collect()).collect();
    let all: Vec<(&str, &[&str])> = texts.iter().zip(&others).map(|((t, _), o)| (t.as_str(), o.as_slice())).collect();
    pairs(&all);
}

/// 3.7: a name is that of the parameter at its place, and moves nothing.
#[test]
fn names_of_arguments() {
    pairs(&[
        (
            "fn sub(from: i64, take: i64) -> i64 { from - take }\naxiom a : (n: i64) -> sub(from = n, take = 1) < n;",
            &[
                "fn sub(from: i64, take: i64) -> i64 { from - take }\naxiom a : (n: i64) -> sub(take = n, from = 1) < n;",
                "fn sub(from: i64, take: i64) -> i64 { from - take }\naxiom a : (n: i64) -> sub(from = 1, take = n) < n;",
                "fn sub(from: i64, take: i64) -> i64 { from - take }\naxiom a : (n: i64) -> sub(n, tale = 1) < n;",
                "fn sub(from: i64, take: i64) -> i64 { from - take }\naxiom a : (n: i64) -> sub(n, take = 2) < n;",
            ],
        ),
        (
            "type P { p(x: i64, y: i64) }\nfn low(ghost T: Own, ref v: vec.Vec(T), at: i64) -> i64 where at in 0..vec.len(v) { at }\n\
             axiom a : (ref v: vec.Vec(i64), ghost h: 3 < vec.len(v)) -> low(v = v, at = 3) < P.p(x = 1, y = 2).x;",
            &[
                "type P { p(x: i64, y: i64) }\nfn low(ghost T: Own, ref v: vec.Vec(T), at: i64) -> i64 where at in 0..vec.len(v) { at }\n\
                 axiom a : (ref v: vec.Vec(i64), ghost h: 3 < vec.len(v)) -> low(T = v, at = 3) < P.p(x = 1, y = 2).x;",
                "type P { p(x: i64, y: i64) }\nfn low(ghost T: Own, ref v: vec.Vec(T), at: i64) -> i64 where at in 0..vec.len(v) { at }\n\
                 axiom a : (ref v: vec.Vec(i64), ghost h: 3 < vec.len(v)) -> low(v = v, at = 3) < P.p(y = 1, x = 2).x;",
            ],
        ),
        // Nothing of the value before the `with` is left, so only its type says what it is.
        (
            "type P { p(x: i64, y: i64) }\ntype L { l(from: P, n: i64) }\nconst K: L = L.l(P.p(1, 2), 3);\naxiom a : (K.from with { x = 5, y = 6 }).x < 9;",
            &["type P { p(x: i64, y: i64) }\ntype L { l(from: P, n: i64) }\nconst K: L = L.l(P.p(1, 2), 3);\naxiom a : (K.n with { x = 5, y = 6 }).x < 9;",
              "type P { p(x: i64, y: i64) }\ntype L { l(from: P, n: i64) }\nconst K: L = L.l(P.p(1, 2), 3);\naxiom a : (K.to with { x = 5, y = 6 }).x < 9;"],
        ),
        // Of a type, and in one that is computed.
        (
            "type Row(n: i64) { row(ok: Bool) }\nfn Op(b: Bool) -> Type { if b { (x: i64) -> i64 } else { i64 } }\n\
             fn f(r: Row(n = 3), g: Op(b = true)) -> i64 { g(1) }",
            &[
                "type Row(n: i64) { row(ok: Bool) }\nfn Op(b: Bool) -> Type { if b { (x: i64) -> i64 } else { i64 } }\n\
                 fn f(r: Row(n = 4), g: Op(b = true)) -> i64 { g(1) }",
                "type Row(n: i64) { row(ok: Bool) }\nfn Op(b: Bool) -> Type { if b { (x: i64) -> i64 } else { i64 } }\n\
                 fn f(r: Row(m = 3), g: Op(b = true)) -> i64 { g(1) }",
                "type Row(n: i64) { row(ok: Bool) }\nfn Op(b: Bool) -> Type { if b { (x: i64) -> i64 } else { i64 } }\n\
                 fn f(r: Row(n = 3), g: Op(c = true)) -> i64 { g(1) }",
                "type Row(n: i64) { row(ok: Bool) }\nfn Op(b: Bool) -> Type { if b { (x: i64) -> i64 } else { i64 } }\n\
                 fn f(r: Row(n = 3), g: Op(b = false)) -> i64 { g(1) }",
            ],
        ),
        // A constant decides what a type is.
        (
            "const FAST: Bool = 1 < 2;\ntype C { c(on: Bool) }\nconst K: C = C.c(true);\nfn Op(b: Bool) -> Type { if b { (x: i64) -> i64 } else { i64 } }\n\
             fn f(g: Op(FAST), h: Op(K.on)) -> i64 { g(1) + h(2) }",
            &["const FAST: Bool = 1 < 2;\ntype C { c(on: Bool) }\nconst K: C = C.c(true);\nfn Op(b: Bool) -> Type { if b { (x: i64) -> i64 } else { i64 } }\n\
               fn f(g: Op(!FAST), h: Op(K.on)) -> i64 { g(1) + h(2) }",
              "const FAST: Bool = 1 < 2;\ntype C { c(on: Bool) }\nconst K: C = C.c(true);\nfn Op(b: Bool) -> Type { if b { (x: i64) -> i64 } else { i64 } }\n\
               fn f(g: Op(FAST), h: Op(!K.on)) -> i64 { g(1) + h(2) }"],
        ),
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
        "rec { fn a(x: i64) -> i64 decreases x { if x < 1 { 0 } else { b(x - 1) } } export fn b(y: i64) -> i64 decreases y { if 0 < y { a(y - 1) } else { 1 } } }",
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

/// The options for `derive` say nothing about the type, and hide nothing of it.
#[test]
fn options_are_read_past() {
    vow_kernel::with_big_stack(|| {
        let mut c = base();
        c.add("type C { c(a: i64, b: Bool) where 0 < a, d } type S : Own { s(n: i64) }", false);
        let mut texts = c.texts.clone();
        let mut against = |text: &str| {
            *texts.last_mut().expect("one") = text.to_string();
            c.against(&texts)
        };
        let text = "type C { c(a: i64 @x.name(\"a) where\", (1), -2) @short, b: Bool @default(true),) @hidden @get(\"/{a}\", vec.Vec(C)) where 0 < a, d @x() } \
                    @version(\"1.0\") derive (show) type S : Own { s(n: i64 @ y) } @z";
        assert_eq!(against(text), Vec::<String>::new());
        for (from, to) in [
            ("b: Bool @", "b: i64 @"),
            ("a: i64 @", "z: i64 @"),
            ("where 0 < a", "where 1 < a"),
            (" where 0 < a", ""),
            (", d @x()", ""),
            ("@short, b", "@short, more: i64, b"),
            (": Own {", "{"),
            ("s(n: i64 @ y)", "s(n: i64 @ y, m: i64)"),
        ] {
            assert!(text.contains(from), "{from}");
            let found = against(&text.replace(from, to));
            assert!(found.iter().any(|d| d.starts_with("E4109") || d.starts_with("E4110")), "{from} -> {to}: {found:?}");
        }
        // One that is not closed is not read, and never equal.
        let found = against(&text.replace("@z", "@z(\"a\""));
        assert!(!found.is_empty());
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

/// A file with a character that an editor shows in another way than it is read is not compared at all, wherever the character is.
#[test]
fn a_file_with_hidden_characters_says_nothing() {
    let text = "fn f(a: i64) -> i64 { // one\n  a\n}\n";
    let with = |c: &str| {
        let hidden = |at: &str| text.replacen(at, &format!("{at}{c}"), 1);
        [hidden("one"), hidden(" a"), format!("{text}// {c}"), format!("{text}{c}")]
    };
    let mut all: Vec<String> = with("\r").into();
    all.extend((0x2028..=0x202e).chain(0x2066..=0x2069).filter_map(char::from_u32).flat_map(|c| with(&c.to_string())));
    all.push(format!("\u{feff}{text}"));
    // Before a line feed the carriage return is the end of the line.
    all.retain(|t| t != text && !t.contains("\r\n"));
    let all: Vec<&str> = all.iter().map(String::as_str).collect();
    pairs(&[(text, &all)]);
    // These are not hidden, or end a line as LF does.
    vow_kernel::with_big_stack(|| {
        let mut c = base();
        c.add("// \u{2027}\u{202f}\u{2065}\u{206a}\u{e9}\r\nfn f(a: i64) -> i64 {\r\n  a // \u{200b}\r\n}\r\n", false);
        assert_eq!(c.against(&c.texts), [""; 0]);
    });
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
        ".." => "..=",
        "..=" => "..",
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
        } else if rest.starts_with("..") {
            long(|c| c == '.' || c == '=')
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

/// Statements with the short forms, which the library does not have.
const SHORT: &str = r#"
type Month = i64 where self in 1..=12
type Below(n: i64, m: i64) = i64 where m <= self && self < n
type Summer = Month where 6 <= self && self != 9
type Point { point(x: i64, y: i64) }
type Line { line(from: Point, to: Point, wide: i64, high: i64) where wide <= high }
type Kind { word(n: i64), sign(n: i64), end }
type Far = Point where self.x < self.y || self.x in 5..100
fn eq_of(a: Kind, b: Kind) -> Bool { true }
fn Kind.eq(a: Kind, b: Kind) -> Bool { true }
fn next(m: Month, n: Month) -> Month { m }
fn mix(p: Point, q: Point, n: i64) -> Point { p }
fn see(a: Kind, b: Kind) -> i64 { 0 }
fn a1(m: Month, s: Summer, n: i64) -> i64 where m < s, next(s, m) == n, next(m, m) in s..n + 1 { 1 }
fn a2(p: Point, l: Line) -> i64 where mix(p with { x = p.y + 1 }, l.to with { y = l.from.x, x = 2 }, 3) == p { 1 }
fn a3(l: Line, f: Far) -> i64 where (l with { from = f, high = l.wide }).from.x < f.x, 0 < (f with { x = f.x + 1 }).x { 1 }
fn a4(k: Kind, j: Kind, p: Point) -> i64 where 0 < match k { word(n) => n + p.x, other => see(j, other) }, k == j || p.x in 0..p.y { 1 }
fn a5(k: Kind, n: i64) -> i64 where n + 1 in "+-", see(k, k) < match mix(Point.point(n, 1), Point.point(2, n), n) with { x = 4 } { point(a, b) => a - b } { 1 }
fn a6(ref s: Str, m: Month, b: Below(m, 0)) -> i64 where s == "ab", b != m, (s == "c") == true { 1 }
const LOW: Month = 2 + 3;
const HOME: Point = Point.point(LOW, -7);
const ROAD: Line = Line.line(from = HOME, to = Point.point(x = 4, y = 5), wide = 6, high = 8);
const DAYS: vec.Table(i64, _) = [31, 28 + 1, 31 - 1];
const NAMES: vec.Table(Str, 2) = ["ab", "cd"];
const ON: vec.Table(Bool, _) = [1 < 2, true && false];
const p.x: i64 = 9;
fn a7(p: Point, q: Point) -> i64 where p.x < LOW, HOME.y < q.x, ROAD.to.x < q.y, vec.len(DAYS) < q.x { 1 }
fn a8(q: Point, m: Month) -> i64 where p.x < q.x, next(m = LOW, n = m) < 9, mix(q, HOME, n = 3) == ROAD.from { 1 }
"#;

/// One word of a statement is changed, and what was checked for the true one is compared with it.
#[test]
fn every_changed_word_is_a_difference() {
    vow_kernel::with_big_stack(|| {
        let mut c = Checked::library(&["builtins", "std", "eq", "option", "vec", "sort"]);
        // Two points are compared by a function that is not `derive`d.
        c.add(&SHORT.replace("fn eq_of", "fn Point.eq(a: Point, b: Point) -> Bool { true } fn eq_of"), false);
        assert_eq!(c.against(&c.texts), Vec::<String>::new());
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
                // What `derive` writes is compared as declarations of its own.
                let derive = before.trim_end_matches(|c| c != '(').trim_end_matches(['(', ' ']).ends_with("derive");
                // Nor is the function behind `by` in the declaration: it is compared where a call leaves it to the instance.
                let by = before.rfind(" by ").is_some_and(|i| before[i + 4..].chars().all(|c| c.is_alphanumeric() || "._".contains(c)));
                if after.starts_with(':') || lambda || derive || by {
                    continue;
                }
                let Some(to) = changed(word, &words, i) else { continue };
                // Only a function has a body, and with one another declaration would be unread.
                let body = if ["fn", "proc", "export"].contains(&parts[0].1) { " { }" } else { "" };
                let other = format!("{}{to}{}{body}", &text[..*start], &text[start + word.len()..]);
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
    let short = format!(
        "{op} type Month = i64 where self in 1..=12 type P {{ p(x: i64, y: i64) }} type Low = P where self.x < 9 \
         fn P.eq(a: P, b: P) -> Bool {{ a.x == b.x }} fn is(a: i64, b: i64) -> Bool {{ a == b }} "
    );
    let short = short.as_str();
    // The operators of a type with instances, and of the two builtin types that have an order.
    let instances = format!(
        "{op} type V {{ v(x: i64) }} instance std.Ord(V) by derive instance std.Equal(V) {{ fn eq(a, b) {{ a.x == b.x }} }} \
         instance std.Add(V) {{ fn add(a, b) {{ V.v(a.x + b.x) }} }} "
    );
    let instances = instances.as_str();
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
        // The short forms in such a type.
        (short, "(n: i64, f: Op(3 in 1..n))", &["(n: i64, f: Op(3 in 1..n + 1))", "(n: i64, f: Op(3 in 1..=n))"]),
        (short, "(f: Op(3 in 1..4))", &["(f: Op(3 in 1..3))", "(f: Op(1 in \"ab\"))"]),
        (short, "(f: Op('b' in \"ab\"))", &["(f: Op('c' in \"ab\"))"]),
        (short, "(m: Month, f: Op(m == 3))", &["(m: Month, f: Op(m == 4))", "(m: Month, f: Op(m != 3))", "(m: Month, f: Op(m <= 3))"]),
        (short, "(m: Month, f: Op(is(m, 2)))", &["(m: Month, f: Op(is(m, 3)))", "(m: Month, f: Op(is(2, m)))", "(m: Month, f: Op(m == 2))"]),
        (short, "(p: P, f: Op((p with { x = 1 }).x == 1))", &["(p: P, f: Op((p with { x = 1 }).x == 2))", "(p: P, f: Op((p with { x = 1 }).y == 1))"]),
        (short, "(p: P, q: P, f: Op(p with { x = 1 } == q))", &["(p: P, q: P, f: Op(p with { y = 1 } == q))", "(p: P, q: P, f: Op(q with { x = 1 } == q))"]),
        (short, "(l: Low, f: Op(l.x == 1))", &["(l: Low, f: Op(l.y == 1))"]),
        (short, "(b: Bool, f: Op(b == true))", &["(b: Bool, f: Op(b == false))", "(b: Bool, f: Op(b != true))"]),
        (short, "(f: Op(is(P.p(1, 2).y, 2)))", &["(f: Op(is(P.p(1, 2).x, 2)))"]),
        (instances, "(a: V, b: V, f: Op(a < b))", &["(a: V, b: V, f: Op(b < a))", "(a: V, b: V, f: Op(a <= b))", "(a: V, b: V, f: Op(a == b))"]),
        (instances, "(a: V, b: V, f: Op(a in b..a))", &["(a: V, b: V, f: Op(a in b..=a))", "(a: V, b: V, f: Op(b in b..a))"]),
        (instances, "(a: V, b: V, f: Op(a + b == b))", &["(a: V, b: V, f: Op(b + a == b))", "(a: V, b: V, f: Op(a + b != b))"]),
        (op, "(a: Bool, b: Bool, f: Op(a < b))", &["(a: Bool, b: Bool, f: Op(b < a))", "(a: Bool, b: Bool, f: Op(a <= b))"]),
        (op, "(ghost a: Str, ghost b: Str, ghost f: Op(a <= b))", &["(ghost a: Str, ghost b: Str, ghost f: Op(b <= a))"]),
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
    let names = "type P(V: Type) { p(x: V) } fn M(V: Type) -> Type { P(V) } fn N(V: Type) -> Type { M(V) } fn get(ghost V: Type, m: N(V)) -> i64 { 1 } \
                 fn S(n: i64) -> Type { P(i64) } fn size(ghost n: i64, m: S(n)) -> i64 { 1 } ";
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
        (names, "(m: S(3)) -> Eq(i64, size(3, m), 1)", &["(m: S(3)) -> Eq(i64, size(m), 1)", "(m: S(3)) -> Eq(i64, size(4, m), 1)"]),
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

/// Each text is what stands before it and it, or the first with it in the place of `$`.
fn with_changes<'a>(cases: &[(&'a str, &'a str, &[&'a str])]) {
    let whole = |before: &str, says: &str| match before.split_once('$') {
        Some((a, b)) => format!("{a}{says}{b}"),
        None => format!("{before}{says}"),
    };
    let texts: Vec<(String, Vec<String>)> =
        cases.iter().map(|(before, says, others)| (whole(before, says), others.iter().map(|o| whole(before, o)).collect())).collect();
    let others: Vec<Vec<&str>> = texts.iter().map(|c| c.1.iter().map(String::as_str).collect()).collect();
    pairs(&texts.iter().zip(&others).map(|(c, o)| (c.0.as_str(), o.as_slice())).collect::<Vec<_>>());
}

/// A lemma that `auto` proves by induction has a measure that nobody wrote (8.3). No other function has one.
#[test]
fn a_measure_that_nobody_wrote() {
    let half = "fn half(n: i64) -> i64 decreases n { if n <= 1 { 0 } else { half(n - 2) + 1 } } ";
    with_changes(&[
        (
            half,
            "fn half_lo(n: i64) -> 0 <= half(n) && (n < 0 || half(n) <= n) { auto }",
            &[
                "fn half_lo(n: i64) -> 0 <= half(n) && (n < 0 || half(n) <= n) decreases n + 1 { auto }",
                "fn half_lo(n: i64) -> 0 <= half(n) && (n < 0 || half(n) < n) { auto }",
            ],
        ),
        ("fn down(n: i64) -> i64 $ { if n <= 0 { 0 } else { down(n - 1) } }", "decreases n", &["", "decreases n + 1", "decreases 0 - n"]),
    ]);
}

#[test]
fn refinement_types() {
    let types = "type Month = i64 where self in 1..=12 type Summer = Month where 6 <= self && self <= 8 \
                 type Below(n: i64) = i64 where self in 0..n type Yes = Bool where self \
                 type P { p(x: i64, y: i64) } type Low = P where self.x < 100; type Full : Own = vec.Vec(i64) where 0 < vec.len(self) \
                 fn plus(a: i64, b: i64) -> i64 { if a in 0..100 && b in 0..100 { a + b } else { 0 } } fn next(m: Month) -> Month { 1 } \
                 fn at(ref v: vec.Vec(i64), i: Below(vec.len(v))) -> i64 { v[i] } ";
    with_changes(&[
        (
            "",
            "type Month = i64 where 1 <= self && self <= 12",
            &[
                "type Month = i64 where 1 <= self && self <= 13",
                "type Month = i64 where 1 <= self || self <= 12",
                "type Month = i64 where 0 <= self && self <= 12",
                "type Month = i64 where 1 <= self",
                "type Month = Bool where 1 <= self && self <= 12",
                "type Month : Own = i64 where 1 <= self && self <= 12",
                "type Month(n: i64) = i64 where 1 <= self && self <= 12",
                "type Month { of(self: i64) }",
                "type Month { is(self: i64) where 1 <= self && self <= 12 }",
            ],
        ),
        (
            "",
            "type At(n: i64, m: i64) = i64 where n <= self && self < m derive (eq, show)",
            &[
                "type At(m: i64, n: i64) = i64 where n <= self && self < m derive (eq, show)",
                "type At(n: i64, m: i64) = i64 where m <= self && self < n derive (eq, show)",
                "type At(n: i64, m: Bool) = i64 where n <= self && self < m derive (eq, show)",
            ],
        ),
        (
            types,
            "type Big : Own = Full where 2 < vec.len(self)",
            &["type Big : Own = vec.Vec(i64) where 2 < vec.len(self)", "type Big : Own = Full where 2 < vec.len(vec.new())"],
        ),
        // A value goes in and out without a word; which value, and of which type, is still said.
        (
            types,
            "fn f(m: Month, s: Summer) -> i64 where m < s, next(s) == 3 { 1 }",
            &[
                "fn f(m: Summer, s: Summer) -> i64 where m < s, next(s) == 3 { 1 }",
                "fn f(m: Month, s: Month) -> i64 where m < s, next(s) == 3 { 1 }",
                "fn f(m: Month, s: Summer) -> i64 where s < m, next(s) == 3 { 1 }",
                "fn f(m: Month, s: Summer) -> i64 where m < s, next(m) == 3 { 1 }",
                "fn f(m: Month, s: Summer) -> i64 where m < s, s == 3 { 1 }",
                "fn f(m: i64, s: Summer) -> i64 where m < s, next(s) == 3 { 1 }",
            ],
        ),
        (
            types,
            "fn g(ref v: vec.Vec(i64), i: Below(vec.len(v))) -> Eq(i64, at(v, i), v[i]) { auto }",
            &[
                "fn g(ref v: vec.Vec(i64), i: Below(vec.len(v))) -> Eq(i64, at(v, i), v[0]) { auto }",
                "fn g(ref v: vec.Vec(i64), i: Below(vec.len(v) + 1)) -> Eq(i64, at(v, i), v[i]) { auto }",
                "fn g(ref v: vec.Vec(i64), i: i64) -> Eq(i64, at(v, i), v[i]) { auto }",
            ],
        ),
        (
            types,
            "fn h(m: Month) -> i64 where next(m.self) == m { 1 }",
            &[
                "fn h(m: Month) -> i64 where next(m.self) == 12 { 1 }",
                "fn h(m: Month) -> i64 where next(12) == m { 1 }",
                "fn h(m: Month) -> i64 where m == m { 1 }",
            ],
        ),
        (
            types,
            "fn k(l: Low, y: Yes) -> Low where l.x < l.y, if y { true } else { l.x == 3 } { l }",
            &[
                "fn k(l: Low, y: Yes) -> Low where l.y < l.x, if y { true } else { l.x == 3 } { l }",
                "fn k(l: Low, y: Yes) -> P where l.x < l.y, if y { true } else { l.x == 3 } { l }",
                "fn k(l: Low, y: Yes) -> Low where l.x < l.y, if y { true } else { l.y == 3 } { l }",
                "fn k(l: P, y: Yes) -> Low where l.x < l.y, if y { true } else { l.x == 3 } { l }",
            ],
        ),
        (
            types,
            "fn n(ref v: Full) -> Eq(i64, v[0], vec.at(v, 0)) { auto }",
            &[
                "fn n(ref v: Full) -> Eq(i64, v[0], vec.at(v, 1)) { auto }",
                "fn n(ref v: vec.Vec(i64)) -> Eq(i64, v[0], vec.at(v, 0)) { auto }",
            ],
        ),
        (
            types,
            "fn e(m: Month, x: i64) -> i64 where Month.of(3) == m, Month.of(m) == x { 1 }",
            &[
                "fn e(m: Month, x: i64) -> i64 where Month.of(4) == m, Month.of(m) == x { 1 }",
                "fn e(m: Month, x: i64) -> i64 where Month.of(3) == m, Month.of(3) == x { 1 }",
            ],
        ),
    ]);
}

#[test]
fn ranges_and_sets_of_bytes() {
    let before = "fn sq(n: i64) -> i64 { if n in 0..9 { n * n } else { 0 } } ";
    with_changes(&[
        (
            before,
            "fn f(x: i64, n: i64) -> i64 where x in 0..n { x }",
            &[
                "fn f(x: i64, n: i64) -> i64 where x in 0..=n { x }",
                "fn f(x: i64, n: i64) -> i64 where x in 1..n { x }",
                "fn f(x: i64, n: i64) -> i64 where n in 0..n { x }",
                "fn f(x: i64, n: i64) -> i64 where x in 0..x { x }",
                "fn f(x: i64, n: i64) -> i64 where x in 0..n - 1 { x }",
                "fn f(x: i64, n: i64) -> i64 where !(x in 0..n) { x }",
            ],
        ),
        (
            before,
            "fn f(x: i64) -> i64 where sq(x + 1) in x..=sq(x) + 1 { x }",
            &[
                "fn f(x: i64) -> i64 where sq(x + 2) in x..=sq(x) + 1 { x }",
                "fn f(x: i64) -> i64 where sq(x + 1) in x..sq(x) + 1 { x }",
                "fn f(x: i64) -> i64 where sq(x + 1) in x..=sq(x) { x }",
                "fn f(x: i64) -> i64 where x + 1 in x..=sq(x) + 1 { x }",
            ],
        ),
        (
            before,
            r#"fn f(b: i64) -> i64 where b in "+-*" { b }"#,
            &[
                r#"fn f(b: i64) -> i64 where b in "+-" { b }"#,
                r#"fn f(b: i64) -> i64 where b in "+-*/" { b }"#,
                r#"fn f(b: i64) -> i64 where b in "-+*" { b }"#,
                r#"fn f(b: i64) -> i64 where b == '+' { b }"#,
                r#"fn f(b: i64) -> i64 where 43 in "+-*" { b }"#,
            ],
        ),
    ]);
    pairs(&[(
        r##"fn f(b: i64) -> i64 where b in r#""\"#, b - 1 in "a" { b }"##,
        &[
            r##"fn f(b: i64) -> i64 where b in r#"\""#, b - 1 in "a" { b }"##,
            r##"fn f(b: i64) -> i64 where b in r#""\"#, b - 1 in "b" { b }"##,
        ],
    )]);
}

#[test]
fn comparisons_by_type() {
    let types = "type K { a, b(n: i64) } derive (eq) type L { a, b(n: i64) } derive (eq) type T : Own { t(s: Str) } derive (eq, free) \
                 type M = i64 where 0 <= self fn M.eq(a: M, b: M) -> Bool { true } fn other(x: K, y: K) -> Bool { true } ";
    with_changes(&[
        (
            types,
            "fn f(x: K, y: K) -> i64 where x == y { 1 }",
            &[
                "fn f(x: K, y: K) -> i64 where x != y { 1 }",
                "fn f(x: K, y: K) -> i64 where y == x { 1 }",
                "fn f(x: K, y: K) -> i64 where other(x, y) { 1 }",
                "fn f(x: L, y: L) -> i64 where x == y { 1 }",
                "fn f(x: K, y: K) -> i64 where x == K.a { 1 }",
            ],
        ),
        (types, "fn f(x: K, y: K) -> i64 where other(x, y) { 1 }", &["fn f(x: K, y: K) -> i64 where x == y { 1 }"]),
        (types, "fn f(x: K, y: K) -> i64 where K.eq(x, y) { 1 }", &["fn f(x: K, y: K) -> i64 where L.eq(x, y) { 1 }"]),
        (
            types,
            r#"fn f(ref s: Str, b: Bool, ref t: T) -> i64 where s == "ab", b == (s != "c"), t == t { 1 }"#,
            &[
                r#"fn f(ref s: Str, b: Bool, ref t: T) -> i64 where s == "ac", b == (s != "c"), t == t { 1 }"#,
                r#"fn f(ref s: Str, b: Bool, ref t: T) -> i64 where s == "ab", b == (s == "c"), t == t { 1 }"#,
                r#"fn f(ref s: Str, b: Bool, ref t: T) -> i64 where s == "ab", b != (s != "c"), t == t { 1 }"#,
                r#"fn f(ref s: Str, b: Bool, ref t: T) -> i64 where s == "ab", b == (s != "c"), t != t { 1 }"#,
            ],
        ),
        // The numbers are compared, and not what `M.eq` says.
        (types, "fn f(x: M, y: M) -> i64 where x == y { 1 }", &["fn f(x: M, y: M) -> i64 where M.eq(x, y) { 1 }"]),
        (types, "fn f(x: M, y: M) -> i64 where M.eq(x, y) { 1 }", &["fn f(x: M, y: M) -> i64 where x == y { 1 }"]),
    ]);
}

#[test]
fn values_with_new_fields() {
    let types = "type P { p(x: i64, y: i64) } type Q { p(x: i64, y: i64) } type R { r(at: P, lo: i64, hi: i64) where lo <= hi } \
                 fn mk(n: i64) -> P { P.p(n, n) } fn sum(q: P) -> i64 { 0 } fn right(q: P, n: i64) -> P { q } \
                 type Adult = P where 18 <= self.x fn x_of(ghost T: Type, a: T, b: T) -> i64 { 1 } ";
    with_changes(&[
        (
            types,
            "fn f(a: P, b: P) -> i64 where sum(a with { x = a.y + 0 }) == 0 { 1 }",
            &[
                "fn f(a: P, b: P) -> i64 where sum(b with { x = a.y + 0 }) == 0 { 1 }",
                "fn f(a: P, b: P) -> i64 where sum(a with { x = b.y + 0 }) == 0 { 1 }",
                "fn f(a: P, b: P) -> i64 where sum(a with { x = a.x + 0 }) == 0 { 1 }",
                "fn f(a: P, b: P) -> i64 where sum(a with { y = a.y + 0 }) == 0 { 1 }",
                "fn f(a: P, b: P) -> i64 where sum(a with { x = a.y + 0, y = 0 }) == 0 { 1 }",
                "fn f(a: P, b: P) -> i64 where sum(a) == 0 { 1 }",
                "fn f(a: P, b: P) -> i64 where sum(P.p(a.y + 0, b.y)) == 0 { 1 }",
            ],
        ),
        // Each field is new, and only the type of the old value counts.
        (
            types,
            "fn f(a: P, b: Q) -> i64 where sum(a with { y = 1, x = 2 }) == 0 { 1 }",
            &[
                "fn f(a: P, b: Q) -> i64 where sum(a with { y = 2, x = 1 }) == 0 { 1 }",
                "fn f(a: P, b: Q) -> i64 where sum(b with { y = 1, x = 2 }) == 0 { 1 }",
                "fn f(a: P, b: Q) -> i64 where sum(a.x with { y = 1, x = 2 }) == 0 { 1 }",
                "fn f(a: P, b: Q) -> i64 where sum(a with { y = 1 }) == 0 { 1 }",
                "fn f(a: P, b: Q) -> i64 where sum(a with { y = 1, x = 2, z = 3 }) == 0 { 1 }",
            ],
        ),
        (
            types,
            "fn f(n: i64, r: R) -> i64 where sum(mk(n) with { x = 3 } with { y = n }) == sum(r.at with { y = r.at.x }) { 1 }",
            &[
                "fn f(n: i64, r: R) -> i64 where sum(mk(n) with { y = n } with { x = 3 }) == sum(r.at with { y = r.at.x }) { 1 }",
                "fn f(n: i64, r: R) -> i64 where sum(mk(3) with { x = 3 } with { y = n }) == sum(r.at with { y = r.at.x }) { 1 }",
                "fn f(n: i64, r: R) -> i64 where sum(mk(n) with { x = 4 } with { y = n }) == sum(r.at with { y = r.at.x }) { 1 }",
                "fn f(n: i64, r: R) -> i64 where sum(mk(n) with { x = 3 } with { y = n }) == sum(r.at with { y = r.at.y }) { 1 }",
                "fn f(n: i64, r: R) -> i64 where sum(mk(n) with { x = 3 } with { y = n }) == sum(mk(r.lo) with { y = r.at.x }) { 1 }",
            ],
        ),
        // The proof is found again, and one written by hand is another text.
        (
            types,
            "fn f(r: R) -> i64 where (r with { lo = r.hi }).lo == 0 { 1 }",
            &[
                "fn f(r: R) -> i64 where (r with { lo = r.hi }).hi == 0 { 1 }",
                "fn f(r: R) -> i64 where (r with { hi = r.hi }).lo == 0 { 1 }",
            ],
        ),
        (
            types,
            "fn f(a: Adult) -> i64 where sum(a with { y = a.x }) == 0 { 1 }",
            &["fn f(a: Adult) -> i64 where sum(a with { y = a.y }) == 0 { 1 }", "fn f(a: Adult) -> i64 where sum(a) == 0 { 1 }"],
        ),
    ]);
}

#[test]
fn names_for_the_rest_and_strings() {
    let types = "type K { a, b(n: i64), c(n: i64) } fn see(k: K) -> i64 { 1 } fn mk(n: i64) -> K { K.b(n) } type W { w(k: K, n: i64) } \
                 fn same(ref s: Str) -> Bool { true } ";
    with_changes(&[
        (
            types,
            "fn f(k: K, l: K) -> i64 where 0 < match k { b(n) => n, other => see(other) } { 1 }",
            &[
                "fn f(k: K, l: K) -> i64 where 0 < match k { b(n) => n, other => see(l) } { 1 }",
                "fn f(k: K, l: K) -> i64 where 0 < match l { b(n) => n, other => see(other) } { 1 }",
                "fn f(k: K, l: K) -> i64 where 0 < match k { c(n) => n, other => see(other) } { 1 }",
                "fn f(k: K, l: K) -> i64 where 0 < match k { b(n) => n, _ => 1 } { 1 }",
                "fn f(k: K, l: K) -> i64 where 0 < match k { other => see(other) } { 1 }",
            ],
        ),
        (
            types,
            "fn f(k: K, n: i64) -> i64 where 0 < match mk(n + 0) { a => 3, it => match it { b(k) => k, more => see(more) } } { 1 }",
            &[
                "fn f(k: K, n: i64) -> i64 where 0 < match mk(n + 1) { a => 3, it => match it { b(k) => k, more => see(more) } } { 1 }",
                "fn f(k: K, n: i64) -> i64 where 0 < match mk(n + 0) { a => 3, it => match k { b(k) => k, more => see(more) } } { 1 }",
                "fn f(k: K, n: i64) -> i64 where 0 < match mk(n + 0) { a => 3, it => match it { b(k) => k, more => see(k) } } { 1 }",
            ],
        ),
        (
            types,
            "fn f(w: W) -> i64 where 0 < match w { w(k, n) => match k { a => n, _ => 1 } } { 1 }",
            &[
                "fn f(w: W) -> i64 where 0 < match w { w(k, n) => match k { a => 1, _ => n } } { 1 }",
                "fn f(w: W) -> i64 where 0 < match w { w(k, n) => match w.k { a => n, _ => 1 } } { 1 }",
            ],
        ),
        (
            types,
            r##"fn f(n: i64) -> i64 where same(r"\d+"), same(r#"a"b"#), same("a\"b\n") { 1 }"##,
            &[
                r##"fn f(n: i64) -> i64 where same("\\\\d+"), same(r#"a"b"#), same("a\"b\n") { 1 }"##,
                r##"fn f(n: i64) -> i64 where same(r"\d+"), same(r#"a"c"#), same("a\"b\n") { 1 }"##,
                r##"fn f(n: i64) -> i64 where same(r"\d+"), same(r#"a"b"#), same(r#"a\"b\n"#) { 1 }"##,
            ],
        ),
        (
            types,
            "fn f(n: i64) -> i64 where same(\"\"\"\n    a\\tb \\\n      c\n\n    \\\"\"\"\n    \"\"\") { 1 }",
            &[
                "fn f(n: i64) -> i64 where same(\"\"\"\n    a\\tb \\\n      c\n\n    \\\"\"\"\n   \"\"\") { 1 }",
                "fn f(n: i64) -> i64 where same(r\"\"\"\n    a\\tb \\\n      c\n\n    \\\"\"\"\n    \"\"\") { 1 }",
                "fn f(n: i64) -> i64 where same(\"a\\tb c\\n\\n\\\"\\\"\\\"\") { 1 }",
            ],
        ),
        (
            types,
            "fn f(n: i64) -> i64 where same(\"\"\"\n  a\\tb \\\n    c\n\n  \\\"\"\"\n  \"\"\") { 1 }",
            &["fn f(n: i64) -> i64 where same(\"a\\tb   c\\n\\n\\\"\\\"\") { 1 }"],
        ),
        (
            types,
            "fn f(n: i64) -> i64 where same(\"a\\tb   c\\n\\n\\\"\\\"\\\"\") { 1 }",
            &["fn f(n: i64) -> i64 where same(\"\"\"\n  a\\tb \\\n    c\n\n  \\\"\"\"\n\n  \"\"\") { 1 }"],
        ),
    ]);
}

/// The short forms in bodies are skipped, whatever brackets their strings have.
#[test]
fn bodies_with_every_short_form_are_skipped() {
    let bodies = [
        r##"for i in 0..n with s: i64 = 0 { s }"##,
        r##"let a = r"}\"; let b = r#"}"{"#; 1"##,
        "let a = \"\"\"\n  } \"quoted\" \\\"\"\" {\n  \"\"\"; 1",
        "let a = r#\"\"\"\n  } \"\"\" { \\\n  \"\"\"#; 1",
        "let a = $\"\"\"\n  }} {f(\"}\")} {{ {r\"}\\\"} { '}' } \\\"\n  \"\"\"; 1",
        r###"let a = $"{f(r"}\")} }} {r#""}"#}"; 1"###,
        r##"if x in '{'..='}' { 1 } else { 2 }"##,
    ];
    for body in bodies {
        let text = format!("fn a(n: i64) -> i64 {{ {body} }} fn b(n: i64) -> i64 {{ 1 }}");
        let mut s = Statements::default();
        s.read(0, &text);
        assert!(s.unread().is_empty() && s.written("a").is_some() && s.written("b").is_some(), "{body}: {:?}", s.unread());
    }
    // After a refinement that is not understood the next declaration is read.
    let mut s = Statements::default();
    s.read(0, "type A = i64 where self in loop\ntype B = i64 where self in 0..2 export fn b(service: i64) -> i64 { 1 }");
    assert_eq!(s.unread().iter().map(|u| u.name.as_str()).collect::<Vec<_>>(), ["A"]);
    assert!(s.written("B").is_some() && s.written("b").is_some());
}

/// `text` is equal to what was checked for it, and no text is that comes out when one of `changes` is made in it.
fn changes(text: &str, changes: &[(&str, &str)]) {
    let made: Vec<String> = changes
        .iter()
        .map(|(old, new)| {
            assert_eq!(text.matches(old).count(), 1, "`{old}` has to be there once");
            text.replace(old, new)
        })
        .collect();
    pairs(&[(text, &made.iter().map(String::as_str).collect::<Vec<_>>())]);
}

/// What stands for the members of an interface has the types that the interface says (5.14).
#[test]
fn interfaces_and_instances() {
    changes(
        "interface Same(T: Own) { fn eq(ref a: T, ref b: T) -> Bool; law eq_refl(a: T) -> eq(a, a); }
interface Rank(T: Own) where T: Same {
  fn le(ref a: T, ref b: T) -> Bool;
  law le_total(a: T, b: T) -> le(a, b) || le(b, a);
  law le_trans(a: T, b: T, c: T) -> Rank.le(a, c) where le(a, b), h: le(b, c);
  fn below(ref a: T, ref b: T) -> Bool { !le(b, a) }
  law le_self(d: T) -> le(d, d) { le_total(d, d); auto }
}
type Seat { at(row: i64, col: i64) }
instance Same(Seat) { fn eq(a, b) { a.row == b.row && a.col == b.col } }
instance Rank(Seat) { fn le(p, q) { p.row < q.row || p.row == q.row && p.col <= q.col } }
instance Same(i64) { fn eq(a, b) { a == b } }
instance Rank(i64) { fn le(a, b) { a <= b } fn below(a, b) { a < b } }
type Pair(A: Own, B: Own) : Own { of(a: A, b: B) }
instance Same(Pair(A: Own, B: Own)) where A: Same, B: Same { fn eq(x, y) { Same.eq(x.a, y.a) && Same.eq(x.b, y.b) } }
type Many { none, more(first: i64, rest: Many) }
instance Same(Many) {
  fn eq(v, w) { match v { none => match w { none => true, more(_, _) => false }, more(a, b) => match w { none => false, more(c, d) => a == c && eq(b, d) } } }
  law eq_refl(v) { match v { none => auto, more(_, r) => { eq_refl(r); auto } } }
}
interface Down(T: Own) { fn down(ref k: T, v: i64) -> i64; }
instance Down(i64) { fn down(v, k) decreases k { if 0 < k { down(v, k - 1) } else { v } } }
fn least(ghost T: Type, a: T, b: T) -> T where T: Rank { if Rank.le(a, b) { a } else { b } }
fn is_least(ghost T: Type, a: T, b: T) -> Rank.le(least(a, b), b) where T: Rank { Rank.le_self(b); auto }
fn seats(a: Seat, b: Seat) -> Rank.le(least(a, b), b) where s: Same.eq(a, b) { is_least(a, b) }
fn pairs(ref a: Pair(i64, Seat), ref b: Pair(i64, Seat)) -> Same.eq(a, a) where Same.eq(a, b) { auto }
",
        &[
            // The interface.
            ("law eq_refl(a: T) -> eq(a, a)", "law eq_refl(a: T) -> !eq(a, a)"),
            ("law le_total(a: T, b: T) -> le(a, b) || le(b, a)", "law le_total(a: T, b: T) -> le(a, b)"),
            ("law le_total(a: T, b: T) -> le(a, b) || le(b, a)", "law le_total(a: T, b: T) -> eq(a, b) || le(b, a)"),
            ("law le_total(a: T, b: T) -> le(a, b) || le(b, a)", "law le_total(a: T, b: T) -> le(a, b) || Same.eq(b, a)"),
            ("Rank.le(a, c)", "Rank.le(c, a)"),
            (" where le(a, b), h: le(b, c)", ""),
            ("h: le(b, c)", "h: le(c, b)"),
            ("fn below(ref a: T, ref b: T) -> Bool", "fn below(ref a: T, b: T) -> Bool"),
            ("fn below(ref a: T, ref b: T) -> Bool", "fn below(ref a: T, ref b: T) -> i64"),
            ("fn below(ref a: T, ref b: T) -> Bool { !le(b, a) }", "fn below(ref a: T, ref b: T) -> Bool;"),
            ("law le_self(d: T) -> le(d, d) { le_total(d, d); auto }", ""),
            ("law le_self(d: T) -> le(d, d)", "law le_self(d: T) -> le_total(d, d)"),
            ("interface Rank(T: Own) where T: Same", "interface Rank(T: Own)"),
            ("interface Rank(T: Own)", "interface Rank(T: Type)"),
            ("law le_trans", "fn le_trans"),
            // The instances.
            ("instance Same(i64) { fn eq(a, b) { a == b } }", ""),
            ("instance Rank(Seat)", "instance Rank(Many)"),
            ("instance Rank(Seat)", "instance Same(Seat)"),
            ("fn le(p, q)", "fn le(q, p)"),
            ("fn le(p, q)", "law le(p, q)"),
            ("instance Same(Pair(A: Own, B: Own)) where A: Same, B: Same", "instance Same(Pair(A: Own, B: Own)) where A: Same"),
            ("instance Same(Pair(A: Own, B: Own)) where A: Same, B: Same", "instance Same(Pair(A: Own, B: Own)) where A: Down, B: Same"),
            ("instance Same(Pair(A: Own, B: Own))", "instance Same(Pair(B: Own, A: Own))"),
            ("fn down(v, k) decreases k", "fn down(v, k) decreases v"),
            ("fn down(v, k) decreases k", "fn down(v, k)"),
            // What asks for them.
            ("fn least(ghost T: Type, a: T, b: T) -> T where T: Rank", "fn least(ghost T: Type, a: T, b: T) -> T"),
            ("fn least(ghost T: Type, a: T, b: T) -> T where T: Rank", "fn least(ghost T: Type, a: T, b: T) -> T where T: Same"),
            ("fn is_least(ghost T: Type, a: T, b: T) -> Rank.le(least(a, b), b)", "fn is_least(ghost T: Type, a: T, b: T) -> Rank.le(b, least(a, b))"),
            ("fn is_least(ghost T: Type, a: T, b: T) -> Rank.le(least(a, b), b)", "fn is_least(ghost T: Type, a: T, b: T) -> Rank.below(least(a, b), b)"),
            ("fn is_least(ghost T: Type, a: T, b: T) -> Rank.le(least(a, b), b)", "fn is_least(ghost T: Type, a: T, b: T) -> Same.eq(least(a, b), b)"),
            ("where s: Same.eq(a, b)", "where s: Rank.le(a, b)"),
            ("where s: Same.eq(a, b)", "where s: Same.eq(b, a)"),
            ("-> Same.eq(a, a) where", "-> Same.eq(a, b) where"),
        ],
    );
}

/// The text of an interface sees nothing of the place where a parameter for it stands.
#[test]
fn the_names_of_an_interface_are_its_own() {
    changes(
        "type A { a }
type B { b }
interface Of(T: Own) { fn one(ref x: T, y: A) -> B; law same(x: T, A: B) -> Eq(B, one(x, A.a), A); }
type Box(A: Own, le: i64) : Own { of(a: A) }
instance Of(Box(A: Own, le: i64)) { fn one(x, T) { B.b } law same(x, y) { match y { b => refl(B, B.b) } } }
fn f(ghost A: Own, ghost T: Own, ref one: T, y: B) -> B where T: Of, A: Of { y }
fn g(ghost T: Own, ref x: T, same: A) -> Eq(B, Of.one(x, same), Of.one(T, x, y = same)) where T: Of { refl(B, Of.one(x, same)) }
",
        &[
            ("fn one(ref x: T, y: A) -> B", "fn one(ref x: T, y: B) -> B"),
            ("fn one(ref x: T, y: A) -> B", "fn one(ref x: T, y: T) -> B"),
            ("fn one(ref x: T, y: A) -> B", "fn one(ref x: A, y: A) -> B"),
            ("where T: Of, A: Of", "where A: Of"),
            ("Of.one(T, x, y = same)", "Of.one(T, x, x = same)"),
            ("Of.one(T, x, y = same)", "Of.one(A, x, y = same)"),
        ],
    );
}

/// Operators, `==` and `a[i]` are the functions that the instances and the file of the type have for them (3.7, 5.14).
#[test]
fn operators_through_instances() {
    changes(
        "type V { v(x: i64) }
instance std.Add(V) { fn add(a, b) { V.v(a.x + b.x) } }
instance std.Sub(V) { fn sub(a, b) { V.v(a.x - b.x) } }
instance std.Mul(V) { fn mul(a, b) { V.v(a.x * b.x) } }
instance std.Ord(V) { fn le(a, b) { a.x <= b.x } }
instance std.Equal(V) { fn eq(a, b) { a.x == b.x } }
type Span { of(from: i64) }
fn Span.at(s: Span, i: i64) -> i64 where 0 <= i, i < 9 { i }
fn add(a: V, b: V) -> Eq(V, a + b, V.v(a.x + b.x)) { auto }
fn sub(a: V, b: V) -> Eq(V, a - b, V.v(a.x - b.x)) { auto }
fn mul(a: V, b: V) -> Eq(V, a * b, V.v(a.x * b.x)) { auto }
fn le(a: V, b: V) -> a <= b where a.x < b.x { auto }
fn ge(c: V, d: V) -> c >= d where d.x < c.x { auto }
fn lt(e: V, f: V) -> e < f where e.x < f.x { auto }
fn gt(g: V, h: V) -> g > h where h.x < g.x { auto }
fn eq(k: V, l: V) -> k == l where k.x == l.x { auto }
fn ne(m: V, n: V) -> m != n where m.x < n.x { auto }
fn any(ghost T: Type, p: T, q: T) -> p <= q || q <= p where T: std.Ord { std.Ord.le_total(p, q); auto }
fn same(ghost T: Type, r: T) -> r == r where T: std.Equal { std.Equal.eq_refl(r); auto }
fn at(s: Span, t: Span) -> s[2] == t[2] { auto }
type Name : Own { of(last: Str, age: i64) }
instance std.Ord(Name) by derive
",
        &[
            ("Eq(V, a + b, ", "Eq(V, a - b, "),
            ("Eq(V, a + b, ", "Eq(V, b + a, "),
            ("Eq(V, a - b, ", "Eq(V, a * b, "),
            ("Eq(V, a - b, ", "Eq(V, b - a, "),
            ("Eq(V, a * b, ", "Eq(V, a + b, "),
            ("-> a <= b", "-> a < b"),
            ("-> a <= b", "-> b <= a"),
            ("-> a <= b", "-> a >= b"),
            ("-> a <= b", "-> a == b"),
            ("-> c >= d", "-> c > d"),
            ("-> c >= d", "-> c <= d"),
            ("-> e < f", "-> e <= f"),
            ("-> e < f", "-> f < e"),
            ("-> e < f", "-> e > f"),
            ("-> e < f", "-> f <= e"),
            ("-> g > h", "-> g < h"),
            ("-> g > h", "-> g >= h"),
            ("-> k == l", "-> k != l"),
            ("-> k == l", "-> l == k"),
            ("-> k == l", "-> k <= l"),
            ("-> m != n", "-> m == n"),
            ("-> m != n", "-> m < n"),
            ("-> p <= q || q <= p", "-> p <= q || p <= q"),
            ("-> p <= q || q <= p", "-> p < q || q <= p"),
            ("-> r == r", "-> r != r"),
            ("s[2] == t[2]", "s[2] == s[2]"),
            ("s[2] == t[2]", "s[2] == t[1]"),
            ("std.Ord(Name) by derive", "std.Equal(Name) by derive"),
        ],
    );
}

/// A refinement has the functions of the type of its values, and the text says which type that is.
#[test]
fn members_of_a_refinement() {
    changes(
        "type V { v(x: i64) }
instance std.Ord(V) by derive
type P = V where 0 < self.x
type Two(A: Own, B: Own) : Own { two(a: A, b: B) }
instance std.Ord(Two(A: Own, B: Own)) where A: std.Ord, B: std.Ord by derive
type G(A: Own, B: Own, n: i64) : Own = Two(A, B) where true
fn first(ghost T: Own, ref p: T, ref q: T) -> Bool where T: std.Ord { p <= q }
fn a(p: P, q: P) -> i64 where std.Ord.le(P, p, q) { 1 }
fn b(r: P, s: P) -> i64 where first(P, r, s) { 1 }
fn c(t: P, u: P) -> i64 where first(t, u) { 1 }
fn d(v: P, w: P) -> i64 where v in w..=w { 1 }
fn e(ref g: G(P, i64, 3), ref h: G(P, i64, 3)) -> i64 where std.Ord.le(G(P, i64, 3), g, h) { 1 }
fn f(ghost A: Own, ref k: G(A, i64, 3), ref l: G(A, i64, 3)) -> i64 where A: std.Ord, std.Ord.le(G(A, i64, 3), k, l) { 1 }
",
        &[
            ("std.Ord.le(P, p, q)", "std.Ord.le(P, q, p)"),
            ("std.Ord.le(P, p, q)", "std.Ord.le(i64, p, q)"),
            ("std.Ord.le(P, p, q)", "std.Ord.le(G(P, P, 3), p, q)"),
            ("first(P, r, s)", "first(V, r, s)"),
            ("first(P, r, s)", "first(P, s, r)"),
            ("first(t, u)", "first(u, t)"),
            ("first(t, u)", "t <= u"),
            ("v in w..=w", "v in w..w"),
            ("std.Ord.le(G(P, i64, 3), g, h)", "std.Ord.le(G(V, i64, 3), g, h)"),
            ("std.Ord.le(G(P, i64, 3), g, h)", "std.Ord.le(G(i64, P, 3), g, h)"),
            ("std.Ord.le(G(P, i64, 3), g, h)", "std.Ord.le(P, g, h)"),
            ("std.Ord.le(G(A, i64, 3), k, l)", "std.Ord.le(G(i64, i64, 3), k, l)"),
            ("std.Ord.le(G(A, i64, 3), k, l)", "std.Ord.le(A, k, l)"),
        ],
    );
}

/// Without a type in front the first value says whose member is meant. A refinement can have an instance of its own of an
/// interface of the program, and nothing else tells `p` and `p.self` apart.
#[test]
fn the_values_say_which_member_is_meant() {
    changes(
        "interface Size(T: Type) { fn size(x: T) -> i64; fn of(n: i64, x: T) -> i64; }
type V { v(x: i64) }
type P = V where 0 < self.x
type N = i64 where 0 < self
type W(A: Type) { w(a: A, p: P) }
instance Size(V) { fn size(a) { 1 } fn of(n, a) { n } }
instance Size(P) { fn size(a) { 2 } fn of(n, a) { 0 } }
instance Size(i64) { fn size(a) { a } fn of(n, a) { a } }
instance Size(N) { fn size(a) { 5 } fn of(n, a) { a.self } }
instance Size(W(A: Type)) where A: Size { fn size(a) { Size.size(a.a) } fn of(n, a) { n } }
fn a(p: P) -> i64 where Size.size(p) == 2 { 1 }
fn b(q: P) -> i64 where Size.size(q.self) == 1 { 1 }
fn c(m: N) -> i64 where Size.of(3, m) == 3 { 1 }
fn d(k: N) -> i64 where Size.of(3, k + 0) == 3 { 1 }
fn e(w: W(N)) -> i64 where Size.size(w.p) == Size.size(w) { 1 }
fn f(ghost A: Type, x: W(A)) -> i64 where A: Size, Size.size(x) == Size.size(x.a), Size.size(x.p.self) == 1 { 1 }
fn g(c: Bool, r: V, v: V) -> i64 where Size.size(if c { r } else { v }) == 1, Size.size(match c { true => r, false => v }) == 1 { 1 }
",
        &[
            ("Size.size(p) == 2", "Size.size(p.self) == 2"),
            ("Size.size(q.self)", "Size.size(q)"),
            ("Size.of(3, m)", "Size.of(3, m.self)"),
            ("Size.of(3, k + 0)", "Size.of(3, k)"),
            ("Size.size(w.p)", "Size.size(w.p.self)"),
            ("Size.size(x.p.self)", "Size.size(x.p)"),
        ],
    );
}

/// The same where the member is that of a type parameter, or one that a function gets for a type that the call leaves out. A
/// refinement of a refinement has the function of the same instance, for another type.
#[test]
fn the_values_say_for_which_type_a_function_is() {
    changes(
        "interface Size(T: Type) { fn size(x: T) -> i64; fn twin(x: T) -> T; fn first(x: T, y: T) -> i64; }
type R(A: Type) = A where true
type P = i64 where 0 < self
type Q = P where self.self < 9
type Box(A: Type) { box(x: A), empty }
instance Size(i64) { fn size(a) { 1 } fn twin(a) { a } fn first(a, b) { a } }
instance Size(P) { fn size(a) { 2 } fn twin(a) { a } fn first(a, b) { b.self } }
instance Size(R(A: Type)) where A: Size { fn size(a) { 1 + Size.size(a.self) } fn twin(a) { a } fn first(a, b) { 0 } }
instance Size(Box(A: Type)) where A: Size { fn size(a) { match a { box(x) => Size.size(x), empty => 0 } } fn twin(a) { a } fn first(a, b) { 0 } }
fn gen(ghost T: Type, x: T) -> i64 where T: Size { Size.size(x) }
fn both(ghost T: Type, ghost U: Type, x: T, y: U) -> i64 where T: Size, U: Size { Size.size(x) - Size.size(y) }
fn id(ghost T: Type, x: T) -> T { x }
fn ap(ghost T: Type, x: T, f: (x: T) -> i64) -> i64 { f(x) }
fn low(p: P) -> Bool { p.self < 5 }
fn a(ghost A: Type, r: R(A)) -> i64 where A: Size, Size.size(r.self) == 1 { 1 }
fn b(ghost A: Type, s: R(A)) -> i64 where A: Size, Size.size(A, s) == 1 { 1 }
fn c(ghost A: Type, t: R(R(A))) -> i64 where A: Size, Size.size(t.self) == 2 { 1 }
fn d(ghost A: Type, u: R(R(A))) -> i64 where A: Size, Size.size(u.self.self) == 2 { 1 }
fn e(v: P) -> i64 where gen(v.self) == 1 { 1 }
fn f(w: P) -> i64 where gen(i64, w) == 1 { 1 }
fn g(p: P, n: i64) -> i64 where both(n, p.self) == 1 { 1 }
fn h(z: P) -> i64 where Size.size(id(z.self)) == 1 { 1 }
fn i(k: P) -> i64 where gen(Box.box(k.self)) == 1 { 1 }
fn j(l: P) -> i64 where 1 == { let q = l.self; Size.size(q) } { 1 }
fn k(m: P) -> i64 where 1 == match Box.box(m.self) { box(x) => Size.size(x), empty => 1 } { 1 }
fn l(o: P) -> i64 where ap(o.self, fn(x) => Size.size(x)) == 1 { 1 }
fn m(c: Bool, x: P, y: P) -> i64 where Size.size(if c { x.self } else { y.self }) == 1 { 1 }
fn n(x: P, y: Q) -> i64 where Size.first(x.self, y.self.self) == 1 { 1 }
",
        &[
            ("Size.size(r.self)", "Size.size(r)"),
            ("Size.size(A, s)", "Size.size(s)"),
            ("Size.size(t.self)", "Size.size(t)"),
            ("Size.size(t.self)", "Size.size(t.self.self)"),
            ("Size.size(u.self.self)", "Size.size(u.self)"),
            ("Size.size(u.self.self)", "Size.size(u)"),
            ("gen(v.self)", "gen(v)"),
            ("gen(i64, w)", "gen(w)"),
            ("both(n, p.self)", "both(n, p)"),
            ("Size.size(id(z.self))", "Size.size(id(z))"),
            ("gen(Box.box(k.self))", "gen(Box.box(k))"),
            ("let q = l.self;", "let q = l;"),
            ("match Box.box(m.self)", "match Box.box(m)"),
            ("ap(o.self, fn", "ap(o, fn"),
            ("if c { x.self } else { y.self }", "if c { x } else { y }"),
            ("Size.first(x.self, y.self.self)", "Size.first(x, y.self)"),
        ],
    );
}

/// The type that is expected can say which one is meant, and the value in the text has another one. Whatever is looked through inside of
/// an operator, a `match` or an `if`, their types are known. None of these is a difference, and none is left out of the comparison.
#[test]
fn a_type_that_the_values_do_not_say_alone() {
    changes(
        "interface Size(T: Type) { fn size(x: T) -> i64; fn twin(x: T) -> T; }
type V { v(x: i64) }
type P = V where 0 < self.x
type N = i64 where 0 < self
instance Size(V) { fn size(a) { 1 } fn twin(a) { a } }
instance Size(P) { fn size(a) { 2 } fn twin(a) { a } }
instance Size(i64) { fn size(a) { a } fn twin(a) { a } }
instance Size(Bool) { fn size(a) { 3 } fn twin(a) { a } }
instance Size(f64) { fn size(a) { 4 } fn twin(a) { a } }
instance std.Add(V) { fn add(a, b) { V.v(a.x + b.x) } }
type F = f64 where self <. 2.0
fn takes(p: P) -> i64 { p.x }
fn max(ghost T: Type, a: T, b: T) -> T where T: std.Ord { if a <= b { b } else { a } }
fn a(p: P, q: P) -> i64 where Size.size(p + q) == 1 { 1 }
fn b(c: Bool, p: P, q: P) -> i64 where Size.size(if c { p + q } else { p + p }) == 1 { 1 }
fn c(c: Bool, n: N, m: N) -> i64 where Size.size(match c { true => n + 1, false => m * 2 }) == 1 { 1 }
fn d(n: N, m: N) -> i64 where Size.size(!(n < 3)) == 3, Size.size(n in 1..=m) == 3, Size.size(n == m || n < 2) == 3 { 1 }
fn e(f: F) -> i64 where Size.size(f +. f) == 4 { 1 }
fn f(n: N, ref s: Array(i64, 2)) -> i64 where Size.size(s[0] + n) == 1, Size.size(-n) == 1 { 1 }
fn g(n: N, m: N) -> i64 where Size.size(max(i64, n, m)) == 1 { 1 }
fn h(n: N) -> i64 where Size.size({ let k = n + 1; k * n }) == 1 { 1 }
fn i(p: P) -> i64 where takes(Size.twin(p)) == 1, Size.size(Size.twin(p)) == 2 { 1 }
",
        &[("Size.size(p + q)", "Size.size(q + p)")],
    );
}

/// Every way to take a value out of its refinements, in every call whose function depends on the type: what was checked for one is never
/// what another one says, and always what it says itself.
#[test]
fn every_layer_of_a_refinement_in_every_call() {
    let before = "interface Size(T: Type) { fn size(x: T) -> i64; fn twin(x: T) -> T; }
type P = i64 where 0 < self
type Q = P where self.self < 9
type R(A: Type) = A where true
type Box(A: Type) { box(x: A), empty }
instance Size(i64) { fn size(a) { 1 } fn twin(a) { a } }
instance Size(P) { fn size(a) { 2 } fn twin(a) { a } }
instance Size(Q) { fn size(a) { 3 } fn twin(a) { a } }
instance Size(R(A: Type)) where A: Size { fn size(a) { 1 + Size.size(a.self) } fn twin(a) { a } }
instance Size(Box(A: Type)) where A: Size { fn size(a) { match a { box(x) => Size.size(x), empty => 0 } } fn twin(a) { a } }
fn gen(ghost T: Type, x: T) -> i64 where T: Size { Size.size(x) }
fn same(ghost T: Type, x: T) -> T where T: Size { Size.twin(x) }
fn last(ghost U: Type, ghost T: Type, y: U, x: T) -> i64 where T: Size { Size.size(x) }
fn id(ghost T: Type, x: T) -> T { x }
fn ap(ghost T: Type, x: T, f: (x: T) -> i64) -> i64 { f(x) }
";
    let calls = [
        "Size.size(X)",
        "gen(X)",
        "gen(x = X)",
        "last(c, X)",
        "last(X, X)",
        "Size.size(id(X))",
        "gen(id(id(X)))",
        "Size.size(Size.twin(X))",
        "gen(Size.twin(X))",
        "Size.size(same(X))",
        "gen(same(id(X)))",
        "Size.size(Box.box(X))",
        "gen(Box.box(id(X)))",
        "gen(Size.twin(Box.box(X)))",
        "Size.size(if c { X } else { X })",
        "gen(if c { id(X) } else { X })",
        "Size.size(match c { true => X, false => X })",
        "Size.size({ let y = X; y })",
        "gen({ let y = id(X); y })",
        "{ let y = X; Size.size(y) }",
        "{ let y = Box.box(X); gen(y) }",
        "match Box.box(X) { box(y) => Size.size(y), empty => 0 }",
        "gen(match Box.box(X) { box(y) => y, empty => X })",
        "ap(X, fn(y) => Size.size(y))",
        "ap(id(X), fn(y) => gen(y))",
        "Size.size(Box.box(Box.box(X)))",
        "1 + Size.size(X) * 2",
        "(if Size.size(X) < 2 { 1 } else { 0 })",
    ];
    let families: [(&str, &[&str]); 5] = [
        ("v: P", &["v", "v.self"]),
        ("v: Q", &["v", "v.self", "v.self.self"]),
        ("v: R(A)", &["v", "v.self"]),
        ("v: R(R(A))", &["v", "v.self", "v.self.self"]),
        ("v: R(Q)", &["v", "v.self", "v.self.self", "v.self.self.self"]),
    ];
    let of = |ty: &str, value: &str| {
        let one = |(n, call): (usize, &&str)| {
            format!("fn f{n}(ghost A: Type, {ty}, c: Bool) -> i64 where A: Size, 1 == {} {{ 1 }}\n", call.replace('X', value))
        };
        calls.iter().enumerate().map(one).collect::<String>()
    };
    vow_kernel::with_big_stack(|| {
        let mut base = base();
        base.add(before, false);
        for (ty, values) in families {
            for checked in values {
                let mut c = base.clone();
                c.add(&of(ty, checked), false);
                for text in values {
                    *c.texts.last_mut().expect("one") = of(ty, text);
                    let found = c.against(&c.texts);
                    let refused =
                        (0..calls.len()).filter(|n| found.iter().any(|d| d.starts_with("E4109") && d.contains(&format!("`f{n}`"))));
                    let refused: Vec<_> = refused.collect();
                    let wanted: Vec<_> = if checked == text { Vec::new() } else { (0..calls.len()).collect() };
                    assert_eq!(refused, wanted, "{ty}: `{checked}` was checked, and the text has `{text}`: {found:?}");
                    assert!(checked != text || found.is_empty(), "{ty}, {text}: {found:?}");
                }
            }
        }
    });
}

/// Where a refinement is expected, the reader does not know whether that or the value says the type. That is listed, and is no error
/// for the text itself.
#[test]
fn a_type_that_may_be_the_expected_one_is_listed() {
    let before = "interface Size(T: Type) { fn twin(x: T) -> T; fn small(n: i64) -> T; }
type V { v(x: i64) }
type P = V where 0 <= self.x
instance Size(V) { fn twin(a) { V.v(1) } fn small(n) { V.v(1) } }
instance Size(P) { fn twin(a) { V.v(2) } fn small(n) { V.v(2) } }
fn takes(p: P) -> i64 { p.self.x }
";
    vow_kernel::with_big_stack(|| {
        let base = base();
        for (checked, text) in [
            ("takes(Size.twin(v))", "takes(Size.twin(v))"),
            ("takes(Size.twin(V, v))", "takes(Size.twin(v))"),
            ("takes(Size.small(V, 3))", "takes(Size.small(3))"),
        ] {
            let of = |call: &str| format!("{before}fn f(v: V) -> i64 where 0 <= v.x, {call} == {call} {{ 1 }}\n");
            let mut c = base.clone();
            c.add(&of(checked), false);
            *c.texts.last_mut().expect("one") = of(text);
            let found = c.against(&c.texts);
            assert!(!found.is_empty() && found.iter().all(|d| d.starts_with("unread `f`: the type whose `Size.")), "{checked}: {found:?}");
        }
        // Here the call alone says it.
        let mut c = base.clone();
        c.add(&format!("{before}fn f(p: P) -> i64 where takes(Size.twin(p)) == takes(Size.small(3)) {{ 1 }}\n"), false);
        assert_eq!(c.against(&c.texts), [""; 0]);
    });
}

/// What the table below has for each type.
const TYPES: &str = "type V { v(x: i64) }
instance std.Add(V) { fn add(a, b) { V.v(a.x + b.x) } }
instance std.Sub(V) { fn sub(a, b) { V.v(a.x - b.x) } }
instance std.Mul(V) { fn mul(a, b) { V.v(a.x * b.x) } }
instance std.Ord(V) by derive
instance std.Equal(V) { fn eq(a, b) { a.x == b.x } }
instance std.Show(V) { fn show(a) { Str.from_i64(a.x) } }
type Low = i64 where self < 100
type P = V where self.x < 100
fn V.at(v: V, i: i64) -> V where 0 <= i { V.v(v.x + i) }
";

/// Where an operator can stand, and for which types.
#[derive(Clone, Copy, PartialEq)]
enum Form {
    /// It gives a number or a truth value.
    Plain,
    /// It needs `+`, `-` or `*`, which `Str` and `Bool` do not have.
    Arithmetic,
    /// It makes a string, which something has to own.
    Text,
    /// It looks at an element.
    Index,
}

/// Every operator in every place for every type: it is accepted where 5.14 says so, and then both checkers accept it and
/// the second reader finds what the text says.
#[test]
fn every_operator_for_every_type_in_every_place() {
    use Form::{Arithmetic, Index, Plain, Text};
    let forms = [
        ("a < b", Plain),
        ("a <= b", Plain),
        ("a > b", Plain),
        ("a >= b", Plain),
        ("a == b", Plain),
        ("a != b", Plain),
        ("a in b..c", Plain),
        ("a in b..=c", Plain),
        ("!(a in b..c)", Plain),
        ("a <= b && b < c || a == c", Plain),
        ("(a < b) == (b < c)", Plain),
        ("(if d { a } else { b }) < c", Plain),
        ("(if d { a } else { b }) == c", Plain),
        ("(if d { a } else { b }) in b..=c", Plain),
        ("a + b == b", Arithmetic),
        ("b == a + b", Arithmetic),
        ("(a + b) == b", Arithmetic),
        ("a + b == b + a", Arithmetic),
        ("a - b != a * b", Arithmetic),
        ("a + b < b", Arithmetic),
        ("b < a + b", Arithmetic),
        ("a - b - c <= a * b * c", Arithmetic),
        ("(a + b) * c in b..c", Arithmetic),
        ("a in b..=b + c", Arithmetic),
        ("(if d { a } else { b }) + a == c", Arithmetic),
        ("(if d { a } else { b }) * a < c", Arithmetic),
        ("a + (if d { a } else { b }) == c", Arithmetic),
        ("(match d { true => a + b, false => b }) - c == c", Arithmetic),
        ("$\"{a}\" == $\"{b}\"", Text),
        ("$\"{a} {b}\" < $\"{c}\"", Text),
        ("a[1] == b", Index),
        ("a[1] + b <= b[2] - a", Index),
        ("a[1][2] in b..c[0]", Index),
    ];
    // The type, its values in a constant, and what comes before the parameters and after them.
    let types = [
        ("i64", ["1", "2", "3"], "", ""),
        ("Low", ["1", "2", "3"], "", ""),
        ("V", ["V.v(1)", "V.v(2)", "V.v(3)"], "", ""),
        ("P", ["V.v(1)", "V.v(2)", "V.v(3)"], "", ""),
        ("Str", ["\"a\"", "\"b\"", "\"c\""], "", ""),
        ("Bool", ["false", "true", "true"], "", ""),
        ("T", [""; 3], "ghost T: Type, ", "T: std.Ord, T: std.Equal, T: std.Show, T: std.Add, T: std.Sub, T: std.Mul"),
    ];
    // `text` with the letters a, b, c and d replaced where they are words.
    let with = |text: &str, values: &[&str]| {
        let mut out = String::new();
        for part in text.split_inclusive(|c: char| !c.is_alphanumeric()) {
            let word = part.trim_end_matches(|c: char| !c.is_alphanumeric());
            let value = ["a", "b", "c", "d"].iter().position(|v| *v == word).map_or(word, |i| values[i]);
            out += value;
            out += &part[word.len()..];
        }
        out
    };
    let table = |(ty, values, before, bounds): (&str, [&str; 3], &str, &str)| {
        let mut c = base();
        c.add(TYPES, false);
        let by = if ty == "Str" { "ref " } else { "" };
        let params = format!("{before}{by}a: {ty}, {by}b: {ty}, {by}c: {ty}, d: Bool");
        let only = if bounds.is_empty() { String::new() } else { format!(" where {bounds}") };
        let and = if bounds.is_empty() { String::new() } else { format!("{bounds}, ") };
        let mut text = String::new();
        for (n, (form, kind)) in forms.iter().enumerate() {
            let has = match kind {
                Plain | Text => true,
                Arithmetic => !matches!(ty, "Str" | "Bool"),
                Index => matches!(ty, "V" | "P"),
            };
            let mut cases = vec![
                (has, format!("fn cond{n}({params}) -> i64 where {and}{form} {{ 1 }}\n")),
                (has, format!("fn law{n}({params}) -> Eq(Bool, {form}, {form}){only} {{ refl(Bool, {form}) }}\n")),
                // A branch lends a string that is borrowed.
                (has && *kind != Text, format!("fn body{n}({params}) -> Bool{only} {{ {form} }}\n")),
            ];
            if bounds.is_empty() {
                let sort = if ty == "Str" { " : Own" } else { "" };
                cases.push((has, format!("type D{n}{sort} {{ d(a: {ty}, b: {ty}, c: {ty}, d: Bool, ghost h: {form}) }}\n")));
                let value = with(form, &[values[0], values[1], values[2], "true"]);
                // An instance computes, and so does a branch.
                let known = !["if ", "match "].iter().any(|w| form.contains(w)) && !matches!(ty, "V" | "P");
                // Of a range the values have to be numbers that are written there.
                if !form.contains(" in ") {
                    cases.push((has && known && *kind != Text, format!("const C{n}: Bool = {value};\n")));
                }
            }
            for (accepted, case) in cases {
                let r = c.clone().try_add(&case, false);
                assert_eq!(r.is_ok(), accepted, "{ty}: {case}{r:?}");
                if accepted {
                    text += &case;
                }
            }
        }
        c.add(&text, false);
        let mut found = c.against(&c.texts);
        // What is in a string is not read a second time.
        found.retain(|d| !d.ends_with(": a text with values"));
        assert_eq!(found, [""; 0], "{ty}");
        let mut second = Rechecker::new();
        for name in &c.names {
            let d = c.env.decl(name).expect("it was checked");
            second.add(d).unwrap_or_else(|e| panic!("{ty}, {name}: {e:?}"));
        }
    };
    std::thread::scope(|threads| {
        for row in types {
            let table = &table;
            threads.spawn(move || vow_kernel::with_big_stack(|| table(row)));
        }
    });
}

/// The order of strings and of `Bool` is there without an instance (5.14).
#[test]
fn the_order_of_strings_and_truth_values() {
    changes(
        "fn le(ref a: Str, ref b: Str) -> Eq(Bool, a <= b, std.cmp_str(a, b) <= 0) { auto }
fn gt(ref c: Str, ref d: Str) -> Eq(Bool, c > d, !(std.cmp_str(c, d) <= 0)) { auto }
fn bools(e: Bool, f: Bool) -> Eq(Bool, e < f, !std.le_bool(f, e)) { auto }
fn trans(ref g: Str, ref h: Str, ref i: Str) -> g <= i where p: g <= h, q: h <= i { std.Ord.le_trans(Str, g, h, i, p, q) }
",
        &[
            ("Eq(Bool, a <= b, ", "Eq(Bool, b <= a, "),
            ("Eq(Bool, a <= b, ", "Eq(Bool, a < b, "),
            ("Eq(Bool, a <= b, ", "Eq(Bool, a == b, "),
            ("Eq(Bool, c > d, ", "Eq(Bool, c < d, "),
            ("Eq(Bool, c > d, ", "Eq(Bool, c >= d, "),
            ("Eq(Bool, e < f, ", "Eq(Bool, f < e, "),
            ("Eq(Bool, e < f, ", "Eq(Bool, e <= f, "),
            ("-> g <= i", "-> i <= g"),
            ("p: g <= h", "p: g < h"),
        ],
    );
}

/// `bench "name" { .. }` is a proc without parameters whose name is in quotes.
#[test]
fn measurements() {
    let each = "proc bench.each(n: i64) { }\n";
    let with = |rest: &str| format!("{each}{rest}");
    let text = with("bench \"one: fn two\" { bench.each(1); }\nfn three() -> i64 { 3 }\n");
    let changed = [
        with("bench \"one: fn too\" { bench.each(1); }\nfn three() -> i64 { 3 }\n"),
        with("fn three() -> i64 { 3 }\n"),
        with("bench \"one: fn two\" { bench.each(1); }\nbench \"one\" { bench.each(1); }\nfn three() -> i64 { 3 }\n"),
        // What follows one that is not understood is still read.
        with("proc four(n: ?) { }\nbench \"one: fn two\" { bench.each(1); }\nfn three() -> Bool { 3 }\n"),
        with("proc four(n: ?) { }\nbench \"one\" { bench.each(1); }\nfn three() -> i64 { 3 }\n"),
    ];
    pairs(&[(&text, &changed.each_ref().map(String::as_str))]);
}

/// Every form of docs/FFI.md.
const FOREIGN: &str = r#"
const n: i64 = 4;
const p.size: i64 = 4;
extern "C" type t.Db;
extern "C" type t.Pair { pair(x: c.int, y: c.double, z: i64) }
extern "C" type t.Line { line(from: t.Pair, to: t.Pair, id: c.ushort) }
extern "C" proc t.nothing() = "m" "nothing";
extern "C" proc t.numbers(a: c.schar, b: c.uchar, c: c.short, d: c.ushort, e: c.int, f: c.uint) -> c.uint = "m" "numbers";
extern "C" proc t.wide(a: c.long, b: c.ulong, c: c.size, d: c.bool, e: c.float, f: c.double) -> c.ulong = "m" "wide";
extern "C" proc t.plain(a: i64, b: Bool, c: f64, d: c.address) -> c.address = "m" "plain";
extern "C" proc t.close(db: t.Db) -> c.int = "m" "close";
extern "C" proc t.open(ref path: c.string, db: c.out(option.Owned(t.Db)), what: c.is(5), no: c.null) -> c.int = "m" "open";
extern "C" proc t.less(what: c.is(-5)) -> Unit = "m" "less";
extern "C" proc t.name(ref db: t.Db) -> option.Owned(c.string) = "m" "name";
extern "C" proc t.word(ref db: t.Db) -> c.string = "m" "word";
extern "C" proc t.next(db: option.Owned(t.Db), again: c.inout(t.Db)) -> t.Db = "m" "next";
extern "C" proc t.read(ref db: t.Db, m: c.size, to: c.inout(Bytes(m))) -> c.long where m <= n, 0 < m = "m" "read";
extern "C" proc t.fill(m: c.size, k: c.inout(c.size), to: c.inout(Bytes(m)), and: c.inout(Bytes(p.size)), p: t.Pair) -> c.int = "m" "fill";
extern "C" proc t.only(to: c.inout(Bytes(n)), n: c.size) = "m" "only";
extern "C" proc t.sum(ghost k: i64, ref a: Array(f64, 8), ref b: Bytes(8), ref i: I32s(4), ref s: Str, l: c.is(8)) -> c.double where k == 3 = "m" "sum";
extern "C" proc t.move(at: t.Pair, by: c.in(t.Line), back: c.out(t.Pair), i: c.in(c.int), j: c.inout(c.short)) -> t.Pair = "m" "move";
extern "C" proc t.printf(ref f: c.string, more: c.rest, x: c.int) -> c.int = "m" "printf";
extern "C" proc t.each(k: i64, f: proc(in_d: i64, in_x: c.int, ref in_s: c.string, in_h: t.Db) -> c.int, d: c.data(i64)) -> c.data(i64) = "m" "each";
extern "C" proc t.lend(ref d: c.data(Bytes(8)), f: proc(ref in_d: c.data(Bytes(8)), in_at: c.in(t.Pair)) -> Unit) = "m" "lend";
"#;

/// What C gets is in the text as much as what the proofs see, and nothing checks it but this comparison.
#[test]
fn declarations_for_c() {
    vow_kernel::with_big_stack(|| {
        let mut c = base();
        let of_library = c.names.len();
        c.add(FOREIGN, false);
        assert_eq!(c.against(&c.texts), Vec::<String>::new());
        let file = u32::try_from(c.texts.len() - 1).expect("few files");
        let of_file: Vec<&Decl> = c.names.iter().skip(of_library).filter_map(|n| c.env.decl(n)).collect();
        assert!(of_file.len() > 25, "{}", of_file.len());
        let of_c = [
            "c.schar",
            "c.uchar",
            "c.short",
            "c.ushort",
            "c.int",
            "c.uint",
            "c.long",
            "c.ulong",
            "c.size",
            "c.bool",
            "c.float",
            "c.double",
            "c.address",
            "c.string",
            "c.null",
            "c.rest",
            "i64",
            "Bool",
            "f64",
            "Unit",
            "Str",
            "t.Db",
            "t.Pair",
            "t.Line",
        ];
        let around = ["c.in(", "c.out(", "c.inout(", "c.data(", "option.Owned(", "c.is("];
        let equal = [["c.long", "i64"], ["c.bool", "Bool"], ["c.double", "f64"]];
        let whole = |text: &str, at: usize, len: usize| {
            let part = |c: char| c.is_ascii_alphanumeric() || c == '_' || c == '.';
            !text[..at].ends_with(part) && !text[at + len..].starts_with(part)
        };
        let mut others: Vec<(usize, usize, String)> = Vec::new();
        for (words, whole_word) in [(&of_c[..], true), (&around[..], false)] {
            for w in words {
                for (at, _) in FOREIGN.match_indices(w).filter(|(at, _)| !whole_word || whole(FOREIGN, *at, w.len())) {
                    // Not the declaration of the type itself.
                    if FOREIGN[..at].ends_with("type ") || FOREIGN[..at].rfind("const").is_some_and(|i| !FOREIGN[i..at].contains('\n')) {
                        continue;
                    }
                    let to = words.iter().filter(|o| *o != w && !equal.iter().any(|e| e.contains(w) && e.contains(o)));
                    others.extend(to.map(|o| (at, w.len(), o.to_string())));
                }
            }
        }
        for (at, word) in parts(FOREIGN) {
            let after = FOREIGN[at + word.len()..].chars().next();
            match word {
                "ref" => others.push((at, 4, String::new())),
                "<" | "<=" | "==" => others.push((at, word.len(), changed(word, &[], 0).expect("another"))),
                "extern" => {
                    let end = at + FOREIGN[at..].find('\n').expect("a line");
                    others.push((at, end - at, String::new()));
                    // A parameter, a field, a condition, a library or a name less.
                    let line = &FOREIGN[at..end];
                    for (comma, _) in line.match_indices(", ") {
                        let to = comma + 2 + line[comma + 2..].find([',', ')', ' ']).unwrap_or(0);
                        others.push((at + comma, to - comma, String::new()));
                    }
                    let symbol = line.rfind(" \"").map(|i| i + 2);
                    others.extend(symbol.map(|i| (at + i, 0, "x".to_string())));
                    others.extend(line.find("\"m\"").map(|i| (at + i + 1, 1, "c".to_string())));
                }
                w if w.parse::<u64>().is_ok() => others.push((at, w.len(), format!("{w}1"))),
                // The name of a parameter, but not of one that nobody passes, or of a proc.
                w if after == Some(':')
                    && !w.starts_with("in_")
                    && !["c.is(", "c.null", "c.rest"].iter().any(|t| FOREIGN[at + w.len() + 2..].starts_with(t)) =>
                {
                    others.push((at, w.len(), format!("{w}x")));
                }
                _ => {}
            }
        }
        assert!(others.len() > 1_800, "{}", others.len());
        let mut missed = Vec::new();
        for (at, len, to) in &others {
            let other = format!("{}{to}{}", &FOREIGN[..*at], &FOREIGN[at + len..]);
            let declared = |n: &str| c.env.decl(n);
            let mut s = Statements::default();
            s.read(file, &other);
            let same = |d: &Decl| s.compare(d, &declared).is_ok_and(|unsure| unsure.is_empty());
            if s.unread().is_empty() && of_file.iter().all(|d| same(d)) && s.missing(&declared).is_empty() {
                let line = FOREIGN[..*at].rfind('\n').map_or(0, |i| i + 1);
                missed.push(format!(
                    "`{}` -> `{to}` at {} in {}",
                    &FOREIGN[*at..at + len],
                    at - line,
                    FOREIGN[line..].lines().next().unwrap_or("")
                ));
            }
        }
        assert!(missed.is_empty(), "{} of {}:\n{}", missed.len(), others.len(), missed[..missed.len().min(60)].join("\n"));
    });
}

/// The C side is no term, so a mistake in it is made here by hand, as is one in `NAME.Result`.
#[test]
fn a_wrong_c_side_and_a_wrong_type_of_results() {
    vow_kernel::with_big_stack(|| {
        let mut c = base();
        c.add(FOREIGN, false);
        let mut s = Statements::default();
        for (file, text) in (0..).zip(&c.texts) {
            s.read(file, text);
        }
        let declared = |n: &str| c.env.decl(n);
        let fails = |d: &Decl| s.compare(d, &declared).is_err();
        let wrong_c = |name: &str, change: &dyn Fn(&mut Foreign)| {
            let Some(Decl::Extern(e)) = c.env.decl(name) else { panic!("{name}") };
            let mut e = e.clone();
            assert!(!fails(&Decl::Extern(e.clone())), "{name}");
            let Link::C(of) = &e.link else { panic!("{name}") };
            let mut of = (**of).clone();
            change(&mut of);
            e.link = Link::C(Rc::new(of));
            assert!(fails(&Decl::Extern(e)), "{name}");
        };
        wrong_c("t.close", &|f| f.args[0] = CArg::Borrowed(CType::Handle { name: "t.Db".into(), maybe: false }));
        wrong_c("t.close", &|f| f.ret = None);
        wrong_c("t.move", &|f| {
            let CArg::Value(CType::Struct(s)) = &mut f.args[0] else { panic!() };
            let s = Rc::make_mut(s);
            s.fields.swap(0, 1);
        });
        wrong_c("t.printf", &|f| {
            f.args.remove(1);
        });
        wrong_c("t.each", &|f| {
            let CArg::Function(of) = &mut f.args[1] else { panic!() };
            Rc::make_mut(of).args.pop();
        });
        let wrong_data = |name: &str, change: &dyn Fn(&mut DataDecl)| {
            let Some(Decl::Data(d)) = c.env.decl(name) else { panic!("{name}") };
            let mut d = d.clone();
            assert!(!fails(&Decl::Data(d.clone())), "{name}");
            change(&mut d);
            assert!(fails(&Decl::Data(d)), "{name}");
        };
        wrong_data("t.read.Result", &|d| d.sort = Sort::Type(0));
        wrong_data("t.move.Result", &|d| d.sort = Sort::Own);
        wrong_data("t.read.Result", &|d| {
            d.ctors[0].fields.pop();
        });
        wrong_data("t.fill.Result", &|d| d.ctors[0].fields.swap(0, 1));
        wrong_data("t.fill.Result", &|d| d.params[0].name = "%to".into());
        wrong_data("t.fill.Result", &|d| d.ctors[0].fields[2].ty = d.ctors[0].fields[3].ty.clone());
        // What a buffer is as long as is what the caller gave, not what C left in `k` or in `result`.
        let left = Decl::Data(DataDecl {
            name: "t.other.Result".into(),
            ..match c.env.decl("t.fill.Result") {
                Some(Decl::Data(d)) => d.clone(),
                _ => panic!(),
            }
        });
        assert!(fails(&left));
    });
}

/// Reading goes on behind a declaration for C that is not understood.
#[test]
fn a_strange_declaration_for_c_is_named() {
    let text = "extern \"C\" proc t.a(x: c.is($\"a{1}\")) = \"m\" \"a\";\nextern \"C\" type t.B { b(x: c.int), c(y: c.int) }\nextern \"C\" type t.C;\nfn d() -> i64 { 1 }";
    let mut s = Statements::default();
    s.read(0, text);
    assert_eq!(s.unread().iter().map(|u| u.name.as_str()).collect::<Vec<_>>(), ["t.a", "t.B"]);
    assert!(s.written("t.C").is_some() && s.written("d").is_some() && s.written("t.B").is_none());
    for end in 0..FOREIGN.len() {
        let mut s = Statements::default();
        s.read(0, &FOREIGN[..end]);
    }
}

/// Only the result of a `main` without one is not as in the file: the status 0.
#[test]
fn a_main_without_a_result() {
    pairs(&[
        ("proc main() ends { }", &["proc main() forever { }", "proc main() ends by 1 { }", "proc main() -> Bool ends { true }"]),
        ("proc main() ends by 1 { }", &["proc main() ends by 2 { }", "proc main() ends { }", "proc main() { }"]),
        (
            "proc main(n: i64) { }",
            &["proc main(n: Bool) { }", "proc main(k: i64) { }", "proc main() { }", "proc main(n: i64) where 0 <= n { }"],
        ),
    ]);
}

/// A comma may stand after the last condition.
#[test]
fn a_comma_after_the_last_condition() {
    pairs(&[
        ("fn f(n: i64) -> i64 where 0 <= n, { n }", &["fn f(n: i64) -> i64 where 1 <= n, { n }"]),
        ("fn f(n: i64) -> i64 where 0 <= n, decreases n { n }", &["fn f(n: i64) -> i64 where 0 <= n, decreases n + 1 { n }"]),
        ("proc f(n: i64) -> i64 where 0 <= n, ends by n { n }", &["proc f(n: i64) -> i64 where 0 <= n, ends by n + 1 { n }"]),
        ("proc f(n: i64) -> i64 where 0 <= n, ends { n }", &["proc f(n: i64) -> i64 where 0 <= n, forever { n }"]),
        ("proc f(n: i64) -> i64 where 0 <= n, forever { n }", &["proc f(n: i64) -> i64 where 0 <= n, ends { n }"]),
        ("fn f(ends: i64) -> i64 where 0 <= ends, ends < 9, { ends }", &["fn f(ends: i64) -> i64 where 0 <= ends, ends < 8, { ends }"]),
    ]);
}

/// The second checker refuses a file of the program that declares a name which it looks for, whatever the front end let through.
#[test]
fn a_program_declares_nothing_that_this_checker_looks_for() {
    vow_kernel::with_big_stack(|| {
        let base = Checked::library(&["builtins", "std", "operators"]);
        let words: Vec<_> = vow_syntax::C_WORDS.iter().map(|(w, _)| (format!("fn {w}(n: i64) -> i64 {{ n }}"), *w)).collect();
        assert!(words.len() > 20);
        let words = words.iter().map(|(text, w)| (text.as_str(), *w));
        for (text, name) in words.chain([
            ("type c.int = i64 where self == 5", "c.int"),
            ("type c { int(n: i64), other }", "c.int"),
            ("type vec.Vec(T: Type) { mk(x: T) }", "vec.Vec"),
            ("fn vec.Table(T: Type, n: i64) -> Type { T }", "vec.Table"),
            ("fn vec.table_one(ghost T: Type, x: i64) -> i64 { 0 - x }", "vec.table_one"),
            ("fn vec.at(n: i64) -> i64 { n }", "vec.at"),
            ("fn std.mine(n: i64) -> i64 { n }", "std.mine"),
            ("rec {\n  proc one(n: i64) -> i64 { fun.call(n) }\n  proc fun.call(n: i64) -> i64 { one(n) }\n}", "fun.call"),
            ("type vec { at(n: i64), other }", "vec.at"),
            ("type f32 { exact(value: f64) }", "f32"),
            ("fn f32.add(a: f64, b: f64) -> f64 { a -. b }", "f32.add"),
            ("fn f32.of(x: f64) -> f64 { 0.0 -. x }", "f32.of"),
            ("fn f32.lt(a: f64, b: f64) -> Bool { b <. a }", "f32.lt"),
            ("type arc.Arc(T: Type) { mk(x: T) }", "arc.Arc"),
        ]) {
            let mut c = base.clone();
            (c.names, c.members) = (Vec::new(), Vec::new());
            c.add(text, true);
            assert_eq!(c.against(&c.texts), Vec::<String>::new(), "of the library: {text}");
            let file = u32::try_from(c.texts.len() - 1).expect("few files");
            let mut s = Statements::default();
            for (n, t) in (0..).zip(&c.texts) {
                if n == file {
                    s.read_program(n, t)
                } else {
                    s.read(n, t)
                }
            }
            let decls = c.names.iter().chain(&c.members).filter_map(|n| c.env.decl(n));
            let found: Vec<_> = decls.filter_map(|d| s.compare(d, &|n: &str| c.env.decl(n)).err()).flatten().collect();
            assert!(!found.is_empty(), "{text}");
            assert!(
                found[0].code == "E4109"
                    && found[0].message.starts_with(&format!("`{name}` is a "))
                    && found[0].message.contains("that this checker looks for"),
                "{text}: {found:?}"
            );
        }
    });
}

/// A name that two files declare is an error in both: either could be the one that was checked.
#[test]
fn a_name_that_two_files_declare() {
    vow_kernel::with_big_stack(|| {
        let mut c = base();
        c.add("fn mine(n: i64) -> i64 { n }", false);
        let mut texts = c.texts.clone();
        texts.push("fn vec.len(n: i64) -> i64 { n }".into());
        let found = c.against(&texts);
        let says = "E4109: `vec.len` is declared in two files, so it is not known which one was checked";
        assert_eq!(found.iter().filter(|d| *d == says).count(), 2, "{found:?}");
    });
}

/// Each name of a module of the library that is in the source of this checker is in its list of those that a program cannot have.
#[test]
fn the_names_that_this_checker_knows_are_listed() {
    let std = repo().join("std");
    let (mut files, mut dirs) = (Vec::new(), vec![std.clone()]);
    while let Some(dir) = dirs.pop() {
        for path in std::fs::read_dir(&dir).expect("a directory").map(|e| e.expect("an entry").path()) {
            match path.extension() {
                None if path.is_dir() => dirs.push(path),
                Some(x) if x == "vow" => files.push(path),
                _ => {}
            }
        }
    }
    let word = |s: &str| s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.');
    let mut library = std::collections::HashSet::new();
    for path in files.iter().filter(|p| **p != std.join("builtins.vow")) {
        for line in read(path).lines() {
            let line = line.trim_start_matches("builtin ").trim_start_matches("extern ").trim_start_matches("export ");
            let of = ["fn ", "proc ", "type ", "axiom ", "const ", "service ", "interface "].iter().find_map(|k| line.strip_prefix(k));
            let name = of.and_then(|r| r.split(|c: char| !word(&c.to_string())).next()).unwrap_or_default();
            if name.contains('.') && !name.starts_with("std.") {
                library.insert(name.to_string());
            }
        }
    }
    assert!(library.len() > 5_000, "{}", library.len());
    let constants = read(&repo().join("crates/core/src/builtins.rs"));
    let constants: Vec<(&str, &str)> = constants
        .lines()
        .filter_map(|l| l.strip_prefix("pub const ")?.split_once(": &str = \""))
        .filter_map(|(name, value)| Some((name, value.split('"').next()?)))
        .collect();
    let mut found = std::collections::BTreeSet::new();
    for e in std::fs::read_dir(repo().join("crates/recheck/src")).expect("the sources") {
        let text = read(&e.expect("an entry").path());
        // The list itself is none of the places that look for a name.
        let (before, list) = text.split_once("pub const KNOWN").unwrap_or((&text, ""));
        let text = format!("{before}{}", list.split_once("];").map_or(list, |(_, after)| after));
        found.extend(text.split('"').filter(|s| library.contains(*s)).map(str::to_string));
        let words: std::collections::HashSet<&str> = text.split(|c: char| !c.is_ascii_alphanumeric() && c != '_').collect();
        found.extend(constants.iter().filter(|(name, value)| words.contains(name) && library.contains(*value)).map(|(_, v)| v.to_string()));
    }
    assert!(found.contains("vec.table_one") && found.contains("vec.Vec"), "{found:?}");
    let known = vow_recheck::statement::KNOWN;
    let missing: Vec<&String> = found.iter().filter(|n| !known.contains(&n.as_str())).collect();
    assert!(missing.is_empty(), "not in `KNOWN`: {missing:?}");
}

/// `5` where a `u64` or an `i128` stands is the constructor of the type with this number and no other one (5.13).
#[test]
fn numbers_of_wide_types() {
    let library = || Checked::library(&["builtins", "std", "operators", "option", "table/key", "u64", "i128"]);
    let mut cases: Vec<(String, Vec<String>)> = Vec::new();
    for of in ["u64", "i128"] {
        let head = format!("interface Size(T: Type) {{ fn size(x: T) -> i64; }} instance Size(i64) {{ fn size(x) {{ 1 }} }} instance Size({of}) {{ fn size(x) {{ 2 }} }}\n");
        let mut add = |text: &str, others: &[&str]| {
            let whole = |s: &str| format!("{head}{}", s.replace("WIDE", of));
            cases.push((whole(text), others.iter().map(|o| whole(o)).collect()));
        };
        add(
            "fn f(x: WIDE) -> i64 where x == 5 { 1 }",
            &[
                "fn f(x: WIDE) -> i64 where x == 6 { 1 }",
                "fn f(x: WIDE) -> i64 where x != 5 { 1 }",
                "fn f(x: WIDE) -> i64 where 5 == x { 1 }",
                "fn f(x: WIDE) -> i64 where x <= 5 { 1 }",
                "fn f(x: i64) -> i64 where x == 5 { 1 }",
            ],
        );
        add(
            "fn f(x: WIDE) -> i64 where 5 < x { 1 }",
            &[
                "fn f(x: WIDE) -> i64 where 4 < x { 1 }",
                "fn f(x: WIDE) -> i64 where x < 5 { 1 }",
                "fn f(x: WIDE) -> i64 where 5 <= x { 1 }",
            ],
        );
        add(
            "fn f(x: WIDE) -> i64 where x in 1..=12 { 1 }",
            &[
                "fn f(x: WIDE) -> i64 where x in 1..12 { 1 }",
                "fn f(x: WIDE) -> i64 where x in 0..=12 { 1 }",
                "fn f(x: WIDE) -> i64 where x in 1..=13 { 1 }",
            ],
        );
        add(
            "fn f(x: WIDE) -> Eq(WIDE, x + 1, WIDE.add_wraps(x, 1)) { WIDE.sum_is(x, 1) }",
            &[
                "fn f(x: WIDE) -> Eq(WIDE, x + 2, WIDE.add_wraps(x, 1)) { WIDE.sum_is(x, 1) }",
                "fn f(x: WIDE) -> Eq(WIDE, x + 1, WIDE.add_wraps(x, 2)) { WIDE.sum_is(x, 1) }",
                "fn f(x: WIDE) -> Eq(WIDE, x - 1, WIDE.add_wraps(x, 1)) { WIDE.sum_is(x, 1) }",
            ],
        );
        add(
            "type S = WIDE where self <= 9\nfn f(x: S) -> i64 where x == 3 { 1 }",
            &[
                "type S = WIDE where self <= 9\nfn f(x: S) -> i64 where x == 4 { 1 }",
                "type S = WIDE where self <= 8\nfn f(x: S) -> i64 where x == 3 { 1 }",
            ],
        );
        // `+%` is the function that wraps around, and to a proof `+` is that, too.
        add(
            "fn f(x: WIDE) -> i64 where x -% 1 <= 5 { 1 }",
            &[
                "fn f(x: WIDE) -> i64 where x +% 1 <= 5 { 1 }",
                "fn f(x: WIDE) -> i64 where x *% 1 <= 5 { 1 }",
                "fn f(x: WIDE) -> i64 where x -% 2 <= 5 { 1 }",
                "fn f(x: WIDE) -> i64 where 1 -% x <= 5 { 1 }",
            ],
        );
        add(
            "fn f(x: WIDE) -> i64 where x - 1 in 1..=12 { 1 }",
            &["fn f(x: WIDE) -> i64 where x - 1 in 1..=13 { 1 }", "fn f(x: WIDE) -> i64 where x - 2 in 1..=12 { 1 }"],
        );
        add(
            "type S = WIDE where self <= 9\nfn f(s: S) -> i64 where std.Ord.le(s, 5), std.Equal.eq(s, 3) { 1 }",
            &["type S = WIDE where self <= 9\nfn f(s: S) -> i64 where std.Ord.le(s, 4), std.Equal.eq(s, 3) { 1 }"],
        );
        // A number says no type, on whichever side it stands.
        add(
            "fn f(c: Bool, x: WIDE) -> i64 where (if c { 0 } else { 5 }) > x { 1 }",
            &[
                "fn f(c: Bool, x: WIDE) -> i64 where x > (if c { 0 } else { 5 }) { 1 }",
                "fn f(c: Bool, x: WIDE) -> i64 where (if c { 0 } else { 5 }) >= x { 1 }",
                "fn f(c: Bool, x: WIDE) -> i64 where (if c { 1 } else { 5 }) > x { 1 }",
            ],
        );
        // The arm of the first constructor says the type of a `match`, wherever it stands (6.3).
        add(
            "fn f(c: Bool, x: WIDE) -> i64 where (match c { false => 5, true => x }) < 7 { 1 }",
            &[
                "fn f(c: Bool, x: WIDE) -> i64 where (match c { false => 5, true => x }) < 8 { 1 }",
                "fn f(c: Bool, x: WIDE) -> i64 where (match c { false => 4, true => x }) < 7 { 1 }",
                "fn f(c: Bool, x: WIDE) -> i64 where (match c { true => 5, false => x }) < 7 { 1 }",
                "fn f(c: Bool, x: i64) -> i64 where (match c { false => 5, true => x }) < 7 { 1 }",
            ],
        );
        // Alone it is an `i64`.
        add(
            "fn f() -> i64 where Size.size(WIDE, 5) == 2 { 1 }",
            &[
                "fn f() -> i64 where Size.size(5) == 2 { 1 }",
                "fn f() -> i64 where Size.size(WIDE, 4) == 2 { 1 }",
                "fn f() -> i64 where Size.size(i64, 5) == 2 { 1 }",
            ],
        );
        add("fn f() -> i64 where Size.size(5) == 1 { 1 }", &["fn f() -> i64 where Size.size(WIDE, 5) == 1 { 1 }"]);
    }
    let mut add = |text: &str, other: &str| cases.push((text.into(), vec![other.into()]));
    add("fn f(x: i128) -> i64 where -5 < x { 1 }", "fn f(x: i128) -> i64 where 5 < x { 1 }");
    add("fn f(x: i128) -> i64 where x == -1 { 1 }", "fn f(x: i128) -> i64 where x == i128.of_words(0, -1) { 1 }");
    add("fn f(x: i128) -> i64 where x == i128.of_words(0, -1) { 1 }", "fn f(x: i128) -> i64 where x == -1 { 1 }");
    add("fn f(x: i128) -> i64 where x == i128.of_words(1, 1) { 1 }", "fn f(x: i128) -> i64 where x == 1 { 1 }");
    add("fn f(x: u64) -> i64 where x == u64.of_bits(-1) { 1 }", "fn f(x: u64) -> i64 where x == -1 { 1 }");
    // What no parameter says and the text leaves out is an `i64`, in a call, in an operator and in what is called with a variable.
    let head = "fn id(ghost T: Type, x: T) -> T { x }\nfn two(ghost T: Type, x: T, y: T) -> T { x }\nfn ap(ghost T: Type, x: T, f: (x: T) -> Bool) -> Bool { f(x) }\n\
                fn less(ghost T: Type, x: T, y: T) -> Bool where T: std.Sub, T: std.Ord { x - y <= x }\nconst FIVE: u64 = 5;\n";
    for (checked, text) in [
        ("id(u64, 0) - id(u64, 1) <= id(u64, 0)", "id(0) - id(1) <= id(0)"),
        ("u64.of_bits(0) - 1 <= u64.of_bits(0)", "0 - 1 <= 0"),
        ("std.Ord.le(std.Sub.sub(u64.of_bits(0), 1), 0)", "std.Ord.le(std.Sub.sub(0, 1), 0)"),
        ("less(u64, 0, 1)", "less(0, 1)"),
        ("less(u64.of_bits(0), 1)", "less(0, 1)"),
        ("id(u64, 0) -% id(u64, 1) <= id(u64, 0)", "id(0) -% id(1) <= id(0)"),
        ("id(u64, 0) == (if c { u64.of_bits(0) } else { 1 }) - 1", "id(0) == (if c { 0 } else { 1 }) - 1"),
        ("(if c { u64.of_bits(0) } else { 5 }) > u64.of_bits(3)", "(if c { 0 } else { 5 }) > 3"),
        ("ap(u64, 0, fn(x) => x - 1 <= x)", "ap(0, fn(x) => x - 1 <= x)"),
        ("(if c { u64.of_bits(0) } else { 1 }) - 1 <= x", "(if c { 0 } else { 1 }) - 1 <= x"),
        ("true == { let y = u64.of_bits(0); y - 1 <= y }", "true == { let y = 0; y - 1 <= y }"),
        ("true == { let y: u64 = 0; y - 1 <= y }", "true == { let y = 0; y - 1 <= y }"),
        (
            "match option.Option.some(u64, 0) { some(y) => y - 1 <= y, none => c }",
            "match option.Option.some(0) { some(y) => y - 1 <= y, none => c }",
        ),
    ] {
        let of = |call: &str| format!("{head}fn f(c: Bool, x: u64) -> i64 where {call} {{ 1 }}\n");
        cases.push((of(checked), vec![of(text)]));
    }
    // And where one says it, or an operand before it, the text needs no more.
    for text in [
        "two(x, 5) == x",
        "x == (if x < 3 { 5 } else { 6 })",
        "x + (if x < 3 { 5 } else { 6 }) < x",
        "x * 5 - x * 3 < x * (x + 1)",
        "std.Ord.le(x, 5), std.Add.add(x, 5) == 6",
        "x < (if c { x } else { 5 })",
        "x > (if c { 0 } else { 5 }), (if c { 0 } else { 5 }) >= x, (if c { 0 } else { 5 }) == x, x != (if c { 0 } else { 5 })",
        "x < (match c { true => 0, false => 5 }), x - 1 in 1..=12, x *% 2 -% 1 in 1..x +% 5",
        "(match c { false => 5, true => x }) < 7, (match c { false => 5, true => x }) == 7, (match c { false => 5, true => x }) - 1 < 7",
        "7 < (match c { false => 5, true => x }), 7 != (match c { false => 5, true => x }), (match c { false => 5, true => x }) == (match c { true => x, false => 4 })",
        "(match c { false => 5, true => { let y = x; y } }) >= x, true == { let y = match c { false => 5, true => x }; y - 1 < 7 }",
        "(if c { x } else { 5 }) - 1 < x, 5 <= (if c { x } else { 5 }), (if c { x } else { 5 }) == 5",
        "true == { let y = if c { x } else { 5 }; y + 1 < y }",
        "true == { let y = x + 5; 5 < y - 1 }",
        "less(x, 5), less(FIVE, 5), FIVE - 1 < FIVE",
        "ap(x, fn(y) => 5 < y)",
        "match option.Option.some(x) { some(y) => 1 < y + 1, none => c }",
        "less(option.or(option.Option.none(u64), 5), 5)",
        "5 < x - 1 && x - 1 < 9",
        "-5 < id(5) - 6",
    ] {
        cases.push((format!("{head}fn f(c: Bool, x: u64) -> i64 where {text} {{ 1 }}\n"), Vec::new()));
    }
    let others: Vec<Vec<&str>> = cases.iter().map(|c| c.1.iter().map(String::as_str).collect()).collect();
    pairs_in(library, &cases.iter().zip(&others).map(|(c, o)| (c.0.as_str(), o.as_slice())).collect::<Vec<_>>());
}

/// `0.5` where an `f32` stands is `f32.of(0.5)`, and the operators with a dot are the functions of the type of their first operand that is
/// more than a number (docs/FLOATS.md).
#[test]
fn numbers_of_32_bits() {
    let library = || Checked::library(&["builtins", "std", "option", "simd", "float", "operators", "f32"]);
    let head = "interface Size(T: Type) { fn size(x: T) -> i64; } instance Size(f64) { fn size(x) { 1 } } instance Size(f32) { fn size(x) { 2 } }\n\
                fn id(ghost T: Type, x: T) -> T { x }\n";
    let of = |text: &str| format!("{head}fn f(c: Bool, x: f32, y: f32, z: f64) -> i64 where {text} {{ 1 }}\n");
    let mut cases: Vec<(String, Vec<String>)> = Vec::new();
    for (text, others) in [
        ("x <. 0.5", &["x <. 0.25", "0.5 <. x", "x <=. 0.5", "x ==. 0.5", "z <. 0.5", "f32.to_f64(x) <. 0.5", "x <. -0.5", "x <. y"][..]),
        ("x <. -0.5", &["x <. 0.5", "x <. f32.of(0.5)"]),
        ("0.5 <=. x", &["x <=. 0.5", "0.5 <. x", "0.5 <=. z", "0.5 <=. y"]),
        ("x >. y", &["x <. y", "x >=. y", "y >. x"]),
        ("x !=. 0.5", &["x ==. 0.5", "z !=. 0.5", "x !=. 0.25"]),
        ("x +. 0.5 <. y *. x", &["x -. 0.5 <. y *. x", "x +. 0.5 <. y /. x", "x +. 0.5 <. x *. y", "z +. 0.5 <. z *. z"]),
        ("0.5 -. x ==. y", &["0.5 +. x ==. y", "x -. 0.5 ==. y"]),
        ("(0.5 +. 0.25) *. z <. z", &["(0.25 +. 0.5) *. z <. z"]),
        ("Size.size(f32, 0.5) == 2", &["Size.size(0.5) == 2", "Size.size(f64, 0.5) == 2", "Size.size(f32, 0.25) == 2"]),
        ("Size.size(0.5) == 1", &["Size.size(f32, 0.5) == 1"]),
        ("(if c { 0.5 } else { x }) <. y", &["(if c { 0.25 } else { x }) <. y", "(if c { x } else { 0.5 }) <. y"]),
        ("y <. (match c { true => 0.5, false => x })", &["y <. (match c { true => x, false => 0.5 })"]),
        ("true == { let w = x *. 2.0; w <. 0.5 }", &["true == { let w = x *. 0.5; w <. 0.5 }"]),
        ("true == { let w: f32 = 0.5; w <. x }", &["true == { let w: f32 = 0.25; w <. x }"]),
        ("id(f32, 0.5) <. x", &["id(f32, 0.25) <. x"]),
        ("id(0.5) <. z", &["id(f32, 0.5) <. x"]),
    ] {
        cases.push((of(text), others.iter().map(|o| of(o)).collect()));
    }
    let equal = |of: &str| format!("{head}fn f(ghost x: f32, ghost y: f32, ghost z: f64, ghost h: Eq({of})) -> i64 {{ 1 }}\n");
    cases.push((equal("f32, x, 0.5"), ["f32, x, 0.25", "f32, y, 0.5", "f64, z, 0.5"].map(equal).to_vec()));
    // The same function in two ways.
    for (a, b) in [("x <. 0.5", "f32.lt(x, f32.of(0.5))"), ("x +. y ==. x", "f32.eq(f32.add(x, y), x)"), ("x >. y", "f32.lt(y, x)")] {
        cases.push((of(b), Vec::new()));
        cases.push((of(a), Vec::new()));
    }
    let others: Vec<Vec<&str>> = cases.iter().map(|c| c.1.iter().map(String::as_str).collect()).collect();
    pairs_in(library, &cases.iter().zip(&others).map(|(c, o)| (c.0.as_str(), o.as_slice())).collect::<Vec<_>>());
}

/// A call that leaves an argument to the instance: the text does not say which function that is, so it is compared with what
/// stands behind `by` and with the type in the parameter.
#[test]
fn arguments_that_an_instance_gives() {
    let given = "interface Rank(T: Own) { fn le(ref a: T, ref b: T) -> Bool; fn ge(ref a: T, ref b: T) -> Bool; law self(a: T) -> le(a, a); }
instance Rank(i64) { fn le(a, b) { a <= b } fn ge(a, b) { b <= a } }
instance Rank(Bool) { fn le(a, b) { true } fn ge(a, b) { true } }
type Box(T: Own, le: (ref a: T, ref b: T) -> Bool by Rank.le) : Own { box(v: vec.Vec(T)) }
type Laws(T: Own, le: (ref a: T, ref b: T) -> Bool) { laws(ghost self: (a: T) -> le(a, a)) }
fn laws(ghost T: Own) -> Laws(T, fn(ref a, ref b) => Rank.le(a, b)) where T: Rank { Laws.laws(T, fn(ref a, ref b) => Rank.le(a, b), fn(a) => Rank.self(a)) }
fn first(ghost T: Own, ref v: vec.Vec(T), i: i64, le: (ref a: T, ref b: T) -> Bool by Rank.le) -> Bool { 0 <= i && 0 < vec.len(v) && le(v[0], v[0]) }
fn law(ghost T: Own, ghost le: (ref a: T, ref b: T) -> Bool by Rank.le, ghost l: Laws(T, le) by laws, ghost x: T) -> le(x, x) { ghost let h = l.self(x); auto }
";
    let with = |tail: &str| format!("{given}{tail}");
    let cases: [(&str, &[(&str, &str)]); 6] = [
        ("fn f(b: Box(i64)) -> Box(i64) { b }", &[
            ("fn f(b: Box(i64)) -> Box(i64) { b }", "fn f(b: Box(Bool)) -> Box(i64) { b }"),
            ("fn f(b: Box(i64)) -> Box(i64) { b }", "fn f(b: Box(i64, fn(a, b) => b <= a)) -> Box(i64) { b }"),
            ("Bool by Rank.le) : Own", "Bool by Rank.ge) : Own"),
        ]),
        ("fn f(ghost T: Own, b: Box(T)) -> Box(T) where T: Rank { b }", &[("b: Box(T)) -> Box(T)", "b: Box(T)) -> Box(i64)")]),
        // A call in a statement, with the type of the elements and without.
        ("fn f(ref v: vec.Vec(i64)) -> i64 where first(v, 1) { 1 }", &[
            ("first(v, 1) {", "first(v, 2) {"),
            ("first(v, 1) {", "first(v, 1, fn(a, b) => b <= a) {"),
            ("i: i64, le: (ref a: T, ref b: T) -> Bool by Rank.le", "i: i64, le: (ref a: T, ref b: T) -> Bool by Rank.ge"),
        ]),
        ("fn f(ref v: vec.Vec(i64)) -> i64 where first(i64, v, 1) { 1 }", &[("first(i64, v, 1) {", "first(Bool, v, 1) {")]),
        // A function whose arguments follow from the parameter.
        ("fn f(x: i64) -> Eq(Eq(Bool, Rank.le(x, x), true), law(i64, x), law(i64, x)) { refl(Eq(Bool, Rank.le(x, x), true), law(i64, x)) }", &[(
            "law(i64, x), law(i64, x)) {",
            "law(i64, x), law(i64, 3)) {",
        )]),
        ("fn f(x: i64) -> i64 { let b: Box(i64) = Box.box(vec.new(i64)); let box(v) = b; vec.drop(v); x }", &[]),
    ];
    for (tail, others) in cases {
        changes(&with(tail), others);
    }
}

/// What is said of `other` when `text` was checked, as a kernel would have done that takes a wrong function for an argument that a
/// call in `other` leaves out.
fn said_of(text: &str, other: &str) -> Vec<String> {
    vow_kernel::with_big_stack(|| {
        let mut c = base();
        c.add(text, false);
        let mut texts = c.texts.clone();
        *texts.last_mut().expect("one") = other.to_string();
        c.against(&texts)
    })
}

const TAGS: &str = "interface Rank(T: Own) { fn le(ref a: T, ref b: T) -> Bool; fn ge(ref a: T, ref b: T) -> Bool; }
type Card { card(rank: i64) }
instance Rank(Card) { fn le(a, b) { a.rank <= b.rank } fn ge(a, b) { b.rank <= a.rank } }
type Tag(T: Type, le: (ref a: T, ref b: T) -> Bool) { tag(x: T, y: T) }
fn g(ghost T: Type, ghost le: (ref a: T, ref b: T) -> Bool by Rank.le, x: T, y: T, c: (ref a: T, ref b: T) -> Bool by Rank.le) -> Tag(T, le) { Tag.tag(x, y) }
fn one(ghost T: Type, ghost le: (ref a: T, ref b: T) -> Bool by Rank.le, x: T, y: T) -> Tag(T, le) { Tag.tag(x, y) }
fn ask(ghost T: Type, le: (ref a: T, ref b: T) -> Bool, t: Tag(T, le)) -> Bool { match t { tag(x, y) => le(x, y) } }
fn asks(ghost T: Type, le: (ref a: T, ref b: T) -> Bool by Rank.le, t: Tag(T, le), y: T) -> Bool { match t { tag(x, _) => le(x, y) } }
";

/// A parameter with a `by` among the first ones that a call leaves out with the types. In `g` and `one` nothing but the result shows
/// it, in `asks` the tag does.
#[test]
fn a_first_argument_that_an_instance_gives() {
    let (up, down) = ("fn(ref a: Card, ref b: Card) => Rank.le(a, b)", "fn(ref a: Card, ref b: Card) => Rank.ge(a, b)");
    let with = |tail: &str| format!("{TAGS}{tail}");
    let g = |le: &str, c: &str| with(&format!("fn thm() -> i64 where ask(g(Card, {le}, Card.card(2), Card.card(1), {c})) {{ 1 }}"));
    let short = with("fn thm() -> i64 where ask(g(Card.card(2), Card.card(1))) { 1 }");
    assert_eq!(said_of(&short, &short), Vec::<String>::new());
    assert_eq!(said_of(&g(up, up), &short), Vec::<String>::new());
    // The call can have been expected to be a tag of another order, which the text does not say: it is listed.
    let listed = said_of(&g(down, up), &short);
    assert!(listed.len() == 1 && listed[0].starts_with("unread `thm`") && listed[0].contains("a call of `g` leaves out"), "{listed:?}");
    let refused = said_of(&g(up, down), &short);
    assert!(refused.iter().any(|d| d.starts_with("E4109") && d.contains("`thm`")), "{refused:?}");
    // The same where nothing behind it is left out.
    let one = |le: &str| with(&format!("fn thm() -> i64 where ask(one(Card, {le}, Card.card(2), Card.card(1))) {{ 1 }}"));
    let short = with("fn thm() -> i64 where ask(one(Card.card(2), Card.card(1))) { 1 }");
    assert_eq!(said_of(&one(up), &short), Vec::<String>::new());
    let listed = said_of(&one(down), &short);
    assert!(listed.len() == 1 && listed[0].starts_with("unread `thm`") && listed[0].contains("a call of `one` leaves out"), "{listed:?}");
    // An expected type does say it: the tag of a parameter of `same`. The text of the call alone does not, so it is listed.
    let same = "fn same(ghost le: (ref a: Card, ref b: Card) -> Bool, t: Tag(Card, le), u: Tag(Card, le)) -> Bool { true }\n";
    let other = with(&format!("{same}fn thm(t: Tag(Card, {down})) -> i64 where same(t, one(Card.card(2), Card.card(1))) {{ 1 }}"));
    let listed = said_of(&other, &other);
    assert!(listed.len() == 1 && listed[0].starts_with("unread `thm`") && listed[0].contains("a call of `one` leaves out"), "{listed:?}");
    // Another argument shows an order that is not the one of the instance, and with the instance it is another call.
    let shown = with(&format!("fn thm(t: Tag(Card, {down})) -> i64 where asks(t, Card.card(1)) {{ 1 }}"));
    assert_eq!(said_of(&shown, &shown), Vec::<String>::new());
    let shown = with(&format!("fn thm(t: Tag(Card, {down}), u: Tag(Card, {up})) -> i64 where asks(t, Card.card(1)) {{ 1 }}"));
    let refused = said_of(&shown, &shown.replace("asks(t,", "asks(u,"));
    assert!(refused.iter().any(|d| d.starts_with("E4109") && d.contains("`thm`")), "{refused:?}");
}

/// The type that a member is taken for stands anywhere in the types of its parameters, or in that of its result alone.
#[test]
fn where_the_type_of_an_instance_is_found() {
    let given = "interface Conv(T: Own) { fn conv(n: i64, ref a: T) -> i64; fn back(n: i64, ref a: T) -> i64; }
instance Conv(i64) { fn conv(n, a) { n + 1 } fn back(n, a) { n - 1 } }
instance Conv(Bool) { fn conv(n, a) { n } fn back(n, a) { n } }
interface All(T: Own) { fn all(ref v: vec.Vec(T)) -> Bool; fn any(ref v: vec.Vec(T)) -> Bool; }
instance All(i64) { fn all(v) { true } fn any(v) { false } }
interface Make(T: Own) { fn make(n: i64) -> T; fn next(n: i64) -> T; }
instance Make(i64) { fn make(n) { n } fn next(n) { n + 1 } }
type Pair(A: Own, B: Own) : Own { pair(a: A, b: B) }
instance Conv(Pair(A: Own, B: Own)) where A: Conv, B: Conv { fn conv(n, p) { Conv.conv(n, p.a) + Conv.conv(n, p.b) } fn back(n, p) { n } }
fn f(ghost T: Own, ref a: T, c: (n: i64, ref a: T) -> i64 by Conv.conv) -> i64 { c(1, a) }
fn g(ghost T: Own, ref v: vec.Vec(T), c: (ref v: vec.Vec(T)) -> Bool by All.all) -> Bool { c(v) }
fn m(ghost T: Own, ref a: T, c: (n: i64) -> T by Make.make) -> T { c(1) }
";
    for (tail, short, written) in [
        ("fn thm(x: i64) -> i64 where CALL == 2 { 1 }", "f(x)", "f(i64, x, fn(n: i64, ref a: i64) => Conv.back(n, a))"),
        (
            "fn thm(ghost T: Own, ref x: T) -> i64 where T: Conv, CALL == 2 { 1 }",
            "f(x)",
            "f(T, x, fn(n: i64, ref a: T) => Conv.back(n, a))",
        ),
        (
            "fn thm(ref x: Pair(i64, Bool)) -> i64 where CALL == 2 { 1 }",
            "f(x)",
            "f(Pair(i64, Bool), x, fn(n: i64, ref a: Pair(i64, Bool)) => Conv.back(n, a))",
        ),
        ("fn thm(ref v: vec.Vec(i64)) -> i64 where CALL { 1 }", "g(v)", "g(i64, v, fn(ref v: vec.Vec(i64)) => All.any(v))"),
        ("fn thm(x: i64) -> i64 where CALL == 1 { 1 }", "m(x)", "m(i64, x, fn(n: i64) => Make.next(n))"),
    ] {
        let with = |call: &str| format!("{given}{}", tail.replace("CALL", call));
        assert_eq!(said_of(&with(short), &with(short)), Vec::<String>::new(), "{tail}");
        let right = written.replace("back", "conv").replace("any", "all").replace("next", "make");
        assert_eq!(said_of(&with(&right), &with(short)), Vec::<String>::new(), "{right}");
        let said = said_of(&with(written), &with(short));
        assert!(said.iter().any(|d| d.starts_with("E4109") && d.contains("`thm`")), "{written}: {said:?}");
    }
}

/// A member in whose types the type that it is about does not stay. The kernel refuses the call (`E1128`). Of a kernel that takes one,
/// the text is not compared with the function, and that is listed.
#[test]
fn an_instance_whose_type_is_not_found_is_listed() {
    let given = "fn Num(ghost T: Own) -> Type { i64 }
interface Size(T: Own) { fn of(n: Num(T)) -> i64; fn to(n: Num(T)) -> i64; }
instance Size(Bool) { fn of(n) { n } fn to(n) { n + 1 } }
fn f(ghost T: Type, x: T, c: (n: Num(T)) -> i64 by Size.of) -> i64 { c(1) }
";
    let with = |call: &str| format!("{given}fn thm() -> i64 where {call} == 2 {{ 1 }}");
    let said = said_of(&with("f(Bool, true, fn(n: i64) => n)"), &with("f(true)"));
    assert!(
        said.len() == 1 && said[0].starts_with("unread `thm`") && said[0].contains("for which type a call takes `Size.of`"),
        "{said:?}"
    );
}

/// One among the first arguments that only an argument mentions which the call leaves out, too: nothing in the text says it but the
/// instance, and what stands for the other one goes with every order. And facts with a `by`.
#[test]
fn an_argument_that_is_left_out_shows_nothing() {
    let given = "interface Rank(T: Type) { fn le(a: T, b: T) -> Bool; fn ge(a: T, b: T) -> Bool; }
instance Rank(i64) { fn le(a, b) { a <= b } fn ge(a, b) { b <= a } }
type Is(T: Type, le: (a: T, b: T) -> Bool) { is }
fn is(ghost T: Type, ghost le: (a: T, b: T) -> Bool) -> Is(T, le) { Is.is(T, le) }
fn g(ghost T: Type, le: (a: T, b: T) -> Bool by Rank.le, x: T, ghost t: Is(T, le) by is) -> Bool { le(x, x) }
fn same(ghost a: i64) -> Eq(i64, a, a) { auto }
fn f(a: i64, le: (a: i64, b: i64) -> Bool by Rank.le, ghost h: Eq(i64, a, a), ghost j: Eq(i64, a, a) by same) -> Bool { le(a, a) }
";
    let with = |call: &str| format!("{given}fn thm() -> i64 where {call} {{ 1 }}");
    let order = |name: &str| format!("fn(a: i64, b: i64) => Rank.{name}(a, b)");
    for (short, full) in [("g(1)", "g(i64, ORDER, 1, is(i64, ORDER))"), ("f(1)", "f(1, ORDER, auto, same(1))")] {
        let short = with(short);
        for text in [short.clone(), with(&full.replace("ORDER", &order("le")))] {
            assert_eq!(said_of(&text, &short), Vec::<String>::new(), "{text}");
        }
        let said = said_of(&with(&full.replace("ORDER", &order("ge"))), &short);
        assert!(said.iter().any(|d| d.starts_with("E4109") && d.contains("`thm`")), "{full}: {said:?}");
    }
}

/// In a type that has to be computed a call which leaves a function to an instance is not computed. The statement is listed and is no
/// difference, with the type in front and without.
#[test]
fn a_computed_type_with_a_function_of_an_instance() {
    let given = "interface Rank(T: Own) { fn le(ref a: T, ref b: T) -> Bool; }
instance Rank(i64) { fn le(a, b) { a <= b } }
fn Op(two: Bool) -> Type { if two { (a: i64, b: i64) -> i64 } else { (a: i64) -> i64 } }
fn yes(ghost T: Type, a: T, le: (ref a: T, ref b: T) -> Bool by Rank.le) -> Bool { true }
";
    for call in ["yes(3)", "yes(i64, 3)"] {
        let text = format!("{given}fn f(g: Op({call})) -> i64 {{ 1 }}");
        let said = said_of(&text, &text);
        assert!(said.len() == 1 && said[0].starts_with("unread `f`"), "{call}: {said:?}");
    }
}
