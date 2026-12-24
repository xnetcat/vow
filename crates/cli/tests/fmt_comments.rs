//! `vow fmt` with one or two comments at every place of small programs of every form: nothing is
//! refused, what comes out stays as it is when it is formatted again, and a longer comment changes nothing
//! but itself.

#[path = "../../lsp/tests/support/mod.rs"]
mod support;
use support::*;

use std::collections::BTreeMap;

use vow_cli::fmt::{format, format_file, FormatError};
use vow_syntax::Tok;

const FORMS: [(&str, &str); 31] = [
    ("fn", "fn f(x: i64) -> i64 { g(x, 1) }"),
    ("if", "fn f(x: i64) -> i64 { if x { 1 } else { 2 } }"),
    ("let", "proc f() -> i64 { let x: i64 = 1; x }"),
    ("match", "fn f(x: T) -> i64 { match x { a(y) => y, b => 2 } }"),
    ("loop", "proc f() -> i64 { loop (i: i64 = 0) -> i64 { break(i) } }"),
    ("type", "type T : Own { a(x: i64), b } derive (free, eq)"),
    ("lambda", "fn f() -> i64 { g(fn(x: i64) => x) }"),
    ("operators", "fn f(x: i64) -> i64 { x + 1 * 2 }"),
    ("let else", "fn f(x: T) -> i64 { let a(y) = x else { b => 2 }; y }"),
    ("service", "service S { op(x: i64) -> i64 = real }"),
    ("needs", "proc f() -> i64 needs S, T { S.op(1) }"),
    ("provide", "proc f() -> i64 { provide S { op(x) => x } { g() } }"),
    ("rec", "rec { proc a() -> i64 { b() } proc b() -> i64 { a() } }"),
    ("decreases", "fn f(n: i64) -> i64 decreases n { 0 }"),
    ("ghost", "fn f(ghost h: Eq(i64, 1, 1)) -> i64 { ghost let _ = h; 1 }"),
    ("import", "import \"a.vow\"; import \"b.vow\"; fn f() -> i64 { 1 }"),
    ("par", "proc f() -> i64 { par let a = g(), b = h(); a }"),
    ("question", "fn f() -> R { let x = g()?; h(x)?; R.ok(x) }"),
    ("extern", "extern proc p(a: i64) -> Unit = \"m\" \"n\";"),
    ("export", "export proc f() -> i64 { spawn g(); 1 }"),
    ("where", "fn f(a: i64, b: i64) -> i64 where 0 < a, a < b { a }"),
    ("where needs", "proc f(a: i64) -> i64 where 0 < a needs S, T { S.op(a) }"),
    ("statements", "proc f(x: i64) -> i64 { if x { g(); } else { h(); }; match x { 1 => { g(); } _ => h() }; { g() }; k(x)(1).m }"),
    ("else if", "fn f(x: i64) -> i64 { if x { 1 } else if y { 2 } else { 3 } }"),
    ("index", "fn f(x: i64) -> i64 { a[-x](1)[y] }"),
    ("returns", "fn f(x: Eq(i64, 1, 1)) -> i64 { match x as y returns i64 { a => !b && c } }"),
    ("provide two", "proc f() -> i64 { provide S = m(1), T { op(x) => x, no() => 1 } { S.op(1) } }"),
    ("constructors where", "type T { a(x: i64) where 0 < x, b(y: i64, z: i64) where p: y < z }"),
    ("loop where", "proc f() -> i64 { loop (i: i64 = 0) -> i64 where 0 <= i, i < 9 { continue(i + 1) } }"),
    ("service where", "service S(T: Own) { op(x: i64) -> T where 0 < x, no() -> i64 } axiom a: (ghost n: i64) -> Eq(i64, n, n);"),
    ("empty", "fn f() -> Unit { } type T { }"),
];

const LONG: &str = "what is said here is longer than the whole width of a line: a layout that depended on it would be another one";

/// A comment on the rest of the line, on a line of its own, and with empty lines around it.
fn written(form: usize, words: &str) -> String {
    match form {
        0 => format!(" // {words}\n"),
        1 => format!("\n// {words}\n"),
        _ => format!("\n\n// {words}\n\n"),
    }
}

/// `tokens` with a comment, by its form, before each of the places.
fn commented(tokens: &[&str], comments: &[(usize, usize, &str)]) -> String {
    let mut out = String::new();
    for i in 0..=tokens.len() {
        for (_, form, words) in comments.iter().filter(|c| c.0 == i) {
            out.push_str(&written(*form, words));
        }
        if let Some(t) = tokens.get(i) {
            if i > 0 {
                out.push(' ');
            }
            out.push_str(t);
        }
    }
    out + "\n"
}

/// The tokens of `src`. One are a value and the `?` that passes its failure on, and a text with the values
/// in it: no comment stands inside of them.
fn tokens(src: &str) -> Vec<&str> {
    let all = vow_syntax::tokens(src);
    let mut places: Vec<std::ops::Range<usize>> = Vec::new();
    let mut texts = 0;
    for (i, t) in all.iter().enumerate() {
        match places.last_mut() {
            Some(before) if texts > 0 || vow_syntax::passes_on(&all, i) => before.end = t.span.end as usize,
            _ => places.push(t.span.start as usize..t.span.end as usize),
        }
        match t.tok {
            Tok::TextOpen(_) => texts += 1,
            Tok::TextClose(_) => texts -= 1,
            _ => {}
        }
    }
    places.into_iter().map(|p| &src[p]).filter(|t| !t.is_empty()).collect()
}

/// What is wrong with what `format` makes of `src`.
fn trouble(format: impl Fn(&str) -> Result<String, FormatError>, src: &str) -> Result<String, (&'static str, String)> {
    let once = match format(src) {
        Ok(o) => o,
        Err(FormatError::Syntax(_)) => return Err(("syntax", String::new())),
        Err(FormatError::Unfaithful(why)) => return Err(("refused", why)),
    };
    match format(&once) {
        Ok(twice) if twice == once => Ok(once),
        Ok(twice) => Err(("unstable", format!("{once}--- twice\n{twice}"))),
        Err(_) => Err(("refused the second time", once)),
    }
}

#[test]
fn a_comment_at_every_place() {
    let all = std::env::var_os("VOW_TEST_ALL_COMMENTS").is_some();
    let found = std::sync::Mutex::new((0, BTreeMap::<&str, Vec<(String, String)>>::new()));
    let parts: Vec<&[(&str, &str)]> = FORMS.chunks(FORMS.len().div_ceil(4)).collect();
    at_once(&parts, |_, forms| {
        for (_, program) in *forms {
            let src = *program;
            assert!(format(src).is_ok(), "{src}");
            let tokens = tokens(src);
            let n = tokens.len() + 1;
            let mut cases: Vec<Vec<(usize, usize, &str)>> = (0..n * 3).map(|k| vec![(k / 3, k % 3, "a")]).collect();
            let pairs = (0..n * 3).flat_map(|k| (k / 3..n).flat_map(move |j| (0..3).map(move |g| vec![(k / 3, k % 3, "a"), (j, g, "b")])));
            cases.extend(pairs.enumerate().filter(|(i, _)| all || i % 7 == 0).map(|p| p.1));
            for c in cases {
                let src = commented(&tokens, &c);
                // One that says more stands where the short one does.
                let longer = |short: &str| short.replace("// a\n", &format!("// {LONG}\n"));
                let longer = |once: &str| Some(format(&longer(&src)).ok()?).filter(|l| *l != longer(once));
                let result = trouble(format, &src).and_then(|once| match longer(&once) {
                    Some(other) => Err(("another layout with a longer comment", format!("{once}--- longer\n{other}"))),
                    None => Ok(()),
                });
                let mut found = match result {
                    Ok(()) => found.lock().expect("a count"),
                    Err((what, why)) => {
                        let mut f = found.lock().expect("a count");
                        f.1.entry(what).or_default().push((src, why));
                        f
                    }
                };
                found.0 += 1;
            }
        }
    });
    let (count, mut found) = found.into_inner().expect("a count");
    println!("{count} texts");
    for (what, cases) in &mut found {
        cases.sort_by_key(|c| c.0.matches("//").count() * 1000 + c.0.len());
        println!("== {what}: {}", cases.len());
        for (src, why) in cases.iter().take(5) {
            println!("--- in\n{src}--- {why}");
        }
    }
    assert!(found.is_empty());
}

/// Programs of the repository with comments of any length here and there.
#[test]
fn comments_here_and_there() {
    let of = |dir: &str| {
        let files = std::fs::read_dir(repository().join(dir)).expect("a directory").flatten().map(|e| e.path());
        files.filter(|p| p.extension().is_some_and(|e| e == "vow")).collect::<Vec<_>>()
    };
    let mut files: Vec<_> = ["std", "std/crypto", "examples"].into_iter().flat_map(of).collect();
    files.sort();
    let rounds = std::env::var("VOW_TEST_COMMENTS").ok().and_then(|n| n.parse().ok()).unwrap_or(1);
    let threads: Vec<usize> = (0..4).collect();
    at_once(&threads, |_, thread| {
        for (i, path) in files.iter().enumerate().filter(|(i, _)| i % threads.len() == *thread) {
            let src = std::fs::read_to_string(path).expect("a file");
            let tokens = tokens(&src);
            for round in 0..rounds {
                let r = &mut Random::new((round * files.len() + i) as u64 + 1);
                let every = *r.pick(&[3, 10, 40, 150]);
                let long = LONG.repeat(3);
                let places: Vec<usize> = (0..=tokens.len()).filter(|_| r.below(every) == 0).collect();
                let comments: Vec<(usize, usize, &str)> = places.into_iter().map(|at| (at, r.below(3), &long[..r.below(300)])).collect();
                if let Err((what, why)) = trouble(format, &commented(&tokens, &comments)) {
                    panic!("{}, round {round}: {what}\n{why}", path.display());
                }
            }
        }
    });
}

/// With the rule that drops what the text could leave out, which looks at the comments too.
#[test]
fn comments_at_what_is_left_out() {
    let forms = [
        "fn f(n: i64, ghost p: 0 <= 1) -> i64 { n } fn g() -> i64 { f(1, auto) }",
        "fn f(ghost p: 0 <= 1) -> i64 { 1 } fn g() -> i64 { f(auto) }",
        "fn f() -> Unit { { }; Unit.unit }",
        "proc f(x: Bool) -> Unit { if x { f(false); } else { }; }",
    ];
    at_once(&forms, |_, src| {
        let tokens = tokens(src);
        for k in 0..(tokens.len() + 1) * 3 {
            for next in [None, Some((k / 3 + 1, 0, "b")), Some((k / 3 + 1, 1, "b"))] {
                let comments: Vec<(usize, usize, &str)> = std::iter::once((k / 3, k % 3, "a")).chain(next).collect();
                let src = commented(&tokens, &comments);
                if let Err((what, why)) = trouble(|s| format_file("main.vow", s), &src) {
                    panic!("{what}\n{src}---\n{why}");
                }
            }
        }
    });
}
