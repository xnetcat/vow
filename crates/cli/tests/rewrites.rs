//! What rewrites a source file loses nothing: `vow fmt --light`, the fixes of `vow lint` and those that an editor gets, with comments at
//! every place of a program. Each comment has a number, and after a rewrite all of them are there, in their order.
//!
//! `VOW_TEST_REWRITES=n/m` takes the n-th of m shares of all programs of the repository, with
//! `cargo test -p vow-cli --test rewrites -- --ignored`. On a busy machine with eight processors all of them take nine minutes for
//! `vow fmt --light`, and a twelfth of them (`1/12`) nine minutes for the fixes.

#[path = "../../lsp/tests/support/mod.rs"]
mod support;

use std::collections::HashSet;
use std::ops::Range;
use std::path::{Path, PathBuf};

use support::{directory, repository};
use vow_cli::commands::lsp::Driver;
use vow_cli::fmt::light::{in_full, lighten_from, Before};
use vow_cli::fmt::{format, format_light};
use vow_lsp::engine::Engine;
use vow_lsp::lint::{self, apply, fix_all, Finding, Looked, Refused};
use vow_lsp::session::Session;
use vow_syntax::comments::{comments, keeps_comments};
use vow_syntax::Tok;

/// Calls `f` with each of `items` and its number, on a few threads.
fn each<T: Sync>(items: &[T], f: impl Fn(usize, &T) + Sync) {
    let next = std::sync::atomic::AtomicUsize::new(0);
    let work = || {
        vow_core::stack::with_big_stack(|| loop {
            let n = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            let Some(item) = items.get(n) else { break };
            f(n, item);
        });
    };
    std::thread::scope(|s| (0..4).for_each(|_| _ = s.spawn(work)));
}

/// Where a comment may stand: behind each token, but not before a `?` that passes a failure on, nor in a text with values.
fn places(src: &str) -> Vec<usize> {
    let mut out: Vec<Range<usize>> = Vec::new();
    let mut open = 0;
    let tokens = vow_syntax::tokens(src);
    for (i, t) in tokens.iter().enumerate().filter(|(_, t)| t.tok != Tok::Eof) {
        let (start, end) = (t.span.start as usize, t.span.end as usize);
        match out.last_mut() {
            Some(piece) if open > 0 || vow_syntax::passes_on(&tokens, i) => piece.end = end,
            _ => out.push(start..end),
        }
        match t.tok {
            Tok::TextOpen(_) => open += 1,
            Tok::TextClose(_) => open -= 1,
            _ => {}
        }
    }
    out.into_iter().map(|p| p.end).collect()
}

/// `src` with a comment that has a number behind each token of which `at` says so: on its line, or on one of its own.
fn commented(src: &str, at: impl Fn(usize) -> bool) -> String {
    let (mut out, mut done) = (String::new(), 0);
    for (n, end) in places(src).into_iter().enumerate().filter(|(n, _)| at(*n)) {
        out.push_str(&src[done..end]);
        out.push_str(&if n % 3 == 0 { format!("\n// c{n}\n") } else { format!(" // c{n}\n") });
        done = end;
    }
    out + &src[done..]
}

/// One comment in so many places, and which of these.
const SHARES: [(usize, usize); 6] = [(1, 0), (2, 0), (2, 1), (5, 1), (9, 4), (23, 11)];

/// What is wrong with `vow fmt --light` of `src`, whose imports `before` has.
fn light(what: &str, before: &Before, src: &str, shares: &[(usize, usize)]) -> Vec<String> {
    let mut wrong = Vec::new();
    // In full there is most to do.
    let mut long = src.to_string();
    for l in in_full(before.clone(), src).unwrap_or_default().into_iter().rev() {
        if let Some((text, true)) = l.text {
            long.replace_range(l.span.start as usize..l.span.end as usize, &text);
        }
    }
    let long = if before.meaning(&long).is_ok() { long } else { src.to_string() };
    for (every, first) in shares {
        let with = commented(&long, |n| n % every == *first);
        let once = match lighten_from(before.clone(), &with) {
            Ok(once) => once,
            // A type can say what its comments say.
            Err(e) if src.contains("derive") => {
                println!("{what}, {every}/{first}: {e:?}");
                continue;
            }
            Err(e) => {
                wrong.push(format!("{what}, {every}/{first}: {e:?}"));
                continue;
            }
        };
        if !keeps_comments(&with, &once, &[]) {
            wrong.push(format!("{what}, {every}/{first}: comments are gone\n{}", first_lost(&with, &once)));
        }
        if lighten_from(before.clone(), &once).ok().as_ref() != Some(&once) {
            wrong.push(format!("{what}, {every}/{first}: not done at once"));
        }
        if let Err(e) = format(&once) {
            wrong.push(format!("{what}, {every}/{first}: no layout: {e:?}"));
        }
    }
    wrong
}

/// The text around the first comment of `before` that `after` does not have in its place.
fn first_lost(before: &str, after: &str) -> String {
    let (a, b) = (comments(before), comments(after));
    let n = a
        .iter()
        .zip(b.iter().map(Some).chain(std::iter::repeat(None)))
        .position(|(x, y)| y.is_none_or(|y| before[x.clone()] != after[y.clone()]));
    let Some(at) = n.map(|n| a[n].start) else { return "there are more than before".into() };
    let from = before[..at].char_indices().rev().take(200).last().map_or(0, |c| c.0);
    before[from..].chars().take(400).collect()
}

/// The findings of all rules in `src`, or `None` when it does not check.
fn found(session: &mut Session, path: &Path, src: &str, rules: &HashSet<&'static str>) -> Option<Looked> {
    session.engine.set_text(path, &path.to_string_lossy(), src.into());
    match session.lint(&[path.to_path_buf()], rules, rules, &|| false, None) {
        Ok(found) => found.into_iter().next(),
        Err(Refused::Errors(_)) => None,
        Err(Refused::Stopped) => panic!("nobody stopped it"),
    }
}

/// All rules but those with a fix that removes something as a whole.
fn rules() -> HashSet<&'static str> {
    lint::RULES.iter().map(|r| r.name).filter(|r| !["unused-declaration", "unused-allow"].contains(r)).collect()
}

/// What is wrong with the fixes for `src`, all at once and each alone.
fn fixes(session: &mut Session, path: &Path, src: &str, shares: &[(usize, usize)]) -> Vec<String> {
    let (mut wrong, rules) = (Vec::new(), rules());
    let what = path.display();
    let Some(plain) = found(session, path, src, &rules) else { return Vec::new() };
    for (every, first) in shares {
        let with = commented(src, |n| n % every == *first);
        let Some(all) = found(session, path, &with, &rules) else {
            wrong.push(format!("{what}, {every}/{first}: does not check with comments"));
            continue;
        };
        // `vow lint` says so then. Fixes that are refused are work, too.
        if plain.too_much || all.too_much {
            println!("{what}, {every}/{first}: NOT RUN, too much work");
            continue;
        }
        let all = all.findings;
        // A comment hides nothing of what is found, and only takes the fix. There can be more: what the fix of another one would have removed.
        let names = |f: &[Finding]| f.iter().map(|f| format!("{} {}", f.rule, f.message)).collect::<Vec<_>>();
        let (there, mut lost) = (names(&all), names(&plain.findings));
        lost.retain(|f| !there.contains(f));
        if !lost.is_empty() {
            wrong.push(format!("{what}, {every}/{first}: not found any more:\n  {}", lost.join("\n  ")));
        }
        let each = all.iter().filter_map(|f| Some((f.rule, f.fix.as_ref()?.edits.clone())));
        for (rule, edits) in each.chain([("all", fix_all(&all))]) {
            let now = apply(&with, &edits);
            if !keeps_comments(&with, &now, &[]) {
                wrong.push(format!("{what}, {every}/{first}, {rule}: comments are gone\n{}", first_lost(&with, &now)));
            }
        }
        let now = apply(&with, &fix_all(&all));
        if now != with && found(session, path, &now, &HashSet::new()).is_none() {
            wrong.push(format!("{what}, {every}/{first}: does not check after the fixes\n{now}"));
        }
    }
    wrong
}

fn session() -> Session {
    Session::new(Engine::new(Box::new(Driver), None, true))
}

fn none(wrong: Vec<String>) {
    assert!(wrong.is_empty(), "{} are wrong\n{}", wrong.len(), wrong.iter().take(8).cloned().collect::<Vec<_>>().join("\n----\n"));
}

/// A program for each rule with a fix, and for several at one place.
const WITH_FIXES: &[&str] = &[
    "import \"std/vec.vow\"; import \"std/text.vow\";\n\nproc main() { print(text.lower_byte('A')); }\n",
    "import \"std/vec.vow\";\n\nproc main() { print(1); }\n",
    "fn f(a: i64, b: i64) -> i64 { a }\n\nproc tick() -> i64 { print(1); 2 }\n\nproc main() { let x = 3; let y = tick(); print(f(1, b = 2)); }\n",
    "type P { mk(a: i64, b: i64) }\n\nproc main() { match P.mk(1, 2) { mk(a, b) => print(a) }; for i in 0..2 { print(1); } }\n",
    "fn f(n: i64) -> i64 { n }\n\nproc g(n: i64) -> i64 { print(n); n }\n\nproc main() { f(1); g(2); { f(3); f(4) }; print(4); }\n",
    "fn f(n: i64) -> i64 { if 5 < n { if 3 < n { 1 } else { 2 } } else { if 7 < n { 3 } else { 4 } } }\n\nproc main() { if 1 == 1 { print(f(1)); } if 1 == 2 { print(2) } else if 2 == 2 { print(3) } else { print(4) }; }\n",
    "fn at(n: i64, ghost low: 0 <= n) -> i64 { n }\n\nproc main() { ghost let a: 1 <= 2 = auto; ghost let b: 0 <= 5 = auto; print(at(5, b)); }\n",
    "proc size(ref s: Str) -> i64 { let copy = Str.clone(s); let n = Str.len(copy) + Str.len(s); Str.drop(copy); n }\n\nproc main() { print(size(\"abc\")); }\n",
    "proc main() { loop (i: i64 = 0) -> Unit { if i < 3 { let s = Str.clone(\"abc\"); print(s); Str.drop(s); continue(i + 1) } else { break(Unit.unit) } } }\n",
    "fn f(n: i64) -> i64 { match n < 3 with at { true => 1, false => 2 } }\n\nproc main() { print(f(1)); }\n",
    "proc main() { for i in 0..3 { let s = Str.clone(\"abc\"); print(s); Str.drop(s); } print(1); }\n",
    "proc twice(n: i64) -> i64 { n + n }\n\nproc main() { print(twice(2)); }\n",
    "proc f(x: i64) -> i64 { match x { 0 => { let y = 2; 1 }, n => { if true { n } else { 3 } } } }\n\nproc main() { let a = 1; let b = a; let c = f(x = 3); f(1); 1; }\n",
];

#[test]
fn fixes_keep_comments() {
    let dir = directory("rewrites-fixes");
    each(WITH_FIXES, |n, src| {
        let path = dir.join(format!("a{n}.vow"));
        std::fs::write(&path, src).expect("a file");
        let mut session = session();
        let findings = found(&mut session, &path, src, &rules()).expect("it checks");
        assert!(!findings.too_much && findings.findings.iter().any(|f| f.fix.is_some()), "{src}");
        // Each place alone, and all together.
        let alone = places(src).len();
        let shares: Vec<(usize, usize)> = (0..alone).map(|n| (alone, n)).chain(SHARES).collect();
        none(fixes(&mut session, &path, src, &shares));
    });
}

/// Every `.vow` file of `dirs`, in directories in them, too.
fn files(dirs: &[&str]) -> Vec<PathBuf> {
    let mut todo: Vec<PathBuf> = dirs.iter().map(|d| repository().join(d)).collect();
    let mut out = Vec::new();
    while let Some(p) = todo.pop() {
        if p.is_dir() {
            todo.extend(std::fs::read_dir(&p).expect("a directory").flatten().map(|e| e.path()));
        } else if p.extension().is_some_and(|e| e == "vow") {
            out.push(p);
        }
    }
    out.sort();
    out
}

/// What the file `path` sees, when it is one that checks.
fn before(path: &Path, src: &str) -> Option<Before> {
    let before = match path.strip_prefix(repository().join("std")) {
        Ok(module) => Before::library(&module.to_string_lossy().replace('\\', "/"), src),
        Err(_) => Before::new(&path.to_string_lossy(), src, &|_| None),
    };
    before.ok().filter(|b| b.meaning(src).is_ok())
}

fn light_of(paths: &[PathBuf], shares: &[(usize, usize)]) {
    let wrong = std::sync::Mutex::new(Vec::new());
    each(paths, |_, p| {
        let src = std::fs::read_to_string(p).expect("a text");
        let Some(before) = before(p, &src) else { return };
        let found = light(&p.display().to_string(), &before, &src, shares);
        found.iter().for_each(|f| println!("{f}"));
        wrong.lock().expect("no panic").extend(found);
    });
    none(wrong.into_inner().expect("no panic"));
}

/// Files with groups, interfaces, instances, services and most short forms.
#[test]
fn light_keeps_comments() {
    let some = ["std/deque.vow", "std/option.vow", "apps/vawk/syntax.vow", "examples/csv.vow", "crates/cli/tests/programs/interfaces.vow"];
    light_of(&some.map(|p| repository().join(p)), &SHARES);
}

/// The share of `all` that the environment asks for.
fn share(all: Vec<PathBuf>) -> Vec<PathBuf> {
    let asked = std::env::var("VOW_TEST_REWRITES").unwrap_or("1/1".into());
    let (n, m) = asked.split_once('/').expect("n/m");
    let (n, m): (usize, usize) = (n.parse().expect("a number"), m.parse().expect("a number"));
    all.into_iter().skip(n - 1).step_by(m).collect()
}

#[test]
#[ignore = "takes very long"]
fn light_keeps_comments_everywhere() {
    light_of(&share(files(&["std", "apps", "examples", "crates/cli/tests"])), &[(1, 0), (4, 1)]);
}

#[test]
#[ignore = "takes very long"]
fn fixes_keep_comments_everywhere() {
    let wrong = std::sync::Mutex::new(Vec::new());
    each(&share(files(&["apps", "examples", "crates/cli/tests"])), |_, p| {
        let src = std::fs::read_to_string(p).unwrap_or_default();
        let found = fixes(&mut session(), p, &src, &[(1, 0), (4, 1), (9, 4)]);
        found.iter().for_each(|f| println!("{f}"));
        wrong.lock().expect("no panic").extend(found);
    });
    none(wrong.into_inner().expect("no panic"));
}

/// The example that showed it: a second member of a group, and those of interfaces and instances.
#[test]
fn light_keeps_comments_in_every_member() {
    let group = "rec {\n  proc a(c: i64) -> i64 { if c == 0 { 0 } else { b(c - 1) } }\n\n  proc b(c: i64) -> i64 {\n    if c == '+'\n    // K1\n    || c == '-' {\n      1\n    } else {\n      a(c - 1)\n    }\n  }\n}\n\nproc main() { print(a(3)); }\n";
    let instance = "interface Sign(T: Type) {\n  fn first(x: T) -> Bool;\n  fn second(x: T) -> Bool;\n}\n\ninstance Sign(i64) {\n  fn first(x) { x == '+' // K1\n    || x == '-' }\n  fn second(x) { 1 <= x // K2\n    && x <= 3 }\n}\n\nproc main() { print(1); }\n";
    for src in [group, instance] {
        let new = format_light("a.vow", src).unwrap_or_else(|e| panic!("{e:?}\n{src}"));
        assert!(keeps_comments(src, &new, &[]), "{new}");
    }
    // Without its comment the member of the group has a short form.
    let bare = group.replace("    // K1\n", "");
    assert!(format_light("a.vow", &bare).expect("it checks").contains("c in \"+-\""), "{bare}");
}
