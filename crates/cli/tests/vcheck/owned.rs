//! Linear values and `ref` in the third checker, beside the second.

use super::*;
use real::damage::decl_group;
use real::string_literals;
use vow_kernel::Env;
use vow_syntax::{parse_file, Globals, ParseOptions};

/// A part of the library, and the kernel after it, where a broken rule of ownership stops nothing.
#[derive(Clone)]
pub(super) struct Base {
    pub(super) globals: Globals,
    pub(super) env: Env,
    pub(super) decls: Vec<Decl>,
}

pub(super) fn base(parts: &[&str]) -> Base {
    let mut b = Base { globals: Globals::with_builtins(), env: Env::new().with_ownership_aside(), decls: Vec::new() };
    for (i, name) in ["builtins", "std"].iter().chain(parts).enumerate() {
        let text = real::read(&repo(&format!("std/{name}.vow")));
        let opts = ParseOptions { allow_builtin: true, visible: None };
        for d in parse_file(&mut b.globals, u32::try_from(i).expect("few"), &text, &opts).expect("parses") {
            b.decls.push(b.env.check_decl(&d).unwrap_or_else(|e| panic!("{name}: {e:?}")));
            assert_eq!(b.env.take_ownership(), [], "{name}");
        }
    }
    b
}

/// The declarations of `text` after `b`, right or wrong in how they use what they own. `None` if anything else is wrong with it.
fn after(b: &Base, text: &str) -> Option<Vec<Decl>> {
    let mut b = b.clone();
    let parsed = parse_file(&mut b.globals, 99, text, &ParseOptions { allow_builtin: false, visible: None }).ok()?;
    parsed.iter().map(|d| b.env.check_decl(d).ok()).collect()
}

/// `decls` with `tag` before each of their names, so that many programs fit into one file.
pub(super) fn tagged(decls: &[Decl], tag: &str) -> Vec<Decl> {
    let new = |n: &str| -> vow_core::Name { format!("{tag}{n}").into() };
    let mine: HashSet<_> = decls.iter().flat_map(decl_group).map(|(n, _)| n).collect();
    let one = |d: &Decl| {
        let d = map_terms(d, &mut |t| {
            rewrite(t, &mut |t| match &**t {
                Term::Global { name, span } if mine.contains(name) => Some(Rc::new(Term::Global { name: new(name), span: *span })),
                _ => None,
            })
        });
        // The calls of a declaration to itself have the new name already.
        match rename(&d, &new(d.name())) {
            Decl::Rec(mut group) => {
                group.rest.iter_mut().zip(d.names().skip(1)).for_each(|(f, n)| f.name = new(n));
                Decl::Rec(group)
            }
            one => one,
        }
    };
    decls.iter().map(one).collect()
}

/// What both checkers say of `decls`, that come after `base`: each name, whether the second takes it, and the words of the third.
fn both(tag: &str, base: &Base, decls: Vec<Decl>) -> Vec<(String, bool, String, String)> {
    let mut second = Rechecker::new();
    base.decls.iter().for_each(|d| second.add(d).expect("the library"));
    let mut takes = Vec::new();
    for d in &decls {
        let ok = second.add(d).is_ok();
        if !ok {
            // What follows may use it.
            let _ = second.assume(d);
        }
        takes.push((d.name().to_string(), ok));
    }
    let mut all = base.decls.clone();
    all.extend(decls);
    let mut said: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new();
    for (kind, name, why) in judge(tag, &all) {
        said.entry(name).or_default().push((kind, why));
    }
    let mut out = Vec::new();
    for (name, ok) in takes {
        let begins = format!("{name}.");
        // Of a data type its constructors, too: it is as good as the worst of them.
        let of = |k: &str| {
            said.get(&name)
                .into_iter()
                .flatten()
                .chain(said.range(begins.clone()..).take_while(|(n, _)| n.starts_with(&begins)).flat_map(|(_, v)| v))
                .find(|v| v.0 == k)
                .cloned()
        };
        let (kind, why) = ["refused", "not judged", "out", "believed", "proved"]
            .into_iter()
            .find_map(of)
            .unwrap_or_else(|| panic!("nothing is said of {name}"));
        out.push((name, ok, kind, why));
    }
    out
}

/// The programs in the tests of the second checker, `crates/recheck/tests/own.rs`: each rule of LANGUAGE.md 7.2 to 7.5 kept and broken. The third
/// checker proves none that the second refuses, and refuses none that the second takes.
#[test]
fn programs_about_ownership_are_judged_alike() {
    let run = || {
        let b = base(&["eq", "vec", "fun", "chan"]);
        let texts = string_literals(&real::read(&repo("crates/recheck/tests/own.rs")));
        let texts: Vec<&String> = texts.iter().filter(|t| ["fn ", "proc ", "type "].iter().any(|k| t.contains(k))).collect();
        let (mut all, mut from, mut n) = (Vec::new(), BTreeMap::new(), 0);
        for (i, t) in texts.iter().enumerate() {
            // Many stand behind declarations that the test puts before all of its programs.
            let before = texts[i.saturating_sub(90)..i].iter().rev().map(|p| format!("{p} {t}"));
            let Some(decls) = std::iter::once((*t).clone()).chain(before).find_map(|t| after(&b, &t)) else { continue };
            n += 1;
            for d in tagged(&decls, &format!("t{i}.")) {
                from.insert(d.name().to_string(), (*t).clone());
                all.push(d);
            }
        }
        let mut counts: BTreeMap<(bool, String), usize> = BTreeMap::new();
        let mut wrong = Vec::new();
        for (name, ok, kind, why) in both("ownership", &b, all) {
            if ok && kind == "refused" || !ok && kind == "proved" {
                wrong.push(format!("{name}: {kind} ({why}), the second: {ok}\n    {}", from[&name]));
            }
            *counts.entry((ok, kind)).or_default() += 1;
        }
        println!("{n} of {} programs: {counts:?}", texts.len());
        assert!(wrong.is_empty(), "{}", wrong.join("\n"));
        assert!(n > 300 && counts[&(false, "refused".into())] > 100, "{n} {counts:?}");
    };
    std::thread::Builder::new().stack_size(1 << 30).spawn(run).expect("thread").join().expect("no panic");
}

/// What the attacks are about.
const THINGS: &str =
    "type Box(T: Own) : Own { box(x: T) } type Pair : Own { pair(a: Str, n: i64, b: Str) } type Know(s: Str) { know(n: i64) } \
     fn Id(T: Own) -> Own { T } fn Pick(b: Bool, T: Own) -> Own { if b { T } else { Str } } \
     fn len(ref s: Str) -> i64 { Str.len(s) } fn first(ref p: Pair) -> ref Str { match p { pair(a, _, _) => a } } \
     fn one(ref a: Str, ref b: Str) -> ref(a) Str { a } fn told(ghost s: Str, n: i64) -> i64 { n } \
     fn on(ghost A: Type, x: A, f: (x: A) -> A) -> A { f(f(x)) } fn off(ghost A: Type, x: A, f: (x: A) -> A) -> A { x } \
     fn took(s: Str, n: i64) -> i64 { Str.drop(s); n } fn calls(f: (n: i64) -> i64, k: i64) -> i64 { f(k) }";

/// Programs that break one rule each, and next to it one that keeps it. The second checker refuses the first and takes the second, and so does the
/// third.
#[test]
fn attacks_on_ownership_fail() {
    let cases: &[(&str, &str, &str)] = &[
        ("used twice", "fn f(s: Str) -> Str { Str.concat(s, s) }", "fn f(s: Str, ref t: Str) -> Str { Str.concat(s, t) }"),
        ("used twice in a field", "fn f(s: Str) -> Pair { Pair.pair(s, 1, s) }", "fn f(s: Str) -> Pair { Pair.pair(Str.clone(s), 1, s) }"),
        ("never used", "fn f(s: Str) -> i64 { 0 }", "fn f(ref s: Str) -> i64 { 0 }"),
        ("a `let` never used", "fn f(n: i64) -> i64 { let s = Str.from_i64(n); n }", "fn f(n: i64) -> i64 { ghost let s = Str.from_i64(n); n }"),
        (
            "used in one branch",
            "fn f(b: Bool, s: Str) -> Unit { if b { Str.drop(s) } else { Unit.unit } }",
            "fn f(b: Bool, s: Str) -> Unit { if b { Str.drop(s) } else { Str.drop(s) } }",
        ),
        ("used after it moved", "fn f(s: Str) -> Str { let t = s; Str.drop(s); t }", "fn f(s: Str) -> Str { let t = s; let n = Str.len(t); t }"),
        (
            "looked at after it moved",
            "fn f(s: Str) -> i64 { Str.drop(s); Str.len(s) }",
            "fn f(s: Str) -> i64 { let n = Str.len(s); Str.drop(s); n }",
        ),
        (
            "given away while it is lent",
            "fn g(ref a: Str, b: Str) -> i64 { let n = Str.len(a); Str.drop(b); n } fn f(s: Str) -> i64 { g(s, s) }",
            "fn g(ref a: Str, b: Str) -> i64 { let n = Str.len(a); Str.drop(b); n } fn f(ref r: Str, s: Str) -> i64 { g(r, s) }",
        ),
        ("a `ref` given away", "fn f(ref s: Str) -> Unit { Str.drop(s) }", "fn f(ref s: Str) -> Unit { Str.drop(Str.clone(s)) }"),
        ("a `ref` returned", "fn f(ref s: Str) -> Str { s }", "fn f(ref s: Str) -> ref Str { s }"),
        ("a `ref` in a value", "fn f(ref s: Str) -> Box(Str) { Box.box(s) }", "fn f(ref s: Str) -> Box(Str) { Box.box(Str.clone(s)) }"),
        (
            "a part outlives the whole",
            "fn f(p: Pair) -> i64 { let a = first(p); let pair(x, n, y) = p; Str.drop(x); Str.drop(y); Str.len(a) }",
            "fn f(p: Pair) -> i64 { let a = first(p); let k = Str.len(a); let pair(x, n, y) = p; Str.drop(x); Str.drop(y); k }",
        ),
        (
            "a part of a value that is gone",
            "fn f(n: i64) -> i64 { Str.len(first(Pair.pair(Str.from_i64(n), n, Str.from_i64(n)))) }",
            "fn f(ref p: Pair) -> i64 { Str.len(first(p)) }",
        ),
        ("a part of the other one", "fn f(ref a: Str, ref b: Str) -> ref(a) Str { b }", "fn f(ref a: Str, ref b: Str) -> ref(b) Str { b }"),
        ("a part of the wrong one", "fn f(ref a: Str, ref b: Str) -> ref(b) Str { one(a, b) }", "fn f(ref a: Str, ref b: Str) -> ref(b) Str { one(b, a) }"),
        (
            "in a function that is called twice",
            "fn f(s: Str) -> i64 { on(i64, 1, fn(n: i64) => took(s, n)) }",
            "fn f(s: Str) -> i64 { let r = on(i64, 1, fn(n: i64) => n + 1); took(s, r) }",
        ),
        (
            "in a function that is never called",
            "fn f(s: Str) -> i64 { off(i64, 1, fn(n: i64) => took(s, n)) }",
            "fn f(s: Str) -> i64 { let r = off(i64, 1, fn(n: i64) => n + Str.len(s)); took(s, r) }",
        ),
        (
            "in a function with a name",
            "fn f(s: Str) -> i64 { let g = fn(n: i64) => took(s, n); g(1) }",
            "fn f(s: Str) -> i64 { let g = fn(n: i64) => n + Str.len(s); let r = g(1) + g(2); took(s, r) }",
        ),
        (
            "in a function that is returned",
            "fn f(ref s: Str) -> (n: i64) -> i64 { fn(n: i64) => n + Str.len(s) }",
            "fn f(ref s: Str) -> (n: i64) -> i64 { let k = Str.len(s); fn(n: i64) => n + k }",
        ),
        // The rules took these two at first: a function that is returned for one more parameter, and a call that still waits for an argument.
        (
            "in a function that a block returns",
            "fn f(s: Str) -> (n: i64) -> i64 { fn(n: i64) => took(s, n) }",
            "fn f(s: Str) -> (n: i64) -> i64 { let k = took(s, 1); fn(n: i64) => n + k }",
        ),
        (
            "in a call that is not complete",
            "fn f(ref s: Str) -> i64 { let h = calls(fn(n: i64) => n + Str.len(s)); h(1) }",
            "fn f(ref s: Str) -> i64 { calls(fn(n: i64) => n + Str.len(s), 1) }",
        ),
        (
            "in a named function that is not called to its end",
            "fn f(ref s: Str) -> i64 { let g = fn(n: i64, m: i64) => n + m + Str.len(s); let h = g(1); h(2) }",
            "fn f(ref s: Str) -> i64 { let g = fn(n: i64, m: i64) => n + m + Str.len(s); g(1, 2) }",
        ),
        ("only told to the checker", "fn f(s: Str) -> i64 { told(s, 1) }", "fn f(s: Str) -> i64 { let n = told(s, 1); took(s, n) }"),
        (
            "only in a proof",
            "fn f(s: Str) -> i64 { ghost let h = refl(Str, s); 1 }",
            "fn f(s: Str) -> i64 { ghost let h = refl(Str, s); took(s, 1) }",
        ),
        ("only in a type", "fn f(s: Str) -> Know(s) { Know.know(s, 1) }", "fn f(ref s: Str) -> Know(s) { Know.know(s, 1) }"),
        (
            "a field that nobody takes",
            "fn f(p: Pair) -> Str { match p { pair(a, _, _) => a } }",
            "fn f(p: Pair) -> Str { match p { pair(a, _, b) => took_and(b, a) } }",
        ),
        ("a value that is nothing's", "fn f(s: Str, t: Str) -> Str { let _ = t; s }", "fn f(s: Str, t: Str) -> Str { let _ = Str.drop(t); s }"),
        (
            "copied at a type that is computed",
            "fn f(x: Id(Str)) -> Box(Str) { let y: Str = x; Str.drop(y); Box.box(x) }",
            "fn f(x: Id(Str)) -> Box(Str) { let y: Str = x; Box.box(y) }",
        ),
        ("dropped at a type that depends", "fn f(b: Bool, x: Pick(b, i64)) -> i64 { 1 }", "fn f(b: Bool, x: Pick(b, i64)) -> Pick(b, i64) { x }"),
        ("copied at a parameter", "fn f(ghost T: Own, x: T) -> i64 { 1 }", "fn f(ghost T: Type, x: T) -> i64 { 1 }"),
        (
            "taken out of what is lent",
            "fn f(ghost T: Own, ref b: Box(T)) -> T { match b { box(x) => x } }",
            "fn f(ghost T: Type, ref b: Box(T)) -> T { match b { box(x) => x } }",
        ),
        (
            "at another type by a proof",
            "fn f(ghost T: Own, ghost h: Eq(Own, Str, T), s: Str) -> i64 { let t = Eq.elim(Own, Str, T, fn(X: Own, e: Eq(Own, Str, X)) => X, h, s); 1 }",
            "fn f(ghost T: Own, ghost h: Eq(Own, Str, T), s: Str) -> T { let t = Eq.elim(Own, Str, T, fn(X: Own, e: Eq(Own, Str, X)) => X, h, s); t }",
        ),
        (
            "used twice on the way down",
            "fn f(n: i64, s: Str) -> Str decreases n { if n <= 0 { s } else { f(n -% 1, Str.concat(s, s)) } }",
            "fn f(n: i64, s: Str) -> Str decreases n { if n <= 0 { s } else { f(n -% 1, Str.push(s, 48)) } }",
        ),
        (
            "lost on the way down",
            "fn f(n: i64, s: Str) -> Str decreases n { if n <= 0 { s } else { f(n -% 1, Str.from_i64(n)) } }",
            "fn f(n: i64, s: Str) -> Str decreases n { if n <= 0 { s } else { f(n -% 1, s) } }",
        ),
        // A text in the program is a new value where something owned is asked for. Where something lent is, nobody has to own it.
        ("a text that nobody takes", "fn f() -> i64 { let s = \"ab\"; 1 }", "fn f() -> i64 { let s = \"ab\"; took(s, 1) }"),
        ("a text that two take", "fn f() -> Str { let s = \"ab\"; took_and(s, s) }", "fn f() -> Str { took_and(\"ab\", \"ab\") }"),
        ("a part of a text, given away", "fn f() -> Unit { let s = one(\"ab\", \"c\"); Str.drop(s) }", "fn f() -> i64 { let s = one(\"ab\", \"c\"); Str.len(s) }"),
        (
            "a part of a new value with a text in it",
            "fn f(n: i64) -> i64 { Str.len(one(Str.from_i64(n), \"c\")) }",
            "fn f(n: i64) -> i64 { Str.len(one(\"c\", \"d\")) + n }",
        ),
        (
            "a text as the part of something",
            "fn f(b: Bool, ref s: Str, ref t: Str) -> ref(s) Str { if b { \"a\" } else { t } }",
            "fn f(b: Bool, ref s: Str, ref t: Str) -> ref(s) Str { if b { \"a\" } else { s } }",
        ),
        ("a text in a value", "fn f() -> i64 { let b = Box.box(\"ab\"); 1 }", "fn f() -> Box(Str) { Box.box(\"ab\") }"),
        ("a text for a field that is looked at", "fn f(ref p: Pair) -> Str { match p { pair(a, _, _) => a } }", "fn f(ref p: Pair) -> Str { match p { pair(a, _, _) => \"a\" } }"),
    ];
    let run = move || {
        let b = base(&[]);
        let things = format!("{THINGS} fn took_and(s: Str, t: Str) -> Str {{ Str.drop(s); t }} ");
        let mut all = after(&b, &things).expect("the types");
        let n = all.len();
        let (mut want, mut odd) = (BTreeMap::new(), Vec::new());
        for (i, (what, bad, good)) in cases.iter().enumerate() {
            for (kind, text) in [("bad", bad), ("good", good)] {
                let Some(decls) = after(&b, &format!("{things}{text}")) else {
                    odd.push(*what);
                    continue;
                };
                for d in tagged(&decls[n..], &format!("{kind}{i}.")) {
                    if d.name().ends_with(".f") {
                        want.insert(d.name().to_string(), (kind == "good", format!("{what}: {text}")));
                    }
                    all.push(d);
                }
            }
        }
        assert!(odd.is_empty(), "these are wrong in another way: {odd:?}");
        let mut wrong = Vec::new();
        for (name, ok, kind, why) in both("attacks", &b, all) {
            let (good, what) = want.get(&name).cloned().unwrap_or((true, name.clone()));
            if ok != good || kind != if good { "proved" } else { "refused" } {
                wrong.push(format!("{what}\n    second: {ok}, third: {kind} {why}"));
            }
        }
        assert!(wrong.is_empty() && want.len() == 2 * cases.len(), "{}", wrong.join("\n"));
    };
    std::thread::Builder::new().stack_size(1 << 30).spawn(run).expect("thread").join().expect("no panic");
}

/// `m` for the mark of the first variable in the first arm of `d`.
fn arm_marked(d: &Decl, m: Mult) -> Decl {
    let mut done = false;
    map_terms(d, &mut |t| {
        rewrite(t, &mut |t| {
            let Term::Match { arms, .. } = &**t else { return None };
            if done || arms[0].mults.is_empty() {
                return None;
            }
            done = true;
            let mut t = (**t).clone();
            if let Term::Match { arms, .. } = &mut t {
                arms[0].mults[0] = m;
            }
            Some(Rc::new(t))
        })
    })
}

/// The marks that a file says for the variables of an arm are the right ones, or neither checker takes it: a copied mark at a linear type, also behind a
/// computed type and a type parameter, a linear one at a type that is copied, a `ref` where nothing is lent, and a `ghost` that is none.
#[test]
fn the_marks_of_arms_are_compared() {
    let box_ = "type Box(T: Own) : Own { box(x: T) } type G(T: Own) { g(ghost x: T) } fn Id(T: Own) -> Own { T } ";
    let programs = [
        ("fn owned(b: Box(Str)) -> Str { match b { box(x) => x } }", Mult::Linear),
        ("fn lent(ref b: Box(Str)) -> i64 { match b { box(x) => Str.len(x) } }", Mult::Ref),
        ("fn copied(b: Box(i64)) -> i64 { match b { box(x) => x } }", Mult::Many),
        ("fn seen(ref b: Box(i64)) -> i64 { match b { box(x) => x } }", Mult::Many),
        ("fn unknown(ghost T: Own, b: Box(T)) -> T { match b { box(x) => x } }", Mult::Linear),
        ("fn known(ghost T: Type, b: Box(T)) -> T { match b { box(x) => x } }", Mult::Many),
        ("fn computed(b: Box(Id(Str))) -> Str { match b { box(x) => x } }", Mult::Linear),
        ("fn number(b: Box(Id(i64))) -> i64 { match b { box(x) => x } }", Mult::Many),
        ("fn inner(b: Box(Box(i64))) -> Box(i64) { match b { box(x) => x } }", Mult::Linear),
        ("fn erased(ghost T: Own, b: G(T)) -> i64 { match b { g(x) => 1 } }", Mult::Ghost),
    ];
    let run = move || {
        let b = base(&[]);
        let mut all = after(&b, box_).expect("parses");
        let (n, mut want) = (all.len(), BTreeMap::new());
        for (text, right) in programs {
            let d = after(&b, &format!("{box_}{text}")).unwrap_or_else(|| panic!("{text}")).remove(n);
            for m in [Mult::Ghost, Mult::Many, Mult::Linear, Mult::Ref] {
                let name = format!("{}~{m:?}", d.name());
                want.insert(name.clone(), m == right);
                all.push(rename(&arm_marked(&d, m), &name));
            }
        }
        for (name, ok, kind, why) in both("marks", &b, all) {
            let good = want.get(&name).copied().unwrap_or(true);
            assert_eq!((ok, &*kind), (good, if good { "proved" } else { "refused" }), "{name}: {why}");
        }
    };
    std::thread::Builder::new().stack_size(1 << 30).spawn(run).expect("thread").join().expect("no panic");
}

/// `-> ref` names parameters with the mark `ref`, and nothing else. The parser sees to that in a text. A declaration that names another one is not taken
/// for the one without it, which stands: `ref(b)` for `b: Str` is no function that gives `b` away.
#[test]
fn a_result_is_lent_by_a_ref_only() {
    let run = || {
        let b = base(&[]);
        let texts = [("fn given(ref a: Str, b: Str) -> Str { b }", 1), ("fn lent(ref a: Str, b: i64) -> ref(a) Str { a }", 0)];
        let (mut all, mut want) = (Vec::new(), BTreeMap::new());
        for (text, own) in texts {
            let d = after(&b, text).unwrap_or_else(|| panic!("{text}")).remove(0);
            for (i, lends) in [vec![], vec![0], vec![1], vec![0, 1], vec![0, 7], vec![7]].into_iter().enumerate() {
                for export in [false, true] {
                    let Decl::Fn(mut f) = rename(&d, &format!("{}~{i}{export}", d.name())) else { panic!("{text}") };
                    want.insert(f.name.to_string(), own == 0 && lends == [0] && !export);
                    f.lends = Some(lends.clone());
                    f.export = export;
                    all.push(Decl::Fn(f));
                }
            }
            want.insert(d.name().to_string(), true);
            all.push(d);
        }
        for (name, ok, kind, why) in both("lent", &b, all) {
            assert_eq!((ok, kind == "proved"), (want[&name], want[&name]), "{name}: {kind} {why}");
        }
    };
    std::thread::Builder::new().stack_size(1 << 30).spawn(run).expect("thread").join().expect("no panic");
}

/// A function may be `ref` at a number in its own type and not in the one that is asked for. A `match` has the type that is written at it, so there the
/// two are the same, when it runs and in a proof.
#[test]
fn the_type_at_a_match_says_its_marks() {
    let run = || {
        let b = base(&[]);
        let texts = [
            "fn whole(b: Bool) -> (x: i64) -> i64 { match b { true => fn(x: i64) => x, false => fn(x: i64) => 3 } }",
            "fn under(b: Bool) -> (n: i64) -> (x: i64) -> i64 { fn(n: i64) => match b { true => fn(x: i64) => x, false => fn(x: i64) => n } }",
            "fn told(b: Bool) -> i64 { ghost let f: (x: i64) -> i64 = match b { true => fn(x: i64) => x, false => fn(x: i64) => 3 }; 1 }",
            "fn plain(f: (x: i64) -> i64) -> (x: i64) -> i64 { f }",
        ];
        let (mut all, mut want) = (Vec::new(), BTreeMap::new());
        for text in texts {
            let d = after(&b, text).unwrap_or_else(|| panic!("{text}")).remove(0);
            let mut n = 0;
            let changed = map_terms(&d, &mut |t| {
                rewrite(t, &mut |t| {
                    let Term::Match { motive: Some(m), .. } = &**t else { return None };
                    let Term::Pi { name, dom, cod, .. } = &*m.body else { return None };
                    n += 1;
                    let body = mk(Term::Pi { mult: Mult::Ref, name: name.clone(), dom: dom.clone(), cod: cod.clone(), span: Span::NONE });
                    let mut t = (**t).clone();
                    if let Term::Match { motive: Some(m), .. } = &mut t {
                        m.body = body;
                    }
                    Some(Rc::new(t))
                })
            });
            want.insert(d.name().to_string(), true);
            if n == 0 {
                // The same at a function with a name, which both take.
                let Decl::Fn(mut f) = rename(&d, "plain~") else { panic!("{text}") };
                let Term::Pi { name, dom, cod, .. } = &*f.params[0].ty else { panic!("{text}") };
                f.params[0].ty = mk(Term::Pi { mult: Mult::Ref, name: name.clone(), dom: dom.clone(), cod: cod.clone(), span: Span::NONE });
                want.insert("plain~".into(), true);
                all.push(Decl::Fn(f));
            } else {
                let name = format!("{}~", d.name());
                want.insert(name.clone(), false);
                all.push(rename(&changed, &name));
            }
            all.push(d);
        }
        for (name, ok, kind, why) in both("at a match", &b, all) {
            assert_eq!((ok, kind == "proved"), (want[&name], want[&name]), "{name}: {kind} {why}");
        }
    };
    std::thread::Builder::new().stack_size(1 << 30).spawn(run).expect("thread").join().expect("no panic");
}

/// A `ref` at a type of which it is not seen that it is copied, a field of the arm: the second checker takes it, so the third may not say that it breaks a
/// rule.
#[test]
fn a_type_that_is_not_seen_through_refuses_nothing() {
    let run = || {
        let b = base(&[]);
        let d = b.decls.iter().find(|d| &**d.name() == "std.mem.kept").expect("it is there");
        let mut n = 0;
        let changed = map_terms(d, &mut |t| {
            rewrite(t, &mut |t| {
                let Term::Lam { name, dom, body, .. } = &**t else { return None };
                if !matches!(&**dom, Term::Var { .. }) {
                    return None;
                }
                n += 1;
                Some(mk(Term::Lam { mult: Mult::Ref, name: name.clone(), dom: dom.clone(), body: body.clone(), span: Span::NONE }))
            })
        });
        assert_eq!(n, 1);
        let said = both("unseen", &b, vec![rename(&changed, "kept")]);
        assert!(said[0].1 && said[0].2 == "not judged", "{said:?}");
    };
    std::thread::Builder::new().stack_size(1 << 30).spawn(run).expect("thread").join().expect("no panic");
}

/// Programs that the third checker did not judge, or refused, each for a reason of its own.
#[test]
fn each_of_these_is_proved() {
    let text = "
        // A function type with `ref` where nothing is owned is the one without it (7.2, rule 1).
        fn asks(k: i64, is: (ref x: i64) -> Bool) -> Bool { is(k) }
        fn says(k: i64) -> Bool { asks(k, fn(x: i64) => x == 3) }
        fn lends(k: i64, is: (x: i64) -> Bool) -> Bool { asks(k, is) }
        // A function with too few arguments and the lambda that calls it.
        fn when(ghost T: Type, a: T, i: i64) -> T { if 0 <= i with h { a } else { a } }
        fn named(ghost T: Type, ghost P: ((a: T, i: i64) -> T) -> Type, p: P(fn(a, i) => when(T, a, i))) -> P(when(T)) { p }
        fn unnamed(ghost T: Type, ghost P: ((a: T, i: i64) -> T) -> Type, p: P(when(T))) -> P(fn(a, i) => when(T, a, i)) { p }
        // The length of an array is no function, and hides none.
        fn put(ghost n: i64, a: Array(i64, n), i: i64, ghost lo: 0 <= i, ghost hi: i < n) -> Array(i64, n) { Array.set(a, i, 7) }
        // The `auto`s in a type that moves under a `let` still name what they are about.
        fn low(ghost n: i64, ghost b: Bytes(n), ghost i: i64, ghost h: 0 <= i, ghost k: i < n) -> 0 <= Bytes.get(n, b, i, auto, auto) {
          ghost let g = Bytes.get_lo(n, b, i, auto, auto);
          auto
        }
        // A result that is a part of one parameter and not of the other.
        fn key(ref a: Str, ref by: Str) -> ref(a) Str { a }
        fn uses(ref a: Str, by: Str) -> ref(a) Str { let r = key(a, by); let _ = Str.drop(by); r }
        ";
    let run = move || {
        let b = base(&[]);
        let decls = after(&b, text).expect("parses");
        assert!(decls.len() > 9);
        for (name, ok, kind, why) in both("proved", &b, decls) {
            assert_eq!((ok, &*kind), (true, "proved"), "{name}: {why}");
        }
    };
    std::thread::Builder::new().stack_size(1 << 30).spawn(run).expect("thread").join().expect("no panic");
}

/// `t` in place of the type of the parameter number `i` of `d`.
fn with_param(d: &Decl, i: usize, t: TermRef) -> Decl {
    let Decl::Fn(mut f) = d.clone() else { panic!("{}", d.name()) };
    f.params[i].ty = t;
    Decl::Fn(f)
}

/// `d` with the other mark at its `match` number `n` that says whether it only looks. `None` if there is none.
fn looks_otherwise(d: &Decl, n: usize) -> Option<Decl> {
    let mut i = 0;
    let new = map_terms(d, &mut |t| {
        rewrite(t, &mut |t| {
            let Term::Match { .. } = &**t else { return None };
            i += 1;
            if i != n + 1 {
                return None;
            }
            let mut t = (**t).clone();
            if let Term::Match { borrow, .. } = &mut t {
                *borrow = !*borrow;
            }
            Some(Rc::new(t))
        })
    });
    (i > n).then_some(new)
}

/// A call that gives a function holds what it was given, and a type may hide that it gives one: behind a lambda that is applied, a name, a name with a
/// parameter, or a type that has itself a type to compute. With the first of each pair a function reads a `Str` that was freed.
#[test]
fn a_hidden_function_type_proves_nothing() {
    type Forge = fn(&Decl) -> Decl;
    let same: Forge = |d| d.clone();
    let twice = "fn twice(ghost U: Type, f: (ref s: Str) -> U, k: (u: U) -> i64) -> i64 { let s = Str.from_i64(1); let u: U = f(s); Str.drop(s); k(u) } \
                 fn h(ref s: Str, n: i64) -> i64 { Str.len(s) +% n } fn len(ref s: Str) -> i64 { Str.len(s) } fn gone(s: Str) -> i64 { Str.drop(s); 1 } ";
    let more = "fn(g: (n: i64) -> i64) => g(2)";
    let elim = |t: &str, h: &str, k: &str| {
        format!(
            "fn G(T: Type) -> Type {{ (ref s: Str) -> T }} fn ind(ghost U: Type, ghost e: Eq(Type, {t}, U), k: (u: U) -> i64) -> i64 {{ \
             let f: (ref s: Str) -> U = Eq.elim(Type, {t}, U, fn(X: Type, q: Eq(Type, {t}, X)) => G(X), e, {h}); \
             let s = Str.from_i64(1); let u: U = f(s); Str.drop(s); k(u) }} fn last() -> i64 {{ ind({t}, refl(Type, {t}), {k}) }}"
        )
    };
    let complete = |to: &str, body: &str, end: &str| {
        format!(
            "fn G() -> Type {{ {to} }} fn last(s: Str) -> i64 {{ let h: (n: i64) -> {to} = fn(n: i64) => {body}; let g: {to} = h(1); Str.drop(s); {end} }}"
        )
    };
    let holds = |types: &str, of: &str, b: &str| {
        let (made, seen) = if of == "Hold" { ("Hold.hold(f)", "hold(g)") } else { ("Box.box(f)", "box(g)") };
        format!("{types} fn wrap(f: (n: i64) -> i64) -> {of} {{ {made} }} fn last(s: Str) -> i64 {{ {b} Str.drop(s); match b {{ {seen} => g(1) }} }}")
    };
    // The kernel writes `G()` as what it is, and the file of a declaration may say it otherwise.
    let gives_g: Forge = |d| {
        map_terms(d, &mut |t| {
            rewrite_first(t, &mut |t| {
                let Term::Let { ty: Some(ty), .. } = &**t else { return None };
                let Term::Pi { dom, .. } = &**ty else { return None };
                let mut new = (**t).clone();
                if let Term::Let { ty, .. } = &mut new {
                    *ty = Some(pi(Mult::Many, dom.clone(), gl("G")));
                }
                Some(Rc::new(new))
            })
        })
    };
    let takes_g: Forge = |d| if &**d.name() == "other" { with_param(d, 1, app(gl("G"), &[var(0)])) } else { d.clone() };
    let first = twice.split("fn h(").next().expect("a part");
    let other = first.replace("fn twice", "fn G(ghost T: Type) -> Type { (ref s: Str) -> T } fn other");
    let w = "fn W(T: Type) -> Type { (a: Str) -> T } fn other(ghost T: Type, f: (a: Str) -> T, k: (x: T) -> i64) -> i64 { k(f(Str.from_i64(1))) } ";
    let takes_w: Forge = |d| if &**d.name() == "other" { with_param(d, 1, app(gl("W"), &[var(0)])) } else { d.clone() };
    let kind = "fn K() -> Type(1) { Type } ";
    let cases: Vec<(&str, String, String, Forge)> = vec![
        (
            "a lambda that is applied",
            format!("fn last() -> i64 {{ twice((fn(z: i64) => (n: i64) -> i64)(0), h, {more}) }}"),
            "fn last() -> i64 { twice((fn(z: i64) => i64)(0), len, fn(g: i64) => g) }".into(),
            same,
        ),
        (
            "a kind that is computed",
            format!("{kind}fn F() -> K() {{ (n: i64) -> i64 }} fn last() -> i64 {{ twice(F(), h, {more}) }}"),
            format!("{kind}fn F() -> K() {{ i64 }} fn last() -> i64 {{ twice(F(), len, fn(g: i64) => g) }}"),
            same,
        ),
        (
            "a name of a type with a parameter",
            format!("{other}fn last() -> i64 {{ other((n: i64) -> i64, h, {more}) }}"),
            format!("{other}fn last() -> i64 {{ other(i64, len, fn(g: i64) => g) }}"),
            takes_g,
        ),
        (
            "the same of a function that owns",
            format!("{w}fn last() -> i64 {{ other((ref b: Str) -> Str, Str.concat, fn(g: (ref b: Str) -> Str) => 1) }}"),
            format!("{w}fn last() -> i64 {{ other(i64, gone, fn(n: i64) => n) }}"),
            takes_w,
        ),
        ("the same in a proof", elim("(n: i64) -> i64", "h", more), elim("i64", "len", "fn(g: i64) => g"), same),
        (
            "a name of what a call gives",
            complete("(m: i64) -> i64", "fn(m: i64) => Str.len(s) +% n +% m", "g(2)"),
            complete("i64", "Str.len(s) +% n", "g"),
            gives_g,
        ),
        (
            "a data type with a function in it",
            holds("type Hold { hold(f: (n: i64) -> i64) }", "Hold", "let b: Hold = wrap(fn(n: i64) => Str.len(s) +% n);"),
            holds("type Hold { hold(f: (n: i64) -> i64) }", "Hold", "let k: i64 = Str.len(s); let b: Hold = wrap(fn(n: i64) => k +% n);"),
            same,
        ),
        (
            "a name of such a type",
            holds(
                "type Box(T: Type) { box(x: T) } fn A() -> Type { Box((n: i64) -> i64) }",
                "A()",
                "let b: A() = wrap(fn(n: i64) => Str.len(s) +% n);",
            ),
            holds(
                "type Box(T: Type) { box(x: T) } fn A() -> Type { Box((n: i64) -> i64) }",
                "A()",
                "let k: i64 = Str.len(s); let b: A() = wrap(fn(n: i64) => k +% n);",
            ),
            same,
        ),
        // And what these rest on, without a name.
        (
            "a function type",
            format!("fn last() -> i64 {{ twice((n: i64) -> i64, h, {more}) }}"),
            "fn last() -> i64 { twice(i64, len, fn(g: i64) => g) }".into(),
            same,
        ),
    ];
    let run = move || {
        let b = base(&[]);
        let (mut all, mut want) = (Vec::new(), BTreeMap::new());
        for (i, (what, bad, good, forge)) in cases.iter().enumerate() {
            for (kind, text) in [("bad", bad), ("good", good)] {
                let decls = after(&b, &format!("{twice}{text}")).unwrap_or_else(|| panic!("{what}: {text}"));
                let decls: Vec<Decl> = decls.iter().map(forge).collect();
                for d in tagged(&decls, &format!("{kind}{i}.")) {
                    let at = d.name().ends_with(".last") || *what == "the same in a proof" && d.name().ends_with(".ind");
                    want.insert(d.name().to_string(), (at.then_some(kind == "good"), format!("{what}: {text}")));
                    all.push(d);
                }
            }
        }
        let (mut wrong, mut proved, mut refused) = (Vec::new(), 0, 0);
        for (name, ok, kind, why) in both("hidden", &b, all) {
            let (good, what) = &want[&name];
            proved += usize::from(*good == Some(true) && kind == "proved");
            refused += usize::from(!ok);
            // In the proof the generic function is right for a type without a function, and the call of it is wrong. The third checker does not
            // judge the function, and says so where it proves the call.
            let in_proof = what.starts_with("the same in a proof");
            let takes = *good != Some(false) || in_proof && name.ends_with(".ind");
            let rests = in_proof && why.contains(".ind, which was not judged");
            if ok != takes || !takes && kind == "proved" && !rests || takes && kind == "refused" {
                wrong.push(format!("{name}, {what}\n    second: {ok}, third: {kind} {why}"));
            }
        }
        assert!(wrong.is_empty(), "{}", wrong.join("\n"));
        // Of the good ones three hide a number in such a type, and what is not seen is not judged.
        assert_eq!((refused, proved), (cases.len(), cases.len() - 2), "refused by the second, and good and proved");
    };
    std::thread::Builder::new().stack_size(1 << 30).spawn(run).expect("thread").join().expect("no panic");
}

/// Each type in these programs, hidden in each of three ways, one at a time: none is proved that the second checker refuses, and none is refused that it
/// takes.
#[test]
fn a_type_in_disguise_changes_nothing() {
    let text = "
        fn twice(ghost U: Type, f: (ref s: Str) -> U, k: (u: U) -> i64) -> i64 { let s = Str.from_i64(1); let u: U = f(s); Str.drop(s); k(u) }
        fn h(ref s: Str, n: i64) -> i64 { Str.len(s) +% n }
        fn len(ref s: Str) -> i64 { Str.len(s) }
        fn twice_bad() -> i64 { twice((n: i64) -> i64, h, fn(g: (n: i64) -> i64) => g(2)) }
        fn twice_good() -> i64 { twice(i64, len, fn(g: i64) => g) }
        fn held_bad(s: Str) -> i64 { let h: (n: i64, m: i64) -> i64 = fn(n: i64, m: i64) => Str.len(s) +% n +% m; let g: (m: i64) -> i64 = h(1); Str.drop(s); g(2) }
        fn held_good(s: Str) -> i64 { let h: (n: i64, m: i64) -> i64 = fn(n: i64, m: i64) => Str.len(s) +% n +% m; let g: i64 = h(1, 2); Str.drop(s); g }
        fn given(ghost T: Type, f: (a: Str) -> T) -> i64 { 0 }
        fn given_bad() -> i64 { given((ref b: Str) -> Str, Str.concat) }
        fn by_bad(ghost U: Type, ghost e: Eq(Type, (n: i64) -> i64, U), k: (u: U) -> i64) -> i64 {
          let f: (ref s: Str) -> U = Eq.elim(Type, (n: i64) -> i64, U, fn(X: Type, q: Eq(Type, (n: i64) -> i64, X)) => (ref s: Str) -> X, e, h);
          let s = Str.from_i64(1); let u: U = f(s); Str.drop(s); k(u)
        }
        type Keeps(T: Type) { keeps(f: (ref s: Str) -> T, k: (u: T) -> i64) }
        fn of(ghost U: Type, x: Keeps(U)) -> i64 { match x { keeps(f, k) => { let s = Str.from_i64(1); let u: U = f(s); Str.drop(s); k(u) } } }
        fn of_bad() -> i64 { of((n: i64) -> i64, Keeps.keeps((n: i64) -> i64, h, fn(g: (n: i64) -> i64) => g(2))) }
        fn of_good() -> i64 { of(i64, Keeps.keeps(i64, len, fn(g: i64) => g)) }
        fn lost_bad(s: Str, t: Str) -> Str { let u: Str = s; t }
        fn lost_good(s: Str, t: Str) -> Str { let u: Str = s; Str.drop(u); t }
        fn part_bad(ref a: Str, ref b: Str) -> ref(a) Str { b }
        fn part_good(ref a: Str, ref b: Str) -> ref(a) Str { a }
        ";
    nothing_changes("disguised", text, (200, 60));
}

/// The same of procs and loops: their parameters, what they give, the variables of a loop, what it gives, and each `let`.
#[test]
fn a_type_in_disguise_changes_no_proc() {
    nothing_changes("disguised-procs", include_str!("procs.vow"), (200, 0));
}

/// More types than `most.0` are hidden in `text`, and at least `most.1` in a function whose name ends with `_bad`.
fn nothing_changes(title: &str, text: &str, most: (usize, usize)) {
    let run = || {
        let b = base(&[]);
        let decls = after(&b, text).expect("parses");
        let mut second = Rechecker::new();
        b.decls.iter().for_each(|d| second.add(d).expect("the library"));
        let (mut all, mut hidden, mut bad) = (Vec::new(), 0, 0);
        for d in &decls {
            // The plain program, and then each `fn` beside itself. What calls a function calls the plain one, and those with a parameter in disguise too.
            let _ = second.add(d).map_err(|_| second.assume(d));
            all.push(d.clone());
            for n in 0..disguise::types_in(d) {
                for way in disguise::WAYS {
                    let name = format!("{}~{n}{way}", d.name());
                    let new = disguise::disguised(d, n, way, &format!("{name}~type"), &mut |d| second.add(d).is_ok());
                    let Some((types, new)) = new else { continue };
                    hidden += 1;
                    bad += usize::from(d.name().ends_with("_bad"));
                    all.extend(types);
                    all.push(rename(&new, &name));
                    let _ = second.assume(all.last().expect("there"));
                    // `twice_bad` of a `twice` in disguise.
                    for caller in decls.iter().filter(|c| c.name().strip_prefix(&**d.name()).is_some_and(|k| k == "_bad" || k == "_good")) {
                        let mut calls = false;
                        let new = map_terms(caller, &mut |t| {
                            rewrite(t, &mut |t| match &**t {
                                Term::Global { name: of, .. } if of == d.name() => {
                                    calls = true;
                                    Some(gl(&name))
                                }
                                _ => None,
                            })
                        });
                        if calls {
                            all.push(rename(&new, &format!("{}~of~{name}", caller.name())));
                        }
                    }
                }
            }
        }
        assert!(hidden > most.0 && bad >= most.1, "{hidden} types are hidden, {bad} of them in what is wrong");
        let (mut wrong, mut counts) = (Vec::new(), BTreeMap::new());
        for (name, ok, kind, why) in both(title, &b, all) {
            *counts.entry((ok, kind.clone())).or_insert(0) += 1;
            if !ok && kind == "proved" || ok && kind == "refused" {
                wrong.push(format!("{name}: second {ok}, third {kind} {why}"));
            }
        }
        println!("{counts:?}");
        assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    };
    std::thread::scope(|s| {
        std::thread::Builder::new().stack_size(1 << 30).spawn_scoped(s, run).expect("thread").join().expect("no panic");
    });
}

/// The mark at a `match` that says whether it only looks is compared with what it is a `match` on (7.3), as the second checker does (`E2651`).
#[test]
fn a_match_looks_at_what_it_may() {
    let text = "
        type Two : Own { two(s: Str, b: Bool) }
        fn two(b: Bool) -> Two { Two.two(Str.from_i64(1), b) }
        fn gone(x: Two) -> i64 { match x { two(s, b) => { Str.drop(s); 0 } } }
        fn part(ref x: Two) -> ref Str { x.s }
        fn copied(b: Bool) -> i64 { match b { true => 1, false => 2 } }
        fn lent(ref x: Two) -> i64 { match x { two(s, b) => Str.len(s) } }
        fn owned(x: Two) -> Str { match x { two(s, b) => s } }
        fn looked(x: Two) -> i64 { let n: i64 = match ref x { two(s, b) => Str.len(s) }; gone(x) +% n }
        fn field_of_lent(ref x: Two) -> i64 { match x.b { true => 1, false => 0 } }
        fn field_of_owned(x: Two) -> i64 { let n: i64 = match x.b { true => 1, false => 0 }; gone(x) +% n }
        fn called(n: i64) -> i64 { match two(n == 1) { two(s, b) => { Str.drop(s); 1 } } }
        fn computed(n: i64) -> i64 { match n == 1 { true => 1, false => 0 } }
        fn made(s: Str) -> Str { match Two.two(s, true) { two(s, b) => s } }
        fn block(n: i64) -> i64 { match { let b: Bool = n == 1; b } { true => 1, false => 0 } }
        fn behind(a: Bool, b: Bool) -> i64 { match (match a { true => b, false => a }) { true => 1, false => 0 } }
        fn told(b: Bool) -> i64 { ghost let k: i64 = match b { true => 1, false => 2 }; 1 }
        ";
    let run = move || {
        let b = base(&[]);
        let mut all = Vec::new();
        for d in after(&b, text).expect("parses") {
            let others: Vec<Decl> = (0..).map_while(|n| Some(rename(&looks_otherwise(&d, n)?, &format!("{}~{n}", d.name())))).collect();
            all.push(d);
            all.extend(others);
        }
        let (mut wrong, mut proved, mut refused) = (Vec::new(), 0, 0);
        for (name, ok, kind, why) in both("looks", &b, all) {
            proved += usize::from(kind == "proved");
            refused += usize::from(kind == "refused");
            if ok != (kind == "proved") || !ok && kind != "refused" {
                wrong.push(format!("{name}: second {ok}, third {kind} {why}"));
            }
        }
        assert!(wrong.is_empty() && proved >= 17 && refused >= 12, "{proved} proved, {refused} refused\n{}", wrong.join("\n"));
    };
    std::thread::Builder::new().stack_size(1 << 30).spawn(run).expect("thread").join().expect("no panic");
}

/// `-> ref T` is for a `T` that has an owner (7.5): not for a number, nor for a type that is a parameter and may be copied.
#[test]
fn what_is_lent_has_an_owner() {
    let run = || {
        let b = base(&[]);
        let texts = [
            ("fn number(ref s: Str, n: i64) -> i64 { n }", false),
            ("fn unknown(ghost T: Type, ref s: Str, n: T) -> T { n }", false),
            ("fn proof(ref s: Str) -> Eq(i64, 1, 1) { auto }", false),
            ("fn whole(ref s: Str) -> ref Str { s }", true),
            ("fn generic(ghost T: Own, ref s: T) -> ref T { s }", true),
            ("type Box(T: Own) : Own { box(x: T) } fn inside(ghost T: Own, ref b: Box(T)) -> ref T { b.x }", true),
        ];
        let (mut all, mut want) = (Vec::new(), BTreeMap::new());
        for (text, good) in texts {
            for mut d in after(&b, text).unwrap_or_else(|| panic!("{text}")) {
                if let Decl::Fn(f) = &mut d {
                    let of = f.params.iter().position(|p| p.mult == Mult::Ref).or(f.params.len().checked_sub(1)).expect("a parameter");
                    f.lends = Some(vec![u32::try_from(of).expect("few")]);
                }
                want.insert(d.name().to_string(), good || matches!(d, Decl::Data(_)));
                all.push(d);
            }
        }
        for (name, ok, kind, why) in both("has an owner", &b, all) {
            assert_eq!((ok, &*kind), (want[&name], if want[&name] { "proved" } else { "refused" }), "{name}: {why}");
        }
    };
    std::thread::Builder::new().stack_size(1 << 30).spawn(run).expect("thread").join().expect("no panic");
}

/// A walk for each variable that somebody owns, through all that is behind it, takes long in a function of a thousand lines. There is a limit, which is
/// asked before the work, and a long function of the usual kind is far from it.
#[test]
fn a_function_that_takes_too_long_is_not_judged() {
    let moves = |n: usize, ty: &str, end: &str| {
        let lines: String = (0..n).map(|i| format!("let s{} = s{i}; ", i + 1)).collect();
        format!("(s0: {ty}) -> i64 {{ {lines}{} }}", end.replace('$', &format!("s{n}")))
    };
    let drop = "Str.drop($); 0";
    let fields = |n: usize| {
        let all = |f: &dyn Fn(usize) -> String, by: &str| (0..n).map(f).collect::<Vec<_>>().join(by);
        format!(
            "type Wide{n} : Own {{ wide{n}({}) }} fn wide{n}(x: Wide{n}) -> i64 {{ match x {{ wide{n}({}) => {{ {} 0 }} }} }}",
            all(&|i| format!("a{i}: Str"), ", "),
            all(&|i| format!("a{i}"), ", "),
            all(&|i| format!("Str.drop(a{i});"), " ")
        )
    };
    // The same in a loop.
    let rounds = |n: usize| {
        let lines: String = (0..n).map(|i| format!("let s{} = s{i}; ", i + 1)).collect();
        format!("proc rounds{n}(k: i64) -> i64 {{ loop (s0: Str = Str.from_i64(k)) -> i64 {{ {lines} Str.drop(s{n}); break(0) }} }} ")
    };
    let text = format!(
        "fn short{} {} fn long{} fn numbers{} {} {}",
        moves(200, "Str", drop),
        rounds(200) + &rounds(1000),
        moves(1000, "Str", drop),
        moves(1000, "i64", "$"),
        fields(60),
        fields(400)
    );
    let run = move || {
        let b = base(&[]);
        let mut decls = after(&b, &text).expect("parses");
        // A thousand views in views, which no text can say.
        let id = after(&b, "fn id(ref s: Str) -> ref Str { s } fn deep(ref s: Str) -> i64 { Str.len(s) }").expect("parses");
        let deep = map_terms(&id[1], &mut |t| {
            rewrite(t, &mut |t| match &**t {
                Term::App { fun, arg, .. } if matches!(&**fun, Term::Global { .. }) => {
                    Some(app(fun.clone(), &[(0..1000).fold(arg.clone(), |a, _| app(gl("id"), &[a]))]))
                }
                _ => None,
            })
        });
        decls.extend([id[0].clone(), deep]);
        checker();
        let start = std::time::Instant::now();
        let said = both("long", &b, decls);
        let took = start.elapsed();
        let all: BTreeMap<&str, (&str, &str)> =
            said.iter().map(|(n, ok, k, why)| (&**n, (&**k, if *ok { &**why } else { "refused by the second" }))).collect();
        for name in ["short", "rounds200", "numbers", "Wide60", "wide60", "deep"] {
            assert_eq!(all[name].0, "proved", "{name}: {}", all[name].1);
        }
        for name in ["long", "rounds1000", "wide400"] {
            assert_eq!(all[name], ("not judged", "too many steps"), "{name}");
        }
        assert!(took < Duration::from_secs(20), "it took {took:?}");
    };
    std::thread::Builder::new().stack_size(1 << 30).spawn(run).expect("thread").join().expect("no panic");
}
