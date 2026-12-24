//! The cache key properties of the design: what changes a key and what does not.

mod common;
use common::*;

use vow_cache::CachedEnv;

/// The cache key of every declaration of `src`, by name, computed as a run would.
fn keys(src: &str) -> Vec<(String, [u8; 32])> {
    keys_in(0, src)
}

fn keys_in(file: u32, src: &str) -> Vec<(String, [u8; 32])> {
    let dir = TempDir::new("keys");
    let mut env = cached(dir.path());
    let mut out = Vec::new();
    for d in parse_in(file, src) {
        let k = env.key_for(&d).expect("every dependency has a semantic hash");
        out.push((d.name().to_string(), k));
        env.check_decl(&d).expect("checks");
    }
    out
}

fn key(ks: &[(String, [u8; 32])], name: &str) -> [u8; 32] {
    ks.iter().find(|(n, _)| n == name).map(|(_, k)| *k).unwrap_or_else(|| panic!("no {name}"))
}

const BASE: &str = "\
type Nat {
  zero,
  succ(n: Nat),
}

fn add(n: Nat, m: Nat) -> Nat {
  match n {
    zero => m,
    succ(k) => Nat.succ(add(k, m)),
  }
}

fn two() -> Nat {
  add(Nat.succ(Nat.zero), Nat.succ(Nat.zero))
}

fn other() -> i64 {
  3
}
";

#[test]
fn editing_a_declaration_changes_its_key() {
    let a = keys(BASE);
    let b = keys(&BASE.replace("fn other() -> i64 {\n  3\n}", "fn other() -> i64 {\n  4\n}"));
    assert_ne!(key(&a, "other"), key(&b, "other"));
    // A binder rename is an edit too: the key covers names.
    let c = keys(&BASE.replace("succ(k) => Nat.succ(add(k, m))", "succ(j) => Nat.succ(add(j, m))"));
    assert_ne!(key(&a, "add"), key(&c, "add"));
    for n in ["Nat", "add", "two"] {
        assert_eq!(key(&a, n), key(&b, n), "{n} is untouched by the edit to `other`");
    }
}

#[test]
fn changing_a_dependency_meaning_changes_dependents_keys() {
    let a = keys(BASE);
    // `add` now recurses on its second argument instead: a different function.
    let edited = BASE.replace(
        "  match n {\n    zero => m,\n    succ(k) => Nat.succ(add(k, m)),\n  }",
        "  match m {\n    zero => n,\n    succ(k) => Nat.succ(add(n, k)),\n  }",
    );
    assert_ne!(edited, BASE);
    let b = keys(&edited);
    assert_ne!(key(&a, "add"), key(&b, "add"));
    assert_ne!(key(&a, "two"), key(&b, "two"), "a dependent of `add`");
    assert_eq!(key(&a, "other"), key(&b, "other"), "not a dependent");
    assert_eq!(key(&a, "Nat"), key(&b, "Nat"), "a dependency, not a dependent");
}

#[test]
fn whitespace_and_comments_change_only_that_declaration() {
    let a = keys(BASE);
    let edited = BASE.replace(
        "    succ(k) => Nat.succ(add(k, m)),",
        "    // the recursive case\n    succ(k) =>   Nat.succ( add(k, m) ),",
    );
    let b = keys(&edited);
    assert_ne!(key(&a, "add"), key(&b, "add"), "spans inside `add` moved");
    for n in ["Nat", "two", "other"] {
        assert_eq!(key(&a, n), key(&b, n), "{n}");
    }
}

#[test]
fn moving_a_declaration_or_editing_text_before_it_changes_no_key() {
    let a = keys(BASE);
    // Text before everything.
    let b = keys(&format!("// header\n\n\n{BASE}"));
    assert_eq!(a, b);
    // `other` moved to the top.
    let other = "fn other() -> i64 {\n  3\n}\n";
    let moved = format!("{other}\n{}", BASE.replace(other, ""));
    let c = keys(&moved);
    for (n, k) in &a {
        assert_eq!(*k, key(&c, n), "{n}");
    }
    // Another file number.
    assert_eq!(a, keys_in(9, BASE));
    // No key at all without a cache.
    let d = &parse(BASE)[0];
    assert!(CachedEnv::new(None).key_for(d).is_none());
}

/// The cache key of every declaration of the standard library followed by `src`, by
/// name, computed as a run would; `None` when a dependency failed.
fn keys_std(src: &str) -> Vec<(String, Option<[u8; 32]>)> {
    let dir = TempDir::new("keys-std");
    let mut env = cached(dir.path());
    let mut out = Vec::new();
    for d in parse_with_std(&[src]) {
        out.push((d.name().to_string(), env.key_for(&d)));
        let _ = env.check_decl(&d);
    }
    out
}

fn key_std(ks: &[(String, Option<[u8; 32]>)], name: &str) -> [u8; 32] {
    ks.iter().find(|(n, _)| n == name).and_then(|(_, k)| *k).unwrap_or_else(|| panic!("no key for {name}"))
}

const V1: &str = "\
fn countdown(n: i64) -> i64 decreases n {
  if n <= 0 with h { 0 } else { countdown(n - 1) + 1 }
}

fn by_lemma(ghost x: i64) -> i64 {
  ghost let e = countdown.unfold(x);
  0
}

proc sum(n: i64) -> i64 {
  loop (i: i64 = 0, acc: i64 = 0) -> i64 {
    if i < n { continue(i + 1, acc + i) } else { break(acc) }
  }
}

proc greet() -> Unit {
  let s = \"hello\";
  Str.drop(s)
}

extern proc host.log(level: i64, ref msg: Str) -> Unit = \"env\" \"log\";

export proc add(a: i64, b: i64) -> i64 { a + b }

fn untouched(x: i64) -> i64 { x }
";

#[test]
fn version_1_edits_change_exactly_the_edited_keys() {
    let a = keys_std(V1);
    assert!(a.iter().all(|(n, k)| k.is_some() || n == "none"), "everything checks: {a:?}");
    let edits: &[(&str, &str, &str)] = &[
        ("countdown", "decreases n {", "decreases n + 1 {"),
        ("sum", "acc + i)", "acc + i + i)"),
        ("greet", "\"hello\"", "\"hellp\""),
        ("host.log", "\"env\" \"log\"", "\"env\" \"log2\""),
        ("host.log", "\"env\" \"log\"", "\"env2\" \"log\""),
        ("add", "export proc add", "proc add"),
        ("host.log", "ref msg", "msg"),
    ];
    for (name, from, to) in edits {
        assert!(V1.contains(from), "{from}");
        let b = keys_std(&V1.replace(from, to));
        assert_ne!(key_std(&a, name), key_std(&b, name), "editing `{from}` changes the key of {name}");
        for n in ["untouched", "std.not", "Array.get", "Str.len"] {
            assert_eq!(key_std(&a, n), key_std(&b, n), "editing `{from}` leaves {n}");
        }
    }
}

#[test]
fn a_dependent_of_a_derived_lemma_follows_its_function() {
    let a = keys_std(V1);
    let b = keys_std(&V1.replace("countdown(n - 1) + 1", "countdown(n - 1) + 2"));
    assert_ne!(key_std(&a, "countdown"), key_std(&b, "countdown"));
    // `by_lemma` names only `countdown.unfold`, whose meaning is `countdown`'s.
    assert_ne!(key_std(&a, "by_lemma"), key_std(&b, "by_lemma"));
    assert_eq!(key_std(&a, "sum"), key_std(&b, "sum"));
}

#[test]
fn a_string_literal_depends_on_the_declaration_of_str() {
    use vow_syntax::{parse_file, Globals, ParseOptions};
    // A declaration that names no `Str` global but holds a string literal, typed `Str`.
    let src = "fn lit() -> i64 { let s = \"a\"; 0 }\n";
    let key_of_lit = |builtins: &str| {
        let mut g = Globals::with_builtins();
        let lib = ParseOptions { allow_builtin: true, visible: None };
        let mut decls = parse_file(&mut g, 0, builtins, &lib).expect("builtins parse");
        decls.extend(parse_file(&mut g, 1, src, &ParseOptions::default()).expect("parses"));
        let dir = TempDir::new("keys-str");
        let mut env = cached(dir.path());
        let mut last = None;
        for d in &decls {
            last = env.key_for(d);
            let _ = env.check_decl(d);
        }
        let deps = vow_cache::testing::deps(decls.last().expect("lit"));
        assert_eq!(deps.iter().map(|d| &**d).collect::<Vec<_>>(), ["i64"], "`Str` is not named");
        last.expect("lit has a key")
    };
    let builtins = STD[0].1;
    let changed = builtins.replace("builtin type Str : Own;", "builtin type Str : Type;");
    assert_ne!(builtins, changed);
    assert_ne!(key_of_lit(builtins), key_of_lit(&changed), "the meaning of `Str` is part of the key");
}

#[test]
fn a_float_literal_depends_on_the_declaration_of_f64() {
    use vow_syntax::{parse_file, Globals, ParseOptions};
    // As above, for a literal typed `f64`. The kernel refuses the literal when `f64` is
    // declared in another way, so a proof stored for one must not be found for the other.
    let src = "fn lit(b: Bool) -> i64 { let x = 1.5; 0 }\n";
    let key_of_lit = |builtins: &str| {
        let mut g = Globals::with_builtins();
        let lib = ParseOptions { allow_builtin: true, visible: None };
        let mut decls = parse_file(&mut g, 0, builtins, &lib).expect("builtins parse");
        decls.extend(parse_file(&mut g, 1, src, &ParseOptions::default()).expect("parses"));
        let dir = TempDir::new("keys-f64");
        let mut env = cached(dir.path());
        let (mut key, mut checked) = (None, false);
        for d in &decls {
            key = env.key_for(d);
            checked = env.check_decl(d).is_ok();
        }
        let deps = vow_cache::testing::deps(decls.last().expect("lit"));
        assert_eq!(deps.iter().map(|d| &**d).collect::<Vec<_>>(), ["Bool", "i64"], "`f64` is not named");
        (key.expect("lit has a key"), checked)
    };
    let builtins = STD[0].1;
    let changed = builtins.replace("builtin type f64 : Type;", "builtin type f64 : Own;");
    assert_ne!(builtins, changed);
    let ((before, checked), (after, still)) = (key_of_lit(builtins), key_of_lit(&changed));
    assert!(checked && !still);
    assert_ne!(before, after, "the meaning of `f64` is part of the key");
}

const GROUP: &str = "\
rec {
  proc even(n: i64) -> Bool { if n == 0 { true } else { odd(n - 1) } }
  proc odd(n: i64) -> Bool { if n == 0 { false } else { even(n - 1) } }
}

proc uses_even() -> Bool { even(4) }

proc uses_odd() -> Bool { odd(4) }

proc apart() -> Bool { true }
";

/// A group has one key, and what calls any member depends on all of them.
#[test]
fn a_change_to_any_member_changes_the_key_of_all_that_use_the_group() {
    let a = keys_std(GROUP);
    for (from, to) in [
        ("{ true } else { odd(n - 1) }", "{ false } else { odd(n - 1) }"),
        ("{ false } else { even(n - 1) }", "{ true } else { even(n - 1) }"),
        // One member more, before the others and after them.
        ("rec {\n", "rec {\n  proc more(n: i64) -> Bool { even(n) }\n"),
        ("}\n\nproc uses_even", "  proc more(n: i64) -> Bool { odd(n) }\n}\n\nproc uses_even"),
    ] {
        let edited = GROUP.replace(from, to);
        assert_ne!(edited, GROUP, "{from}");
        let b = keys_std(&edited);
        let first = b.iter().map(|(n, _)| n.as_str()).find(|n| ["even", "more"].contains(n)).expect("the group");
        assert_ne!(key_std(&a, "even"), key_std(&b, first), "{to}");
        for user in ["uses_even", "uses_odd"] {
            assert_ne!(key_std(&a, user), key_std(&b, user), "{user}: {to}");
        }
        assert_eq!(key_std(&a, "apart"), key_std(&b, "apart"), "{to}");
    }
}

/// A member that fails takes the group along: nothing of it is stored, and what calls a member
/// that is fine by itself is checked again in every run.
#[test]
fn a_failed_group_is_not_stored() {
    let bad = GROUP.replace("{ false } else { even(n - 1) }", "{ 5 } else { even(n - 1) }");
    let decls = parse_with_std(&[bad.as_str()]);
    let dir = TempDir::new("group-fail");
    let cold = describe_all(&run(&mut cached(dir.path()), &decls));
    let mut env = cached(dir.path());
    let warm = describe_all(&run(&mut env, &decls));
    assert_eq!(cold, warm);
    assert!(env.env().has_errors());
    // The group and its two users; `apart` and the library come from the cache.
    assert_eq!(env.checked(), 3);
    for n in ["even", "odd"] {
        assert!(!env.env().is_checked(n), "{n}");
    }
}
