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
    let edited = BASE.replace("    succ(k) => Nat.succ(add(k, m)),", "    // the recursive case\n    succ(k) =>   Nat.succ( add(k, m) ),");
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

/// A function of an instance has the type that its interface says, which it does not name.
#[test]
fn a_function_of_an_instance_depends_on_its_interface() {
    use vow_core::{Decl, FnDecl, MemberOf};
    use vow_syntax::{parse_file, Globals, ParseOptions};
    let key_of_member = |result: &str| {
        let mut g = Globals::with_builtins();
        let lib = ParseOptions { allow_builtin: true, visible: None };
        let mut decls = parse_file(&mut g, 0, STD[0].1, &lib).expect("builtins parse");
        let src = format!("interface I(T: Type) {{ fn m(x: T) -> {result}; }}\nfn f(x: i64) -> i64 {{ x }}\n");
        decls.extend(parse_file(&mut g, 1, &src, &ParseOptions::default()).expect("parses"));
        let Some(Decl::Fn(f)) = decls.pop() else { panic!("a function") };
        let member = Some(MemberOf { of: Some("i64".into()), member: "I.m".into() });
        decls.push(Decl::Fn(FnDecl { name: "i64.I.m".into(), member, ..f }));
        let dir = TempDir::new("keys-member");
        let mut env = cached(dir.path());
        let (mut key, mut checked) = (None, false);
        for d in &decls {
            key = env.key_for(d);
            checked = env.check_decl(d).is_ok();
        }
        (key.expect("the function has a key"), checked)
    };
    let ((before, checked), (after, still)) = (key_of_member("i64"), key_of_member("Bool"));
    assert!(checked && !still);
    assert_ne!(before, after, "the type of the member is part of the key");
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

/// A group has one key. What calls any member depends on the signatures of all of them, and not on what they do: a proc
/// never computes in a type.
#[test]
fn a_change_to_a_signature_changes_the_key_of_all_that_use_the_group() {
    let a = keys_std(GROUP);
    for (from, to, of_users) in [
        ("{ true } else { odd(n - 1) }", "{ false } else { odd(n - 1) }", false),
        ("{ false } else { even(n - 1) }", "{ true } else { even(n - 1) }", false),
        ("proc odd(n: i64)", "proc odd(ghost m: i64, n: i64)", true),
        // One member more, before the others and after them.
        ("rec {\n", "rec {\n  proc more(n: i64) -> Bool { even(n) }\n", true),
        ("}\n\nproc uses_even", "  proc more(n: i64) -> Bool { odd(n) }\n}\n\nproc uses_even", true),
    ] {
        // Its calls fit the other signature.
        let calls = |text: String| {
            if to.contains("ghost") {
                text.replace("odd(4)", "odd(0, 4)").replace("odd(n - 1)", "odd(0, n - 1)")
            } else {
                text
            }
        };
        let edited = calls(GROUP.replace(from, to));
        assert_ne!(edited, GROUP, "{from}");
        let b = keys_std(&edited);
        let first = b.iter().map(|(n, _)| n.as_str()).find(|n| ["even", "more"].contains(n)).expect("the group");
        assert_ne!(key_std(&a, "even"), key_std(&b, first), "{to}");
        for user in ["uses_even", "uses_odd"] {
            assert_eq!(key_std(&a, user) != key_std(&b, user), of_users, "{user}: {to}");
        }
        assert_eq!(key_std(&a, "apart"), key_std(&b, "apart"), "{to}");
    }
}

const TOTAL: &str = "\
rec {
  fn even(n: i64) -> Bool decreases n { if n <= 0 { true } else { odd(n - 1) } }
  fn odd(n: i64) -> Bool decreases n { if n <= 0 { false } else { even(n - 1) } }
}

fn uses_odd(n: i64) -> Eq(Bool, odd(n), if n <= 0 { false } else { even(n - 1) }) { odd.unfold(n) }

proc apart() -> Bool { true }
";

/// What uses the lemma of a member depends on the group: on its bodies and its measures.
#[test]
fn a_change_to_a_total_member_changes_the_key_of_what_uses_its_lemma() {
    let a = keys_std(TOTAL);
    for (from, to) in [
        ("{ true } else { odd(n - 1) }", "{ false } else { odd(n - 1) }"),
        ("odd(n: i64) -> Bool decreases n {", "odd(n: i64) -> Bool decreases n + 0 {"),
        ("even(n: i64) -> Bool decreases n {", "even(n: i64) -> Bool decreases n + 0 {"),
    ] {
        let edited = TOTAL.replace(from, to);
        assert_ne!(edited, TOTAL, "{from}");
        let b = keys_std(&edited);
        assert_ne!(key_std(&a, "even"), key_std(&b, "even"), "{to}");
        assert_ne!(key_std(&a, "uses_odd"), key_std(&b, "uses_odd"), "{to}");
        assert_eq!(key_std(&a, "apart"), key_std(&b, "apart"), "{to}");
    }
    // From a store on disk the group comes back with its lemmas.
    let decls = parse_with_std(&[TOTAL]);
    let dir = TempDir::new("group-total");
    let cold = describe_all(&run(&mut cached(dir.path()), &decls));
    let mut env = cached(dir.path());
    assert_eq!(cold, describe_all(&run(&mut env, &decls)));
    assert_eq!(env.checked(), 0);
    assert!(!env.env().has_errors() && env.env().is_derived("odd.unfold"));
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

/// A form that the parser hands on under a name that nothing declares is no dependency without a hash: every
/// declaration with one has a key, is taken from the cache the second time, and is checked again when what the form
/// stands for changes.
#[test]
fn short_forms_are_kept() {
    let program = |fields: &str, more: &str| {
        format!(
            "type P {{ p({fields}) }}
type M = i64 where 0 < self
type T : Own {{ leaf, one(a: Str) }}
fn P.eq(a: P, b: P) -> Bool {{ a.x == b.x{more} }}
fn make() -> P {{ P.p(1, 2) }}
fn with_() -> P {{ let p = make(); p with {{ y = 3 }} }}
fn twice() -> P {{ let p = make(); p with {{ y = 3 }} with {{ x = p.y }} }}
fn called() -> P {{ make() with {{ y = 3, x = i64.div(4, 2) }} }}
proc each(ref v: Array(i64, 3)) -> i64 {{ for x in v with s: i64 = 0 {{ s + x }} }}
proc bytes(ref v: Str) -> i64 {{ for x in v with s: i64 = 0 {{ s + x }} }}
proc range(n: i64) -> i64 {{ for i in 0..n with s: i64 = 0 {{ s + i }} }}
fn same() -> Bool {{ let p = make(); p == p && 3 in 1..5 }}
fn text(ref a: Str) -> Bool {{ a == \"b\" }}
fn rest(n: i64) -> i64 {{ match n {{ 0 => 1, other => other }} }}
fn look(t: T) -> T {{ let n = match ref t {{ leaf => 1, _ => 2 }}; match t {{ leaf => T.leaf, other => other }} }}
fn refined(m: M) -> M {{ if m == 3 {{ 1 }} else {{ m }} }}
fn first(a: Str, k: (a: Str, n: i64) -> i64) -> i64 {{ k(a, Str.len(a)) }}
"
        )
    };
    let dir = TempDir::new("forms");
    let run = |src: &str| {
        let mut env = cached(dir.path());
        for d in parse_with_std(&[src]) {
            assert!(env.key_for(&d).is_some(), "`{}` has no key", d.name());
            env.check_decl(&d).unwrap_or_else(|e| panic!("`{}`: {e:?}", d.name()));
        }
        env.checked()
    };
    let (first, now) = (program("x: i64, y: i64", ""), program("y: i64, x: i64", ""));
    assert!(run(&first) > 16);
    assert_eq!(run(&first), 0);
    // `P`, its `eq`, and what makes, changes or compares a `P`.
    assert_eq!(run(&now), 7);
    assert_eq!(run(&now), 0);
    // Another `eq` changes itself and what compares with it, and moves what stands below it.
    assert_eq!(run(&program("y: i64, x: i64", " && a.y == b.y")), 2);
}

/// `x.f` finds a field by its name, so two fields that change their names are another type: what was proved about
/// `x.f` is checked again, and is false now.
#[test]
fn the_names_of_fields_have_a_meaning() {
    let program = |fields: &str| {
        format!(
            "type P {{ p({fields}) }}
fn make() -> P {{ P.p(1, 2) }}
fn first() -> i64 {{ make().x }}
fn proof() -> Eq(i64, make().x, 1) {{ refl(i64, 1) }}
"
        )
    };
    let dir = TempDir::new("fields");
    let run = |fields: &str| {
        let mut env = cached(dir.path());
        let results: Vec<bool> = parse_with_std(&[&program(fields)]).iter().map(|d| env.check_decl(d).is_ok()).collect();
        (env.checked(), results.iter().filter(|ok| !**ok).count())
    };
    assert_eq!(run("x: i64, y: i64").1, 0);
    assert_eq!(run("x: i64, y: i64"), (0, 0));
    assert_eq!(run("y: i64, x: i64"), (4, 1));
    // Still refused the second time, and the first program is still right.
    assert_eq!(run("y: i64, x: i64"), (1, 1));
    assert_eq!(run("x: i64, y: i64"), (0, 0));
}

/// `==` and a text look at the value in a refinement. So a function `eq` or `show` of its own that comes later changes
/// nothing, and what is kept stays right.
#[test]
fn a_later_eq_of_a_refinement() {
    let program = |eq: &str| {
        format!(
            "type Angle = i64 where 0 <= self
{eq}fn same(a: Angle, b: Angle) -> Bool {{ a == b }}
fn proof() -> Eq(Bool, same(10, 190), false) {{ refl(Bool, false) }}
proc text(a: Angle) -> Str {{ $\"{{a}}\" }}
"
        )
    };
    let dir = TempDir::new("later");
    let run = |eq: &str| {
        let mut env = cached(dir.path());
        for d in parse_with_std(&[&program(eq)]) {
            env.check_decl(&d).unwrap_or_else(|e| panic!("`{}`: {e:?}", d.name()));
        }
        env.checked()
    };
    assert!(run("") > 3);
    assert_eq!(run(""), 0);
    let more = "fn Angle.eq(a: Angle, b: Angle) -> Bool { true }\nfn Angle.show(a: Angle) -> Str { \"angle\" }\n";
    // The two functions, and nothing that compares.
    assert_eq!(run(more), 2);
}

/// What `auto` finds with the `eq` of a type and the proof in a refinement is kept, and is checked again when the `eq` is another one.
#[test]
fn lemmas_about_short_forms_are_kept() {
    let program = |eq: &str| {
        format!(
            "type C {{ red, blue(n: i64) }} {eq}
type Month = i64 where 1 <= self && self <= 12
fn after(m: Month) -> Month {{ if m == 12 {{ 1 }} else {{ m + 1 }} }}
fn after_is(m: Month) -> Eq(i64, after(m), m + 1) where m < 12 {{ auto }}
fn same(a: C, b: C) -> Eq(C, a, b) where a == b {{ auto }}
"
        )
    };
    let dir = TempDir::new("lemmas");
    let run = |eq: &str| {
        let mut env = cached(dir.path());
        let refused = parse_with_std(&[&program(eq)]).iter().filter(|d| env.check_decl(d).is_err()).count();
        (env.checked(), refused)
    };
    assert_eq!(run("derive (eq)").1, 0);
    assert_eq!(run("derive (eq)"), (0, 0));
    let all_equal = "fn C.eq(a: C, b: C) -> Bool { true }";
    assert_eq!(run(all_equal), (2, 1));
    // The lemma that says too much is refused each time.
    assert_eq!(run(all_equal), (1, 1));
    assert_eq!(run("derive (eq)"), (0, 0));
}
