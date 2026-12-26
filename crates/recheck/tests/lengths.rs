//! The lengths of strings (docs/LANGUAGE.md 5.6 and 8.2): `Str.len` and `Str.byte` compute on a literal, in both
//! checkers and for the builtins alone; `Str.push` and `Str.concat` have laws, which agree with the
//! longest string there is; and `auto` finds a law about a function of a call by its name.

mod common;

use std::rc::Rc;

use common::std_sources;
use common::terms::{int, map_terms, rewrite};
use vow_core::{Decl, Term, TermRef};
use vow_kernel::Env;
use vow_recheck::Rechecker;
use vow_syntax::{parse_file, Globals, ParseOptions};

/// `files`, each with whether it may declare builtins, checked one after the other: both checkers
/// with all but the last, and the elaborated declarations of the last or its first diagnostic.
fn elaborate(files: &[(String, bool)]) -> Result<(Vec<Decl>, Env, Rechecker), (&'static str, String)> {
    let first = |d: Vec<vow_core::Diag>| (d[0].code, format!("{d:?}"));
    let (mut g, mut env, mut rc) = (Globals::with_builtins(), Env::new(), Rechecker::new());
    let mut last = Vec::new();
    for (i, (s, b)) in files.iter().enumerate() {
        let opts = ParseOptions { allow_builtin: *b, visible: None };
        for d in &std::mem::take(&mut last) {
            rc.add(d).unwrap_or_else(|e| panic!("the second checker rejects `{}`: {e:?}", d.name()));
        }
        for d in parse_file(&mut g, i as u32, s, &opts).map_err(first)? {
            last.push(env.check_decl(&d).map_err(first)?);
        }
    }
    Ok((last, env, rc))
}

fn with_std(src: &str) -> Result<(Vec<Decl>, Env, Rechecker), (&'static str, String)> {
    let mut files = std_sources();
    if let Some(rest) = src.strip_prefix("import \"std/vec.vow\";\n") {
        files.extend(["std/eq.vow", "std/vec.vow"].map(|f| (std::fs::read_to_string(common::repo().join(f)).expect(f), true)));
        files.push((rest.to_string(), false));
    } else {
        files.push((src.to_string(), false));
    }
    elaborate(&files)
}

/// Both checkers accept `src`.
fn both(src: &str) -> Vec<Decl> {
    let (decls, _, mut rc) = with_std(src).unwrap_or_else(|(_, d)| panic!("the kernel rejects:\n{src}\n{d}"));
    for d in &decls {
        rc.add(d).unwrap_or_else(|e| panic!("the second checker rejects `{}`: {e:?}\n{src}", d.name()));
    }
    decls
}

/// The kernel rejects `src` with `code`; returns what it says.
fn rejected(src: &str, code: &str) -> String {
    match with_std(src) {
        Ok(_) => panic!("accepted:\n{src}"),
        Err((c, d)) => {
            assert_eq!(c, code, "{src}\n{d}");
            d
        }
    }
}

/// Literals and the numbers of their bytes.
const LITERALS: [(&str, i64); 6] =
    [(r#""""#, 0), (r#""abc""#, 3), (r#""é""#, 2), (r#""\0""#, 1), (r#""\u{10ffff}""#, 4), (r#""\\\"\n""#, 3)];

#[test]
fn the_length_of_a_literal_is_a_number() {
    for (s, n) in LITERALS {
        both(&format!("fn f() -> Eq(i64, Str.len({s}), {n}) {{ refl(i64, {n}) }}"));
        both(&format!("fn f() -> Eq(i64, Str.len({s}), {n}) {{ auto }}"));
        both(&format!("fn f(ref s: Str, ghost h: Eq(i64, Str.len(s), Str.len({s}))) -> Eq(i64, Str.len(s), {n}) {{ auto }}"));
        for m in [n - 1, n + 1] {
            rejected(&format!("fn f() -> Eq(i64, Str.len({s}), {m}) {{ refl(i64, {m}) }}"), "E2002");
            rejected(&format!("fn f() -> Eq(i64, Str.len({s}), {m}) {{ auto }}"), "E2035");
        }
    }
    // Also behind a name, as an index of a type and as a bound.
    both("fn f() -> i64 { let s = \"abc\"; let n = Str.byte(s, 2); Str.drop(s); n }");
    both("fn f() -> Bytes(3) { Str.to_bytes(\"abc\") }");
    rejected("fn f() -> i64 { Str.byte(\"abc\", 3) }", "E2035");
    rejected("fn f() -> Bytes(4) { Str.to_bytes(\"abc\") }", "E2002");
    // Any other string keeps its length to itself.
    rejected("fn f(ref s: Str) -> Eq(i64, Str.len(s), 3) { auto }", "E2035");
    rejected("fn f() -> Eq(i64, Str.len(Str.from_i64(100)), 3) { auto }", "E2035");
}

#[test]
fn the_second_checker_counts_itself() {
    for (s, n) in LITERALS {
        let (decls, _, rc) = with_std(&format!("fn f() -> Eq(i64, Str.len({s}), {n}) {{ refl(i64, {n}) }}")).unwrap();
        rc.clone().add(&decls[0]).unwrap();
        for m in [n - 1, n + 1, -1, i64::MAX] {
            let wrong =
                map_terms(&decls[0], &mut |t| rewrite(t, &mut |t| matches!(&**t, Term::Int { value, .. } if *value == n).then(|| int(m))));
            let e = rc.clone().add(&wrong).expect_err("a wrong length");
            assert_eq!(e[0].code, "E2602", "{s} {m}: {e:?}");
        }
    }
}

/// `Str.len` computes only when it is the builtin that measures strings.
#[test]
fn another_function_of_the_name_does_not_compute() {
    const STR: &str = "builtin type Str : Own;\n";
    let claim = "fn f() -> Eq(i64, Str.len(\"abc\"), 3) { refl(i64, 3) }".to_string();
    let files = |len: &str, last: &str| [(format!("{STR}{len}"), true), (last.to_string(), false)];
    let (right, _, rc) = elaborate(&files("builtin fn Str.len(ref s: Str) -> i64;", &claim)).unwrap();
    rc.clone().add(&right[0]).unwrap();
    for (len, says) in [
        // What it says itself is another number, or nothing.
        ("fn Str.len(ref s: Str) -> i64 { 0 }", Some("0")),
        ("fn Str.len(ref s: Str) -> i64 { i64.add(1, 2) }", Some("3")),
        ("axiom Str.len: (s: Str) -> i64;", None),
        ("builtin fn Str.len(s: Str) -> Bool;", None),
        ("builtin fn Str.len(ref s: Str, n: i64) -> i64;", None),
        ("builtin type Text : Own; builtin fn Str.len(ref s: Text) -> i64;", None),
        ("type Two { two(n: i64) } builtin fn Str.len(ref s: Str) -> Two;", None),
    ] {
        let (_, mut env, mut rc) = elaborate(&files(len, "")).unwrap_or_else(|e| panic!("{len}: {e:?}"));
        let three = says == Some("3");
        assert_eq!(env.check_decl(&right[0]).is_ok(), three, "the kernel, with {len}");
        assert_eq!(rc.add(&right[0]).is_ok(), three, "the second checker, with {len}");
        if let Some(n) = says {
            let own = format!("fn g() -> Eq(i64, Str.len(\"abc\"), {n}) {{ refl(i64, {n}) }}");
            let (own, _, mut rc) = elaborate(&files(len, &own)).unwrap();
            rc.add(&own[0]).unwrap();
        }
    }
    // While its own body is checked it computes nothing either.
    let own = "fn Str.len(ref s: Str, n: i64) -> i64 decreases n { if n <= 0 { 0 } else { Str.len(s, n - 1) } }";
    assert!(elaborate(&files(own, &claim.replace("\"abc\"", "\"abc\", 0"))).is_err());
}

/// Bytes of literals: text, position, byte.
const BYTES: [(&str, i64, i64); 6] =
    [(r#""abc""#, 0, 97), (r#""abc""#, 2, 99), (r#""é""#, 1, 0xa9), (r#""\0""#, 0, 0), (r#""\xff""#, 0, 255), (r#""a\"b""#, 1, 34)];

/// `Str.byte` computes on a literal and a number that is a position in it, in both checkers.
#[test]
fn a_byte_of_a_literal_is_a_number() {
    for (s, i, b) in BYTES {
        both(&format!("fn f() -> Eq(i64, Str.byte({s}, {i}), {b}) {{ refl(i64, {b}) }}"));
        for wrong in [b - 1, b + 1, b - 256] {
            rejected(&format!("fn f() -> Eq(i64, Str.byte({s}, {i}), {wrong}) {{ refl(i64, {wrong}) }}"), "E2002");
        }
        let (decls, _, rc) = with_std(&format!("fn f() -> Eq(i64, Str.byte({s}, {i}), {b}) {{ refl(i64, {b}) }}")).unwrap();
        let wrong = map_terms(&decls[0], &mut |t| {
            rewrite(t, &mut |t| matches!(&**t, Term::Int { value, .. } if *value == b && b != i).then(|| int(b + 1)))
        });
        if b != i {
            assert_eq!(rc.clone().add(&wrong).expect_err("a wrong byte")[0].code, "E2602", "{s} {i}");
        }
    }
    // A function that goes through a literal computes, so a proof about it is `refl`.
    let count = "type Left { none, more(rest: Left) }
      fn count(ref s: Str, b: i64, i: i64, left: Left) -> i64 { match left { none => 0,
        more(rest) => if 0 <= i && i < Str.len(s) { (if s[i] == b { 1 } else { 0 }) + count(s, b, i + 1, rest) } else { 0 } } }
      fn four(n: Left) -> Left { Left.more(Left.more(Left.more(Left.more(n)))) }";
    let claim = |n: i64| format!("{count} fn f() -> Eq(i64, count(\"banana\", 'a', 0, four(four(Left.none))), {n}) {{ refl(i64, {n}) }}");
    both(&claim(3));
    rejected(&claim(2), "E2002");
    // Another text, another position: nothing is known.
    rejected("fn f(ref s: Str, ghost h: 0 < Str.len(s)) -> Eq(i64, Str.byte(s, 0), 97) { refl(i64, 97) }", "E2002");
    let any = "fn f(i: i64, ghost h: 0 <= i && i < 1)";
    rejected(&format!("{any} -> Eq(i64, Str.byte(\"a\", i), 97) {{ refl(i64, 97) }}"), "E2002");
}

/// With a false proof that a position is there, nothing is computed: not the byte of another position, and no panic.
#[test]
fn there_is_no_byte_outside_of_a_literal() {
    for i in ["-1", "3", "4294967296", "9223372036854775807", "-9223372036854775808"] {
        for b in [0, 97, 99] {
            let src = format!(
                "fn f(ghost lo: 0 <= {i}, ghost hi: {i} < Str.len(\"abc\")) -> Eq(i64, Str.byte(\"abc\", {i}, lo, hi), {b}) {{ refl(i64, {b}) }}"
            );
            rejected(&src, "E2002");
        }
    }
    let outside =
        "fn f(ghost lo: 0 <= 3, ghost hi: 3 < Str.len(\"abc\")) -> Eq(i64, Str.byte(\"abc\", 3, lo, hi), Str.byte(\"abc\", 3, lo, hi)) \
                   { refl(i64, Str.byte(\"abc\", 3, lo, hi)) }";
    let decls = both(outside);
    // The second checker by itself says nothing about such a byte either, neither 0 nor the last one.
    for b in [0, 99] {
        let wrong = map_terms(&decls[0], &mut |t| {
            // Each is the whole call with its four arguments, on the right of the equation and in its proof.
            let whole = |t: &TermRef| matches!(head_and_args(t), (h, n) if n == 4 && matches!(&*h, Term::Global { name, .. } if &**name == "Str.byte"));
            rewrite(t, &mut |t| match &**t {
                Term::Eq { ty, lhs, rhs, span } if whole(rhs) => {
                    Some(Rc::new(Term::Eq { ty: ty.clone(), lhs: lhs.clone(), rhs: int(b), span: *span }))
                }
                Term::Refl { ty, val, span } if whole(val) => Some(Rc::new(Term::Refl { ty: ty.clone(), val: int(b), span: *span })),
                _ => None,
            })
        });
        let (_, _, mut rc) = with_std("").unwrap();
        assert_eq!(rc.add(&wrong).expect_err("no byte is there")[0].code, "E2602", "{b}");
    }
}

fn head_and_args(t: &TermRef) -> (TermRef, usize) {
    match &**t {
        Term::App { fun, .. } => {
            let (h, n) = head_and_args(fun);
            (h, n + 1)
        }
        _ => (t.clone(), 0),
    }
}

/// `Str.byte` has four parameters for both checkers, two of them proofs that a program does not have when it runs, and only
/// lends the text.
#[test]
fn a_byte_takes_four_arguments() {
    let given = "(ref s: Str, i: i64, ghost lo: 0 <= i, ghost hi: i < Str.len(s))";
    let decls = both(&format!("fn f{given} -> i64 {{ Str.byte(s, i, lo, hi) }}"));
    both(&format!("fn f{given} -> i64 {{ Str.byte(s, i, lo, hi) + Str.byte(s, i, lo, hi) }}"));
    let owned = "(s: Str, i: i64, ghost lo: 0 <= i, ghost hi: i < Str.len(s))";
    // The text is still there afterwards, so somebody has to take it.
    rejected(&format!("fn f{owned} -> i64 {{ Str.byte(s, i, lo, hi) }}"), "E2503");
    both(&format!("fn f{owned} -> i64 {{ let b = Str.byte(s, i, lo, hi); let _ = Str.drop(s); b }}"));
    // A call without its proofs is a function, and no number.
    let short = map_terms(&decls[0], &mut |t| {
        rewrite(t, &mut |t| match &**t {
            Term::App { fun, .. } if head_and_args(t).1 == 4 => Some(match &**fun {
                Term::App { fun, .. } => fun.clone(),
                _ => fun.clone(),
            }),
            _ => None,
        })
    });
    let (_, _, mut rc) = with_std("").unwrap();
    assert!(rc.add(&short).is_err(), "two arguments");
}

/// `Str.byte` computes only when it is the builtin that reads strings.
#[test]
fn another_reader_of_the_name_does_not_compute() {
    const STR: &str = "builtin type Str : Own; builtin fn Str.len(ref s: Str) -> i64;\n";
    let claim = "fn f(ghost p: Bool, ghost q: Bool) -> Eq(i64, Str.byte(\"abc\", 1, p, q), 98) { refl(i64, 98) }".to_string();
    let files = |byte: &str, last: &str| [(format!("{STR}{byte}"), true), (last.to_string(), false)];
    let (right, _, rc) =
        elaborate(&files("builtin fn Str.byte(ref s: Str, i: i64, ghost p: Bool, ghost q: Bool) -> i64;", &claim)).unwrap();
    rc.clone().add(&right[0]).unwrap();
    for byte in [
        "fn Str.byte(ref s: Str, i: i64, ghost p: Bool, ghost q: Bool) -> i64 { 0 }",
        "axiom Str.byte: (s: Str, i: i64, p: Bool, q: Bool) -> i64;",
        "builtin fn Str.byte(ref s: Str, i: i64, ghost p: Bool, ghost q: Bool) -> Bool;",
        "type Two { two(n: i64) } builtin fn Str.byte(ref s: Str, i: Two, ghost p: Bool, ghost q: Bool) -> i64;",
        "builtin type Text : Own; builtin fn Str.byte(ref s: Text, i: i64, ghost p: Bool, ghost q: Bool) -> i64;",
    ] {
        let (_, mut env, mut rc) = elaborate(&files(byte, "")).unwrap_or_else(|e| panic!("{byte}: {e:?}"));
        assert!(env.check_decl(&right[0]).is_err(), "the kernel, with {byte}");
        assert!(rc.add(&right[0]).is_err(), "the second checker, with {byte}");
    }
}

const SHORT: &str = "ghost r: Eq(Bool, Str.len(a) < 1000 && Str.len(b) < 1000, true)";

#[test]
fn what_a_push_and_a_join_add() {
    for (left, right) in [
        ("Str.push(a, 65)", "Str.len(a) + 1"),
        ("Str.push(Str.push(Str.push(a, 65), 66), 67)", "Str.len(a) + 3"),
        ("Str.concat(a, b)", "Str.len(a) + Str.len(b)"),
        ("Str.concat(a, \"abc\")", "Str.len(a) + 3"),
        ("Str.push(Str.concat(Str.push(\"\", 65), \"abc\"), 66)", "5"),
        ("Str.concat(Str.concat(a, b), Str.push(b, 0))", "Str.len(a) + 2 * Str.len(b) + 1"),
    ] {
        both(&format!("fn f(ghost a: Str, ghost b: Str, {SHORT}) -> Eq(i64, Str.len({left}), {right}) {{ auto }}"));
        rejected(&format!("fn f(ghost a: Str, ghost b: Str, {SHORT}) -> Eq(i64, Str.len({left}), {right} + 1) {{ auto }}"), "E2035");
    }
    // What holds of every string, however long.
    both("fn f(ghost a: Str) -> Eq(Bool, Str.len(a) <= Str.len(Str.push(a, 65)) && 0 < Str.len(Str.push(a, 65)), true) { auto }");
    both("fn f(ghost a: Str, ghost b: Str) -> Eq(Bool, Str.len(b) <= Str.len(Str.concat(a, b)), true) { auto }");
}

/// A string may be 2^63 - 1 bytes long in a proof, so the laws may not say that it can grow.
#[test]
fn the_longest_string_does_not_grow() {
    const LONGEST: &str = "ghost let n: i64 = 9223372036854775807; ghost let s: Str = Bytes.to_str(n, Bytes.new(n, 0)); \
         ghost let l: Eq(i64, Str.len(s), n) = Bytes.to_str_len(n, Bytes.new(n, 0));";
    let d = rejected("fn f(ghost a: Str) -> Eq(i64, Str.len(Str.push(a, 65)), Str.len(a) + 1) { auto }", "E2035");
    assert!(d.contains("Str.len(a) = 9223372036854775807"), "{d}");
    both(&format!("fn f() -> Eq(i64, 1, 1) {{ {LONGEST} ghost let m: Eq(i64, Str.len(Str.push(s, 65)), n) = auto; refl(i64, 1) }}"));
    for says in [
        "",
        "ghost let a = Str.len_push(s, 65);",
        "ghost let a = Str.len_push(s, 65); ghost let b = Str.len_push(Str.push(s, 65), 65); ghost let c = Str.len_nonneg(Str.push(s, 65));",
        "ghost let a = Str.len_concat(s, s); ghost let b = Str.len_nonneg(Str.concat(s, s));",
        "ghost let a = Str.len_concat(s, \"a\"); ghost let b = Str.len_concat(\"a\", s); ghost let c = Str.len_push(Str.concat(\"a\", s), 0);",
        "ghost let a = Str.len_concat(Str.concat(s, s), Str.push(s, 65)); ghost let b = Str.len_concat(s, s);",
    ] {
        for absurd in ["Eq(Bool, true, false)", "Eq(i64, 0, 1)", "Eq(Bool, Str.len(Str.push(\"\", 65)) == 0, true)"] {
            rejected(&format!("fn f() -> {absurd} {{ {LONGEST} {says} auto }}"), "E2035");
        }
    }
}

/// `f_h` says what `f` is of a call of a function whose name ends with `h`.
#[test]
fn a_law_about_a_function_of_a_call_is_used_by_its_name() {
    const VEC: &str = "import \"std/vec.vow\";\nfn f(ghost T: Own, ghost v: vec.Vec(T), ghost x: T";
    both(&format!(
        "{VEC}, ghost r: Eq(Bool, vec.len(T, v) < 1000, true)) -> Eq(i64, vec.len(T, vec.push(T, v, x)), vec.len(T, v) + 1) {{ auto }}"
    ));
    both(&format!("{VEC}) -> Eq(i64, vec.len(T, vec.push(T, vec.new(T), x)), 1) {{ auto }}"));
    both(&format!(
        "{}, ghost r: Eq(Bool, 0 < vec.len(T, v), true)) -> Eq(i64, vec.len(T, vec.set(T, v, 0, x)), vec.len(T, v)) {{ auto }}",
        VEC.replace("T: Own", "T: Type")
    ));
    // Its condition has to hold.
    rejected(&format!("{VEC}) -> Eq(i64, vec.len(T, vec.push(T, v, x)), vec.len(T, v) + 1) {{ auto }}"), "E2035");
    // `L.back` takes a list apart onto another one: induction on `l` needs a statement about every list to put it onto.
    const SIZE: &str = "type L { nil, cons(n: i64, l: L) }
        fn size(l: L) -> i64 { match l { nil => 0, cons(n, r) => size(r) } }
        fn L.onto(l: L, on: L) -> L { match l { nil => on, cons(n, r) => L.onto(r, L.cons(n, on)) } }
        fn L.back(l: L) -> L { L.onto(l, L.nil) }
        fn onto_all(l: L, on: L) -> Eq(i64, size(L.onto(l, on)), size(on)) {
          match l { nil => auto, cons(n, r) => onto_all(r, L.cons(n, on)) }
        }";
    let law = "fn size_back(l: L) -> Eq(i64, size(L.back(l)), 0) { onto_all(l, L.nil) }";
    let goal = "fn f(ghost l: L) -> Eq(i64, size(L.back(l)), 0) { auto }";
    both(&format!("{SIZE} {law} {goal}"));
    rejected(&format!("{SIZE} {goal}"), "E2035");
    // Not one of another name, not one declared after the goal, and not one that needs more than facts.
    rejected(&format!("{SIZE} {} {goal}", law.replace("size_back", "turned")), "E2035");
    rejected(&format!("{SIZE} {goal} {law}"), "E2035");
    let more = "fn size_back(l: L, n: i64) -> Eq(i64, size(L.back(l)) * n, 0) { ghost let _ = turned(l); auto }";
    rejected(&format!("{SIZE} {} {more} {goal}", law.replace("size_back", "turned")), "E2035");
}

/// The second checker sees the law as a proof in the term, and rejects the term without it.
#[test]
fn the_second_checker_needs_the_law() {
    let decls = both(&format!("fn f(ghost a: Str, ghost b: Str, {SHORT}) -> Eq(i64, Str.len(Str.push(a, 65)), Str.len(a) + 1) {{ auto }}"));
    let (_, _, rc) = with_std("").unwrap();
    let mut dropped = 0;
    let bad = map_terms(&decls[0], &mut |t| {
        rewrite(t, &mut |t| match &**t {
            Term::Let { val, .. } => {
                let mut head = val.clone();
                while let Term::App { fun, .. } = &*head.clone() {
                    head = fun.clone();
                }
                let law = matches!(&*head, Term::Global { name, .. } if &**name == "Str.len_push");
                dropped += usize::from(law);
                // The same `let` of a proof that says nothing.
                law.then(|| {
                    let Term::Let { mult, name, body, run, span, .. } = &**t else { unreachable!() };
                    let truth = || common::terms::gl("Bool.true");
                    let ty = common::terms::mk(Term::Eq { ty: common::terms::gl("Bool"), lhs: truth(), rhs: truth(), span: *span });
                    let val = common::terms::mk(Term::Refl { ty: common::terms::gl("Bool"), val: truth(), span: *span });
                    common::terms::mk(Term::Let {
                        mult: *mult,
                        name: name.clone(),
                        ty: Some(ty),
                        val,
                        body: body.clone(),
                        run: *run,
                        span: *span,
                    })
                })
            }
            _ => None,
        })
    });
    assert_eq!(dropped, 1);
    let e = rc.clone().add(&bad).expect_err("no law");
    assert_eq!(e[0].code, "E2631", "{e:?}");
}

/// Equations between values of a type make terms that double with each one. The search for a law
/// about them stops before it has written out millions of nodes.
#[test]
fn equations_that_double_a_term_do_not_stop_the_search() {
    for (fields, levels) in [(4usize, 12usize), (30, 5)] {
        let own: Vec<String> = (0..fields).map(|i| format!("a{i}: Q")).collect();
        let xs: Vec<String> = (0..=levels).map(|i| format!("ghost x{i}: Q")).collect();
        let hs: Vec<String> =
            (0..levels).map(|i| format!("ghost h{i}: Eq(Q, x{i}, Q.q({}))", vec![format!("x{}", i + 1); fields].join(", "))).collect();
        let src = format!(
            "type Q : Own {{ e, q({}) }}
            fn g(ghost x: Q, n: i64) -> i64 decreases n {{ if n <= 0 {{ 1 }} else {{ g(x, n - 1) }} }}
            fn f({}, {}, ghost k: Eq(Bool, 0 <= g(x0, 1), true), ref s: Str) -> Eq(Bool, 0 <= Str.len(s), true) {{ auto }}",
            own.join(", "),
            xs.join(", "),
            hs.join(", ")
        );
        let start = std::time::Instant::now();
        both(&src);
        assert!(start.elapsed().as_secs() < 60, "{fields} fields, {levels} levels: {:?}", start.elapsed());
    }
}

/// An argument that a function uses twice is computed once, in both checkers. Without that these take
/// 2^60 steps, and a `let` of a value that stands in 2^60 places too.
#[test]
fn a_shared_argument_is_computed_once() {
    let types = "type N { z, s(n: N) }
      fn many(n: N, x: i64) -> i64 { match n { z => x, s(m) => many(m, x + x) } }
      fn six(n: N) -> N { N.s(N.s(N.s(N.s(N.s(N.s(n)))))) }
      fn sixty(u: Unit) -> N { six(six(six(six(six(six(six(six(six(six(N.z)))))))))) }
      type T { leaf, two(a: T, b: T) }
      fn grown(n: N, t: T) -> T { match n { z => t, s(m) => grown(m, T.two(t, t)) } }
      fn left(t: T) -> i64 { match t { leaf => 0, two(a, b) => left(a) + 1 } }";
    let sum = |n: i64| format!("{types} fn f(u: Unit) -> Eq(i64, many(sixty(u), 1), {n}) {{ match u {{ unit => refl(i64, {n}) }} }}");
    let closed = |e: &str, n: i64| format!("{types} fn f() -> Eq(i64, {e}, {n}) {{ refl(i64, {n}) }}");
    rejected(&sum(7), "E2002");
    for (e, n) in [
        ("many(sixty(Unit.unit), 1)", 1 << 60),
        ("left(grown(sixty(Unit.unit), T.leaf))", 60),
        ("{ let t = grown(sixty(Unit.unit), T.leaf); let u = T.two(t, t); left(u) + left(t) }", 121),
    ] {
        let decls = both(&closed(e, n));
        rejected(&closed(e, n - 1), "E2002");
        // The second checker says no by itself.
        let (_, _, mut rc) = with_std("").unwrap();
        let (last, before) = decls.split_last().unwrap();
        before.iter().for_each(|d| rc.add(d).unwrap());
        let wrong =
            map_terms(last, &mut |t| rewrite(t, &mut |t| matches!(&**t, Term::Int { value, .. } if *value == n).then(|| int(n + 1))));
        assert_eq!(rc.add(&wrong).expect_err("a wrong number")[0].code, "E2602", "{e}");
    }
}

/// `auto` proves by `refl` that a value is itself. The value can have a proof in it that needs a law, here that a vector has no
/// negative length: without the law in the term the second checker rejects what the first one accepts.
#[test]
fn a_proof_inside_of_a_value_keeps_its_law() {
    const AT: &str =
        "import \"std/vec.vow\";\nfn f(ghost T: Own, ghost v: vec.Vec(T), ghost i: i64, ghost lo: 0 <= i, ghost hi: i < vec.len(v) - 1";
    both(&format!("{AT}) -> Eq(T, vec.at(v, i), vec.at(v, i)) {{ auto }}"));
    both(&format!("{AT}, ghost le: (ref x: T, ref y: T) -> Bool, ghost h: le(vec.at(v, i), vec.at(v, i + 1))) -> Eq(T, vec.at(v, i), vec.at(v, i)) {{ auto }}"));
    rejected(&format!("{AT}) -> Eq(T, vec.at(v, i), vec.at(v, i + 1)) {{ auto }}"), "E2034");
    // So does one in the type of a `let` that says none: here `0 <= j` follows from the field `ok`.
    both(
        "import \"std/vec.vow\";
type Top(n: i64) { top(len: i64) where ok: 0 <= len && len <= n }
fn top(n: i64) -> Top(n) where 0 <= n decreases n { Top.top(0) }
fn same(ghost v: vec.Vec(i64), ghost j: i64, ghost hi: j < vec.len(v), ghost lo: 0 <= j) -> Eq(i64, vec.at(v, j), vec.at(v, j)) { auto }
fn use(ghost v: vec.Vec(i64), ghost j: i64, ghost lo: top(vec.len(v)).len <= j, ghost hi: j < vec.len(v)) -> Eq(i64, 0, 0) {
  ghost let z = same(v, j, hi, auto);
  auto
}",
    );
}
