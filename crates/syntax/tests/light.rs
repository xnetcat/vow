//! The short forms of LANGUAGE.md 3.7 as far as the parser completes them: each is the same core
//! term as the long form, and what a call leaves out is decided by counting.

mod common;
use common::*;

use vow_core::Span;
use vow_syntax::{item_spans, parse_file, parse_file_changing, Globals, ParseOptions, Wanted};

/// Both texts are the same declarations.
#[track_caller]
fn same(short: &str, long: &str) {
    assert_eq!(ok_std(short), ok_std(long), "{short}");
}

/// The only diagnostic of `src`: its code, the text it points at and the message.
#[track_caller]
fn one(src: &str) -> (&'static str, String, String) {
    let d = errs_std(src);
    assert_eq!(d.len(), 1, "{src}\n{}", render(&d));
    (d[0].code, src[d[0].span.start as usize..d[0].span.end as usize].to_string(), format!("{} {}", d[0].message, d[0].notes.join(" ")))
}

const F: &str = "fn even(n: i64) -> Bool { n == 0 }\n";

#[test]
fn a_condition_is_the_proposition_that_it_holds() {
    for (short, long) in [
        ("0 <= n", "Eq(Bool, 0 <= n, true)"),
        ("0 <= n && n < 9", "Eq(Bool, 0 <= n && n < 9, true)"),
        ("n < 1 || b", "Eq(Bool, n < 1 || b, true)"),
        ("!b", "Eq(Bool, !b, true)"),
        ("!(n == 1)", "Eq(Bool, !(n == 1), true)"),
        ("n + 1 != 2 * n", "Eq(Bool, n + 1 != 2 * n, true)"),
        ("even(n)", "Eq(Bool, even(n), true)"),
        ("(even(n))", "Eq(Bool, even(n), true)"),
        ("even(n) == b", "Eq(Bool, even(n) == b, true)"),
        ("x <. 1.0", "Eq(Bool, x <. 1.0, true)"),
        ("i64.lt(n, 2)", "Eq(Bool, i64.lt(n, 2), true)"),
        ("b", "Eq(Bool, b, true)"),
        ("p(n)", "Eq(Bool, p(n), true)"),
        ("true", "Eq(Bool, true, true)"),
        ("Eq(Bool, b, true)", "Eq(Bool, b, true)"),
    ] {
        if !short.contains("==") || !short.ends_with('b') {
            // Wherever a type is written.
            let params = "n: i64, b: Bool, x: f64, p: (n: i64) -> Bool";
            for place in [
                "fn t(PARAMS, ghost h: T) -> i64 { 0 }",
                "fn t(PARAMS, ghost h: T) -> T { h }",
                "proc t(PARAMS) -> i64 { ghost let h: T = auto; 0 }",
                "proc t(PARAMS) -> i64 { loop (i: i64 = 0, ghost h: T = auto) -> i64 { break(i) } }",
                "fn t(PARAMS) -> (ghost h: T) -> T { fn(ghost h: T) => h }",
                "fn t(PARAMS) -> Type { T -> T }",
                "type t(ghost n: i64, ghost b: Bool, ghost x: f64, ghost p: (n: i64) -> Bool) { mk(ghost h: T, i: i64) }",
                "proc t(PARAMS, f: proc(x: i64) -> T) -> i64 { 0 }",
            ] {
                let text =
                    |ty: &str| format!("{F}{}", place.replace("PARAMS", params).replace('T', &format!("({ty})")).replace("(Bool)", "Bool"));
                // `Type` has a `T`, too.
                let text = |ty: &str| text(ty).replace(&format!("({ty})ype"), "Type");
                same(&text(short), &text(long));
            }
        }
    }
    // Without brackets, too: a condition ends where a type does.
    same(
        "fn t(n: i64, ghost h: 0 <= n) -> n < n + 1 { h }",
        "fn t(n: i64, ghost h: Eq(Bool, 0 <= n, true)) -> Eq(Bool, n < n + 1, true) { h }",
    );
    same(
        "axiom a : (n: i64, ghost h: 0 <= n) -> 0 <= n + 1;",
        "axiom a : (n: i64, ghost h: Eq(Bool, 0 <= n, true)) -> Eq(Bool, 0 <= n + 1, true);",
    );
}

/// Only the form of the text and the declared result of a function count, and what a name means here.
#[test]
fn what_is_no_condition_stays_a_type() {
    let types = "fn A(n: i64) -> Type { i64 }\ntype even { mk }\n";
    same(&format!("{types}fn t(x: A(1), y: even) -> i64 {{ 0 }}"), &format!("{types}fn t(x: (A(1)), y: (even)) -> i64 {{ 0 }}"));
    // A function that waits for arguments is no `Bool`, and neither is a variable that hides one.
    assert!(!ok_std(&format!("{F}fn t(ghost h: even) -> i64 {{ 0 }}")).contains("Eq"));
    assert!(!ok_std(&format!("{F}fn t(ghost even: i64 -> Type, ghost h: even(1)) -> i64 {{ 0 }}")).contains("Eq"));
    assert!(!ok_std("fn t(ghost b: Type, ghost h: b) -> i64 { 0 }").contains("Eq"));
    // An ordinary place: `0 <= n` is a `Bool`.
    assert!(!ok_std("fn t(n: i64) -> Bool { let b: Bool = 0 <= n; b }").contains("Eq"));
}

#[test]
fn where_adds_ghost_parameters() {
    same("fn t(n: i64) -> i64 where 0 <= n { n }", "fn t(n: i64, ghost _: Eq(Bool, 0 <= n, true)) -> i64 { n }");
    same(
        "fn t(n: i64) -> Eq(Bool, 0 <= n, true) where lo: 0 <= n, n < 9, Eq(i64, n, 3), { lo }",
        "fn t(n: i64, ghost lo: Eq(Bool, 0 <= n, true), ghost _: Eq(Bool, n < 9, true), ghost _: Eq(i64, n, 3)) -> Eq(Bool, 0 <= n, true) { lo }",
    );
    // A later condition can mention the proof of an earlier one, as parameters can.
    same(
        "fn t(n: i64) -> i64 where a: 0 <= n, Eq(Bool, 0 <= n, true) { n }",
        "fn t(n: i64, ghost a: Eq(Bool, 0 <= n, true), ghost _: Eq(Bool, 0 <= n, true)) -> i64 { n }",
    );
    // A comma in front of what follows on the conditions. `ends` alone is a name.
    for (with, without) in [
        ("proc t(n: i64) -> i64 where 0 <= n, ends by n { n }", "proc t(n: i64) -> i64 where 0 <= n ends by n { n }"),
        ("proc t(n: i64) -> i64 where 0 <= n, ends { n }", "proc t(n: i64) -> i64 where 0 <= n ends { n }"),
        ("proc t(n: i64) -> i64 where 0 <= n, forever { n }", "proc t(n: i64) -> i64 where 0 <= n forever { n }"),
        (
            "proc t() -> i64 { loop (i: i64 = 9) -> i64 where 0 <= i, ends by i { break(i) } }",
            "proc t() -> i64 { loop (i: i64 = 9) -> i64 where 0 <= i ends by i { break(i) } }",
        ),
        (
            "proc t() -> i64 { loop (i: i64 = 9) -> i64 where 0 <= i, forever { continue(i) } }",
            "proc t() -> i64 { loop (i: i64 = 9) -> i64 where 0 <= i forever { continue(i) } }",
        ),
        (
            "fn t(ends: i64) -> i64 where 0 <= ends, ends < 9 { ends }",
            "fn t(ends: i64, ghost _: Eq(Bool, 0 <= ends, true), ghost _: Eq(Bool, ends < 9, true)) -> i64 { ends }",
        ),
    ] {
        same(with, without);
    }
    same("fn t() -> i64 where 1 < 2 { 1 }", "fn t(ghost _: Eq(Bool, 1 < 2, true)) -> i64 { 1 }");
    same(
        "fn t(n: i64) -> i64 where 0 <= n decreases n { if 0 < n { t(n - 1) } else { 0 } }",
        "fn t(n: i64, ghost _: Eq(Bool, 0 <= n, true)) -> i64 decreases n { if 0 < n { t(n - 1, auto) } else { 0 } }",
    );
    same("proc t(n: i64) where 0 <= n {}", "proc t(n: i64, ghost _: Eq(Bool, 0 <= n, true)) -> Unit { Unit.unit }");
    same(
        "proc t(f: proc(i: i64) -> i64 where 0 <= i) -> i64 { f(1, auto) }",
        "proc t(f: proc(i: i64, ghost _: Eq(Bool, 0 <= i, true)) -> i64) -> i64 { f(1, auto) }",
    );
    same(
        "proc t(f: proc(i: i64) where c: 0 <= i) -> i64 { 0 }",
        "proc t(f: proc(i: i64, ghost c: Eq(Bool, 0 <= i, true)) -> Unit) -> i64 { 0 }",
    );
    same(
        "type T { a(n: i64) where 0 <= n, b, c where ok: 1 < 2 }",
        "type T { a(n: i64, ghost _: Eq(Bool, 0 <= n, true)), b, c(ghost ok: Eq(Bool, 1 < 2, true)) }",
    );
    same(
        "proc t() -> i64 { loop (i: i64 = 0) -> i64 where 0 <= i, i < 9 { if i < 5 { continue(i + 1) } else { break(i) } } }",
        "proc t() -> i64 { loop (i: i64 = 0, ghost _: Eq(Bool, 0 <= i, true) = auto, ghost _: Eq(Bool, i < 9, true) = auto) -> i64 { if i < 5 { continue(i + 1, auto, auto) } else { break(i) } } }",
    );
    same(
        "fn t() -> i64 { loop () -> i64 where 1 < 2 { break(1) } }".replace("fn", "proc").as_str(),
        "proc t() -> i64 { loop (ghost _: Eq(Bool, 1 < 2, true) = auto) -> i64 { break(1) } }",
    );
}

/// `where` is a word only after what it belongs to.
#[test]
fn where_is_a_name_elsewhere() {
    same(
        "fn t(where: i64) -> i64 { let where = where + 1; where }",
        "fn t(w: i64) -> i64 { let w = w + 1; w }".replace('w', "where").as_str(),
    );
    assert_eq!(ok_std("fn where(n: i64) -> i64 { n } proc t(where: i64) -> i64 where where < 1 { where }").lines().count(), 2);
    assert_eq!(ok_std("type where { where(where: i64) where where < 1 }").lines().count(), 1);
}

#[test]
fn a_condition_has_no_name_that_a_program_can_use() {
    let (code, at, _) = one("fn t(n: i64) -> i64 where 0 <= n { _ }");
    assert_eq!((code, at.as_str()), ("E1002", "_"));
    // The field of an unnamed condition cannot be taken either.
    assert_eq!(one("type T { mk(n: i64) where 0 <= n } fn t(x: T) -> i64 { x._ }").0, "E1002");
    assert_eq!(one("type T { mk(n: i64) where 0 <= n } fn u(x: T) -> T { x } fn t(x: T) -> i64 { u(x)._ }").0, "E1002");
}

#[test]
fn a_where_that_is_no_condition_is_refused() {
    for (src, code, found) in [
        ("fn t(n: i64) -> i64 where i64 { n }", "E1071", "i64"),
        ("fn t(n: i64) -> i64 where (x: i64) -> 0 <= x { n }", "E1071", "(x: i64) -> 0 <= x"),
        ("fn t(n: i64) -> i64 where Eq(Str, \"\", \"\") { n }", "E1071", "Eq(Str, \"\", \"\")"),
        ("type T { a(n: i64, ok: Bool) where 0 <= n, ok }", "E1072", "ok"),
        ("extern proc t(n: i64) -> i64 where 0 <= n = \"m\" \"n\";", "E0100", "where"),
        ("fn t(n: i64) -> i64 where { n }", "E0100", "{"),
        ("fn t(n: i64) -> i64 where ok: { n }", "E0100", "{"),
        ("proc t() -> i64 { loop () -> i64 where { break(1) } }", "E0100", "{"),
    ] {
        let (c, at, _) = one(src);
        assert_eq!((c, at.as_str()), (code, found), "{src}");
    }
    for (more, wanted) in [("n < 9", "E1072"), ("1 < n", "E0100"), ("m < 9", "E0100")] {
        let (code, _, message) = one(&format!("type T {{ a(n: i64) where 0 <= n, {more} }}"));
        assert!(code == wanted && message.contains("join several with `&&`"), "{message}");
    }
    let (_, _, message) = one("type T { a(n: i64) where 0 <= n, b(m: 1 2) }");
    assert!(!message.contains("join several"), "{message}");
}

const G: &str = "type Box(ghost n: i64) { mk(i: i64) }
fn get(ghost T: Own, ghost n: i64, ref a: Array(T, n), i: i64, ghost lo: 0 <= i, ghost hi: i < n) -> i64 { 0 }
fn of(ghost n: i64, i: i64) -> Box(n) { Box.mk(n, i) }
fn twice(ghost n: i64, b: Box(2 * n)) -> i64 { 0 }
fn made(n: i64, i: i64) -> Box(n) { Box.mk(n, i) }
fn both(ghost n: i64, b: Box(n), ghost m: i64, c: Box(m)) -> i64 { 0 }
fn as_type(ghost T: Type, T2: Type, x: T, y: T2) -> i64 { 0 }
fn sized(n: i64, b: Box(n)) -> i64 { n }\n";

/// The last declaration, with a `_` for each argument that is left out.
fn body(call: &str) -> String {
    let printed = ok_std(&format!("{G}fn t(ref a: Array(i64, 3), b: Box(3)) -> i64 {{ {call} }}"));
    let line = printed.lines().last().unwrap_or_default().to_string();
    line[line.find(" = ").expect("a body") + 3..].to_string()
}

#[test]
fn counting_says_what_a_call_leaves_out() {
    for (call, core) in [
        ("get(i64, 3, a, 1, auto, auto)", "(get i64 3 a@1 1 auto auto)"),
        ("get(i64, 3, a, 1)", "(get i64 3 a@1 1 auto auto)"),
        ("get(a, 1)", "(get _ _ a@1 1 auto auto)"),
        // One fact is given: these are the last three of a call without the first ones.
        ("get(a, 1, auto)", "(get _ _ a@1 1 auto auto)"),
        // A type first: this call waits for the rest.
        ("get(i64, 3)", "(get i64 3)"),
        ("get(i64)", "(get i64)"),
        ("get(a)", "(get a@1)"),
        // The result says what `n` is, but only for a ghost one.
        ("of(1)", "(of _ 1)"),
        ("made(1)", "(made 1)"),
        ("Box.mk(1)", "(Box.mk _ 1)"),
        // `2 * n` does not say what `n` is.
        ("twice(b)", "(twice b@0)"),
        // Only from the start, and as many as possible.
        ("both(b, 3, b)", "(both _ b@0 3 b@0)"),
        ("both(3, b, b)", "(both _ 3 b@0 b@0)"),
        ("as_type(i64, 1, 2)", "(as_type i64 1 2)"),
        ("as_type(1, 2)", "(as_type _ _ 1 2)"),
        // A size that is there at run time is left out like any other.
        ("sized(b)", "(sized _ b@0)"),
        ("sized(3, b)", "(sized 3 b@0)"),
        ("sized(3)", "(sized _ 3)"),
        // Two lists of arguments are what they say.
        ("get(a, 1)(auto)", "(get a@1 1 auto)"),
        ("Array.get(a, 1)", "(Array.get _ _ a@1 1 auto auto)"),
    ] {
        assert_eq!(body(call), core, "{call}");
    }
    // A variable hides the function.
    let printed = ok_std(&format!("{G}fn t(sized: Box(3) -> i64, b: Box(3)) -> i64 {{ sized(b) }}"));
    assert!(printed.ends_with("(sized@1 b@0)"), "{printed}");
}

/// A `fn` that gives a type another name shows what that type shows, and one that hides a parameter does not.
#[test]
fn another_name_of_a_type_shows_the_same() {
    const NAMES: &str = "type Two(A: Type, n: i64) { two(a: A) }\nfn Named(A: Type) -> Type { Two(A, 3) }\n\
        fn Outer(A: Type) -> Type { Named(Named(A)) }\nfn Twice(n: i64) -> Type { Two(i64, 2 * n) }\nfn Lost(A: Type) -> Type { Two(i64, 3) }\n\
        fn named(ghost A: Type, x: Named(A)) -> i64 { 0 }\nfn outer(ghost A: Type, x: Outer(A)) -> i64 { 0 }\n\
        fn twice(ghost n: i64, x: Twice(n)) -> i64 { 0 }\nfn lost(ghost A: Type, x: Lost(A)) -> i64 { 0 }\nfn made(ghost A: Type) -> Named(A) { ? }\n";
    for (call, core) in [
        ("named(x)", "(named _ x@0)"),
        ("named(i64, x)", "(named i64 x@0)"),
        ("named(i64)", "(named i64)"),
        ("outer(x)", "(outer _ x@0)"),
        ("twice(x)", "(twice x@0)"),
        ("lost(x)", "(lost x@0)"),
        ("made()", "(made _)"),
    ] {
        let printed = ok_std(&format!("{NAMES}fn t(x: i64) -> i64 {{ {call} }}"));
        let line = printed.lines().last().unwrap_or_default().to_string();
        assert_eq!(&line[line.find(" = ").expect("a body") + 3..], core, "{call}");
    }
}

/// A condition shows what the equation that it stands for shows, in a parameter and in the result.
#[test]
fn counting_does_not_depend_on_how_a_condition_is_written() {
    for (short, long) in [("b", "Eq(Bool, b, true)"), ("0 <= n", "Eq(Bool, 0 <= n, true)")] {
        for f in [
            "fn f(ghost n: i64, ghost b: Bool, ghost h: C) -> C { h }",
            "fn f(ghost b: Bool, ghost n: i64, ghost h: C) -> C { h }",
            "fn f(ghost b: Bool, n: i64, ghost g: C -> i64) -> i64 { n }",
            "fn f(ghost b: Bool, ghost h: C, n: i64) -> i64 { n }",
        ] {
            for args in ["", "auto", "1", "1, auto", "true, 1", "1, true, auto"] {
                let text = |c: &str| format!("{} fn t() -> i64 {{ let x = f({args}); 0 }}", f.replace('C', c));
                let printed = |src: &str| {
                    parse_std(src)
                        .map(|d| d.iter().map(decl).collect::<Vec<_>>())
                        .map_err(|d| d.into_iter().map(|d| d.code).collect::<Vec<_>>())
                };
                assert_eq!(printed(&text(short)), printed(&text(long)), "{f} {args}");
            }
        }
    }
}

/// Every way to give `k` of `n` arguments has one meaning, whatever the declaration: what the
/// fast count says is what the rule of LANGUAGE.md 3.7 says when it is read word for word.
#[test]
fn the_count_is_the_rule() {
    // Parameters `a`, `b`, .. whose types mention some of those before them.
    let mut r = 12345u64;
    let mut next = |n: u64| {
        r = r.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (r >> 33) % n
    };
    for _ in 0..400 {
        let n = 1 + next(5) as usize;
        let name = |i: usize| (b'a' + i as u8) as char;
        let mut params = Vec::new();
        // Of each: its text, whether it is ghost, what it shows and whether it is a type.
        let mut info: Vec<(bool, Vec<usize>, bool)> = Vec::new();
        for i in 0..n {
            let ghost = next(2) == 0;
            let of = (0..i).filter(|_| next(3) == 0).collect::<Vec<_>>();
            let (ty, shows, sort) = match (of.first(), next(4)) {
                (Some(j), 0) => (format!("Pair({}, i64)", name(*j)), vec![*j], false),
                (Some(j), 1) => (format!("Pair(id({}), i64)", name(*j)), vec![], false),
                (Some(j), _) => {
                    (format!("Pair(i64, {}) -> Pair({}, i64)", name(*j), name(of[of.len() - 1])), vec![*j, of[of.len() - 1]], false)
                }
                (None, 0) => ("Type".to_string(), vec![], true),
                (None, _) => ("i64".to_string(), vec![], false),
            };
            params.push(format!("{}{}: {ty}", if ghost { "ghost " } else { "" }, name(i)));
            info.push((ghost, shows, sort));
        }
        let result = (next(2) == 0).then(|| next(n as u64) as usize);
        let ret = result.map_or("i64".to_string(), |i| format!("Pair({}, i64)", name(i)));
        // The most first ones that follow: tried from the longest.
        let follows = |i: usize, m: usize| info[m..].iter().any(|(_, shows, _)| shows.contains(&i)) || (info[i].0 && result == Some(i));
        let first = (1..=n).rev().find(|m| !info[*m..].iter().any(|x| x.2) && (0..*m).all(|i| follows(i, *m))).unwrap_or(0);
        for given in 0..=n {
            // No parameter here is a fact.
            let want = if first > 0 && given + first == n { first } else { 0 };
            if given + want == 0 {
                continue;
            }
            let args = vec!["1"; given].join(", ");
            let src = format!("type Pair(ghost a: i64, ghost b: i64) {{ mk }}\nfn id(ghost a: i64) -> i64 {{ 0 }}\nfn f({}) -> {ret} {{ 0 }}\nfn t() -> i64 {{ f({args}) }}", params.join(", "));
            let printed = ok(&src);
            let left = printed.lines().last().unwrap_or_default().matches(" _").count();
            assert_eq!(left, want, "{src}");
        }
    }
}

#[test]
fn procs_without_a_result_give_a_unit() {
    same("proc t(s: Str) { Str.drop(s) }", "proc t(s: Str) -> Unit { Str.drop(s) }");
    same("extern proc t(n: i64) = \"m\" \"n\";", "extern proc t(n: i64) -> Unit = \"m\" \"n\";");
    same("proc t(f: proc(n: i64)) { f(1) }", "proc t(f: proc(n: i64) -> Unit) -> Unit { f(1) }");
    same(
        "rec { proc a(n: i64) { b(n) } proc b(n: i64) { a(n) } }",
        "rec { proc a(n: i64) -> Unit { b(n) } proc b(n: i64) -> Unit { a(n) } }",
    );
    // `Unit` is the type of the language, whatever the names here mean.
    assert!(ok_std("proc t(Unit: i64) { true }").contains("-> Unit ="));
    assert_eq!(one("fn t(n: i64) { n }").0, "E0100");
}

#[test]
fn main_without_a_result_has_the_code_0() {
    let done = "let _: Unit = io.print_i64(2); 0";
    same("proc main() { io.print_i64(1); io.print_i64(2) }", &format!("proc main() -> i64 {{ io.print_i64(1); {done} }}"));
    same("proc main() { io.print_i64(1); }", "proc main() -> i64 { io.print_i64(1); 0 }");
    same("proc main() {}", "proc main() -> i64 { 0 }");
    // A `let` with a pattern: the rest is in its arm, and the others end the program, too.
    let ty = "type T { a(n: i64), b, c }\nfn x() -> T { T.b }\n";
    same(
        &format!("{ty}proc main() {{ let a(n) = x() else {{ b => {{}}, c => {{ io.print_i64(3); }} }}; io.print_i64(n); }}"),
        &format!("{ty}proc main() -> i64 {{ let a(n) = x() else {{ b => 0, c => {{ io.print_i64(3); 0 }} }}; io.print_i64(n); 0 }}"),
    );
    same(
        &format!("{ty}proc main() {{ let a(n) = x() else {{ b => {{}}, c => io.print_i64(3) }}; io.print_i64(2) }}"),
        &format!("{ty}proc main() -> i64 {{ let a(n) = x() else {{ b => 0, c => {{ let _: Unit = io.print_i64(3); 0 }} }}; {done} }}"),
    );
    // Any other proc is what it says.
    assert!(ok_std("proc mains() { io.print_i64(1); }").contains("-> Unit"));
}

#[test]
fn texts_with_values() {
    let t = |e: &str| {
        let printed = ok_std(&format!("proc t(n: i64, s: Str) -> i64 {{ let x = {e}; 0 }}"));
        let from = printed.find("let x = ").expect("a let") + 8;
        printed[from..printed.len() - 4].to_string()
    };
    assert_eq!(t(r#"$"a {n} b""#), r#"(Show (Show "a " n@1) " b")"#);
    assert_eq!(t(r#"$"{n}{s}""#), r#"(Show (Show "" n@1) s@0)"#);
    assert_eq!(t(r#"$"{ n + 1 }\n""#), r#"(Show (Show "" (i64.add n@1 1)) "\n")"#);
    // Braces, and a text without values.
    assert_eq!(t(r#"$"{{{n}}}""#), r#"(Show (Show "{" n@1) "}")"#);
    assert_eq!(t(r#"$"{{}} \x7b\u{7d}""#), r#""{} {}""#);
    // A value is any expression, with strings, blocks and texts in it.
    assert_eq!(t(r#"$"{if n < 1 { "{" } else { "}" }}""#).matches('"').count(), 6);
    assert_eq!(t(r#"$"a{$"b{n}"}c""#), r#"(Show (Show "a" (Show "b" n@1)) "c")"#);
    // Without the `$` nothing changes.
    assert_eq!(t(r#""{n}""#), r#""{n}""#);
}

/// A text says whether its file sees what the library has for an `f64`, not a function of the program
/// with that name nor one that the file does not import.
#[test]
fn texts_know_whether_there_is_one_of_a_float() {
    let float = "fn float.push(s: Str, x: f64) -> Str { s }";
    let of = |library: bool, sees: bool| {
        let mut globals = Globals::with_builtins();
        let builtins = "builtin type Str : Own; builtin type f64 : Type;";
        for (file, src, allow_builtin) in [(0, builtins, true), (1, float, library)] {
            parse_file(&mut globals, file, src, &ParseOptions { allow_builtin, visible: None }).expect(src);
        }
        let visible = if sees { [0, 1].into() } else { [0].into() };
        let decls = parse_file(
            &mut globals,
            2,
            "fn t(x: f64) -> Str { $\"{x}\" }",
            &ParseOptions { allow_builtin: false, visible: Some(&visible) },
        );
        decl(&decls.expect("parses")[0]).contains("ShowAll")
    };
    assert_eq!([of(true, true), of(true, false), of(false, true)], [true, false, false]);
}

#[test]
fn numbers_in_hexadecimal() {
    same(
        "fn t() -> i64 { 0xff + 0x7fff_ffff_ffff_ffff + -0x10 + 0xDEAD_beef }",
        "fn t() -> i64 { 255 + 9223372036854775807 + -16 + 3735928559 }",
    );
    same("fn t() -> i64 { -0x8000_0000_0000_0000 }", "fn t() -> i64 { -9223372036854775808 }");
}

#[test]
fn elements_by_number() {
    let printed = ok_std("fn t(ref a: Array(i64, 3), i: i64) -> i64 { a[i][a[0]] + a[i + 1] }");
    assert!(printed.ends_with("(i64.add (At (At a@1 i@0) (At a@1 0)) (At a@1 (i64.add i@0 1)))"), "{printed}");
}

/// The places of declarations: a type with its `derive`, and a group as one.
#[test]
fn the_places_of_declarations() {
    let src = "import \"a.vow\";\n// c\nexport fn f() -> i64 { 1 }\ntype T { a } derive (show, eq)\nrec { proc a() { b() } proc b() { a() } }\nproc main() {}";
    let texts: Vec<&str> = item_spans(0, src).expect("it parses").iter().map(|s| &src[s.start as usize..s.end as usize]).collect();
    assert_eq!(
        texts,
        ["export fn f() -> i64 { 1 }", "type T { a } derive (show, eq)", "rec { proc a() { b() } proc b() { a() } }", "proc main() {}"]
    );
    assert!(item_spans(0, "fn f(").is_err());
}

/// What the text could leave out is noted only on request, and lies in the text.
#[test]
fn changes_are_in_the_text() {
    let src = "proc t(n: i64, ghost h: Eq(Bool, 0 <= n, true)) -> Unit { io.print_str(\"a\\n\") }";
    let changes = |wanted| parse_file_changing(&mut std_globals(), 1, src, &ParseOptions::default(), wanted).expect("it parses").1;
    assert!(changes(Wanted::Nothing).is_empty());
    let all: Vec<Span> = [Wanted::Forms, Wanted::Arguments, Wanted::Parameters, Wanted::Full]
        .into_iter()
        .flat_map(changes)
        .flat_map(|c| c.edits)
        .map(|e| e.span)
        .collect();
    assert!(all.len() >= 6 && all.iter().all(|s| s.start <= s.end && src.get(s.start as usize..s.end as usize).is_some()), "{all:?}");
    let _ = Globals::with_builtins();
}
