//! Version 1 of the front end (LANGUAGE.md 3 to 6.1): every new production, loop
//! scoping and hoisting, imports and visibility across files, and `builtin`
//! declarations. The new error codes are covered in `errors.rs`.

mod common;
use common::*;
use std::collections::HashSet;
use vow_core::builtins::GlobalKind;
use vow_core::{Decl, Span, Term};
use vow_syntax::{import_section, imports, parse_file, Globals, Import, ParseOptions};

fn opts(visible: &HashSet<u32>) -> ParseOptions<'_> {
    ParseOptions { allow_builtin: false, visible: Some(visible) }
}

/// The printed body of `proc t(params) -> ret { body }` after the standard library.
fn pb(params: &str, ret: &str, body: &str) -> String {
    let printed = ok_std(&format!("proc p(x: i64) -> i64 {{ x }}\nproc t({params}) -> {ret} {{ {body} }}"));
    let line = printed.lines().last().unwrap_or_default();
    line[line.find(" = ").expect("body") + 3..].to_string()
}

// ---- lexer ----

#[test]
fn string_literal_escapes() {
    let src = r#"fn t() -> Str { "a\n\t\r\0\\\"\x41\xfF é" }"#;
    let decls = parse_std(src).unwrap_or_else(|d| panic!("{}", render(&d)));
    let Decl::Fn(f) = &decls[0] else { panic!("fn") };
    let Term::Str { bytes, span } = &*f.body else { panic!("str") };
    let mut expected = b"a\n\t\r\0\\\"A\xff ".to_vec();
    expected.extend_from_slice("é".as_bytes());
    assert_eq!(&**bytes, &expected[..]);
    let start = src.find('"').unwrap() as u32;
    assert_eq!(*span, Span::new(1, start, src.rfind('"').unwrap() as u32 + 1));
    // A character by its number is its UTF-8 bytes.
    let src = r#"fn t() -> Str { "\u{41}\u{e9}\u{0000E9}\u{d7ff}\u{e000}\u{fffd}\u{1F600}\u{10ffff}\u{0}" }"#;
    let decls = parse_std(src).unwrap_or_else(|d| panic!("{}", render(&d)));
    let Decl::Fn(f) = &decls[0] else { panic!("fn") };
    let Term::Str { bytes, .. } = &*f.body else { panic!("str") };
    assert_eq!(&**bytes, "Aéé\u{d7ff}\u{e000}\u{fffd}😀\u{10ffff}\0".as_bytes());
    assert_eq!(pb("", "Str", r#""""#), r#""""#);
    assert_eq!(pb("", "Str", r#""// not a comment""#), r#""// not a comment""#);
}

#[test]
fn new_keywords_are_not_identifiers() {
    for kw in ["Own", "ref", "loop", "continue", "break", "auto", "import", "extern", "export", "builtin", "decreases"] {
        let diags = errs(&format!("fn t({kw}: i64) -> i64 {{ 0 }}"));
        assert!(diags.iter().all(|d| d.code == "E0100"), "{kw}: {}", render(&diags));
        let diags = errs(&format!("fn {kw}() -> i64 {{ 0 }}"));
        assert!(diags.iter().all(|d| d.code == "E0100"), "{kw}: {}", render(&diags));
    }
    // Longer identifiers that start with a keyword are still identifiers.
    assert_eq!(ok("fn t(loops: i64, refs: i64, Owner: i64) -> i64 { loops }"), "fn t(loops: i64, refs: i64, Owner: i64) -> i64 = loops@2");
}

// ---- declarations ----

#[test]
fn own_types_and_sorts() {
    assert_eq!(ok("type L : Own { nil }"), "type L() : Own { nil }");
    assert_eq!(ok("type L : Own { nil, cons(h: i64, t: L) }"), "type L() : Own { nil | cons(h: i64, t: L) }");
    assert_eq!(ok("type T : Type(2) { a }"), "type T() : Type(2) { a }");
    assert_eq!(ok("fn t() -> Type(1) { Own }"), "fn t() -> Type(1) = Own");
    assert_eq!(ok("fn t(A: Own) -> Own -> Type(1) { fn(B: Own) => Own }"), "fn t(A: Own) -> (pi _: Own. Type(1)) = (lam B: Own. Own)");
}

#[test]
fn ref_export_and_decreases() {
    assert_eq!(
        ok_std("proc show(n: i64, ref s: Str, ghost g: i64) -> i64 { Str.len(s) }"),
        "proc show(n: i64, ref s: Str, ghost g: i64) -> i64 = (Str.len s@1)"
    );
    assert_eq!(
        ok("export fn add(a: i64, b: i64) -> i64 { a + b }\nexport proc main() -> i64 { add(1, 2) }"),
        "export fn add(a: i64, b: i64) -> i64 = (i64.add a@1 b@0)\nexport proc main() -> i64 = (add 1 2)"
    );
    assert_eq!(
        ok("fn down(n: i64, m: i64) -> i64 decreases n - m { 0 }"),
        "fn down(n: i64, m: i64) -> i64 decreases (i64.sub n@1 m@0) = 0"
    );
    assert_eq!(ok("export fn f(n: i64) -> i64 decreases n { 0 }"), "export fn f(n: i64) -> i64 decreases n@0 = 0");
}

#[test]
fn decreases_declares_unfold() {
    let mut g = Globals::with_builtins();
    let src = "fn f(a: i64, b: i64) -> i64 decreases a { 0 }
fn use_it(x: i64) -> Eq(i64, f(x, 1), 0) { f.unfold(x, 1) }";
    let decls = parse_file(&mut g, 3, src, &ParseOptions::default()).unwrap_or_else(|d| panic!("{}", render(&d)));
    assert_eq!(decl(&decls[1]), "fn use_it(x: i64) -> (Eq i64 (f x@0 1) 0) = (f.unfold x@0 1)");
    assert_eq!(g.kind("f.unfold"), Some(GlobalKind::Fn { params: 2 }));
    assert_eq!(g.file_of("f.unfold"), Some(3));
    // A user cannot declare it, before or after.
    let diags = errs("fn f(a: i64) -> i64 decreases a { 0 } fn f.unfold(a: i64) -> i64 { 0 }");
    assert_eq!(diags.iter().map(|d| d.code).collect::<Vec<_>>(), ["E1003"]);
    let src = "fn f.unfold(a: i64) -> i64 { 0 } fn f(a: i64) -> i64 decreases a + 1 { 0 }";
    let diags = errs(src);
    assert_eq!(diags.iter().map(|d| d.code).collect::<Vec<_>>(), ["E1003"]);
    let at = src.find("a + 1").unwrap() as u32;
    assert_eq!(diags[0].span, Span::new(0, at, at + 5));
    assert!(diags[0].message.contains("`f.unfold`"), "{}", diags[0].message);
    // The body cannot use its own lemma, and a fn without `decreases` has none.
    assert_eq!(codes("fn f(a: i64) -> i64 decreases a { f.unfold(a) }"), ["E1001"]);
    assert_eq!(codes("fn f(a: i64) -> i64 { 0 } fn g() -> i64 { f.unfold(1) }"), ["E1001"]);
    // A declaration that fails to parse after its measure still declares the lemma.
    let mut g = Globals::with_builtins();
    parse_file(&mut g, 0, "fn f(a: i64) -> i64 decreases a { a + }", &ParseOptions::default()).unwrap_err();
    assert_eq!(g.kind("f.unfold"), Some(GlobalKind::Fn { params: 1 }));
}

#[test]
fn extern_and_builtin_declarations() {
    assert_eq!(
        ok_std(r#"extern proc host.log(level: i64, ref msg: Str) -> Unit = "env" "log";"#),
        r#"extern proc host.log(level: i64, ref msg: Str) -> Unit = "env" "log""#
    );
    assert_eq!(ok_std(r#"extern proc now() -> i64 = "" "\x41";"#), r#"extern proc now() -> i64 = "" "A""#);
    let lib = ParseOptions { allow_builtin: true, visible: None };
    let mut g = Globals::with_builtins();
    let src = "builtin type Box(T: Type) : Own;
builtin type Flag : Type;
builtin fn Box.new(ghost T: Type, x: T) -> Box(T);
builtin proc Box.show(ghost T: Type, ref b: Box(T)) -> Unit;";
    let decls = parse_file(&mut g, 0, src, &lib).unwrap_or_else(|d| panic!("{}", render(&d)));
    let printed: Vec<String> = decls.iter().map(decl).collect();
    assert_eq!(
        printed,
        [
            "builtin type Box(T: Type(0)) : Own",
            "builtin type Flag() : Type(0)",
            "builtin fn Box.new(ghost T: Type(0), x: T@0) -> (Box T@1)",
            "builtin proc Box.show(ghost T: Type(0), ref b: (Box T@0)) -> Unit",
        ]
    );
    assert_eq!(g.kind("Box"), Some(GlobalKind::TypeConst { params: 1 }));
    assert_eq!(g.kind("Flag"), Some(GlobalKind::TypeConst { params: 0 }));
    assert_eq!(g.kind("Box.new"), Some(GlobalKind::Fn { params: 2 }));
    assert_eq!(g.kind("Box.show"), Some(GlobalKind::Proc { params: 2 }));
    // A builtin proc is a proc: it is hoisted.
    let user = "proc t() -> i64 { let b = Box.new(i64, 1); Box.show(i64, b) ; 0 }";
    let d = parse_file(&mut g, 1, user, &ParseOptions::default()).unwrap_or_else(|d| panic!("{}", render(&d)));
    assert_eq!(decl(&d[0]), "proc t() -> i64 = (let b = (Box.new i64 1). (let _ = (Box.show i64 b@0). 0))");
}

#[test]
fn builtin_rejected_outside_the_library() {
    for (src, name) in [("builtin type T : Own;", "T"), ("builtin fn f(x: i64) -> i64;", "f"), ("builtin proc p(x: i64) -> i64;", "p")] {
        let mut g = Globals::with_builtins();
        let diags = parse_file(&mut g, 0, src, &ParseOptions::default()).unwrap_err();
        assert_eq!(diags.len(), 1, "{src}: {}", render(&diags));
        assert_eq!(diags[0].code, "E1012");
        assert_eq!(diags[0].span, Span::new(0, 0, 7), "the keyword `builtin`");
        // The name is still registered so that later references do not cascade.
        assert!(g.kind(name).is_some(), "{src}");
    }
}

#[test]
fn std_builtins_parse_in_full() {
    let mut g = Globals::with_builtins();
    let lib = ParseOptions { allow_builtin: true, visible: None };
    let decls = parse_file(&mut g, 0, STD, &lib).unwrap_or_else(|d| panic!("{}", render(&d)));
    let count = |kind: fn(&Decl) -> bool| decls.iter().filter(|d| kind(d)).count();
    assert_eq!(count(|d| matches!(d, Decl::TypeConst(_))), 7);
    assert_eq!(count(|d| matches!(d, Decl::Extern(_))), 61);
    assert_eq!(count(|d| matches!(d, Decl::Axiom(_))), 16);
    assert_eq!(decls.len(), 156);
    for name in vow_core::builtins::BUILTINS.iter().map(|(n, _)| *n) {
        assert_eq!(g.file_of(name), None, "{name} stays a builtin");
    }
    for name in [
        vow_core::builtins::STR,
        vow_core::builtins::ARRAY,
        vow_core::builtins::ARRAY_NEW,
        vow_core::builtins::ARRAY_GET,
        vow_core::builtins::ARRAY_SET,
        vow_core::builtins::ARRAY_LEN,
        vow_core::builtins::ARRAY_DROP,
        vow_core::builtins::BYTES,
        vow_core::builtins::BYTES_NEW,
        vow_core::builtins::BYTES_GET,
        vow_core::builtins::BYTES_SET,
        vow_core::builtins::BYTES_LEN,
        vow_core::builtins::BYTES_DROP,
        vow_core::builtins::BYTES_TO_STR,
        vow_core::builtins::STR_TO_BYTES,
        vow_core::builtins::STR_LEN,
        vow_core::builtins::STR_BYTE,
        vow_core::builtins::STR_PUSH,
        vow_core::builtins::STR_CONCAT,
        vow_core::builtins::STR_EQ,
        vow_core::builtins::STR_CLONE,
        vow_core::builtins::STR_FROM_I64,
        vow_core::builtins::STR_DROP,
        vow_core::builtins::IO_PRINT_STR,
    ] {
        assert_eq!(g.file_of(name), Some(0), "{name} is declared by std/builtins.vow");
    }
    assert_eq!(g.kind("Array"), Some(GlobalKind::TypeConst { params: 2 }));
    assert_eq!(g.kind("Bytes"), Some(GlobalKind::TypeConst { params: 1 }));
    assert_eq!(g.kind("Str"), Some(GlobalKind::TypeConst { params: 0 }));
    assert_eq!(g.kind("io.print_str"), Some(GlobalKind::Proc { params: 1 }));
    let printed: Vec<String> = decls.iter().map(decl).collect();
    assert_eq!(printed[0], "builtin type Array(T: Type(0), n: i64) : Own");
    assert!(printed.contains(
        &"builtin fn Array.get(ghost T: Type(0), ghost n: i64, ref a: (Array T@1 n@0), i: i64, \
ghost lo: (Eq Bool (i64.le 0 i@0) Bool.true), ghost hi: (Eq Bool (i64.lt i@1 n@3) Bool.true)) -> T@5"
            .to_string()
    ));
    assert!(printed.contains(&"builtin proc io.print_str(ref s: Str) -> Unit".to_string()));
}

// ---- expressions ----

#[test]
fn auto_and_strings_in_expressions() {
    assert_eq!(pb("n: i64", "Eq(Bool, 0 <= n, true)", "auto"), "auto");
    assert_eq!(
        pb("ref s: Str", "i64", r#"let t = "x"; Str.eq(s, t); Str.drop(t); 0"#),
        r#"(let t = "x". (let _ = (Str.eq s@1 t@0). (let _ = (Str.drop t@1). 0)))"#
    );
}

#[test]
fn loop_scoping() {
    // Each init and the result type in the outer scope, each type in scope of the
    // earlier variables, the body in scope of all.
    assert_eq!(
        pb("n: i64", "i64", "loop (i: i64 = n, ghost h: Eq(Bool, i <= n, true) = auto, acc: i64 = n) -> i64 { break(acc + i) }"),
        "(loop (i: i64 = n@0, ghost h: (Eq Bool (i64.le i@0 n@1) Bool.true) = auto, acc: i64 = n@0) -> i64. \
(break (i64.add acc@0 i@2)))"
    );
}

#[test]
fn loop_init_cannot_see_loop_variables() {
    // `i` in the third init is not in scope (the param `j` is): an unknown name.
    assert_eq!(codes("proc t(j: i64) -> i64 { loop (i: i64 = 0, k: i64 = j, m: i64 = i) -> i64 { break(m) } }"), ["E1001"]);
    // The result type cannot see them either.
    assert_eq!(codes("proc t() -> i64 { loop (i: Type = i64) -> i { break(0) } }"), ["E1001"]);
}

#[test]
fn loop_de_bruijn() {
    // Dependent variable types and a ghost invariant.
    assert_eq!(
        pb(
            "n: i64",
            "i64",
            "loop (i: i64 = 0, ghost lo: Eq(Bool, 0 <= i, true) = auto, acc: i64 = 0) -> i64 { \
             if i < n with h { continue(i + 1, auto, acc + i) } else { break(acc) } }"
        ),
        "(loop (i: i64 = 0, ghost lo: (Eq Bool (i64.le 0 i@0) Bool.true) = auto, acc: i64 = 0) -> i64. \
(match (i64.lt i@2 n@3) with h | true => (continue (i64.add i@3 1) auto (i64.add acc@1 i@3)) | false => (break acc@1)))"
    );
    // Nested loops: the inner init sees the outer variables, `continue` in the inner body
    // has the inner arity, and the outer body continues after the inner loop.
    assert_eq!(
        pb(
            "n: i64",
            "i64",
            "loop (i: i64 = 0, total: i64 = 0) -> i64 { \
               if i < n { \
                 let row = loop (j: i64 = i, s: i64 = total) -> i64 { \
                   if j < n { continue(j + 1, s + j) } else { break(s) } }; \
                 continue(i + 1, row) \
               } else { break(total) } }"
        ),
        "(loop (i: i64 = 0, total: i64 = 0) -> i64. (match (i64.lt i@1 n@2) with _ | true => (let row = (loop (j: i64 = i@2, s: i64 = total@1) -> i64. (match (i64.lt j@1 n@5) with _ | true => (continue (i64.add j@2 1) (i64.add s@1 j@2)) | false => (break s@1))). (continue (i64.add i@3 1) row@0)) | false => (break total@1)))"
    );
    // Shadowing: a loop variable shadows a parameter, and an inner variable an outer one;
    // each init still sees the outer binding.
    assert_eq!(
        pb("x: i64", "i64", "loop (x: i64 = x + 1) -> i64 { let y = loop (x: i64 = x * 2) -> i64 { break(x) }; break(x + y) }"),
        "(loop (x: i64 = (i64.add x@0 1)) -> i64. (let y = (loop (x: i64 = (i64.mul x@0 2)) -> i64. (break x@0)). \
(break (i64.add x@1 y@0))))"
    );
    // A loop with no variables.
    assert_eq!(pb("", "i64", "loop () -> i64 { break(1) }"), "(loop () -> i64. (break 1))");
    assert_eq!(pb("", "i64", "loop () -> i64 { continue() }"), "(loop () -> i64. (continue))");
}

// ---- hoisting ----

#[test]
fn loops_hoisted_like_proc_calls() {
    let lp = "loop (i: i64 = 0) -> i64 { break(i) }";
    let core = "(loop (i: i64 = 0) -> i64. (break i@0))";
    // Tail position and the whole value of a `let` or a statement: in place.
    assert_eq!(pb("", "i64", lp), core);
    assert_eq!(pb("", "i64", &format!("let a = {lp}; a")), format!("(let a = {core}. a@0)"));
    assert_eq!(pb("", "i64", &format!("{lp}; 0")), format!("(let _ = {core}. 0)"));
    assert_eq!(pb("c: Bool", "i64", &format!("if c {{ {lp} }} else {{ 0 }}")), format!("(match c@0 with _ | true => {core} | false => 0)"));
    // Nested inside an expression: bound first, in left-to-right order with proc calls.
    assert_eq!(
        pb("", "i64", &format!("p(1) + {lp} + p(2)")),
        format!("(let t0 = (p 1). (let t1 = {core}. (let t2 = (p 2). (i64.add (i64.add t0@2 t1@1) t2@0))))")
    );
    assert_eq!(pb("", "i64", &format!("p({lp})")), format!("(let t0 = {core}. (p t0@0))"));
    assert_eq!(
        pb("", "i64", "match loop () -> Bool { break(true) } { true => 1, false => 0 }"),
        "(let t0 = (loop () -> Bool. (break Bool.true)). (match t0@0 with _ | true => 1 | false => 0))"
    );
    // A non-tail sequence point hoists within its own arm.
    assert_eq!(
        pb("c: Bool", "i64", &format!("let a = if c {{ {lp} }} else {{ 0 }}; a")),
        format!("(let a = (match c@0 with _ | true => (let t0 = {core}. t0@0) | false => 0). a@0)")
    );
    // A block containing a loop and nested in an expression is hoisted whole.
    assert_eq!(
        pb("", "i64", &format!("1 + {{ let z = 2; {lp} }}")),
        format!("(let t1 = (let z = 2. (let t0 = {core}. t0@0)). (i64.add 1 t1@0))")
    );
}

#[test]
fn hoisting_inside_loops() {
    // Initial values are evaluated before the loop, at the enclosing sequence point.
    assert_eq!(
        pb("", "i64", "loop (a: i64 = p(1), b: i64 = p(2) + 1) -> i64 { break(a + b) }"),
        "(let t0 = (p 1). (let t1 = (p 2). (loop (a: i64 = t0@1, b: i64 = (i64.add t1@0 1)) -> i64. \
(break (i64.add a@1 b@0)))))"
    );
    // The body is its own sequence point: statements keep their calls, and a proc call
    // inside `continue` or `break` is hoisted to just before it, inside its arm.
    assert_eq!(
        pb(
            "n: i64",
            "i64",
            "loop (i: i64 = 0) -> i64 { p(i); if i < n { continue(p(i) + 1) } else { break(p(i)) } }"
        ),
        "(loop (i: i64 = 0) -> i64. (let _ = (p i@0). (match (i64.lt i@1 n@2) with _ | true => (let t0 = (p i@2). (continue (i64.add t0@0 1))) | false => (let t1 = (p i@2). (break t1@0)))))"
    );
    // An inner loop in `break` is hoisted inside the outer body, not out of it.
    assert_eq!(
        pb("", "i64", "loop (i: i64 = 0) -> i64 { break(1 + loop (j: i64 = i) -> i64 { break(j) }) }"),
        "(loop (i: i64 = 0) -> i64. (let t0 = (loop (j: i64 = i@0) -> i64. (break j@0)). (break (i64.add 1 t0@0))))"
    );
    // A loop variable shadows a proc of the same name.
    assert_eq!(
        pb("", "i64", "loop (p: i64 -> i64 = fn(x: i64) => x) -> i64 { break(p(1) + 1) }"),
        "(loop (p: (pi _: i64. i64) = (lam x: i64. x@0)) -> i64. (break (i64.add (p@0 1) 1)))"
    );
    // Temporaries are numbered per declaration.
    let printed = ok_std("proc p(x: i64) -> i64 { x } proc a() -> i64 { p(1) + p(2) } proc b() -> i64 { p(3) + p(4) }");
    assert!(printed.ends_with("proc b() -> i64 = (let t0 = (p 3). (let t1 = (p 4). (i64.add t0@1 t1@0)))"), "{printed}");
}

#[test]
fn loops_forbidden_where_proc_calls_are() {
    let lp = "loop (i: i64 = 0) -> i64 { break(i) }";
    for src in [
        format!("fn t() -> i64 {{ {lp} }}"),
        format!("fn t() -> i64 {{ let a = {lp}; a }}"),
        format!("proc t() -> i64 {{ ghost let a = {lp}; 0 }}"),
        format!("proc t() -> i64 {{ let a: Eq(i64, {lp}, 0) = ?; 0 }}"),
        format!("proc t() -> i64 {{ let f = fn(x: i64) => {lp}; 0 }}"),
        format!("proc t(x: Eq(i64, {lp}, 0)) -> i64 {{ 0 }}"),
        format!("proc t() -> i64 {{ refl(i64, {lp}) }}"),
        format!("fn t(n: i64) -> i64 decreases {lp} {{ 0 }}"),
        format!("axiom a: Eq(i64, {lp}, 0);"),
        format!("type T {{ mk(x: Eq(i64, {lp}, 0)) }}"),
        // A ghost loop variable's value and the matching `continue` argument are ghost.
        format!("proc t() -> i64 {{ loop (ghost g: i64 = {lp}) -> i64 {{ break(0) }} }}"),
        "proc p(x: i64) -> i64 { x } proc t() -> i64 { loop (ghost g: i64 = p(1)) -> i64 { break(0) } }".to_string(),
        "proc p(x: i64) -> i64 { x } proc t() -> i64 { loop (a: i64 = 0, ghost g: i64 = 0) -> i64 { continue(p(1), p(2)) } }"
            .replace("continue(p(1), p(2))", "continue(0, p(2))"),
    ] {
        let diags = errs(&src);
        assert!(diags.len() == 1 && diags[0].code == "E1010", "{src}: {}", render(&diags));
    }
    let diags = errs(&format!("fn t() -> i64 {{ {lp} }}"));
    assert_eq!(diags[0].message, "loop not allowed in the body of a `fn`: expected a pure expression, found a `loop`");
    assert_eq!(diags[0].span, Span::new(0, 16, 20));
}

#[test]
fn continue_and_break_placement() {
    for src in [
        "proc t() -> i64 { continue(1) }",
        "proc t() -> i64 { break(1) }",
        "fn t() -> i64 { break(1) }",
        "proc t() -> i64 { loop (i: i64 = 0) -> i64 { let f = fn(x: i64) => continue(x); break(0) } }",
        "proc t() -> i64 { loop (i: i64 = 0) -> i64 { let f = fn(x: i64) => break(x); break(0) } }",
        // The initial values are outside the loop.
        "proc t() -> i64 { loop (i: i64 = break(0)) -> i64 { break(0) } }",
    ] {
        assert_eq!(codes(src), ["E1013"], "{src}");
    }
    let diags = errs("proc t() -> i64 { let f = fn(x: i64) => x; continue(1) }");
    assert!(diags[0].message.contains("outside any loop"), "{}", diags[0].message);
    // An inner loop's init refers to the outer loop.
    assert_eq!(
        pb("", "i64", "loop (i: i64 = 0) -> i64 { loop (j: i64 = continue(1)) -> i64 { break(j) } }"),
        "(loop (i: i64 = 0) -> i64. (loop (j: i64 = (continue 1)) -> i64. (break j@0)))"
    );
    for src in [
        "proc t() -> i64 { loop (i: i64 = 0) -> i64 { continue() } }",
        "proc t() -> i64 { loop (i: i64 = 0) -> i64 { continue(1, 2) } }",
        "proc t() -> i64 { loop (i: i64 = 0, j: i64 = 0) -> i64 { loop (k: i64 = 0) -> i64 { continue(1, 2) } } }",
    ] {
        assert_eq!(codes(src), ["E1014"], "{src}");
    }
    let diags = errs("proc t() -> i64 { loop (i: i64 = 0) -> i64 { continue(1, 2) } }");
    assert_eq!(diags[0].message, "wrong number of arguments to `continue`: expected 1, one per variable of the innermost loop, found 2");
}

// ---- imports and visibility ----

#[test]
fn imports_api() {
    let src = "// header\nimport \"a.vow\";\nimport \"dir/b.vow\" ;\nfn f() -> i64 { $ }";
    let found = imports(4, src).unwrap_or_else(|d| panic!("{}", render(&d)));
    let at = |n: &str| src.find(n).unwrap() as u32;
    assert_eq!(
        found,
        [
            Import { path: "a.vow".into(), span: Span::new(4, at("\"a.vow"), at("\"a.vow") + 7) },
            Import { path: "dir/b.vow".into(), span: Span::new(4, at("\"dir"), at("\"dir") + 11) },
        ]
    );
    // The lexer error in the body is left to `parse_file`.
    assert_eq!(codes(src), ["E0001"]);
    assert_eq!(imports(0, "fn f() -> i64 { 0 }"), Ok(Vec::new()));
    assert_eq!(imports(0, ""), Ok(Vec::new()));
    // Escapes are decoded.
    assert_eq!(imports(0, r#"import "\x61.vow";"#).unwrap()[0].path, "a.vow");
    // Errors in the import section.
    let e = |src: &str| imports(0, src).unwrap_err().iter().map(|d| d.code).collect::<Vec<_>>();
    assert_eq!(e("import a.vow;"), ["E0100"]);
    assert_eq!(e("import \"a.vow\""), ["E0100"]);
    assert_eq!(e("import \"a.vow\" fn f() -> i64 { 0 }"), ["E0100"]);
    assert_eq!(e("import \"a\\q.vow\"; import \"b.vow\";"), ["E0006"]);
    assert_eq!(e("import \"a.vow"), ["E0004"]);
    assert_eq!(e("import \"\\xff.vow\";"), ["E0108"]);
    // Recovery: a broken import does not hide the next one.
    let diags = imports(0, "import 1; import \"b.vow\";").unwrap_err();
    assert_eq!(diags.len(), 1);
    // An import after a declaration is not an import; `parse_file` rejects it.
    let src = "fn f() -> i64 { 0 }\nimport \"a.vow\";";
    assert_eq!(imports(0, src), Ok(Vec::new()));
    assert_eq!(codes(src), ["E0107"]);
    // `parse_file` accepts the imports at the top and ignores them.
    assert_eq!(ok("import \"a.vow\"; import \"b.vow\"; fn f() -> i64 { 0 }"), "fn f() -> i64 = 0");
}

/// Whole names only; in a comment it counts.
#[test]
fn the_interfaces_of_the_operators_are_found_in_a_text() {
    let named = |src: &str| vow_syntax::names_operators(src, false).map(|at| src[at].to_string());
    for (src, name) in [
        ("where T: std.Ord {", "std.Ord"),
        ("std.not(std.Equal.eq(a, b))", "std.Equal"),
        ("std.Mul", "std.Mul"),
        ("// std.Show", "std.Show"),
        ("where T: std . Ord {", "std . Ord"),
        ("std\n  .Add", "std\n  .Add"),
    ] {
        assert_eq!(named(src).as_deref(), Some(name), "{src}");
    }
    for src in
        ["", "std.", "std.Order", "my.std.Ord", "xstd.Ord", "std.Ord_x", "Ord", "std.ord", "é.std.Ord", "std.é", "std Ord", "std . x.Ord"]
    {
        assert_eq!(named(src), None, "{src}");
    }
}

/// A call of a function of the library that can take an instance, with few enough arguments, asks for the same module. A
/// file of the library does not ask for it by the declaration of such a function, nor by a comment.
#[test]
fn calls_that_take_an_instance_are_found_in_a_text() {
    let named = |src: &str, library| vow_syntax::names_operators(src, library).map(|at| src[at].to_string());
    for src in [
        "sort.vec(v)",
        "sort.vec(T, v)",
        "é sort.vec\n (f(a, b, c))",
        "sort.vec(my.Vec(T), v)",
        "sort.vec(",
        "sort.vec(\")\", // ,\n)",
        "fn sort.vec(v)",
        "sort.vec(fnord)",
    ] {
        assert_eq!(named(src, false).as_deref(), Some("sort.vec"), "{src}");
        assert_eq!(named(src, true).as_deref(), Some("sort.vec"), "{src}");
    }
    for src in [
        "sort.vec",
        "sort.vec v",
        "sort.vec(T, v, le)",
        "sort.vec(v, le)",
        "sort.vec(v, fn(a, b) => a)",
        "sort.vec(T, fn (a) => a)",
        "my.sort.vec(v)",
        "sort.vecs(v)",
    ] {
        assert_eq!(named(src, false), None, "{src}");
    }
    for (src, in_library) in [
        ("le: L by std.Ord.le", None),
        ("le: L by\n  std.Ord.le", None),
        ("// std.Ord, sort.vec(v)", None),
        ("rugby std.Ord", Some("std.Ord")),
        ("le: L by std.Ord.le) where T: std.Show {", Some("std.Show")),
    ] {
        assert!(named(src, false).is_some(), "{src}");
        assert_eq!(named(src, true).as_deref(), in_library, "{src}");
    }
}

#[test]
fn the_import_section_is_what_the_imports_are() {
    let long = format!("// {}\nimport \"a.vow\"; // b\nfn f", "x\n// ".repeat(900));
    let cases = [
        ("// a\nimport \"a;.vow\"; // b\nimport \"b.vow\";\nfn f", "// a\nimport \"a;.vow\"; // b\nimport \"b.vow\";"),
        // A `;` and quotes in a comment inside an import.
        ("import // x; y\n\"a.vow\";\nfn f", "import // x; y\n\"a.vow\";"),
        ("import // it's \"\n\"a.vow\" // ;\n;\nfn f", "import // it's \"\n\"a.vow\" // ;\n;"),
        ("import \"a\\\";.vow\"; fn f", "import \"a\\\";.vow\";"),
        ("fn f() -> i64 { 1 }\nimport \"a.vow\";", ""),
        ("important \"a.vow\";", ""),
        ("import \"a.vow\"\nfn f", "import \"a.vow\""),
        ("import \"a.vow\"; $ fn f", "import \"a.vow\";"),
        ("import \"a.vow\" $; fn f", "import \"a.vow\" $;"),
        ("", ""),
        ("// x", ""),
        (" ", ""),
        (&long, long.strip_suffix(" // b\nfn f").expect("its end")),
    ];
    for (src, section) in cases {
        assert_eq!(import_section(src), section, "{src}");
    }
}

const BASE: &str = "type Shape { dot, box(w: i64) } fn Shape.size(s: Shape) -> i64 { 0 } proc base.say(x: i64) -> i64 { x }";

#[test]
fn two_files() {
    let mut g = Globals::with_builtins();
    let none: HashSet<u32> = HashSet::new();
    parse_file(&mut g, 0, BASE, &opts(&none)).unwrap_or_else(|d| panic!("{}", render(&d)));
    assert_eq!(g.file_of("Shape.box"), Some(0));
    assert_eq!(g.file_of("i64.add"), None);
    let vis: HashSet<u32> = [0].into();
    let d = parse_file(&mut g, 1, "proc main() -> i64 { base.say(Shape.size(Shape.box(2))) }", &opts(&vis))
        .unwrap_or_else(|d| panic!("{}", render(&d)));
    assert_eq!(decl(&d[0]), "proc main() -> i64 = (base.say (Shape.size (Shape.box 2)))");
    // `None` means every file parsed so far.
    parse_file(&mut g.clone(), 2, "fn f() -> Shape { Shape.dot }", &ParseOptions::default()).unwrap_or_else(|d| panic!("{}", render(&d)));
}

#[test]
fn not_visible() {
    let mut g = Globals::with_builtins();
    parse_file(&mut g, 0, BASE, &ParseOptions::default()).unwrap();
    let none: HashSet<u32> = HashSet::new();
    let user = "fn f(s: Shape) -> i64 { 0 }";
    let diags = parse_file(&mut g.clone(), 1, user, &opts(&none)).unwrap_err();
    assert_eq!(diags.len(), 1);
    assert_eq!(diags[0].code, "E1015");
    assert_eq!(
        diags[0].message,
        "`Shape` is declared in a file that is not imported: expected a name from this file, an \
imported file or the standard library, found `Shape`"
    );
    assert_eq!(diags[0].span, Span::new(1, 8, 13));
    assert_eq!(g.file_of("Shape"), Some(0), "the driver names the file to import");
    // Calls, constructors and procs are hidden the same way, with no follow-on errors.
    for src in [
        "fn f() -> i64 { Shape.size(Shape.dot) }",
        "proc f() -> i64 { base.say(1) + base.say(2) }",
        "proc f() -> i64 { base.say }",
        "fn f() -> Shape { Shape.box(1)(2) }",
    ] {
        let diags = parse_file(&mut g.clone(), 1, src, &opts(&none)).unwrap_err();
        assert!(diags.iter().all(|d| d.code == "E1015"), "{src}: {}", render(&diags));
    }
    // The builtin table is always visible, and so is the file's own declarations.
    parse_file(&mut g.clone(), 1, "fn f(x: i64) -> Bool { x < 1 } fn g() -> Bool { f(1) }", &opts(&none))
        .unwrap_or_else(|d| panic!("{}", render(&d)));
    // A hidden name cannot be redeclared.
    let diags = parse_file(&mut g.clone(), 1, "type Shape { s }", &opts(&none)).unwrap_err();
    assert_eq!(diags.iter().map(|d| d.code).collect::<Vec<_>>(), ["E1003"]);
    // A local of the same name shadows the hidden global.
    parse_file(&mut g.clone(), 1, "fn f(Shape: i64) -> i64 { Shape }", &opts(&none)).unwrap_or_else(|d| panic!("{}", render(&d)));
}

#[test]
fn three_files_with_a_transitive_import() {
    // c imports b, b imports a: c may use a's declarations, b's and its own.
    let mut g = Globals::with_builtins();
    let empty: HashSet<u32> = HashSet::new();
    parse_file(&mut g, 10, "fn a.one() -> i64 { 1 }", &opts(&empty)).unwrap();
    let b_vis: HashSet<u32> = [10].into();
    parse_file(&mut g, 11, "fn b.two() -> i64 { a.one() + a.one() }", &opts(&b_vis)).unwrap();
    let c_vis: HashSet<u32> = [10, 11].into();
    let d = parse_file(&mut g, 12, "fn c.three() -> i64 { b.two() + a.one() }", &opts(&c_vis)).unwrap_or_else(|d| panic!("{}", render(&d)));
    assert_eq!(decl(&d[0]), "fn c.three() -> i64 = (i64.add b.two a.one)");
    // A sibling that imports only a cannot see b or c.
    let d_vis: HashSet<u32> = [10].into();
    let diags = parse_file(&mut g.clone(), 13, "fn d() -> i64 { b.two() + c.three() + a.one() }", &opts(&d_vis)).unwrap_err();
    assert_eq!(diags.iter().map(|d| d.code).collect::<Vec<_>>(), ["E1015", "E1015"]);
    assert_eq!(g.file_of("c.three"), Some(12));
}

// ---- spans ----

#[test]
fn loop_spans() {
    let src = "proc t(n: i64) -> i64 { loop (i: i64 = 0, ghost h: Eq(Bool, 0 <= i, true) = auto) -> i64 { continue(i + 1, auto) } }";
    let decls = parse_std(src).unwrap_or_else(|d| panic!("{}", render(&d)));
    let Decl::Fn(f) = &decls[0] else { panic!("fn") };
    let Term::Loop { vars, ret, body, span, .. } = &*f.body else { panic!("loop") };
    let at = |n: &str| src.find(n).unwrap() as u32;
    let whole = |n: &str| Span::new(1, at(n), at(n) + n.len() as u32);
    assert_eq!(*span, Span::new(1, at("loop"), src.len() as u32 - 2));
    assert_eq!(vars[0].span, whole("i: i64 = 0"));
    assert_eq!(vars[1].span, whole("ghost h: Eq(Bool, 0 <= i, true) = auto"));
    assert_eq!(vars[1].init.span(), whole("auto"));
    let arrow = src.rfind("-> i64 {").unwrap() as u32;
    assert_eq!(ret.span(), Span::new(1, arrow + 3, arrow + 6));
    let Term::Continue { args, span } = &**body else { panic!("continue") };
    assert_eq!(*span, whole("continue(i + 1, auto)"));
    assert_eq!(args[0].span(), whole("i + 1"));
}
