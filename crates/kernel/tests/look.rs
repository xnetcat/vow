//! What `Env::look` tells about a place, and that it changes nothing.

use vow_core::{Decl, Span};
use vow_kernel::{with_big_stack, Env, Look};
use vow_syntax::{parse_file, Globals, ParseOptions};

fn parse(src: &str) -> Vec<Decl> {
    parse_file(&mut Globals::with_builtins(), 0, src, &ParseOptions::default()).unwrap_or_else(|e| panic!("{e:?}"))
}

/// What is known at the text between the `«»` of the last declaration, whatever the errors are.
fn look(src: &str) -> Look {
    try_look(src).expect("a term there")
}

fn try_look(src: &str) -> Option<Look> {
    let (start, end) = (src.find('«').expect("«"), src.find('»').expect("»") - '«'.len_utf8());
    let plain = src.replace(['«', '»'], "");
    with_big_stack(|| {
        let decls = parse(&plain);
        let mut env = Env::new();
        for d in &decls[..decls.len() - 1] {
            env.check_decl(d).unwrap_or_else(|e| panic!("{e:?}"));
        }
        let last = decls.last()?;
        let seen = env.look(last, Span { file: 0, start: start as u32, end: end as u32 });
        assert!(last.names().all(|n| !env.is_checked(n) && env.decl(n).is_none()) && !env.has_errors());
        seen
    })
}

fn types(l: &Look) -> Vec<&str> {
    l.types.iter().map(|t| t.text.as_str()).collect()
}

fn scope(l: &Look) -> Vec<String> {
    l.scope.iter().map(|v| format!("{:?} {}: {}", v.mult, v.name, v.ty.text)).collect()
}

const PAIR: &str = "type Pair { pair(a: i64, b: Inner) }\n";
const INNER: &str = "type Inner { inner(c: Bool) }\n";

#[test]
fn a_hole_has_a_goal_and_a_scope() {
    let l = look("fn f(n: i64, ghost h: Eq(Bool, 0 < n, true)) -> Eq(Bool, 0 <= n, true) { let m = n + 1; «?» }");
    assert_eq!(l.goal.as_ref().map(|g| g.text.as_str()), Some("Eq(Bool, 0 <= n, true)"));
    assert_eq!(scope(&l), ["Many n: i64", "Ghost h: Eq(Bool, 0 < n, true)", "Many m: i64"]);
    assert!(l.types.is_empty());
}

#[test]
fn a_path_has_the_type_of_each_step() {
    let l = look(&format!("{INNER}{PAIR}fn f(p: Pair) -> Bool {{ «p.b.c» }}"));
    assert_eq!(types(&l), ["Pair", "Inner", "Bool"]);
    let data: Vec<Option<&str>> = l.types.iter().map(|t| t.data.as_deref()).collect();
    assert_eq!(data, [Some("Pair"), Some("Inner"), Some("Bool")]);
    // A field that is not there leaves the types up to it.
    let l = look(&format!("{INNER}{PAIR}fn f(p: Pair) -> Bool {{ «p.b.d» }}"));
    assert_eq!(types(&l), ["Pair", "Inner"]);
}

#[test]
fn what_comes_after_an_error_is_looked_at() {
    // A value of the wrong type, with and without the type it should have.
    for (value, m) in [(": i64 = n(1)", "Many m: i64"), ("= g(true)", "Many m: i64"), ("= n(1)", "Many m: ?")] {
        let l = look(&format!("fn g(n: i64) -> i64 {{ n }}\nfn f(n: i64) -> Bool {{ let m{value}; let k = 0; «k» < 3 }}"));
        assert_eq!(types(&l), ["i64"]);
        assert_eq!(scope(&l), ["Many n: i64", m, "Many k: i64"]);
    }
    // An argument, and an initial value of a loop.
    let l = look("fn g(a: i64, b: i64) -> i64 { a }\nfn f(n: i64) -> i64 { g(true, «n») }");
    assert_eq!(types(&l), ["i64"]);
    let l =
        look("proc f(n: i64) -> i64 { loop (i: i64 = true, s: i64 = 0) -> i64 { if i < n { continue(true, «s») } else { break(s) } } }");
    assert_eq!((types(&l), l.goal.as_ref().map(|g| g.text.as_str())), (vec!["i64"], Some("i64")));
}

#[test]
fn the_arguments_of_a_hole_are_looked_at() {
    let l = look("fn f(n: i64) -> Bool { let m = ?(true, «n»); let k = 0; k < 3 }");
    assert_eq!(types(&l), ["i64"]);
    assert!(l.goal.is_none());
    let l = look("fn f(n: i64) -> Bool { let m = ?(true, n); let k = 0; «k» < 3 }");
    assert_eq!(types(&l), ["i64"]);
    assert_eq!(scope(&l), ["Many n: i64", "Many m: ?", "Many k: i64"]);
}

#[test]
fn the_smallest_term_around_the_place_counts() {
    let l = look("fn f(n: i64) -> i64 { n «+» 1 }");
    assert_eq!(types(&l), ["i64"]);
    assert_eq!(l.span, Span { file: 0, start: 22, end: 27 });
    // The type of a binder, looked at from where it is in scope.
    let l = look("fn f(n: i64) -> i64 { match n < 0 { true => «0», false => n } }");
    assert_eq!(types(&l), ["i64"]);
    assert!(try_look("fn «f»(n: i64) -> i64 { n }").is_none());
}

#[test]
fn a_law_that_auto_tries_is_not_the_place() {
    // The proof that `auto` builds has the span of the `auto`.
    let l = look(
        "fn size(n: i64) -> i64 decreases n { if 0 < n { size(n - 1) } else { 0 } }\n\
         axiom size_nonneg: (n: i64) -> Eq(Bool, 0 <= size(n), true);\n\
         fn f(k: i64) -> Eq(Bool, -1 < size(k), true) { «auto» }",
    );
    assert_eq!(l.goal.map(|g| g.text).as_deref(), Some("Eq(Bool, -1 < size(k), true)"));
    assert_eq!(l.scope.len(), 1);
}

/// Each member of a group is looked at, whatever is wrong with the others.
#[test]
fn a_place_in_a_group() {
    let group = |first: &str, second: &str| {
        format!("type Out {{ out(n: i64) }}\nrec {{\n  proc a(k: i64) -> Out {{ {first} }}\n  proc b(m: i64) -> Out {{ {second} }}\n}}")
    };
    let l = look(&group("let r = «b(k)»; r", "a(true)"));
    assert_eq!((types(&l), scope(&l)), (vec!["Out"], vec!["Many k: i64".to_string()]));
    let l = look(&group("a(true)", "let r = a(m); «?»"));
    assert_eq!(l.goal.as_ref().map(|g| g.text.as_str()), Some("Out"));
    assert_eq!(scope(&l), ["Many m: i64", "Many r: Out"]);
}

#[test]
fn builtins_without_a_declaration_have_types() {
    let all = Env::primitives();
    let find = |n: &str| all.iter().find(|p| p.0 == n).map(|p| p.1.as_str());
    assert_eq!(find("i64.add"), Some("i64 -> i64 -> i64"));
    assert_eq!(find("io.print_i64"), Some("i64 -> Unit"));
    assert_eq!((find("Bool"), find("Bool.true"), find("std.max")), (Some("Type"), Some("Bool"), None));
}

/// Whatever is looked at, the environment and later checks are the same as without looking.
#[test]
fn looking_changes_nothing() {
    let files = ["nat", "eq", "bounded", "fib", "light", "misc"];
    let group = "rec {\n  proc a(k: i64) -> i64 { if k < 1 { 0 } else { b(k - 1) } }\n  proc b(k: i64) -> i64 { a(true) }\n}\nproc c() -> i64 { let x = a(2); b(x) }\n";
    with_big_stack(|| {
        let fixture =
            |f| std::fs::read_to_string(format!("{}/../syntax/tests/fixtures/{f}.vow", env!("CARGO_MANIFEST_DIR"))).expect("a fixture");
        for src in files.map(fixture).into_iter().chain([group.to_string()]) {
            let (mut plain, mut looked) = (Env::new(), Env::new());
            for d in parse(&src) {
                let span = d.span();
                let mut found = 0;
                for at in (span.start..span.end).step_by(7) {
                    found += usize::from(looked.look(&d, Span { start: at, end: at + 1, ..span }).is_some());
                }
                assert!(found > 0 || d.fns().next().is_none(), "nothing in {}", d.name());
                let (a, b) = (plain.check_decl(&d), looked.check_decl(&d));
                assert_eq!(format!("{a:?}"), format!("{b:?}"));
            }
        }
    });
}
