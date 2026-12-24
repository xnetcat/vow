//! Every grammar production, the desugarings of section 3.6 other than hoisting, name
//! resolution and de Bruijn indices.

mod common;
use common::*;
use vow_core::{Decl, Span, Term};
use vow_syntax::{parse_file, Globals, ParseOptions};

const NAT: &str = "type Nat { zero, succ(n: Nat) }";
const PAIR: &str = "type Pair(A: Type, B: Type) { mk(fst: A, snd: B) }";

fn body(params: &str, ret: &str, b: &str) -> String {
    fn_body(&format!("{NAT}\n{PAIR}"), params, ret, b)
}

// ---- declarations ----

#[test]
fn data_declarations() {
    assert_eq!(ok(NAT), "type Nat() : Type(0) { zero | succ(n: Nat) }");
    assert_eq!(
        ok("type Pair(A: Type, B: Type,) : Type(1) { mk(fst: A, ghost snd: B,), }"),
        "type Pair(A: Type(0), B: Type(0)) : Type(1) { mk(fst: A@1, ghost snd: B@1) }"
    );
    assert_eq!(ok("type Empty {}"), "type Empty() : Type(0) {  }");
    assert_eq!(ok("type U : Type { u, }"), "type U() : Type(0) { u }");
    // Fields see the parameters and earlier fields.
    assert_eq!(
        ok("type Sig(A: Type) { mk(x: A, p: Eq(A, x, x)) }"),
        "type Sig(A: Type(0)) : Type(0) { mk(x: A@0, p: (Eq A@1 x@0 x@0)) }"
    );
    // A dotted type name and its constructors.
    let src = "type a.B { c } fn t() -> a.B { a.B.c }";
    assert_eq!(ok(src), "type a.B() : Type(0) { c }\nfn t() -> a.B = a.B.c");
}

#[test]
fn fn_proc_axiom_declarations() {
    assert_eq!(
        ok("fn id(ghost A: Type, x: A,) -> A { x }"),
        "fn id(ghost A: Type(0), x: A@0) -> A@1 = x@0"
    );
    assert_eq!(ok("proc main() -> i64 { 0 }"), "proc main() -> i64 = 0");
    assert_eq!(
        ok("axiom ax: (x: i64) -> Eq(i64, x, x);"),
        "axiom ax : (pi x: i64. (Eq i64 x@0 x@0))"
    );
    assert_eq!(
        ok("fn i64.double(x: i64) -> i64 { x + x }"),
        "fn i64.double(x: i64) -> i64 = (i64.add x@0 x@0)"
    );
    // Comments are ignored.
    assert_eq!(
        ok("// c\nfn f() -> i64 { // c\n 1 } // c"),
        "fn f() -> i64 = 1"
    );
}

/// The members of a group are written as they are outside of one, and see each other.
#[test]
fn groups() {
    let decls = "proc a(n: i64) -> i64 { b(n) }\nproc b(n: i64) -> i64 { a(n) }";
    assert_eq!(ok(&format!("rec {{ {decls} }}")), "rec { proc a(n: i64) -> i64 = (b n@0) proc b(n: i64) -> i64 = (a n@0) }");
    let src = "rec { export proc a() -> i64 { a() } } proc c() -> i64 { a() }";
    assert_eq!(ok(src), "rec { export proc a() -> i64 = a }\nproc c() -> i64 = a");
    // `rec` is a name like any other, also where a group could start.
    ok("fn rec(n: i64) -> i64 { n } proc f(rec: i64) -> i64 { let rec = rec; rec } rec { proc g() -> i64 { rec(1) } }");
    ok("type rec { mk } proc f(rec: rec) -> i64 { match rec { mk => 1 } } rec { proc rec2() -> i64 { 1 } }");
}

#[test]
fn own_name_in_scope() {
    assert_eq!(
        last(&format!("{NAT} fn spin(n: Nat) -> Nat {{ spin(n) }}")),
        "fn spin(n: Nat) -> Nat = (spin n@0)"
    );
    assert_eq!(
        ok("proc forever() -> i64 { forever() }"),
        "proc forever() -> i64 = forever"
    );
}

// ---- literals, names, universes, holes ----

#[test]
fn literals_and_atoms() {
    let p = "a: i64";
    assert_eq!(body(p, "i64", "1_000_000"), "1000000");
    assert_eq!(body(p, "i64", "007"), "7");
    assert_eq!(body(p, "i64", "9223372036854775807"), "9223372036854775807");
    assert_eq!(
        body(p, "i64", "-9223372036854775808"),
        "-9223372036854775808"
    );
    assert_eq!(body(p, "i64", "-5"), "-5");
    assert_eq!(body(p, "i64", "- 5"), "-5");
    assert_eq!(body(p, "i64", "-(5)"), "(i64.sub 0 5)");
    assert_eq!(body(p, "i64", "- -5"), "(i64.sub 0 -5)");
    assert_eq!(body(p, "i64", "-a"), "(i64.sub 0 a@0)");
    assert_eq!(body(p, "Bool", "true"), "Bool.true");
    assert_eq!(body(p, "Bool", "false"), "Bool.false");
    assert_eq!(body(p, "Unit", "Unit.unit"), "Unit.unit");
    assert_eq!(body(p, "Unit", ""), "Unit.unit");
    assert_eq!(body(p, "Unit", "let y = a;"), body(p, "Unit", "let y = a; Unit.unit"));
    assert_eq!(body(p, "Type(1)", "Type"), "Type(0)");
    assert_eq!(body(p, "Type(8)", "Type(7)"), "Type(7)");
    assert_eq!(body(p, "i64", "?"), "?");
    assert_eq!(body(p, "Type", "i64"), "i64");
    assert_eq!(body(p, "Nat", "Nat.zero"), "Nat.zero");
}

#[test]
fn operators() {
    let p = "a: i64, b: i64, c: i64";
    assert_eq!(
        body(p, "i64", "a + b + c"),
        "(i64.add (i64.add a@2 b@1) c@0)"
    );
    assert_eq!(
        body(p, "i64", "a - b - c"),
        "(i64.sub (i64.sub a@2 b@1) c@0)"
    );
    assert_eq!(
        body(p, "i64", "a * b * c"),
        "(i64.mul (i64.mul a@2 b@1) c@0)"
    );
    assert_eq!(body(p, "Bool", "a == b"), "(i64.eq a@2 b@1)");
    assert_eq!(body(p, "Bool", "a < b"), "(i64.lt a@2 b@1)");
    assert_eq!(body(p, "Bool", "a <= b"), "(i64.le a@2 b@1)");
    assert_eq!(body(p, "Bool", "a > b"), "(i64.lt b@1 a@2)");
    assert_eq!(body(p, "Bool", "a >= b"), "(i64.le b@1 a@2)");
    assert_eq!(
        body(p, "i64", "a + (b * c)"),
        "(i64.add a@2 (i64.mul b@1 c@0))"
    );
    assert_eq!(
        body(p, "i64", "(a + b) * c"),
        "(i64.mul (i64.add a@2 b@1) c@0)"
    );
    assert_eq!(body(p, "i64", "a - -b"), "(i64.sub a@2 (i64.sub 0 b@1))");
    assert_eq!(body(p, "i64", "a - -1"), "(i64.sub a@2 -1)");
    assert_eq!(
        body(p, "Bool", "(a + b) < c"),
        "(i64.lt (i64.add a@2 b@1) c@0)"
    );
    assert_eq!(body(p, "i64", "-a * b"), "(i64.mul (i64.sub 0 a@2) b@1)");
}

/// A comparison takes arithmetic chains as operands without parentheses (LANGUAGE.md
/// 3.1), and means exactly what the parenthesised form means.
#[test]
fn comparisons_take_arithmetic_operands() {
    let p = "a: i64, b: i64, c: i64, d: i64";
    let same = |bare: &str, parens: &str, want: &str| {
        assert_eq!(body(p, "Bool", bare), want, "{bare}");
        assert_eq!(body(p, "Bool", parens), want, "{parens}");
    };
    same("a - b < c - d", "(a - b) < (c - d)", "(i64.lt (i64.sub a@3 b@2) (i64.sub c@1 d@0))");
    same("a + 1 < b", "(a + 1) < b", "(i64.lt (i64.add a@3 1) b@2)");
    same("a + b == c", "(a + b) == c", "(i64.eq (i64.add a@3 b@2) c@1)");
    same("0 <= a - 1", "0 <= (a - 1)", "(i64.le 0 (i64.sub a@3 1))");
    same("a * b > c + d", "(a * b) > (c + d)", "(i64.lt (i64.add c@1 d@0) (i64.mul a@3 b@2))");
    same("a + b + c >= d", "(a + b + c) >= d", "(i64.le d@0 (i64.add (i64.add a@3 b@2) c@1))");
    same("-a < b - -c", "(-a) < (b - (-c))", "(i64.lt (i64.sub 0 a@3) (i64.sub b@2 (i64.sub 0 c@1)))");
    same("a + (b * c) < d", "(a + (b * c)) < d", "(i64.lt (i64.add a@3 (i64.mul b@2 c@1)) d@0)");
    // In the arguments of `Eq`, as proofs write them.
    assert_eq!(
        body(p, "Type", "Eq(Bool, a + 1 <= b, true)"),
        "(Eq Bool (i64.le (i64.add a@3 1) b@2) Bool.true)"
    );
}

/// The operands of a comparison written without parentheses span exactly their tokens.
#[test]
fn comparison_operand_spans() {
    let src = "fn t(a: i64, b: i64) -> Bool { a - 1 < b + 2 }";
    let mut g = Globals::with_builtins();
    let ds = parse_file(&mut g, 7, src, &ParseOptions::default()).expect("parses");
    let Decl::Fn(f) = &ds[0] else { panic!("fn") };
    let Term::App { fun, arg, .. } = &*f.body else { panic!("app") };
    assert_eq!(arg.span(), span_of(src, "b + 2"));
    let Term::App { arg: lhs, .. } = &**fun else { panic!("app") };
    assert_eq!(lhs.span(), span_of(src, "a - 1"));
    assert_eq!(f.body.span(), span_of(src, "a - 1 < b + 2"));
}

#[test]
fn calls_and_application() {
    let p = "f: i64 -> i64 -> i64";
    assert_eq!(body(p, "i64", "f(1, 2)"), "(f@0 1 2)");
    assert_eq!(body(p, "i64", "f(1)(2)"), "(f@0 1 2)");
    assert_eq!(body(p, "i64", "f(1, 2,)"), "(f@0 1 2)");
    assert_eq!(body(p, "i64 -> i64", "i64.add(1)"), "(i64.add 1)");
    assert_eq!(body(p, "i64 -> i64 -> i64", "i64.add"), "i64.add");
    assert_eq!(
        body("", "Nat", "Nat.succ(Nat.succ(Nat.zero))"),
        "(Nat.succ (Nat.succ Nat.zero))"
    );
    assert_eq!(
        body("", "Pair(i64, Bool)", "Pair.mk(i64, Bool, 1, true)"),
        "(Pair.mk i64 Bool 1 Bool.true)"
    );
    assert_eq!(
        body("", "i64 -> Pair(i64, i64)", "Pair.mk(i64, i64, 1)"),
        "(Pair.mk i64 i64 1)"
    );
    assert_eq!(body("", "Type", "Pair(i64)(Bool)"), "(Pair i64 Bool)");
    // A zero-parameter fn is called as `f()` and becomes `Global(f)`.
    assert_eq!(
        last("fn five() -> i64 { 5 } fn t() -> i64 { five() + 1 }"),
        "fn t() -> i64 = (i64.add five 1)"
    );
    assert_eq!(
        last("fn add() -> i64 -> i64 { i64.add(1) } fn t() -> i64 { add()(2) }"),
        "fn t() -> i64 = (add 2)"
    );
    // A call on an arbitrary expression.
    assert_eq!(
        body(p, "i64", "(fn(x: i64) => x)(3)"),
        "((lam x: i64. x@0) 3)"
    );
}

#[test]
fn special_forms() {
    let p = "ghost A: Type, a: A, b: A, h: Eq(A, a, b)";
    assert_eq!(body(p, "Type", "Eq(A, a, b)"), "(Eq A@3 a@2 b@1)");
    assert_eq!(body(p, "Eq(A, a, a)", "refl(A, a)"), "(refl A@3 a@2)");
    assert_eq!(
        body(p, "Eq(A, b, a)", "Eq.elim(A, a, b, fn(y: A, e: Eq(A, a, y)) => Eq(A, y, a), h, refl(A, a))"),
        "(Eq.elim A@3 a@2 b@1 (lam y: A@3. (lam e: (Eq A@4 a@3 y@0). (Eq A@5 y@1 a@4))) h@0 (refl A@3 a@2))"
    );
    // A local binder named like a special form shadows it.
    assert_eq!(body("refl: i64 -> i64", "i64", "refl(1)"), "(refl@0 1)");
    assert_eq!(body("Eq: i64", "i64", "Eq"), "Eq@0");
}

#[test]
fn function_types_and_lookahead() {
    let p = "A: Type";
    assert_eq!(
        body(p, "Type", "(x: i64) -> Eq(i64, x, x)"),
        "(pi x: i64. (Eq i64 x@0 x@0))"
    );
    assert_eq!(
        body(p, "Type", "(ghost x: i64) -> i64"),
        "(pi ghost x: i64. i64)"
    );
    assert_eq!(
        body(p, "Type", "i64 -> i64 -> i64"),
        "(pi _: i64. (pi _: i64. i64))"
    );
    assert_eq!(
        body(p, "Type", "(i64 -> i64) -> i64"),
        "(pi _: (pi _: i64. i64). i64)"
    );
    assert_eq!(
        body(p, "Type", "A -> (x: A) -> Eq(A, x, x)"),
        "(pi _: A@0. (pi x: A@1. (Eq A@2 x@0 x@0)))"
    );
    // `(A)` is a parenthesised expression, not a binder.
    assert_eq!(body(p, "Type", "(A) -> A"), "(pi _: A@0. A@1)");
    assert_eq!(body(p, "Type", "(A)"), "A@0");
    assert_eq!(body(p, "Type", "((x: A) -> A)"), "(pi x: A@0. A@1)");
    assert_eq!(
        body(p, "Type", "(Pair(A, A)) -> A"),
        "(pi _: (Pair A@0 A@0). A@1)"
    );
    assert_eq!(
        body(p, "Type", "Type -> Type(1)"),
        "(pi _: Type(0). Type(1))"
    );
    // A dependent binder in a parameter type and a return type.
    assert_eq!(
        ok("fn ap(f: (ghost x: i64) -> i64) -> (y: i64) -> i64 { fn(y: i64) => f(y) }"),
        "fn ap(f: (pi ghost x: i64. i64)) -> (pi y: i64. i64) = (lam y: i64. (f@1 y@0))"
    );
}

#[test]
fn lambdas() {
    assert_eq!(
        body("", "i64 -> i64 -> i64", "fn(x: i64, y: i64) => x + y"),
        "(lam x: i64. (lam y: i64. (i64.add x@1 y@0)))"
    );
    assert_eq!(
        body("", "(A: Type) -> A -> A", "fn(ghost A: Type, x: A) => x"),
        "(lam ghost A: Type(0). (lam x: A@0. x@0))"
    );
    assert_eq!(
        body("", "i64 -> i64 -> i64", "fn(x: i64) => fn(x: i64) => x"),
        "(lam x: i64. (lam x: i64. x@0))"
    );
    assert_eq!(
        body(
            "k: i64",
            "i64 -> i64 -> i64 -> i64",
            "fn(x: i64, y: i64) => fn(z: i64) => x + k"
        ),
        "(lam x: i64. (lam y: i64. (lam z: i64. (i64.add x@2 k@3))))"
    );
}

#[test]
fn blocks_and_lets() {
    assert_eq!(
        body(
            "",
            "i64",
            "let x = 1; let y: i64 = x; ghost let z = y; x; y"
        ),
        "(let x = 1. (let y: i64 = x@0. (let ghost z = y@0. (let _ = x@2. y@2))))"
    );
    assert_eq!(body("", "i64", "{ 1 }"), "1");
    assert_eq!(
        body("", "i64", "{ let a = 1; { let b = a; b } }"),
        "(let a = 1. (let b = a@0. b@0))"
    );
    assert_eq!(
        body("", "i64", "let a = { let b = 2; b }; a"),
        "(let a = (let b = 2. b@0). a@0)"
    );
}

#[test]
fn shadowing() {
    assert_eq!(
        body(
            "x: i64",
            "i64",
            "let x = x + 1; let y = x; let x = y * 2; x"
        ),
        "(let x = (i64.add x@0 1). (let y = x@0. (let x = (i64.mul y@0 2). x@0)))"
    );
    // A local shadows a global of the same name, including a builtin.
    assert_eq!(
        ok("fn t(i64: Type) -> i64 { ? }"),
        "fn t(i64: Type(0)) -> i64@0 = ?"
    );
    assert_eq!(
        last("fn five() -> i64 { 5 } fn t(five: i64) -> i64 { five }"),
        "fn t(five: i64) -> i64 = five@0"
    );
    // A dotted path is always global, even when its first segment is a local.
    assert_eq!(body("i64: Type", "i64", "i64.add(1, 2)"), "(i64.add 1 2)");
    // Shadowing across match arms and lets.
    assert_eq!(
        body(
            "n: Nat",
            "Nat",
            "match n { zero => n, succ(n) => { let n = Nat.succ(n); n } }"
        ),
        "(match n@0 with _ | zero => n@1 | succ(n) => (let n = (Nat.succ n@1). n@0))"
    );
}

#[test]
fn matches() {
    assert_eq!(
        body(
            "n: Nat",
            "Nat",
            "match n { zero => Nat.zero, succ(k) => k }"
        ),
        "(match n@0 with _ | zero => Nat.zero | succ(k) => k@1)"
    );
    assert_eq!(
        body(
            "n: Nat, f: Nat -> Nat -> Nat -> Nat",
            "Nat",
            "match n with h { zero => n, succ(k) => f(k, h, n), }"
        ),
        "(match n@1 with h | zero => n@2 | succ(k) => (f@2 k@1 h@0 n@3))"
    );
    assert_eq!(
        body(
            "n: Nat",
            "Eq(Nat, n, n)",
            "match n as z returns Eq(Nat, z, z) { zero => refl(Nat, Nat.zero), succ(k) => refl(Nat, Nat.succ(k)) }"
        ),
        "(match n@0 with _ returns z. (Eq Nat z@0 z@0) | zero => (refl Nat Nat.zero) | succ(k) => (refl Nat (Nat.succ k@1)))"
    );
    assert_eq!(
        body(
            "n: Nat",
            "Eq(Nat, n, n)",
            "match n as z with h returns Eq(Nat, z, n) { zero => h, succ(k) => h }"
        ),
        "(match n@0 with h returns z. (Eq Nat z@0 n@1) | zero => h@0 | succ(k) => h@0)"
    );
    assert_eq!(
        body(
            "n: Nat",
            "Nat",
            "match n returns Nat { zero => n, succ(k) => n }"
        ),
        "(match n@0 with _ returns _. Nat | zero => n@1 | succ(k) => n@2)"
    );
    // `as z` without `returns` is accepted and has no effect.
    assert_eq!(
        body("n: Nat", "Nat", "match n as z { zero => n, succ(k) => k }"),
        "(match n@0 with _ | zero => n@1 | succ(k) => k@1)"
    );
    assert_eq!(
        body("p: Pair(i64, Bool)", "Bool", "match p { mk(a, b) => b }"),
        "(match p@0 | mk(a, b) => b@0)"
    );
    assert_eq!(
        body("p: Pair(i64, Bool)", "i64", "match p { mk(a, _) => a }"),
        "(match p@0 | mk(a, _) => a@1)"
    );
    assert_eq!(
        body("b: Bool", "i64", "match b { true => 1, false => 0 }"),
        "(match b@0 with _ | true => 1 | false => 0)"
    );
    assert_eq!(body("e: Nat", "i64", "match e {}"), "(match e@0)");
    // The scrutinee may be any expression.
    assert_eq!(
        body("a: i64", "i64", "match a == 0 { true => 1, false => 2 }"),
        "(match (i64.eq a@0 0) with _ | true => 1 | false => 2)"
    );
}

#[test]
fn ifs() {
    assert_eq!(
        body("c: Bool", "i64", "if c { 1 } else { 2 }"),
        "(match c@0 with _ | true => 1 | false => 2)"
    );
    assert_eq!(
        body("a: i64", "i64", "if a == 0 with h { 1 } else if a < 0 { 2 } else { 3 }"),
        "(match (i64.eq a@0 0) with h | true => 1 | false => (match (i64.lt a@1 0) with _ | true => 2 | false => 3))"
    );
    assert_eq!(
        body(
            "a: i64, b: i64",
            "i64",
            "if b == 0 with h { 0 } else { i64.div(a, b, h) }"
        ),
        "(match (i64.eq b@0 0) with h | true => 0 | false => (i64.div a@2 b@1 h@0))"
    );
    assert_eq!(
        body("c: Bool", "i64", "if c { let x = 1; x } else { 2 }"),
        "(match c@0 with _ | true => (let x = 1. x@0) | false => 2)"
    );
}

#[test]
fn two_files_share_globals() {
    let mut globals = Globals::with_builtins();
    let std = parse_file(&mut globals, 0, NAT, &ParseOptions::default()).expect("stdlib parses");
    assert_eq!(std.len(), 1);
    assert_eq!(
        globals.kind("Nat"),
        Some(vow_core::builtins::GlobalKind::Data { params: 0 })
    );
    assert_eq!(
        globals.kind("Nat.succ"),
        Some(vow_core::builtins::GlobalKind::Ctor {
            params: 0,
            fields: 1
        })
    );
    let user = parse_file(
        &mut globals,
        1,
        "fn one() -> Nat { Nat.succ(Nat.zero) }",
        &ParseOptions::default(),
    )
    .expect("user parses");
    assert_eq!(decl(&user[0]), "fn one() -> Nat = (Nat.succ Nat.zero)");
    assert_eq!(user[0].span().file, 1);
    assert_eq!(
        globals.kind("one"),
        Some(vow_core::builtins::GlobalKind::Fn { params: 0 })
    );
    assert_eq!(globals.kind("Eq"), None);
    assert_eq!(
        globals.kind("io.print_i64"),
        Some(vow_core::builtins::GlobalKind::Proc { params: 1 })
    );
}

fn span_of(src: &str, needle: &str) -> Span {
    let start = src
        .find(needle)
        .unwrap_or_else(|| panic!("{needle:?} not in source")) as u32;
    Span::new(7, start, start + needle.len() as u32)
}

/// The span of `len` bytes starting `off` bytes into the first occurrence of `needle`.
fn sub(src: &str, needle: &str, off: u32, len: u32) -> Span {
    let s = span_of(src, needle);
    Span::new(7, s.start + off, s.start + off + len)
}

#[test]
fn spans() {
    let src = "fn t(a: i64) -> i64 { let b = a + 1; -b }\naxiom x: i64;";
    let mut globals = Globals::with_builtins();
    let decls = parse_file(&mut globals, 7, src, &ParseOptions::default()).expect("parses");
    let Decl::Fn(f) = &decls[0] else {
        panic!("expected fn")
    };
    assert_eq!(
        f.span,
        span_of(src, "fn t(a: i64) -> i64 { let b = a + 1; -b }")
    );
    assert_eq!(f.params[0].span, span_of(src, "a: i64"));
    assert_eq!(f.ret.span(), sub(src, "-> i64", 3, 3));
    let Term::Let {
        val, body, span, ..
    } = &*f.body
    else {
        panic!("expected let")
    };
    assert_eq!(*span, span_of(src, "let b = a + 1; -b }"));
    assert_eq!(val.span(), span_of(src, "a + 1"));
    let Term::App { fun, arg, .. } = &**val else {
        panic!("expected app")
    };
    assert_eq!(arg.span(), sub(src, "a + 1", 4, 1));
    let Term::App {
        fun: plus,
        arg: a,
        span: inner,
    } = &**fun
    else {
        panic!("expected app")
    };
    assert_eq!(plus.span(), span_of(src, "+"));
    assert_eq!(a.span(), sub(src, "a + 1", 0, 1));
    assert_eq!(*inner, span_of(src, "a + 1"));
    // `-b` desugars to `i64.sub(0, b)`: the synthesised `0` and `i64.sub` carry the `-`.
    assert_eq!(body.span(), span_of(src, "-b"));
    let Term::App { fun, arg: b, .. } = &**body else {
        panic!("expected app")
    };
    assert_eq!(b.span(), sub(src, "-b", 1, 1));
    let Term::App {
        fun: minus,
        arg: zero,
        ..
    } = &**fun
    else {
        panic!("expected app")
    };
    assert_eq!(minus.span(), sub(src, "-b", 0, 1));
    assert_eq!(zero.span(), sub(src, "-b", 0, 1));
    assert_eq!(decls[1].span(), span_of(src, "axiom x: i64;"));
}

#[test]
fn call_and_match_spans() {
    let src = "type Nat { zero, succ(n: Nat) }\nfn t(n: Nat) -> Nat { match n { zero => n, succ(k) => Nat.succ(k) } }";
    let mut globals = Globals::with_builtins();
    let decls = parse_file(&mut globals, 7, src, &ParseOptions::default()).expect("parses");
    let Decl::Data(d) = &decls[0] else {
        panic!("expected data")
    };
    assert_eq!(d.ctors[1].span, span_of(src, "succ(n: Nat)"));
    let Decl::Fn(f) = &decls[1] else {
        panic!("expected fn")
    };
    let Term::Match { arms, span, .. } = &*f.body else {
        panic!("expected match")
    };
    assert_eq!(
        *span,
        span_of(src, "match n { zero => n, succ(k) => Nat.succ(k) }")
    );
    assert_eq!(arms[1].span, span_of(src, "succ(k) => Nat.succ(k)"));
    assert_eq!(arms[1].body.span(), span_of(src, "Nat.succ(k)"));
    let Term::App { fun, .. } = &*arms[1].body else {
        panic!("expected app")
    };
    assert_eq!(fun.span(), span_of(src, "Nat.succ"));
}
