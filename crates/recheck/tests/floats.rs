//! Attacks on floating point: neither checker may equate two different floats, or compute
//! with one. The operations are opaque and `f64` is abstract, so the only facts about
//! floats are that a literal is itself and what holds for every function.

mod common;

use common::terms::*;
use common::*;
use vow_core::{DataDecl, Decl, FnDecl, FnKind, Mult, Param, Sort, Span, Term, TermRef, TypeConstDecl};
use vow_kernel::{decl_hash, Env};
use vow_recheck::Rechecker;
use vow_syntax::{parse_file, Globals, ParseOptions};

/// Both checkers with std loaded.
fn checkers() -> (Globals, Env, Rechecker) {
    let (mut g, mut env, mut rc) = (Globals::with_builtins(), Env::new(), Rechecker::new());
    for (i, (src, b)) in std_sources().iter().enumerate() {
        let opts = ParseOptions { allow_builtin: *b, visible: None };
        for d in parse_file(&mut g, i as u32, src, &opts).expect("std parses") {
            let e = env.check_decl(&d).expect("the kernel accepts std");
            rc.add(&e).expect("the rechecker accepts std");
        }
    }
    (g, env, rc)
}

fn parse(g: &mut Globals, src: &str) -> Vec<Decl> {
    parse_file(g, 9, src, &ParseOptions { allow_builtin: false, visible: None }).unwrap_or_else(|e| panic!("{src}: {e:?}"))
}

/// Each source is accepted by both checkers.
fn accepted(sources: &[&str]) {
    for src in sources {
        let (mut g, mut env, mut rc) = checkers();
        for d in parse(&mut g, src) {
            let e = env.check_decl(&d).unwrap_or_else(|e| panic!("the kernel rejects {src}: {e:?}"));
            rc.add(&e).unwrap_or_else(|e| panic!("the rechecker rejects {src}: {e:?}"));
        }
    }
}

/// The last declaration of each source is rejected by the kernel, and by the second checker
/// where that is given the declaration as it was written.
fn refused(sources: &[&str]) {
    for src in sources {
        let (mut g, mut env, mut rc) = checkers();
        let mut decls = parse(&mut g, src);
        let last = decls.pop().expect("a declaration");
        for d in decls {
            let e = env.check_decl(&d).unwrap_or_else(|e| panic!("the kernel rejects the start of {src}: {e:?}"));
            rc.add(&e).unwrap();
        }
        assert!(env.check_decl(&last).is_err(), "the kernel accepts {src}");
        assert!(rc.add(&last).is_err(), "the rechecker accepts {src}");
    }
}

#[test]
fn a_literal_is_itself() {
    accepted(&[
        "fn t() -> Eq(f64, 1.0, 1.0) { refl(f64, 1.0) }",
        // Different texts of one value are one literal.
        "fn t() -> Eq(f64, 1.0, 1.00) { refl(f64, 0.1e1) }",
        "fn t() -> Eq(f64, 0.1, 0.1000000000000000055511151231257827021181583404541015625) { refl(f64, 0.1) }",
        "fn t() -> Eq(f64, 0.0, 1.0e-400) { refl(f64, 0.0) }",
        "fn t() -> Eq(f64, -0.0, -1.0e-400) { refl(f64, -0.0) }",
        // What holds for every function.
        "fn t(ghost x: f64) -> Eq(f64, x *. 2.0, x *. 2.0) { refl(f64, x *. 2.0) }",
        "fn t(ghost a: f64, ghost b: f64, ghost h: Eq(f64, a, b)) -> Eq(i64, f64.to_bits(a), f64.to_bits(b)) {
           std.cong(f64, i64, fn(x: f64) => f64.to_bits(x), a, b, h)
         }",
        "fn t(x: f64) -> Eq(Bool, f64.to_i64(x) <= f64.to_i64(x), true) { auto }",
        // The outcome of a test is known where it was made.
        "fn t(x: f64) -> i64 { if x <. 1.0 with h { ghost let p: Eq(Bool, x <. 1.0, true) = h; 1 } else { 0 } }",
    ]);
}

#[test]
fn different_floats_are_not_equal() {
    refused(&[
        "fn t() -> Eq(f64, 0.0, -0.0) { refl(f64, 0.0) }",
        "fn t() -> Eq(f64, 0.0, -0.0) { refl(f64, -0.0) }",
        "fn t() -> Eq(f64, 1.0, 1.0000000000000002) { refl(f64, 1.0) }",
        "fn t() -> Eq(f64, 1.0, -1.0) { refl(f64, 1.0) }",
        "fn t() -> Eq(f64, 5.0e-324, 0.0) { refl(f64, 0.0) }",
        "fn t() -> Eq(f64, 0.0, -0.0) { auto }",
        // Types that depend on them.
        "type P(ghost x: f64) { mk } fn t(p: P(0.0)) -> P(-0.0) { p }",
        // A test for equality is none: `0.0 ==. -0.0`, and no NaN equals itself.
        "fn t(ghost a: f64, ghost b: f64, ghost h: Eq(Bool, a ==. b, true)) -> Eq(f64, a, b) { h }",
        "fn t(ghost a: f64, ghost b: f64, ghost h: Eq(Bool, a ==. b, true)) -> Eq(f64, a, b) { auto }",
        "fn t(ghost a: f64, ghost b: f64, ghost h: Eq(Bool, a ==. b, true)) -> Eq(f64, a, b) { refl(f64, a) }",
    ]);
}

#[test]
fn nothing_computes() {
    refused(&[
        "fn t() -> Eq(f64, 1.0 +. 1.0, 2.0) { refl(f64, 2.0) }",
        "fn t() -> Eq(f64, 1.0 *. 1.0, 1.0) { refl(f64, 1.0) }",
        "fn t(ghost x: f64) -> Eq(f64, x *. 1.0, x) { refl(f64, x) }",
        "fn t(ghost x: f64, ghost y: f64) -> Eq(f64, x +. y, y +. x) { refl(f64, x +. y) }",
        "fn t() -> Eq(f64, f64.neg(0.0), -0.0) { refl(f64, -0.0) }",
        "fn t() -> Eq(Bool, 1.0 <. 2.0, true) { refl(Bool, true) }",
        "fn t() -> Eq(Bool, 1.0 <. 2.0, true) { auto }",
        "fn t() -> Eq(Bool, 1.0 ==. 1.0, true) { refl(Bool, true) }",
        "fn t() -> Eq(Bool, 1.0 ==. 1.0, true) { auto }",
        "fn t(ghost x: f64) -> Eq(Bool, x ==. x, true) { auto }",
        "fn t(ghost x: f64) -> Eq(Bool, x ==. x, false) { auto }",
        "fn t(ghost x: f64, ghost y: f64, ghost h: Eq(Bool, x <. y, true)) -> Eq(Bool, y <. x, false) { auto }",
        "fn t() -> Eq(i64, f64.to_bits(1.0), 4607182418800017408) { refl(i64, 4607182418800017408) }",
        "fn t() -> Eq(i64, f64.to_bits(1.0), 4607182418800017408) { auto }",
        "fn t() -> Eq(f64, f64.from_bits(0), 0.0) { refl(f64, 0.0) }",
        "fn t(ghost n: i64) -> Eq(i64, f64.to_bits(f64.from_bits(n)), n) { auto }",
        "fn t(ghost n: i64) -> Eq(i64, f64.to_i64(f64.from_i64(n)), n) { auto }",
        "fn t() -> Eq(i64, f64.to_i64(1.0), 1) { auto }",
    ]);
}

#[test]
fn nothing_false_follows() {
    refused(&[
        // There is no case analysis on the type.
        "fn t(x: f64) -> std.Empty { match x {} }",
        "fn t(ghost h: Eq(f64, 0.0, 1.0)) -> std.Empty { auto }",
        "fn t(ghost h: Eq(f64, 0.0, -0.0)) -> Eq(Bool, true, false) { h }",
        // Literals of one type are not literals of the other.
        "fn t() -> f64 { 1 }",
        "fn t() -> i64 { 1.0 }",
        "fn t(ghost h: Eq(f64, 1.0, 1.0)) -> Eq(i64, 1, 1) { h }",
        "fn t(x: f64) -> f64 { x + 1.0 }",
        "fn t(x: i64) -> i64 { x +. 1 }",
        "fn t(x: f64) -> Bool { x < 1.0 }",
    ]);
}

fn float(bits: u64) -> TermRef {
    mk(Term::Float { bits, span: Span::NONE })
}

fn reflexive(name: &str, a: u64, b: u64) -> Decl {
    let ret = mk(Term::Eq { ty: gl("f64"), lhs: float(a), rhs: float(b), span: Span::NONE });
    let body = mk(Term::Refl { ty: gl("f64"), val: float(a), span: Span::NONE });
    Decl::Fn(FnDecl {
        assumes: Vec::new(),
        limits: Vec::new(),
        kind: FnKind::Total,
        name: name.into(),
        params: vec![],
        ret,
        body,
        export: false,
        compile: false,
        constant: false,
        member: None,
        decreases: None,
        ends: vow_core::Ends::Unsaid,
        span: Span::NONE,
        lends: None,
    })
}

/// Terms the parser does not make: a literal may have any bits. The NaNs are one value,
/// also for the hash that the proof cache goes by; everything else is told apart.
#[test]
fn literals_with_any_bits() {
    let (_, mut env, mut rc) = checkers();
    let nans = [0x7ff8_0000_0000_0000, 0x7ff0_0000_0000_0001, 0xfff8_0000_0000_0000, u64::MAX];
    let numbers = [0, 1 << 63, 1, 1.0f64.to_bits(), f64::INFINITY.to_bits(), f64::NEG_INFINITY.to_bits()];
    let all: Vec<u64> = nans.iter().chain(&numbers).copied().collect();
    for (i, &a) in all.iter().enumerate() {
        for (j, &b) in all.iter().enumerate() {
            let d = reflexive(&format!("t{i}_{j}"), a, b);
            let same = i == j || (i < nans.len() && j < nans.len());
            let k = env.check_decl(&d);
            assert_eq!(k.is_ok(), same, "kernel: {a:#x} and {b:#x}");
            assert_eq!(rc.add(&d).is_ok(), same, "rechecker: {a:#x} and {b:#x}");
            let hash = |x| decl_hash(&reflexive("t", x, x), &|_| Some([0; 32]));
            let same_hash = hash(a) == hash(b);
            assert_eq!(same_hash, same, "hash: {a:#x} and {b:#x}");
            if let Ok(e) = k {
                rc.add(&reflexive(&format!("u{i}_{j}"), a, b)).unwrap();
                assert_eq!(e.name(), d.name());
            }
        }
    }
}

/// A literal is only typed where `f64` is the abstract type, not something a program or a
/// changed std declares under its name.
#[test]
fn a_literal_needs_the_builtin_type() {
    let lit = Decl::Fn(FnDecl {
        assumes: Vec::new(),
        limits: Vec::new(),
        kind: FnKind::Total,
        name: "t".into(),
        params: vec![],
        ret: gl("f64"),
        body: float(0),
        export: false,
        compile: false,
        constant: false,
        member: None,
        decreases: None,
        ends: vow_core::Ends::Unsaid,
        span: Span::NONE,
        lends: None,
    });
    let constant = |params: Vec<Param>, sort: Sort| Decl::TypeConst(TypeConstDecl { name: "f64".into(), params, sort, span: Span::NONE });
    let param = Param { mult: Mult::Ghost, name: "a".into(), ty: mk(Term::Type { level: 0, span: Span::NONE }), span: Span::NONE };
    let data =
        Decl::Data(DataDecl { name: "f64".into(), params: vec![], sort: Sort::Type(0), ctors: vec![], ends: Vec::new(), span: Span::NONE });
    let wrong = [None, Some(constant(vec![], Sort::Own)), Some(constant(vec![param], Sort::Type(0))), Some(data)];
    for before in wrong {
        let (mut env, mut rc) = (Env::new(), Rechecker::new());
        for d in before.iter() {
            env.check_decl(d).unwrap();
            rc.add(d).unwrap();
        }
        // Nothing but the literal is asked about: its type is not mentioned.
        let mut d = lit.clone();
        if let Decl::Fn(f) = &mut d {
            f.name = "t2".into();
            f.ret = mk(Term::Eq { ty: mk(Term::Type { level: 0, span: Span::NONE }), lhs: float(0), rhs: float(0), span: Span::NONE });
        }
        assert!(env.check_decl(&lit).is_err() && rc.add(&lit).is_err(), "{before:?}");
        let k = env.check_decl(&d).expect_err("the kernel accepts");
        let r = rc.add(&d).expect_err("the rechecker accepts");
        assert!(k.iter().any(|e| e.code == "E2040"), "{before:?}: {k:?}");
        assert!(r.iter().any(|e| e.code == "E2640"), "{before:?}: {r:?}");
    }
    let (mut env, mut rc) = (Env::new(), Rechecker::new());
    let right = constant(vec![], Sort::Type(0));
    env.check_decl(&right).unwrap();
    rc.add(&right).unwrap();
    env.check_decl(&lit).unwrap();
    rc.add(&lit).unwrap();
}
