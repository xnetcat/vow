//! Float literals and the operators on floats.

mod common;
use common::*;
use vow_core::{Decl, Term};

/// The bits of the literal `text`.
fn bits(text: &str) -> u64 {
    let decls = parse_std(&format!("fn t() -> f64 {{ {text} }}")).unwrap_or_else(|d| panic!("{text}: {}", render(&d)));
    let Decl::Fn(f) = &decls[0] else { panic!("fn") };
    let Term::Float { bits, .. } = &*f.body else { panic!("{text} is not a literal: {:?}", f.body) };
    *bits
}

/// The printed body of a function of floats `a` and `b`.
fn body(ret: &str, e: &str) -> String {
    let printed = ok_std(&format!("fn t(a: f64, b: f64) -> {ret} {{ {e} }}"));
    printed[printed.find(" = ").expect("body") + 3..].trim_end().to_string()
}

#[test]
fn literals_are_the_nearest_floats() {
    for (text, x) in [
        ("1.0", 1.0),
        ("0.0", 0.0),
        ("-0.0", -0.0),
        ("- 2.5", -2.5),
        ("2.5e-3", 0.0025),
        ("2.5E+3", 2500.0),
        ("1_000.000_1e1_0", 1.0000001e13),
        ("007.50", 7.5),
        ("1.7976931348623157e308", f64::MAX),
        // Below the halfway point to the next power of two: still the largest float.
        ("1.797693134862315807937289714053034150799341327100378269361737789804449682927647509466490179775872070963302864166928879109465555478519404026306574886715058206819089020007083836762738548458177115317644757302700698555713669596228429148198608349364752927190741684443655107043427115596995080930428801779041744977e308", f64::MAX),
        ("5.0e-324", 5e-324),
        ("2.4703282292062327208e-324", 0.0),
        ("2.4703282292062327209e-324", 5e-324),
        ("1.0e-4000", 0.0),
        ("9007199254740993.0", 9007199254740992.0),
        ("9007199254740993.0000000000000000000000000000000000001", 9007199254740994.0),
        ("0.500000000000000166533453693773481063544750213623046875", 0.5000000000000002),
        ("0.1", 0.1),
        ("123456789.125", 123456789.125),
    ] {
        assert_eq!(bits(text), x.to_bits(), "{text}");
    }
}

/// Digits without a point stay integers, also in front of something that starts with one.
#[test]
fn integers_stay_integers() {
    let printed = ok_std("proc t(x: i64) -> i64 { x - 1 }\nfn u() -> Bool { 1 < 2 }");
    assert!(printed.contains("1") && !printed.contains("1.0"), "{printed}");
}

#[test]
fn operators_are_the_named_functions() {
    for (e, named) in [
        ("a +. b", "f64.add(a, b)"),
        ("a -. b", "f64.sub(a, b)"),
        ("a *. b", "f64.mul(a, b)"),
        ("a /. b", "f64.div(a, b)"),
        ("a +. b +. a", "f64.add(f64.add(a, b), a)"),
        ("a -. b -. a", "f64.sub(f64.sub(a, b), a)"),
        ("a -. (b *. a)", "f64.sub(a, f64.mul(b, a))"),
        ("a-.b", "f64.sub(a, b)"),
        ("a -. -1.0", "f64.sub(a, -1.0)"),
        ("a *.2.0", "f64.mul(a, 2.0)"),
        ("a +. f64.neg(b)", "f64.add(a, f64.neg(b))"),
        ("a +. b *. a", "f64.add(a, f64.mul(b, a))"),
        ("a *. b +. a", "f64.add(f64.mul(a, b), a)"),
        ("a +. b -. a", "f64.sub(f64.add(a, b), a)"),
        ("a /. b *. a", "f64.mul(f64.div(a, b), a)"),
        ("a -. b *. a /. b", "f64.sub(a, f64.div(f64.mul(b, a), b))"),
    ] {
        assert_eq!(body("f64", e), body("f64", named), "{e}");
    }
    for (e, named) in [
        ("a ==. b", "f64.eq(a, b)"),
        ("a <. b", "f64.lt(a, b)"),
        ("a <=. b", "f64.le(a, b)"),
        ("a >. b", "f64.lt(b, a)"),
        ("a >=. b", "f64.le(b, a)"),
        ("a +. b <. a *. b", "f64.lt(f64.add(a, b), f64.mul(a, b))"),
        ("a !=. b", "if f64.eq(a, b) { false } else { true }"),
        ("a <. b && b <=. a", "if f64.lt(a, b) { f64.le(b, a) } else { false }"),
    ] {
        // The equation of a negation has no binder, as nothing in its branches can use it.
        let plain = |e: &str| body("Bool", e).replace(" with _ |", " |");
        assert_eq!(plain(e), plain(named), "{e}");
    }
}

/// Comparisons do not chain, as on integers.
#[test]
fn comparisons_do_not_chain() {
    for (e, code) in [
        ("a <. b <. a", "E0102"),
        ("a ==. b ==. a", "E0102"),
        ("a !=. b !=. a", "E0102"),
        ("a <. b < a", "E0101"),
    ] {
        let diags = errs_std(&format!("fn t(a: f64, b: f64) -> f64 {{ {e} }}"));
        assert!(diags.iter().any(|d| d.code == code), "{e}: {}", render(&diags));
    }
}

/// A call hoisted out of an operand keeps its place in the order of evaluation.
#[test]
fn calls_in_operands_are_hoisted() {
    let printed = ok_std("proc p(x: f64) -> f64 { x }\nproc t(a: f64) -> f64 { p(a) -. p(1.0) }");
    let t = printed.lines().last().unwrap();
    let (first, second) = (t.find("(p a@").unwrap_or_else(|| panic!("{t}")), t.find("(p 1.0)").unwrap_or_else(|| panic!("{t}")));
    assert!(first < second && t.contains("let"), "{t}");
    // `>.` swaps the operands of `f64.lt`, but not when they are evaluated.
    let printed = ok_std("proc p(x: f64) -> f64 { x }\nproc t(a: f64) -> Bool { p(a) >. p(1.0) }");
    let t = printed.lines().last().unwrap();
    assert!(t.find("(p a@").unwrap() < t.find("(p 1.0)").unwrap(), "{t}");
}
