//! The secret of the maps (`table.secret0` to `table.secret4` in `std/table/key.vow`) is a `builtin fn`
//! without a body and without a law: both checkers let a proof say that two calls are equal, and
//! neither lets one say what a call is, so what is proved holds for any numbers the process draws.

mod common;

use std::rc::Rc;

use common::std_sources;
use vow_core::{Decl, Span, Term};
use vow_kernel::Env;
use vow_recheck::Rechecker;
use vow_syntax::{parse_file, Globals, ParseOptions};

/// Std and the modules of the hash table, then `src`: its elaborated declarations and the second
/// checker loaded with everything before them, or the first diagnostic of the kernel.
fn elaborate(src: &str) -> Result<(Vec<Decl>, Rechecker), (&'static str, String)> {
    let mut g = Globals::with_builtins();
    let mut env = Env::new();
    let mut rc = Rechecker::new();
    let mut files = std_sources();
    for f in ["std/eq.vow", "std/vec.vow", "std/option.vow", "std/table/key.vow", "std/table.vow"] {
        files.push((std::fs::read_to_string(common::repo().join(f)).expect(f), true));
    }
    for (i, (s, b)) in files.iter().enumerate() {
        for d in parse_file(&mut g, i as u32, s, &ParseOptions { allow_builtin: *b, visible: None }).expect("std parses") {
            let e = env.check_decl(&d).unwrap_or_else(|e| panic!("std: {e:?}"));
            rc.add(&e).unwrap_or_else(|e| panic!("std: {e:?}"));
        }
    }
    let first = |d: Vec<vow_core::Diag>| (d[0].code, format!("{d:?}"));
    let decls = parse_file(&mut g, 99, src, &ParseOptions { allow_builtin: false, visible: None }).map_err(first)?;
    let mut out = Vec::new();
    for d in &decls {
        out.push(env.check_decl(d).map_err(first)?);
    }
    Ok((out, rc))
}

fn both(src: &str) -> (Vec<Decl>, Rechecker) {
    let (decls, mut rc) = elaborate(src).unwrap_or_else(|(_, d)| panic!("the kernel rejects:\n{src}\n{d}"));
    for d in &decls {
        rc.clone().add(d).unwrap_or_else(|e| panic!("the second checker rejects `{}`: {e:?}\n{src}", d.name()));
        rc.add(d).unwrap();
    }
    (decls, rc)
}

#[test]
fn two_calls_are_equal() {
    both("fn same() -> Eq(i64, table.secret0(), table.secret0()) { refl(i64, table.secret0()) }");
    both("fn mixed() -> Eq(i64, table.mix(3), table.mix(3)) { refl(i64, table.mix(3)) }");
    // What holds for every number holds for the secret.
    both("fn zero() -> Eq(i64, i64.xor(table.secret1(), table.secret1()), i64.xor(table.secret1(), table.secret1())) { refl(i64, i64.xor(table.secret1(), table.secret1())) }");
}

#[test]
fn the_kernel_does_not_say_what_a_call_is() {
    // Not a number, not the interpreter's first word, not another word.
    for claim in [
        "fn known() -> Eq(i64, table.secret0(), 5) { refl(i64, 5) }",
        "fn pi() -> Eq(i64, table.secret0(), 2611923443488327891) { refl(i64, 2611923443488327891) }",
        "fn equal() -> Eq(i64, table.secret0(), table.secret1()) { refl(i64, table.secret0()) }",
        "fn mixed() -> Eq(i64, table.mix(0), table.mix(1)) { refl(i64, table.mix(0)) }",
    ] {
        assert!(elaborate(claim).is_err(), "accepted:\n{claim}");
    }
}

/// A proof that the kernel accepted, then changed to say what a word is: the second checker
/// rejects it on its own.
#[test]
fn the_second_checker_does_not_say_what_a_call_is_either() {
    let src = "fn same() -> Eq(i64, table.secret2(), table.secret2()) { refl(i64, table.secret2()) }";
    let (mut decls, rc) = both(src);
    let Some(Decl::Fn(mut f)) = decls.pop() else { panic!("not a function") };
    // `refl(i64, 7)` for `refl(i64, table.secret2())`.
    let body = Rc::make_mut(&mut f.body);
    let Term::Refl { val, .. } = body else { panic!("not a `refl`: {body:?}") };
    *val = Rc::new(Term::Int { value: 7, span: Span::NONE });
    let r = rc.clone().add(&Decl::Fn(f));
    assert!(r.is_err(), "the second checker accepts `refl(i64, 7)` as a proof of `secret2() = secret2()`");
}
