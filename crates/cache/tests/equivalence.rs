//! A cached run must be indistinguishable from an uncached one.

mod common;
use common::*;

use std::collections::HashSet;

use vow_cache::CachedEnv;
use vow_core::{Decl, Name};
use vow_kernel::deps;

struct Run {
    results: Vec<String>,
    env: String,
    probes: Vec<String>,
    probe_env: String,
    reused: usize,
    checked: usize,
}

fn full_run(mut env: CachedEnv, decls: &[Decl]) -> Run {
    let results = describe_all(&run(&mut env, decls));
    let names: Vec<Name> = decls.iter().flat_map(names_of).collect();
    let report = env_report(env.env(), &names);
    let (reused, checked) = (env.reused(), env.checked());
    let probe_decls = probes(env.env(), &names);
    let probes = describe_all(&run(&mut env, &probe_decls));
    let probe_names: Vec<Name> = probe_decls.iter().flat_map(names_of).chain(names).collect();
    let probe_env = env_report(env.env(), &probe_names);
    Run { results, env: report, probes, probe_env, reused, checked }
}

/// How many declarations a warm run can reuse: those that check and whose dependencies
/// all can, transitively. The rest must be checked again.
fn reusable(decls: &[Decl], plain: &Run) -> usize {
    let mut bad: HashSet<Name> = HashSet::new();
    let mut n = 0;
    for (d, r) in decls.iter().zip(&plain.results) {
        if r.starts_with("ok") && deps(d).iter().all(|x| !bad.contains(x)) {
            n += 1;
        } else {
            bad.extend(names_of(d));
        }
    }
    n
}

/// Asserts equality, reporting the first difference compactly.
fn eq_lines(what: &str, a: &[String], b: &[String]) {
    assert_eq!(a.len(), b.len(), "{what}: lengths");
    for (i, (x, y)) in a.iter().zip(b).enumerate() {
        if x != y {
            let at = x.bytes().zip(y.bytes()).take_while(|(p, q)| p == q).count();
            let lo = at.saturating_sub(150);
            let cut = |s: &str| s.get(lo..(at + 150).min(s.len())).unwrap_or("").to_string();
            panic!("{what}: item {i} differs at byte {at}\n left: ..{}\nright: ..{}", cut(x), cut(y));
        }
    }
}

fn same(name: &str, a: &Run, b: &Run) {
    eq_lines(&format!("{name}: elaborated declarations"), &a.results, &b.results);
    eq_lines(&format!("{name}: environments"), std::slice::from_ref(&a.env), std::slice::from_ref(&b.env));
    eq_lines(&format!("{name}: later checks"), &a.probes, &b.probes);
    eq_lines(&format!("{name}: environments after later checks"), std::slice::from_ref(&a.probe_env), std::slice::from_ref(&b.probe_env));
}

#[test]
fn fixtures_no_cache_cold_warm_agree() {
    let mut probes_ok = 0;
    for (name, src) in FIXTURES {
        let decls = parse(src);
        let dir = TempDir::new("equiv");
        let plain = full_run(CachedEnv::new(None), &decls);
        let cold = full_run(cached(dir.path()), &decls);
        let warm = full_run(cached(dir.path()), &decls);
        let ok = reusable(&decls, &plain);
        probes_ok += plain.probes.iter().filter(|r| r.starts_with("ok")).count();
        assert!(ok > 0, "{name}: something checks");
        assert!(plain.probes.iter().any(|r| r.starts_with("err")), "{name}: some probes fail");
        same(name, &plain, &cold);
        same(name, &plain, &warm);
        assert_eq!((plain.reused, plain.checked), (0, decls.len()), "{name}: no cache checks everything");
        assert_eq!((cold.reused, cold.checked), (0, decls.len()), "{name}: cold run");
        assert_eq!((warm.reused, warm.checked), (ok, decls.len() - ok), "{name}: warm run reuses everything reusable");
        if ok == decls.len() {
            assert_eq!(warm.checked, 0, "{name}");
        }
    }
    assert!(probes_ok > 20, "later declarations that check: {probes_ok}");
}

/// Moving every declaration (text inserted above, in another file number) still hits, and
/// the reused declarations carry spans at their new place.
#[test]
fn fixtures_hit_after_shift_with_rebased_spans() {
    for (name, src) in FIXTURES {
        let dir = TempDir::new("shift");
        let decls = parse(src);
        let _ = full_run(cached(dir.path()), &decls);
        let shifted_src = format!("// a comment that moves everything down\n\n{src}");
        let shifted = parse_in(3, &shifted_src);
        let plain = full_run(CachedEnv::new(None), &shifted);
        let warm = full_run(cached(dir.path()), &shifted);
        same(name, &plain, &warm);
        let ok = reusable(&shifted, &plain);
        assert_eq!((warm.reused, warm.checked), (ok, shifted.len() - ok), "{name}: every reusable declaration reused");
    }
}

/// The standard library and every version 1 fixture: no cache, a cold cache and a warm
/// cache agree on every result, on the environment (derived `f.unfold` lemmas included)
/// and on later checks, and the warm run reuses everything reusable.
#[test]
fn std_and_v1_fixtures_no_cache_cold_warm_agree() {
    for (name, files) in V1_FIXTURES {
        let decls = parse_with_std(files);
        let dir = TempDir::new("equiv-v1");
        let plain = full_run(CachedEnv::new(None), &decls);
        let cold = full_run(cached(dir.path()), &decls);
        let warm = full_run(cached(dir.path()), &decls);
        same(name, &plain, &cold);
        same(name, &plain, &warm);
        let ok = reusable(&decls, &plain);
        assert_eq!(ok, decls.len(), "{name}: every declaration checks");
        assert_eq!((cold.reused, cold.checked), (0, decls.len()), "{name}: cold run");
        assert_eq!((warm.reused, warm.checked), (ok, decls.len() - ok), "{name}: warm run reuses everything reusable");
    }
}

/// A warm hit on a `decreases` function declares its lemma exactly as a check does, and
/// a later declaration using the lemma checks (and is reused) the same way.
#[test]
fn a_reused_decreases_function_declares_its_lemma() {
    let (_, files) = V1_FIXTURES.iter().find(|(n, _)| *n == "countdown.vow").expect("countdown");
    let decls = parse_with_std(files);
    let dir = TempDir::new("unfold");
    let plain = full_run(CachedEnv::new(None), &decls);
    let _ = full_run(cached(dir.path()), &decls);
    let mut warm = cached(dir.path());
    let results = describe_all(&run(&mut warm, &decls));
    assert_eq!(results, plain.results);
    assert_eq!(warm.checked(), 0, "everything reused, the lemma's users included");
    assert!(warm.env().is_derived("countdown.unfold"));
    assert!(warm.env().global_type("countdown.unfold").is_some());
    let names: Vec<Name> = decls.iter().flat_map(names_of).collect();
    assert!(names.iter().any(|n| &**n == "countdown.unfold"));
    assert_eq!(env_report(warm.env(), &names), plain.env);
}

/// `auto` finds a law in the file of the goal or in that of what the law is about. A proof that
/// used one is no proof when the law has moved to another file: a warm run says so too.
#[test]
fn a_proof_is_not_reused_when_its_law_moved_to_another_file() {
    const SIZE: &str = "axiom size: (n: i64) -> i64;\n";
    const LAW: &str = "axiom size_nonneg: (n: i64) -> Eq(Bool, 0 <= size(n), true);\n";
    const GOAL: &str = "fn goal(n: i64) -> Eq(Bool, 0 - 1 < size(n), true) { auto }\n";
    let dir = TempDir::new("moved-law");
    let here = parse_with_std(&[SIZE, "", &format!("{LAW}{GOAL}")]);
    let elsewhere = parse_with_std(&[SIZE, LAW, GOAL]);
    assert!(run(&mut cached(dir.path()), &here).iter().all(|r| r.is_ok()));
    let cold = describe_all(&run(&mut CachedEnv::new(None), &elsewhere));
    let warm = describe_all(&run(&mut cached(dir.path()), &elsewhere));
    assert!(cold.last().is_some_and(|r| r.contains("E2035")), "{:?}", cold.last());
    eq_lines("moved law", &cold, &warm);
    // From the file of what it is about, which stays where it is.
    let with_size = parse_with_std(&[&format!("{SIZE}{LAW}"), "", GOAL]);
    assert!(run(&mut cached(dir.path()), &with_size).iter().all(|r| r.is_ok()));
    eq_lines("moved law", &cold, &describe_all(&run(&mut cached(dir.path()), &elsewhere)));
}

/// The same for `P.ext` and `m.ext`, which are about the type that they state an equation of, and for a law that may be about two
/// functions, of which one is not in its file any more.
#[test]
fn a_proof_is_not_reused_when_what_its_law_is_about_moved() {
    let ext = |p: &str, law: &str| {
        let data = format!("type {p} {{ p(x: i64, y: i64) }}\naxiom sum: (a: {p}) -> i64;\n");
        let law = format!("axiom {law}: (a: {p}, b: {p}, ghost x: Eq(i64, sum(a), sum(b))) -> Eq({p}, a, b);\n");
        let goal = format!("fn goal(a: {p}, b: {p}, ghost x: Eq(i64, sum(a), sum(b))) -> Eq({p}, a, b) {{ auto }}\n");
        (data, law, goal)
    };
    for (p, law) in [("P", "P.ext"), ("m.P", "m.ext")] {
        let (data, law, goal) = ext(p, law);
        moved([&format!("{data}{law}"), "", &goal], [&data, &law, &goal]);
        moved([&data, "", &format!("{law}{goal}")], [&data, &law, &goal]);
    }
    const A: &str = "axiom a: (n: i64) -> i64;\n";
    const AB: &str = "axiom a_b: (n: i64) -> i64;\n";
    const LAW: &str = "axiom a_b_c: (n: i64) -> Eq(Bool, 0 <= a_b(n), true);\n";
    const GOAL: &str = "fn goal(n: i64) -> Eq(Bool, 0 - 1 < a_b(n), true) { auto }\n";
    moved([A, &format!("{AB}{LAW}"), GOAL], [AB, &format!("{A}{LAW}"), GOAL]);
}

/// The goal, which is last, is proved in the program `here` and not in `there`, also with the cache of the other one.
fn moved(here: [&str; 3], there: [&str; 3]) {
    let dir = TempDir::new("moved-about");
    let (here, there) = (parse_with_std(&here), parse_with_std(&there));
    for (decls, accepted) in [(&here, true), (&there, false), (&here, true)] {
        let cold = describe_all(&run(&mut CachedEnv::new(None), decls));
        let warm = run(&mut cached(dir.path()), decls);
        assert_eq!(warm.last().is_some_and(|r| r.is_ok()), accepted);
        eq_lines("moved", &cold, &describe_all(&warm));
    }
}

/// A `?` frees the parts of a value whose type has no `T.free`, and calls `T.free` when there is one:
/// a stored result of the one is none of the other.
#[test]
fn a_function_that_frees_counts_from_when_it_is_declared() {
    const TYPE: &str =
        "type R : Own { ok(s: Str), error(code: i64) }\nproc r(n: i64) -> R { if 0 < n { R.ok(\"x\") } else { R.error(n) } }\n";
    const FREE: &str = "proc R.free(v: R) -> Unit { io.print_i64(7); match v { ok(s) => Str.drop(s), error(c) => {} } }\n";
    const USE: &str = "proc both(v: R) -> R { let s = r(1)?; match v { ok(p) => Str.drop(p), error(c) => {} }; R.ok(s) }\n";
    let dir = TempDir::new("later-free");
    let (without, with) = (parse_with_std(&[TYPE, "", USE]), parse_with_std(&[TYPE, FREE, USE]));
    for (decls, calls) in [(&without, false), (&with, true), (&without, false), (&with, true)] {
        let cold = describe_all(&run(&mut CachedEnv::new(None), decls));
        let mut env = cached(dir.path());
        let warm = describe_all(&run(&mut env, decls));
        assert_eq!(cold.last().is_some_and(|r| r.contains("R.free")), calls, "{:?}", cold.last());
        eq_lines("a function that frees", &cold, &warm);
    }
    // What has no `?` is still reused.
    let mut env = cached(dir.path());
    assert!(run(&mut env, &with).iter().all(|r| r.is_ok()));
    assert_eq!(env.checked(), 0);
}

/// So it is with the function that gives the text of a value.
#[test]
fn a_text_is_not_reused_when_its_function_changed_or_moved() {
    const DATA: &str = "type Seat { seat(n: i64) }\n";
    const SHOW: &str = "fn Seat.show(x: Seat) -> Str { \"a seat\" }\n";
    const OTHER: &str = "fn Seat.show(x: Seat) -> Str { \"another\" }\n";
    const NONE: &str = "fn Seat.show(x: Seat) -> i64 { 1 }\n";
    const TEXT: &str = "fn text(x: Seat) -> Str { $\"{x}\" }\n";
    let dir = TempDir::new("moved-show");
    let near = format!("{DATA}{SHOW}");
    let here = format!("{SHOW}{TEXT}");
    for (files, accepted) in [
        ([&near, "", TEXT], true),
        ([DATA, SHOW, TEXT], false),
        ([DATA, "", &here], true),
        ([&format!("{DATA}{OTHER}"), "", TEXT], true),
        ([&format!("{DATA}{NONE}"), "", TEXT], false),
        ([DATA, "", TEXT], false),
    ] {
        let decls = parse_with_std(&files);
        let cold = describe_all(&run(&mut CachedEnv::new(None), &decls));
        for _ in 0..2 {
            let warm = run(&mut cached(dir.path()), &decls);
            assert_eq!(warm.last().is_some_and(|r| r.is_ok()), accepted, "{files:?}");
            eq_lines("a text", &cold, &describe_all(&warm));
        }
    }
}
